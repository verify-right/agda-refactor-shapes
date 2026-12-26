{-# OPTIONS --safe --without-K #-}

-- Monoids, homomorphisms and folds. A fold of a list is the homomorphism from
-- the free monoid that extends a function on the elements.
-- Reference: G. Hutton, A tutorial on the universality and expressiveness of
-- fold, 1999, https://www.cs.nott.ac.uk/~pszgmh/fold.pdf
module Shape.Fold where

open import Level using (Level; _⊔_)
open import Data.List.Base using (List; []; _∷_; [_]; _++_; concat; foldr; map)
open import Data.List.Relation.Binary.Permutation.Propositional as P using (_↭_)
open import Relation.Binary.Structures using (IsEquivalence)

private variable
  a b m n r s : Level

record IsMonoid {M : Set m} (_≈_ : M → M → Set r) (_∙_ : M → M → M) (ε : M) : Set (m ⊔ r) where
  field
    isEquivalence : IsEquivalence _≈_
    ∙-cong    : ∀ {u v w z} → u ≈ v → w ≈ z → (u ∙ w) ≈ (v ∙ z)
    identityˡ : ∀ u → (ε ∙ u) ≈ u
    identityʳ : ∀ u → (u ∙ ε) ≈ u
    assoc     : ∀ u v w → ((u ∙ v) ∙ w) ≈ (u ∙ (v ∙ w))

record IsHomomorphism {M : Set m} {N : Set n} (_≈_ : N → N → Set r) (_∙_ : M → M → M) (ε : M)
    (_∘_ : N → N → N) (ι : N) (φ : M → N) : Set (m ⊔ n ⊔ r) where
  field
    φ-ε : φ ε ≈ ι
    φ-∙ : ∀ u v → φ (u ∙ v) ≈ (φ u ∘ φ v)

-- A function defined by recursion on lists.
record IsFold {A : Set a} {B : Set b} (_≈_ : B → B → Set r) (step : A → B → B) (start : B) (h : List A → B) :
    Set (a ⊔ b ⊔ r) where
  field
    isEquivalence : IsEquivalence _≈_
    step-cong : ∀ {u v w} → v ≈ w → step u v ≈ step u w
    fold-[]   : h [] ≈ start
    fold-∷    : ∀ u us → h (u ∷ us) ≈ step u (h us)

-- The recursion preserves each relation that its steps preserve. Fusion is
-- the case R x y = φ x ≈ y.
module _ {A : Set a} {B : Set b} {C : Set m} {_≈_ : B → B → Set r} {_≈′_ : C → C → Set s}
    {step : A → B → B} {start : B} {h : List A → B} {step′ : A → C → C} {start′ : C} {h′ : List A → C}
    (F : IsFold _≈_ step start h) (G : IsFold _≈′_ step′ start′ h′) where
  private
    module F = IsFold F
    module G = IsFold G
    module E = IsEquivalence G.isEquivalence

  fold-fusion : (φ : B → C) → (∀ {u v} → u ≈ v → φ u ≈′ φ v) → φ start ≈′ start′ → (∀ u v → φ (step u v) ≈′ step′ u (φ v)) →
    ∀ us → φ (h us) ≈′ h′ us
  fold-fusion φ φ-cong p q []       = E.trans (φ-cong F.fold-[]) (E.trans p (E.sym G.fold-[]))
  fold-fusion φ φ-cong p q (u ∷ us) = E.trans (φ-cong (F.fold-∷ u us))
    (E.trans (q u _) (E.trans (G.step-cong (fold-fusion φ φ-cong p q us)) (E.sym (G.fold-∷ u us))))

-- foldMap: a homomorphism from the free monoid.
record IsListHomomorphism {A : Set a} {M : Set m} (_≈_ : M → M → Set r) (_∙_ : M → M → M) (ε : M) (h : List A → M) :
    Set (a ⊔ m ⊔ r) where
  field
    h-[] : h [] ≈ ε
    h-++ : ∀ us vs → h (us ++ vs) ≈ (h us ∙ h vs)

-- A fold whose step is u , v ↦ g u ∙ v is a homomorphism.
module _ {A : Set a} {M : Set m} {_≈_ : M → M → Set r} {_∙_ : M → M → M} {ε : M} {g : A → M} {h : List A → M}
    (O : IsMonoid _≈_ _∙_ ε) (F : IsFold _≈_ (λ u v → g u ∙ v) ε h) where
  open IsMonoid O
  open IsEquivalence isEquivalence
  open IsFold F using (fold-[]; fold-∷)

  foldMap-homomorphism : IsListHomomorphism _≈_ _∙_ ε h
  foldMap-homomorphism = record { h-[] = fold-[] ; h-++ = go }
    where
    go : ∀ us vs → h (us ++ vs) ≈ (h us ∙ h vs)
    go [] vs = sym (trans (∙-cong fold-[] refl) (identityˡ _))
    go (u ∷ us) vs = trans (fold-∷ u _) (trans (∙-cong refl (go us vs))
      (trans (sym (assoc _ _ _)) (∙-cong (sym (fold-∷ u us)) refl)))

module _ {A : Set a} {M : Set m} {_≈_ : M → M → Set r} {_∙_ : M → M → M} {ε : M} {h : List A → M}
    (O : IsMonoid _≈_ _∙_ ε) (H : IsListHomomorphism _≈_ _∙_ ε h) where
  open IsMonoid O
  open IsEquivalence isEquivalence
  open IsListHomomorphism H

  -- h is determined by its values on lists of length one.
  h-∷ : ∀ u us → h (u ∷ us) ≈ (h [ u ] ∙ h us)
  h-∷ u us = h-++ [ u ] us

  h-concat : ∀ uss → h (concat uss) ≈ foldr (λ us v → h us ∙ v) ε uss
  h-concat []         = h-[]
  h-concat (us ∷ uss) = trans (h-++ us (concat uss)) (∙-cong refl (h-concat uss))

  h-map : ∀ {B : Set b} (k : B → A) us → h (map k us) ≈ foldr (λ u v → h [ k u ] ∙ v) ε us
  h-map k []       = h-[]
  h-map k (u ∷ us) = trans (h-∷ (k u) (map k us)) (∙-cong refl (h-map k us))

  -- In a commutative monoid the order of the elements does not matter.
  h-↭ : (∀ u v → (u ∙ v) ≈ (v ∙ u)) → ∀ {us vs} → us ↭ vs → h us ≈ h vs
  h-↭ comm P.refl = refl
  h-↭ comm (P.prep u p) = trans (h-∷ u _) (trans (∙-cong refl (h-↭ comm p)) (sym (h-∷ u _)))
  h-↭ comm {_ ∷ _ ∷ us} {_ ∷ _ ∷ vs} (P.swap u v p) = trans (h-++ (u ∷ [ v ]) us)
    (trans (∙-cong (trans (h-∷ u [ v ]) (trans (comm _ _) (sym (h-∷ v [ u ])))) (h-↭ comm p)) (sym (h-++ (v ∷ [ u ]) vs)))
  h-↭ comm (P.trans p q) = trans (h-↭ comm p) (h-↭ comm q)
