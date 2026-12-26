{-# OPTIONS --safe --without-K #-}

-- Universal property of a quotient: a map that respects _~_ factors through
-- the projection [_] in exactly one way.
-- Reference: M. Hofmann, Extensional Constructs in Intensional Type Theory,
-- 1997, section 3.2.6.
module Shape.Quotient where

open import Level using (Level; _⊔_)
open import Relation.Binary.Structures using (IsEquivalence)

private variable
  a b c q r s t : Level

record IsQuotient {A : Set a} {Q : Set q} {B : Set b} (_~_ : A → A → Set r) (_≈_ : B → B → Set s)
    ([_] : A → Q) (factor : (g : A → B) → (∀ {u v} → u ~ v → g u ≈ g v) → Q → B) : Set (a ⊔ q ⊔ b ⊔ r ⊔ s) where
  field
    isEquivalence : IsEquivalence _≈_
    factor-[] : ∀ g (p : ∀ {u v} → u ~ v → g u ≈ g v) u → factor g p [ u ] ≈ g u
    agree     : ∀ {φ ψ : Q → B} → (∀ u → φ [ u ] ≈ ψ [ u ]) → ∀ w → φ w ≈ ψ w

  open IsEquivalence isEquivalence public

  factor-unique : ∀ {φ : Q → B} g (p : ∀ {u v} → u ~ v → g u ≈ g v) → (∀ u → φ [ u ] ≈ g u) → ∀ w → φ w ≈ factor g p w
  factor-unique g p e = agree (λ u → trans (e u) (sym (factor-[] g p u)))

module _ {A : Set a} {Q : Set q} {B : Set b} {C : Set c} {_~_ : A → A → Set r} {_≈_ : B → B → Set s} {_≈′_ : C → C → Set t}
    {[_] : A → Q} {factor : (g : A → B) → (∀ {u v} → u ~ v → g u ≈ g v) → Q → B}
    {factor′ : (g : A → C) → (∀ {u v} → u ~ v → g u ≈′ g v) → Q → C}
    (E : IsQuotient _~_ _≈_ [_] factor) (E′ : IsQuotient _~_ _≈′_ [_] factor′) where

  fusion : (φ : B → C) (cong : ∀ {u v} → u ≈ v → φ u ≈′ φ v) → ∀ g (p : ∀ {u v} → u ~ v → g u ≈ g v) →
    ∀ w → φ (factor g p w) ≈′ factor′ (λ u → φ (g u)) (λ e → cong (p e)) w
  fusion φ cong g p = IsQuotient.factor-unique E′ _ _ (λ u → cong (IsQuotient.factor-[] E g p u))
