{-# OPTIONS --safe --without-K #-}

-- Lenses: a part A of a state S that can be read and replaced.
-- Reference: J. N. Foster et al., Combinators for bidirectional tree
-- transformations, 2007, https://doi.org/10.1145/1232420.1232424
module Shape.Lens where

open import Level using (Level; _⊔_)
open import Relation.Binary.Structures using (IsEquivalence)

private variable
  a s q r : Level

record IsLens {S : Set s} {A : Set a} (_≈_ : S → S → Set q) (_≈′_ : A → A → Set r) (get : S → A) (put : S → A → S) :
    Set (a ⊔ s ⊔ q ⊔ r) where
  field
    isEquivalence : IsEquivalence _≈_
    get-put : ∀ t u → get (put t u) ≈′ u
    put-get : ∀ t → put t (get t) ≈ t
    put-put : ∀ t u v → put (put t u) v ≈ put t v
    put-cong : ∀ t {u v} → u ≈′ v → put t u ≈ put t v

module _ {S : Set s} {A : Set a} {_≈_ : S → S → Set q} {_≈′_ : A → A → Set r} {get : S → A} {put : S → A → S}
    (L : IsLens _≈_ _≈′_ get put) where
  open IsLens L
  open IsEquivalence isEquivalence

  put-same : ∀ t u → put (put t u) u ≈ put t u
  put-same t u = put-put t u u

  modify-∘ : (g h : A → A) → ∀ t → put (put t (h (get t))) (g (get (put t (h (get t))))) ≈ put t (g (get (put t (h (get t)))))
  modify-∘ g h t = put-put t _ _
