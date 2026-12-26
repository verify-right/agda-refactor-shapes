{-# OPTIONS --safe --without-K #-}

-- Maps of functions that preserve pointwise operations and relations, such as
-- linear maps of coordinate vectors, the zeta transform and matrix products.
-- Reference: S. Lang, Algebra, 3rd ed., 2002, section III.1.
module Shape.Pointwise where

open import Level using (Level; _⊔_)

private variable
  i j m n p r s : Level

-- A relation that holds at each index is preserved. The relations may be
-- equality, an order or divisibility.
record PreservesPointwise {I : Set i} {M : Set m} {N : Set n} (_~_ : M → M → Set r) (_~′_ : N → N → Set s) (φ : (I → M) → N) :
    Set (i ⊔ m ⊔ r ⊔ s) where
  field
    pointwise : ∀ {f g : I → M} → (∀ u → f u ~ g u) → φ f ~′ φ g

-- φ (f ∙ g) = φ f ∙ φ g, where both sides are functions.
record IsAdditive {I : Set i} {J : Set j} {M : Set m} {N : Set n} (_≈_ : (J → N) → (J → N) → Set r)
    (_∙_ : M → M → M) (_∘_ : N → N → N) (φ : (I → M) → J → N) : Set (i ⊔ m ⊔ r) where
  field
    additive : ∀ f g → φ (λ u → f u ∙ g u) ≈ (λ v → φ f v ∘ φ g v)

record IsHomogeneous {S : Set s} {I : Set i} {J : Set j} {M : Set m} {N : Set n} (_≈_ : (J → N) → (J → N) → Set r)
    (_·_ : S → M → M) (_·′_ : S → N → N) (φ : (I → M) → J → N) : Set (s ⊔ i ⊔ m ⊔ r) where
  field
    homogeneous : ∀ c f → φ (λ u → c · f u) ≈ (λ v → c ·′ φ f v)
