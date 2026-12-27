{-# OPTIONS --safe --without-K #-}

-- Sums over the fibres of a map f : I → J, push f w j = Σ_{f i = j} w i.
-- This is the left Kan extension along f with sets replaced by their sizes.
-- With products for sums and powers for _·_ the same laws describe
-- Π_{f i = j} w i, which is the right Kan extension in the same sense.
-- Reference: S. Mac Lane, Categories for the Working Mathematician,
-- 2nd ed., 1998, chapter X.
module Shape.Fibre where

open import Level using (Level; _⊔_)
open import Relation.Binary.Structures using (IsEquivalence)

private variable
  d i j k m r s : Level

-- push f is adjoint to composition with f, for the pairing Σ w · g.
record IsFibreSum {I : Set i} {J : Set j} {M : Set m} {S : Set s} (_≈_ : M → M → Set r) (_·_ : M → S → M)
    (sum : (I → M) → M) (sum′ : (J → M) → M) (push : (I → J) → (I → M) → J → M) : Set (i ⊔ j ⊔ m ⊔ s ⊔ r) where
  field
    adjoint : ∀ (f : I → J) (w : I → M) (g : J → S) → sum′ (λ v → push f w v · g v) ≈ sum (λ u → w u · g (f u))

-- The same law for a named pairing, such as an expectation E w g.
record IsFibrePairing {I : Set i} {J : Set j} {M : Set m} {S : Set s} (_≈_ : M → M → Set r)
    (E : (I → M) → (I → S) → M) (E′ : (J → M) → (J → S) → M) (push : (I → J) → (I → M) → J → M) : Set (i ⊔ j ⊔ m ⊔ s ⊔ r) where
  field
    adjoint′ : ∀ (f : I → J) (w : I → M) (g : J → S) → E′ (push f w) g ≈ E w (λ u → g (f u))

-- Regrouping, where fibre f v w is the sum of w over the fibre of v.
record IsRegrouping {I : Set i} {J : Set j} {M : Set m} (_≈_ : M → M → Set r) (_·_ : M → M → M)
    (sum : (I → M) → M) (sum′ : (J → M) → M) (fibre : (I → J) → J → (I → M) → M) : Set (i ⊔ j ⊔ m ⊔ r) where
  field
    regrouping : ∀ (f : I → J) (g : J → M) (w : I → M) → sum (λ u → g (f u) · w u) ≈ sum′ (λ v → g v · fibre f v w)

-- The pairing with all functions determines the weights.
record IsSeparating {J : Set j} {M : Set m} {S : Set s} (_≈_ : M → M → Set r) (_·_ : M → S → M) (sum : (J → M) → M) :
    Set (j ⊔ m ⊔ s ⊔ r) where
  field
    isEquivalence : IsEquivalence _≈_
    separate : ∀ {v w : J → M} → (∀ (g : J → S) → sum (λ u → v u · g u) ≈ sum (λ u → w u · g u)) → ∀ u → v u ≈ w u

-- The same sums written with an indicator: ind (dec a b) is 1 if a = b, else 0.
record IsIndicator {I : Set i} {J : Set j} {M : Set m} {D : Set d} (_≈_ : M → M → Set r) (_·_ : M → M → M)
    (sum : (I → M) → M) (sum′ : (J → M) → M) (ind : D → M) (dec : J → J → D) : Set (i ⊔ j ⊔ m ⊔ r) where
  field
    regroup : ∀ (f : I → J) (w : I → M) → sum w ≈ sum′ (λ v → sum (λ u → ind (dec (f u) v) · w u))

record IsPoint {J : Set j} {M : Set m} {D : Set d} (_≈_ : M → M → Set r) (_·_ : M → M → M)
    (sum : (J → M) → M) (ind : D → M) (dec : J → J → D) : Set (j ⊔ m ⊔ r) where
  field
    point : ∀ (v : J) (g : J → M) → sum (λ u → ind (dec v u) · g u) ≈ g v

-- The indicator as one function of two elements.
record IsDelta {J : Set j} {M : Set m} (_≈_ : M → M → Set r) (_·_ : M → M → M) (sum : (J → M) → M) (δ : J → J → M) :
    Set (j ⊔ m ⊔ r) where
  field
    delta : ∀ (v : J) (g : J → M) → sum (λ u → δ v u · g u) ≈ g v

-- The adjunction determines push.
module _ {I : Set i} {J : Set j} {M : Set m} {S : Set s} {_≈_ : M → M → Set r} {_·_ : M → S → M}
    {sum : (I → M) → M} {sum′ : (J → M) → M} {push : (I → J) → (I → M) → J → M}
    (P : IsFibreSum _≈_ _·_ sum sum′ push) (D : IsSeparating _≈_ _·_ sum′) where
  open IsFibreSum P
  open IsSeparating D
  open IsEquivalence isEquivalence

  push-unique : ∀ f w (v : J → M) → (∀ g → sum′ (λ u → v u · g u) ≈ sum (λ u → w u · g (f u))) → ∀ u → v u ≈ push f w u
  push-unique f w v p = separate (λ g → trans (p g) (sym (adjoint f w g)))

module _ {J : Set j} {M : Set m} {S : Set s} {_≈_ : M → M → Set r} {_·_ : M → S → M}
    {sum : (J → M) → M} {push : (J → J) → (J → M) → J → M}
    (P : IsFibreSum _≈_ _·_ sum sum push) (D : IsSeparating _≈_ _·_ sum) where
  open IsFibreSum P
  open IsSeparating D

  push-id : ∀ w v → push (λ u → u) w v ≈ w v
  push-id w = separate (adjoint (λ u → u) w)

-- Adjoints compose, so push is a functor.
module _ {I : Set i} {J : Set j} {K : Set k} {M : Set m} {S : Set s} {_≈_ : M → M → Set r} {_·_ : M → S → M}
    {sum : (I → M) → M} {sum′ : (J → M) → M} {sum″ : (K → M) → M}
    {push : (I → J) → (I → M) → J → M} {push′ : (J → K) → (J → M) → K → M} {push″ : (I → K) → (I → M) → K → M}
    (P : IsFibreSum _≈_ _·_ sum sum′ push) (P′ : IsFibreSum _≈_ _·_ sum′ sum″ push′)
    (P″ : IsFibreSum _≈_ _·_ sum sum″ push″) (D : IsSeparating _≈_ _·_ sum″) where
  open IsSeparating D
  open IsEquivalence isEquivalence

  push-∘ : ∀ (f : I → J) (g : J → K) w v → push′ g (push f w) v ≈ push″ (λ u → g (f u)) w v
  push-∘ f g w = separate (λ h →
    trans (IsFibreSum.adjoint P′ g (push f w) h)
      (trans (IsFibreSum.adjoint P f w (λ v → h (g v))) (sym (IsFibreSum.adjoint P″ (λ u → g (f u)) w h))))
