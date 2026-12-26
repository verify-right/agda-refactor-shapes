{-# OPTIONS --safe --without-K #-}

-- Sums over an index type in a commutative monoid. The summands are functions.
-- Exchange, scaling and splitting are separate records, because they concern
-- two sums, a second operation and two index types.
-- Reference: S. Lang, Algebra, 3rd ed., 2002, section I.1.
module Shape.Sum where

open import Level using (Level; _⊔_)
open import Relation.Binary.Structures using (IsEquivalence)

private variable
  i j k m r s : Level

record IsSum {I : Set i} {M : Set m} (_≈_ : M → M → Set r) (_∙_ : M → M → M) (ε : M) (sum : (I → M) → M) :
    Set (i ⊔ m ⊔ r) where
  field
    isEquivalence : IsEquivalence _≈_
    sum-cong : ∀ {f g : I → M} → (∀ u → f u ≈ g u) → sum f ≈ sum g
    sum-ε    : sum (λ _ → ε) ≈ ε
    sum-∙    : ∀ (f g : I → M) → sum (λ u → f u ∙ g u) ≈ (sum f ∙ sum g)

record IsScaling {I : Set i} {S : Set s} {M : Set m} (_≈_ : M → M → Set r) (_·_ : S → M → M) (sum : (I → M) → M) :
    Set (i ⊔ s ⊔ m ⊔ r) where
  field
    sum-· : ∀ c (f : I → M) → sum (λ u → c · f u) ≈ (c · sum f)

record IsExchange {I : Set i} {J : Set j} {M : Set m} (_≈_ : M → M → Set r) (sum : (I → M) → M) (sum′ : (J → M) → M) :
    Set (i ⊔ j ⊔ m ⊔ r) where
  field
    exchange : ∀ (f : I → J → M) → sum (λ u → sum′ (f u)) ≈ sum′ (λ v → sum (λ u → f u v))

-- A sum over K splits into the sums over I and J.
record IsSplitting {I : Set i} {J : Set j} {K : Set k} {M : Set m} (_≈_ : M → M → Set r) (_∙_ : M → M → M)
    (sum : (K → M) → M) (sum₁ : (I → M) → M) (sum₂ : (J → M) → M) (inl : I → K) (inr : J → K) : Set (i ⊔ j ⊔ k ⊔ m ⊔ r) where
  field
    split : ∀ (f : K → M) → sum f ≈ (sum₁ (λ u → f (inl u)) ∙ sum₂ (λ v → f (inr v)))

-- A map that preserves the monoid commutes with finite sums; as a law of φ:
record PreservesSum {I : Set i} {M : Set m} {N : Set k} (_≈_ : N → N → Set r) (sum : (I → M) → M) (sum′ : (I → N) → N)
    (φ : M → N) : Set (i ⊔ m ⊔ k ⊔ r) where
  field
    φ-sum : ∀ (f : I → M) → φ (sum f) ≈ sum′ (λ u → φ (f u))

module _ {I : Set i} {M : Set m} {_≈_ : M → M → Set r} {_∙_ : M → M → M} {ε : M} {sum : (I → M) → M}
    (S : IsSum _≈_ _∙_ ε sum) where
  open IsSum S
  open IsEquivalence isEquivalence

  sum-zero : ∀ {f : I → M} → (∀ u → f u ≈ ε) → sum f ≈ ε
  sum-zero p = trans (sum-cong p) sum-ε
