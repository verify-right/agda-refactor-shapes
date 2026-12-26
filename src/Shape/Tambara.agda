{-# OPTIONS --safe --without-K #-}

-- Tambara modules: a profunctor P with a map P A B → P (C ⊗ A) (C ⊗ B) that
-- is natural in A and B and dinatural in C. With ⊗ = × this is a strong
-- profunctor (lenses), with ⊗ = ⊎ a choice profunctor (prisms).
-- Reference: C. Pastro, R. Street, Doubles for monoidal categories, 2008,
-- https://arxiv.org/abs/0711.1859
module Shape.Tambara where

open import Level using (Level; _⊔_; suc)
open import Relation.Binary.Structures using (IsEquivalence)
open import Shape.Functor using (IsProfunctor)

private variable
  a f r : Level

record IsTambara {P : Set a → Set a → Set f} {_⊗_ : Set a → Set a → Set a} (_≈_ : ∀ {A B} → P A B → P A B → Set r)
    (dimap : ∀ {A B C D : Set a} → (C → A) → (B → D) → P A B → P C D)
    (_⊗₁_ : ∀ {A B C D : Set a} → (A → C) → (B → D) → (A ⊗ B) → (C ⊗ D))
    (strength : ∀ {A B C : Set a} → P A B → P (C ⊗ A) (C ⊗ B)) : Set (suc a ⊔ f ⊔ r) where
  field
    strength-cong : ∀ {A B C} {p q : P A B} → p ≈ q → strength {C = C} p ≈ strength q
    strength-dinatural : ∀ {A B C D} (l : C → D) (p : P A B) →
      dimap (λ u → u) (l ⊗₁ (λ v → v)) (strength p) ≈ dimap (l ⊗₁ (λ u → u)) (λ v → v) (strength p)
    strength-natural : ∀ {A B A′ B′ C} (h : A′ → A) (k : B → B′) (p : P A B) →
      strength {C = C} (dimap h k p) ≈ dimap ((λ c → c) ⊗₁ h) ((λ c → c) ⊗₁ k) (strength p)

-- An optic (α , β) acts on P; the action is natural.
module _ {P : Set a → Set a → Set f} {_⊗_ : Set a → Set a → Set a} {_≈_ : ∀ {A B} → P A B → P A B → Set r}
    {dimap : ∀ {A B C D : Set a} → (C → A) → (B → D) → P A B → P C D}
    {_⊗₁_ : ∀ {A B C D : Set a} → (A → C) → (B → D) → (A ⊗ B) → (C ⊗ D)}
    {strength : ∀ {A B C : Set a} → P A B → P (C ⊗ A) (C ⊗ B)}
    (D : IsProfunctor {P = P} _≈_ dimap) (T : IsTambara {P = P} {_⊗_ = _⊗_} _≈_ dimap _⊗₁_ strength)
    (dimap-cong : ∀ {A B C D} {h : C → A} {k : B → D} {p q : P A B} → p ≈ q → dimap h k p ≈ dimap h k q) where
  open IsProfunctor D
  open IsTambara T
  private module E {A B} = IsEquivalence (isEquivalence {A} {B})

  optic-natural : ∀ {S T A B A′ B′ C} (α : S → (C ⊗ A)) (β : (C ⊗ B) → T) (h : A → A′) (k : B′ → B) (p : P A′ B′) →
    dimap α β (strength (dimap h k p)) ≈ dimap (λ s → ((λ c → c) ⊗₁ h) (α s)) (λ y → β (((λ c → c) ⊗₁ k) y)) (strength p)
  optic-natural α β h k p = E.trans (dimap-cong (strength-natural h k p)) (E.sym (dimap-∘ _ _ _ _ _))
