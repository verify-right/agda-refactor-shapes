{-# OPTIONS --safe --without-K #-}

-- Natural transformations, and the Yoneda lemma for functors of both
-- variances: a natural family is determined by its value at the identity. The
-- case of a monoid action is Shape.Action.yoneda-action.
-- Reference: E. Riehl, Category Theory in Context, 2016, chapter 2,
-- https://math.jhu.edu/~eriehl/context.pdf
module Shape.Natural where

open import Level using (Level; _⊔_; suc)
open import Relation.Binary.Structures using (IsEquivalence)

private variable
  a f g h r s : Level

record IsNatural {F : Set a → Set f} {G : Set a → Set g} (_≈_ : ∀ {A} → G A → G A → Set r)
    (mapF : ∀ {A B} → (A → B) → F A → F B) (mapG : ∀ {A B} → (A → B) → G A → G B)
    (η : ∀ {A} → F A → G A) : Set (suc a ⊔ f ⊔ g ⊔ r) where
  field
    isEquivalence : ∀ {A} → IsEquivalence (_≈_ {A})
    natural : ∀ {A B} (k : A → B) (u : F A) → η (mapF k u) ≈ mapG k (η u)

-- Vertical composition.
module _ {F : Set a → Set f} {G : Set a → Set g} {H : Set a → Set h}
    {_≈_ : ∀ {A} → G A → G A → Set r} {_≈′_ : ∀ {A} → H A → H A → Set s}
    {mapF : ∀ {A B} → (A → B) → F A → F B} {mapG : ∀ {A B} → (A → B) → G A → G B} {mapH : ∀ {A B} → (A → B) → H A → H B}
    {η : ∀ {A} → F A → G A} {ε : ∀ {A} → G A → H A}
    (N : IsNatural {F = F} {G = G} _≈_ mapF mapG η) (N′ : IsNatural {F = G} {G = H} _≈′_ mapG mapH ε)
    (ε-cong : ∀ {A} {u v : G A} → u ≈ v → ε u ≈′ ε v) where

  natural-∘ : ∀ {A B} (k : A → B) (u : F A) → ε (η (mapF k u)) ≈′ mapH k (ε (η u))
  natural-∘ k u = IsEquivalence.trans (IsNatural.isEquivalence N′) (ε-cong (IsNatural.natural N k u)) (IsNatural.natural N′ k _)

-- Covariant: natural transformations (A → -) → F are elements of F A.
record IsYoneda {F : Set a → Set f} {A : Set a} (_≈_ : ∀ {B} → F B → F B → Set r)
    (map : ∀ {B C} → (B → C) → F B → F C) (α : ∀ {B} → (A → B) → F B) : Set (suc a ⊔ f ⊔ r) where
  field
    isEquivalence : ∀ {B} → IsEquivalence (_≈_ {B})
    α-natural : ∀ {B C} (k : B → C) (l : A → B) → α (λ u → k (l u)) ≈ map k (α l)

module _ {F : Set a → Set f} {A : Set a} {_≈_ : ∀ {B} → F B → F B → Set r} {map : ∀ {B C} → (B → C) → F B → F C}
    {α : ∀ {B} → (A → B) → F B} (Y : IsYoneda {F = F} _≈_ map α) where

  yoneda : ∀ {B} (k : A → B) → α k ≈ map k (α (λ u → u))
  yoneda k = IsYoneda.α-natural Y k (λ u → u)

-- Contravariant: natural transformations (- → A) → F are elements of F A.
record IsCoyoneda {F : Set a → Set f} {A : Set a} (_≈_ : ∀ {B} → F B → F B → Set r)
    (contramap : ∀ {B C} → (B → C) → F C → F B) (α : ∀ {B} → (B → A) → F B) : Set (suc a ⊔ f ⊔ r) where
  field
    isEquivalence : ∀ {B} → IsEquivalence (_≈_ {B})
    α-natural : ∀ {B C} (l : C → A) (k : B → C) → α (λ u → l (k u)) ≈ contramap k (α l)

module _ {F : Set a → Set f} {A : Set a} {_≈_ : ∀ {B} → F B → F B → Set r} {contramap : ∀ {B C} → (B → C) → F C → F B}
    {α : ∀ {B} → (B → A) → F B} (Y : IsCoyoneda {F = F} _≈_ contramap α) where

  yoneda-op : ∀ {B} (k : B → A) → α k ≈ contramap k (α (λ u → u))
  yoneda-op k = IsCoyoneda.α-natural Y (λ u → u) k
