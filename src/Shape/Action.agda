{-# OPTIONS --safe --without-K #-}

-- A monoid (G, ∙, ε) acts on X. Examples: scalars on vectors, matrices on
-- vectors, permutations on lists. Only the laws of the action are assumed.
-- Reference: S. Mac Lane, Categories for the Working Mathematician, VII.4.
module Shape.Action where

open import Level using (Level; _⊔_)
open import Relation.Binary.Structures using (IsEquivalence)

private variable
  g x y z r s t : Level

record IsAction {G : Set g} {X : Set x} (_~_ : G → G → Set s) (_≈_ : X → X → Set r)
    (_∙_ : G → G → G) (ε : G) (act : G → X → X) : Set (g ⊔ x ⊔ r ⊔ s) where
  field
    isEquivalence : IsEquivalence _≈_
    act-cong : ∀ {a b u v} → a ~ b → u ≈ v → act a u ≈ act b v
    act-ε    : ∀ u → act ε u ≈ u
    act-∙    : ∀ a b u → act (a ∙ b) u ≈ act a (act b u)

  open IsEquivalence isEquivalence public

module _ {G : Set g} {X : Set x} {_~_ : G → G → Set s} {_≈_ : X → X → Set r}
    {_∙_ : G → G → G} {ε : G} {act : G → X → X} (A : IsAction _~_ _≈_ _∙_ ε act) where
  open IsAction A

  -- Commuting elements act in either order.
  act-comm : ∀ a b → (a ∙ b) ~ (b ∙ a) → ∀ u → act a (act b u) ≈ act b (act a u)
  act-comm a b p u = trans (sym (act-∙ a b u)) (trans (act-cong p refl) (act-∙ b a u))

  -- A left inverse in G gives a left inverse of the map.
  act-inverse : ∀ a b → (a ∙ b) ~ ε → ∀ u → act a (act b u) ≈ u
  act-inverse a b p u = trans (sym (act-∙ a b u)) (trans (act-cong p refl) (act-ε u))

-- A map that commutes with two actions of the same elements.
record IsEquivariant {G : Set g} {X : Set x} {Y : Set y} (_≈_ : Y → Y → Set r)
    (act : G → X → X) (act′ : G → Y → Y) (φ : X → Y) : Set (g ⊔ x ⊔ y ⊔ r) where
  field equivariant : ∀ a u → φ (act a u) ≈ act′ a (φ u)

module _ {G : Set g} {X : Set x} {Y : Set y} {Z : Set z} {_≈_ : Y → Y → Set r} {_≈′_ : Z → Z → Set t}
    {act : G → X → X} {act′ : G → Y → Y} {act″ : G → Z → Z} {φ : X → Y} {ψ : Y → Z}
    (P : IsEquivariant _≈_ act act′ φ) (Q : IsEquivariant _≈′_ act′ act″ ψ) where

  equivariant-∘ : (∀ {u v w} → u ≈′ v → v ≈′ w → u ≈′ w) → (∀ {u v} → u ≈ v → ψ u ≈′ ψ v) →
    ∀ a u → ψ (φ (act a u)) ≈′ act″ a (ψ (φ u))
  equivariant-∘ trans cong a u = trans (cong (IsEquivariant.equivariant P a u)) (IsEquivariant.equivariant Q a (φ u))

-- The Yoneda lemma for an action: a map from the monoid acting on itself is
-- determined by its value at ε. For the regular action this is Cayley's theorem.
module _ {G : Set g} {X : Set x} {_~_ : G → G → Set s} {_≈_ : X → X → Set r} {_∙_ : G → G → G} {ε : G}
    {act : G → X → X} {φ : G → X} (E : IsEquivalence _≈_) (P : IsEquivariant _≈_ _∙_ act φ) where
  open IsEquivalence E

  yoneda-action : (∀ {a b} → a ~ b → φ a ≈ φ b) → (∀ a → (a ∙ ε) ~ a) → ∀ a → φ a ≈ act a (φ ε)
  yoneda-action φ-cong identityʳ a = trans (sym (φ-cong (identityʳ a))) (IsEquivariant.equivariant P a ε)
