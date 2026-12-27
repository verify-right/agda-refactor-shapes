{-# OPTIONS --safe --without-K #-}

-- Universal property of a free object F on generators X: each f : X → M
-- extends along η : X → F to exactly one structure-preserving map lift f.
--
--   lists              η x = x ∷ []     lift = foldMap
--   polynomials        η = variable     lift = evaluation
--   free modules       η = basis        lift = linear extension
--
-- Hom says which maps F → M preserve the structure.
-- Reference: E. Riehl, Category Theory in Context, 2016, section 4.6,
-- https://math.jhu.edu/~eriehl/context.pdf
module Shape.Extension where

open import Level using (Level; _⊔_)
open import Relation.Binary.Structures using (IsEquivalence)

private variable
  x f m n p r s t h k : Level

record IsExtension {X : Set x} {F : Set f} {M : Set m} (_≈_ : M → M → Set r)
    (η : X → F) (lift : (X → M) → F → M) (Hom : (F → M) → Set h) : Set (x ⊔ f ⊔ m ⊔ r ⊔ h) where
  field
    isEquivalence : IsEquivalence _≈_
    lift-hom : ∀ g → Hom (lift g)
    lift-η   : ∀ g a → lift g (η a) ≈ g a
    unique   : ∀ {φ g} → Hom φ → (∀ a → φ (η a) ≈ g a) → ∀ u → φ u ≈ lift g u

  open IsEquivalence isEquivalence public

module _ {X : Set x} {F : Set f} {M : Set m} {_≈_ : M → M → Set r} {η : X → F} {lift : (X → M) → F → M}
    {Hom : (F → M) → Set h} (E : IsExtension _≈_ η lift Hom) where
  open IsExtension E

  lift-cong : ∀ {g g′} → (∀ a → g a ≈ g′ a) → ∀ u → lift g u ≈ lift g′ u
  lift-cong {g} p = unique (lift-hom g) (λ a → trans (lift-η g a) (p a))

  -- Structure-preserving maps that agree on the generators are equal.
  agree : ∀ {φ ψ} → Hom φ → Hom ψ → (∀ a → φ (η a) ≈ ψ (η a)) → ∀ u → φ u ≈ ψ u
  agree Hφ Hψ p u = trans (unique Hφ p u) (sym (unique Hψ (λ _ → refl) u))

  -- A structure-preserving map is the extension of its values on the generators.
  determined : ∀ {φ} → Hom φ → ∀ u → φ u ≈ lift (λ a → φ (η a)) u
  determined Hφ = unique Hφ (λ _ → refl)

-- A map φ after an extension is the extension of φ ∘ g.
module _ {X : Set x} {F : Set f} {M : Set m} {N : Set n} {_≈_ : M → M → Set r} {_≈′_ : N → N → Set s}
    {η : X → F} {lift : (X → M) → F → M} {lift′ : (X → N) → F → N} {Hom : (F → M) → Set h} {Hom′ : (F → N) → Set k}
    (E : IsExtension _≈_ η lift Hom) (E′ : IsExtension _≈′_ η lift′ Hom′) where

  fusion : (φ : M → N) → (∀ {a b} → a ≈ b → φ a ≈′ φ b) → ∀ g → Hom′ (λ u → φ (lift g u)) →
    ∀ u → φ (lift g u) ≈′ lift′ (λ a → φ (g a)) u
  fusion φ φ-cong g H = IsExtension.unique E′ H (λ a → φ-cong (IsExtension.lift-η E g a))

-- Extending the generators themselves gives the identity.
module _ {X : Set x} {F : Set f} {_≈_ : F → F → Set r} {η : X → F} {lift : (X → F) → F → F}
    {Hom : (F → F) → Set h} (E : IsExtension _≈_ η lift Hom) where
  open IsExtension E

  lift-id : Hom (λ u → u) → ∀ u → lift η u ≈ u
  lift-id H u = sym (unique H (λ _ → refl) u)

-- Substitution, then extension: the associativity law of a monad.
module _ {X : Set x} {F : Set f} {Y : Set n} {G : Set p} {M : Set m} {_≈_ : G → G → Set r} {_≈′_ : M → M → Set s}
    {η : X → F} {η′ : Y → G} {bind : (X → G) → F → G} {lift : (Y → M) → G → M} {lift′ : (X → M) → F → M}
    {Hom : (F → G) → Set h} {Hom₁ : (G → M) → Set k} {Hom₂ : (F → M) → Set t}
    (B : IsExtension _≈_ η bind Hom) (E : IsExtension _≈′_ η′ lift Hom₁) (E′ : IsExtension _≈′_ η lift′ Hom₂) where

  lift-bind : ∀ g → (∀ {a b} → a ≈ b → lift g a ≈′ lift g b) → ∀ σ → Hom₂ (λ u → lift g (bind σ u)) →
    ∀ u → lift g (bind σ u) ≈′ lift′ (λ a → lift g (σ a)) u
  lift-bind g cong σ H = fusion B E′ (lift g) cong σ H

  -- σ sends generators to generators: renaming, or map.
  lift-map : ∀ g → (∀ {a b} → a ≈ b → lift g a ≈′ lift g b) → (ρ : X → Y) → Hom₂ (λ u → lift g (bind (λ a → η′ (ρ a)) u)) →
    ∀ u → lift g (bind (λ a → η′ (ρ a)) u) ≈′ lift′ (λ a → g (ρ a)) u
  lift-map g cong ρ H u = IsExtension.trans E′ (lift-bind g cong _ H u) (lift-cong E′ (λ a → IsExtension.lift-η E g (ρ a)) u)

------------------------------------------------------------------------
-- Uniqueness without existence

-- The generators determine every structure-preserving map: η is epic for these
-- maps. Hom is the hypothesis of the theorem, such as linear, multilinear or additive.
record IsGenerating {X : Set x} {F : Set f} {M : Set m} (_≈_ : M → M → Set r) (η : X → F) (Hom : (F → M) → Set h) :
    Set (x ⊔ f ⊔ m ⊔ r ⊔ h) where
  field equal-on : ∀ {φ ψ} → Hom φ → Hom ψ → (∀ a → φ (η a) ≈ ψ (η a)) → ∀ u → φ u ≈ ψ u

-- The same as a formula: φ u is computed from the values of φ on the generators.
record IsExpansion {X : Set x} {F : Set f} {M : Set m} (_≈_ : M → M → Set r) (η : X → F) (lift : (X → M) → F → M)
    (Hom : (F → M) → Set h) : Set (x ⊔ f ⊔ m ⊔ r ⊔ h) where
  field expand : ∀ {φ} → Hom φ → ∀ u → φ u ≈ lift (λ a → φ (η a)) u

module _ {X : Set x} {F : Set f} {M : Set m} {_≈_ : M → M → Set r} {η : X → F} {lift : (X → M) → F → M}
    {Hom : (F → M) → Set h} where

  generating : IsExtension _≈_ η lift Hom → IsGenerating _≈_ η Hom
  generating E = record { equal-on = agree E }

  expansion : IsExtension _≈_ η lift Hom → IsExpansion _≈_ η lift Hom
  expansion E = record { expand = determined E }

  module _ (equivalence : IsEquivalence _≈_) (lift-hom : ∀ g → Hom (lift g)) (lift-η : ∀ g a → lift g (η a) ≈ g a) where
    open IsEquivalence equivalence

    -- Uniqueness and existence together are the universal property.
    extension : IsGenerating _≈_ η Hom → IsExtension _≈_ η lift Hom
    extension G = record { isEquivalence = equivalence ; lift-hom = lift-hom ; lift-η = lift-η
      ; unique = λ Hφ e → IsGenerating.equal-on G Hφ (lift-hom _) (λ a → trans (e a) (sym (lift-η _ a))) }

    extension′ : (∀ {g g′} → (∀ a → g a ≈ g′ a) → ∀ u → lift g u ≈ lift g′ u) → IsExpansion _≈_ η lift Hom → IsExtension _≈_ η lift Hom
    extension′ lift-cong G = record { isEquivalence = equivalence ; lift-hom = lift-hom ; lift-η = lift-η
      ; unique = λ Hφ e u → trans (IsExpansion.expand G Hφ u) (lift-cong e u) }
