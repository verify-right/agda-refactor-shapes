{-# OPTIONS --safe --without-K #-}

-- Tambara modules: a family P a b, contravariant in a and covariant in b, with a
-- map strength c : P a b → P (c ▷ a) (c ▷ b) that is natural in a and b,
-- dinatural in c, and respects the unit and the product of the c's.
--
-- Objects need not be types: for matrices they are sizes, see Shape.Tensor.
-- For types and functions, ▷ = × gives strong profunctors (lenses) and ▷ = ⊎
-- gives choice profunctors (prisms).
--
-- unit ▷ a and a, or (c ▷ d) ▷ a and c ▷ (d ▷ a), are usually only isomorphic;
-- ρ and α move elements of P along these isomorphisms.
-- References: C. Pastro, R. Street, Doubles for monoidal categories, 2008,
-- https://arxiv.org/abs/0711.1859; B. Clarke and others, Profunctor Optics, a
-- Categorical Update, 2024, https://arxiv.org/abs/2001.07488, Definition 4.1,
-- here for a category acting on itself.
module Shape.Tambara where

open import Level using (Level; _⊔_)
open import Relation.Binary.Structures using (IsEquivalence)

private variable
  o h p r : Level

record IsTambara {Obj : Set o} {Hom : Obj → Obj → Set h} {P : Obj → Obj → Set p} {_▷_ : Obj → Obj → Obj} {unit : Obj}
    (_≈_ : ∀ {a b} → P a b → P a b → Set r) (id : ∀ {a} → Hom a a)
    (dimap : ∀ {a b c d} → Hom c a → Hom b d → P a b → P c d)
    (_▷₁_ : ∀ {a b c d} → Hom a b → Hom c d → Hom (a ▷ c) (b ▷ d))
    (ρ : ∀ {a b} → P (unit ▷ a) (unit ▷ b) → P a b)
    (α : ∀ {a b c d e f} → P ((a ▷ b) ▷ c) ((d ▷ e) ▷ f) → P (a ▷ (b ▷ c)) (d ▷ (e ▷ f)))
    (strength : ∀ {a b} c → P a b → P (c ▷ a) (c ▷ b)) : Set (o ⊔ h ⊔ p ⊔ r) where
  field
    strength-cong : ∀ {a b c} {u v : P a b} → u ≈ v → strength c u ≈ strength c v
    strength-dinatural : ∀ {a b c d} (l : Hom c d) (u : P a b) →
      dimap id (l ▷₁ id) (strength c u) ≈ dimap (l ▷₁ id) id (strength d u)
    strength-natural : ∀ {a b a′ b′ c} (f : Hom a′ a) (g : Hom b b′) (u : P a b) →
      strength c (dimap f g u) ≈ dimap (id ▷₁ f) (id ▷₁ g) (strength c u)
    strength-unit : ∀ {a b} (u : P a b) → ρ (strength unit u) ≈ u
    strength-⊗ : ∀ {a b c d} (u : P a b) → α (strength (c ▷ d) u) ≈ strength c (strength d u)

-- An optic (f , g) acts on P; the action is natural. Of the laws above only
-- strength-natural is needed.
module _ {Obj : Set o} {Hom : Obj → Obj → Set h} {P : Obj → Obj → Set p} {_▷_ : Obj → Obj → Obj}
    {_≈_ : ∀ {a b} → P a b → P a b → Set r} {id : ∀ {a} → Hom a a}
    {_⨾_ : ∀ {a b c} → Hom a b → Hom b c → Hom a c}
    {dimap : ∀ {a b c d} → Hom c a → Hom b d → P a b → P c d}
    {_▷₁_ : ∀ {a b c d} → Hom a b → Hom c d → Hom (a ▷ c) (b ▷ d)}
    {strength : ∀ {a b} c → P a b → P (c ▷ a) (c ▷ b)}
    (isEquivalence : ∀ {a b} → IsEquivalence (_≈_ {a} {b}))
    (dimap-cong : ∀ {a b c d} {f : Hom c a} {g : Hom b d} {u v : P a b} → u ≈ v → dimap f g u ≈ dimap f g v)
    (dimap-⨾ : ∀ {a b c d a′ b′} (f : Hom c a) (g : Hom b d) (f′ : Hom a′ c) (g′ : Hom d b′) (u : P a b) →
      dimap f′ g′ (dimap f g u) ≈ dimap (f′ ⨾ f) (g ⨾ g′) u)
    (strength-natural : ∀ {a b a′ b′ c} (f : Hom a′ a) (g : Hom b b′) (u : P a b) →
      strength c (dimap f g u) ≈ dimap (id ▷₁ f) (id ▷₁ g) (strength c u)) where
  private module E {a b} = IsEquivalence (isEquivalence {a} {b})

  optic-natural : ∀ {s t a b a′ b′ c} (f : Hom s (c ▷ a)) (g : Hom (c ▷ b) t) (k : Hom a a′) (l : Hom b′ b) (u : P a′ b′) →
    dimap f g (strength c (dimap k l u)) ≈ dimap (f ⨾ (id ▷₁ k)) ((id ▷₁ l) ⨾ g) (strength c u)
  optic-natural f g k l u = E.trans (dimap-cong (strength-natural k l u)) (dimap-⨾ _ _ _ _ _)
