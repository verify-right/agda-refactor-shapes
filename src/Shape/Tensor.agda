{-# OPTIONS --safe --without-K #-}

-- A tensor product on the arrows of a category: a functor of two arguments with
-- a unit and associativity. Examples are the Kronecker product of matrices and
-- the product of functions.
--
-- The objects i ⊗ a and a, or (a ⊗ b) ⊗ c and a ⊗ (b ⊗ c), are usually only
-- isomorphic. The maps ρ and α move arrows along these isomorphisms, so ⊗-unit
-- and ⊗-assoc say that the isomorphisms are natural. The coherence laws between
-- the isomorphisms (triangle and pentagon) are not part of the record.
-- Reference: S. Mac Lane, Categories for the Working Mathematician, 2nd ed.,
-- 1998, chapter VII, section 1.
module Shape.Tensor where

open import Data.Product.Base using (_×_; _,_; proj₂; map)
open import Data.Unit.Polymorphic.Base using (⊤; tt)
open import Function.Base using (_∘_)
open import Level using (Level; _⊔_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂)
open import Shape.Category using (IsCategory)
open import Shape.Tambara using (IsTambara)
open import Relation.Binary.Structures using (IsEquivalence)

private variable
  o h r : Level

record IsTensor {Obj : Set o} {Hom : Obj → Obj → Set h} {_⊗₀_ : Obj → Obj → Obj} {unit : Obj}
    (_≈_ : ∀ {a b} → Hom a b → Hom a b → Set r) (id : ∀ {a} → Hom a a)
    (_⨾_ : ∀ {a b c} → Hom a b → Hom b c → Hom a c)
    (_⊗_ : ∀ {a b c d} → Hom a b → Hom c d → Hom (a ⊗₀ c) (b ⊗₀ d))
    (ρ : ∀ {a b} → Hom (unit ⊗₀ a) (unit ⊗₀ b) → Hom a b)
    (α : ∀ {a b c d e f} → Hom ((a ⊗₀ b) ⊗₀ c) ((d ⊗₀ e) ⊗₀ f) → Hom (a ⊗₀ (b ⊗₀ c)) (d ⊗₀ (e ⊗₀ f))) :
    Set (o ⊔ h ⊔ r) where
  field
    ⊗-cong  : ∀ {a b c d} {f f′ : Hom a b} {g g′ : Hom c d} → f ≈ f′ → g ≈ g′ → (f ⊗ g) ≈ (f′ ⊗ g′)
    ⊗-id    : ∀ {a b} → (id {a} ⊗ id {b}) ≈ id
    ⊗-⨾     : ∀ {a b c x y z} (f : Hom a b) (g : Hom x y) (k : Hom b c) (l : Hom y z) →
              ((f ⊗ g) ⨾ (k ⊗ l)) ≈ ((f ⨾ k) ⊗ (g ⨾ l))
    ρ-cong  : ∀ {a b} {f g : Hom (unit ⊗₀ a) (unit ⊗₀ b)} → f ≈ g → ρ f ≈ ρ g
    α-cong  : ∀ {a b c d e f} {k l : Hom ((a ⊗₀ b) ⊗₀ c) ((d ⊗₀ e) ⊗₀ f)} → k ≈ l → α k ≈ α l
    ⊗-unit  : ∀ {a b} (f : Hom a b) → ρ (id ⊗ f) ≈ f
    ⊗-assoc : ∀ {a b c d e f} (k : Hom a b) (l : Hom c d) (m : Hom e f) → α ((k ⊗ l) ⊗ m) ≈ (k ⊗ (l ⊗ m))

module _ {Obj : Set o} {Hom : Obj → Obj → Set h} {_⊗₀_ : Obj → Obj → Obj} {unit : Obj}
    {_≈_ : ∀ {a b} → Hom a b → Hom a b → Set r} {id : ∀ {a} → Hom a a}
    {_⨾_ : ∀ {a b c} → Hom a b → Hom b c → Hom a c}
    {_⊗_ : ∀ {a b c d} → Hom a b → Hom c d → Hom (a ⊗₀ c) (b ⊗₀ d)}
    {ρ : ∀ {a b} → Hom (unit ⊗₀ a) (unit ⊗₀ b) → Hom a b}
    {α : ∀ {a b c d e f} → Hom ((a ⊗₀ b) ⊗₀ c) ((d ⊗₀ e) ⊗₀ f) → Hom (a ⊗₀ (b ⊗₀ c)) (d ⊗₀ (e ⊗₀ f))}
    (C : IsCategory {Hom = Hom} _≈_ id _⨾_)
    (T : IsTensor {Hom = Hom} {_⊗₀_ = _⊗₀_} {unit = unit} _≈_ id _⨾_ _⊗_ ρ α) where
  open IsCategory C
  open IsTensor T
  private module E {a b} = IsEquivalence (isEquivalence {a} {b})

  -- f ⊗ g acts first on one factor and then on the other, in either order.
  split : ∀ {a b c d} (f : Hom a b) (g : Hom c d) → (f ⊗ g) ≈ ((f ⊗ id) ⨾ (id ⊗ g))
  split f g = E.sym (E.trans (⊗-⨾ f id id g) (⊗-cong (⨾-identityʳ f) (⨾-identityˡ g)))

  split′ : ∀ {a b c d} (f : Hom a b) (g : Hom c d) → (f ⊗ g) ≈ ((id ⊗ g) ⨾ (f ⊗ id))
  split′ f g = E.sym (E.trans (⊗-⨾ id g f id) (⊗-cong (⨾-identityˡ f) (⨾-identityʳ g)))

  -- Arrows on separate factors commute.
  exchange : ∀ {a b c d} (f : Hom a b) (g : Hom c d) → ((f ⊗ id) ⨾ (id ⊗ g)) ≈ ((id ⊗ g) ⨾ (f ⊗ id))
  exchange f g = E.trans (E.sym (split f g)) (split′ f g)

  ⊗-inverse : ∀ {a b c d} (f : Hom a b) (f′ : Hom b a) (g : Hom c d) (g′ : Hom d c) →
    (f ⨾ f′) ≈ id → (g ⨾ g′) ≈ id → ((f ⊗ g) ⨾ (f′ ⊗ g′)) ≈ id
  ⊗-inverse f f′ g g′ p q = E.trans (⊗-⨾ f g f′ g′) (E.trans (⊗-cong p q) ⊗-id)

  -- Arrows of the category form a Tambara module with strength g ↦ id ⊗ g.
  tensor-strength : IsTambara {Hom = Hom} {P = Hom} {_▷_ = _⊗₀_} {unit = unit} _≈_ id
    (λ f g p → f ⨾ (p ⨾ g)) _⊗_ ρ α (λ c g → id {c} ⊗ g)
  tensor-strength = record
    { strength-cong      = ⊗-cong E.refl
    ; strength-dinatural = λ l p → E.trans (⨾-identityˡ _) (E.trans
        (E.sym (exchange l p))
        (⨾-cong E.refl (E.sym (⨾-identityʳ _))))
    ; strength-natural   = λ f g p → E.sym (E.trans (⨾-cong E.refl (⊗-⨾ id p id g))
        (E.trans (⊗-⨾ id f _ _) (⊗-cong (E.trans (⨾-identityˡ _) (⨾-identityˡ _)) E.refl)))
    ; strength-unit      = ⊗-unit
    ; strength-⊗         = λ p → E.trans (α-cong (⊗-cong (E.sym ⊗-id) E.refl)) (⊗-assoc id id p)
    }

-- Types and functions, with the cartesian product.
functions : IsTensor {Obj = Set o} {Hom = λ a b → a → b} {_⊗₀_ = _×_} {unit = ⊤}
  (λ f g → ∀ x → f x ≡ g x) (λ x → x) (λ f g → g ∘ f) (λ f g → map f g)
  (λ f x → proj₂ (f (tt , x))) (λ { f (x , y , z) → let ((u , v) , w) = f ((x , y) , z) in u , v , w })
functions = record
  { ⊗-cong  = λ { p q (x , y) → cong₂ _,_ (p x) (q y) }
  ; ⊗-id    = λ _ → refl
  ; ⊗-⨾     = λ _ _ _ _ _ → refl
  ; ρ-cong  = λ e x → cong proj₂ (e (tt , x))
  ; α-cong  = λ { e (x , y , z) → cong (λ { ((u , v) , w) → u , v , w }) (e ((x , y) , z)) }
  ; ⊗-unit  = λ _ _ → refl
  ; ⊗-assoc = λ _ _ _ _ → refl
  }
