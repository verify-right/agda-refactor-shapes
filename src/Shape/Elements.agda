{-# OPTIONS --safe --without-K #-}

-- The category of elements of a presheaf X (Grothendieck construction). An
-- object is u : X a. An arrow from u : X a to v : X b is an arrow f : a → b with
-- act f v ~ u, that is, u is obtained from v by f. P selects the arrows allowed;
-- it must contain identities and be closed under composition.
-- Reference: E. Riehl, Category Theory in Context, 2016, section 2.4,
-- https://math.jhu.edu/~eriehl/context.pdf
module Shape.Elements where

open import Data.Product.Base using (Σ; _×_; _,_; proj₁)
open import Level using (Level; _⊔_)
open import Relation.Binary.Structures using (IsEquivalence)
open import Shape.Category using (IsCategory; IsPresheaf)

private variable
  o o′ h h′ p r r′ s t x y : Level

Element : {Obj : Set o} {Hom : Obj → Obj → Set h} {X : Obj → Set x} (_~_ : ∀ {a} → X a → X a → Set s)
  (act : ∀ {a b} → Hom a b → X b → X a) (P : ∀ {a b} → Hom a b → Set p) → ∀ {a b} → X a → X b → Set (h ⊔ s ⊔ p)
Element {Hom = Hom} _~_ act P {a} {b} u v = Σ (Hom a b) λ f → P f × act f v ~ u

module _ {Obj : Set o} {Hom : Obj → Obj → Set h} {X : Obj → Set x} {_≈_ : ∀ {a b} → Hom a b → Hom a b → Set r}
    {id : ∀ {a} → Hom a a} {_⨾_ : ∀ {a b c} → Hom a b → Hom b c → Hom a c}
    {_~_ : ∀ {a} → X a → X a → Set s} {act : ∀ {a b} → Hom a b → X b → X a}
    (F : IsPresheaf {Hom = Hom} {X = X} _≈_ id _⨾_ _~_ act) (≈-refl : ∀ {a b} {f : Hom a b} → f ≈ f)
    (P : ∀ {a b} → Hom a b → Set p) (P-id : ∀ {a} → P (id {a}))
    (P-⨾ : ∀ {a b c} {f : Hom a b} {g : Hom b c} → P f → P g → P (f ⨾ g)) where
  open IsPresheaf F
  private
    module E {a} = IsEquivalence (isEquivalence {a})
    Arrow : ∀ {a b} → X a → X b → Set _
    Arrow {a} {b} = Element {Hom = Hom} {X} _~_ act P {a} {b}

  element-id : ∀ {a} (u : X a) → Arrow u u
  element-id u = id , P-id , act-id u

  element-⨾ : ∀ {a b c} {u : X a} {v : X b} {w : X c} → Arrow u v → Arrow v w → Arrow u w
  element-⨾ (f , pf , e) (g , pg , e′) = f ⨾ g , P-⨾ pf pg , E.trans (act-⨾ f g _) (E.trans (act-cong ≈-refl e′) e)

  -- Arrows are compared by their first component, so the laws are those of Hom.
  elements : IsCategory {Hom = Hom} _≈_ id _⨾_ →
    IsCategory {Obj = Σ Obj X} {Hom = λ (_ , u) (_ , v) → Arrow u v} (λ f g → proj₁ f ≈ proj₁ g) (λ {(_ , u)} → element-id u)
      (λ {(_ , u)} {(_ , v)} {(_ , w)} → element-⨾ {u = u} {v} {w})
  elements C = record
    { isEquivalence = λ {(a , _)} {(b , _)} → record { refl = C.refl {a} {b} ; sym = C.sym {a} {b} ; trans = C.trans {a} {b} }
    ; ⨾-cong        = λ {(a , _)} {(b , _)} {(c , _)} → Cat.⨾-cong {a} {b} {c}
    ; ⨾-identityˡ   = λ {(a , _)} {(b , _)} f → Cat.⨾-identityˡ {a} {b} (proj₁ f)
    ; ⨾-identityʳ   = λ {(a , _)} {(b , _)} f → Cat.⨾-identityʳ {a} {b} (proj₁ f)
    ; ⨾-assoc       = λ {(a , _)} {(b , _)} {(c , _)} {(d , _)} f g k → Cat.⨾-assoc {a} {b} {c} {d} (proj₁ f) (proj₁ g) (proj₁ k)
    }
    where
    module Cat = IsCategory C
    module C {a b} = IsEquivalence (Cat.isEquivalence {a} {b})

-- A map τ of elements over a map G of arrows sends arrows between elements to
-- arrows between their images, if τ (act f v) ~ act′ (G f) (τ′ v). Here τ and τ′
-- are its components at a and b. A natural transformation gives them for all objects.
element-map : {Obj : Set o} {Hom : Obj → Obj → Set h} {X : Obj → Set x} {_~_ : ∀ {a} → X a → X a → Set s}
  {act : ∀ {a b} → Hom a b → X b → X a} {P : ∀ {a b} → Hom a b → Set p}
  {Obj′ : Set o′} {Hom′ : Obj′ → Obj′ → Set h′} {Y : Obj′ → Set y} {_~′_ : ∀ {a} → Y a → Y a → Set t}
  {act′ : ∀ {a b} → Hom′ a b → Y b → Y a} {Q : ∀ {a b} → Hom′ a b → Set r′} {a b : Obj} {a′ b′ : Obj′} →
  (∀ {u v w : Y a′} → u ~′ v → v ~′ w → u ~′ w) →
  (G : Hom a b → Hom′ a′ b′) → (∀ {f} → P f → Q (G f)) →
  (τ : X a → Y a′) (τ′ : X b → Y b′) → (∀ {u v} → u ~ v → τ u ~′ τ v) →
  (∀ f v → act′ (G f) (τ′ v) ~′ τ (act f v)) →
  ∀ {u v} → Element {Hom = Hom} {X} _~_ act P u v → Element {Hom = Hom′} {Y} _~′_ act′ Q (τ u) (τ′ v)
element-map ~′-trans G G-P τ τ′ τ-cong natural {v = v} (f , pf , e) = G f , G-P pf , ~′-trans (natural f v) (τ-cong e)
