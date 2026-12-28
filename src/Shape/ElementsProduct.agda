{-# OPTIONS --safe --without-K #-}

-- Operations with two arguments and the category of elements.
--
-- Presheaves X on C and Y on D give the presheaf (a , b) ↦ X a × Y b on C × D.
-- A pair of arrows between elements is an arrow between the pairs (`element-×`).
-- Hence an operation τ : X a × Y b → Z c with
--   act (G f g) (τ u v) ~ τ′ (act f u) (act g v)
-- combines an arrow of elements of X and one of Y into an arrow of elements of Z
-- (`element-map₂`): it is `element-map` for the product presheaf. For all objects
-- at once, τ is the multiplication of a lax monoidal presheaf, and the category of
-- elements is then monoidal.
-- Reference: J. Moeller, C. Vasilakopoulou, Monoidal Grothendieck construction,
-- Theory Appl. Categ. 35 (2020), https://arxiv.org/abs/1809.00727
module Shape.ElementsProduct where

open import Data.Product.Base using (_×_; _,_; uncurry)
open import Level using (Level)
open import Shape.Elements using (Element; element-map)

private variable
  o o′ o″ h h′ h″ p q r s s′ s″ x y z : Level

module _ {Obj : Set o} {Hom : Obj → Obj → Set h} {X : Obj → Set x} {_~_ : ∀ {a} → X a → X a → Set s}
    {act : ∀ {a b} → Hom a b → X b → X a} {P : ∀ {a b} → Hom a b → Set p}
    {Obj′ : Set o′} {Hom′ : Obj′ → Obj′ → Set h′} {Y : Obj′ → Set y} {_~′_ : ∀ {a} → Y a → Y a → Set s′}
    {act′ : ∀ {a b} → Hom′ a b → Y b → Y a} {Q : ∀ {a b} → Hom′ a b → Set q} where

  private
    Hom² : Obj × Obj′ → Obj × Obj′ → Set _
    Hom² (a , a′) (b , b′) = Hom a b × Hom′ a′ b′
    X² : Obj × Obj′ → Set _
    X² (a , a′) = X a × Y a′
    _~²_ : ∀ {a} → X² a → X² a → Set _
    (u , u′) ~² (v , v′) = (u ~ v) × (u′ ~′ v′)
    act² : ∀ {a b} → Hom² a b → X² b → X² a
    act² (f , g) (u , v) = act f u , act′ g v
    P² : ∀ {a b} → Hom² a b → Set _
    P² (f , g) = P f × Q g

  element-× : ∀ {a b a′ b′} {u : X a} {v : X b} {u′ : Y a′} {v′ : Y b′} →
    Element {Hom = Hom} {X} _~_ act P u v → Element {Hom = Hom′} {Y} _~′_ act′ Q u′ v′ →
    Element {Hom = Hom²} {X²} _~²_ act² P² (u , u′) (v , v′)
  element-× (f , pf , e) (g , pg , e′) = (f , g) , (pf , pg) , (e , e′)

  element-map₂ : {Obj″ : Set o″} {Hom″ : Obj″ → Obj″ → Set h″} {Z : Obj″ → Set z} {_~″_ : ∀ {a} → Z a → Z a → Set s″}
    {act″ : ∀ {a b} → Hom″ a b → Z b → Z a} {S : ∀ {a b} → Hom″ a b → Set r} {a b : Obj} {a′ b′ : Obj′} {a″ b″ : Obj″} →
    (∀ {u v w : Z a″} → u ~″ v → v ~″ w → u ~″ w) →
    (G : Hom a b → Hom′ a′ b′ → Hom″ a″ b″) → (∀ {f g} → P f → Q g → S (G f g)) →
    (τ : X a → Y a′ → Z a″) (τ′ : X b → Y b′ → Z b″) → (∀ {u v u′ v′} → u ~ v → u′ ~′ v′ → τ u u′ ~″ τ v v′) →
    (∀ f g v v′ → act″ (G f g) (τ′ v v′) ~″ τ (act f v) (act′ g v′)) →
    ∀ {u v u′ v′} → Element {Hom = Hom} {X} _~_ act P u v → Element {Hom = Hom′} {Y} _~′_ act′ Q u′ v′ →
    Element {Hom = Hom″} {Z} _~″_ act″ S (τ u u′) (τ′ v v′)
  element-map₂ {Hom″ = Hom″} {Z} {_~″_} {act″} {S} trans G G-P τ τ′ cong natural d e =
    element-map {Hom = Hom²} {X²} {_~²_} {act²} {P²} {Hom′ = Hom″} {Z} {_~″_} {act″} {S}
      trans (uncurry G) (uncurry G-P) (uncurry τ) (uncurry τ′) (uncurry cong)
      (λ (f , g) (v , v′) → natural f g v v′) (element-× d e)
