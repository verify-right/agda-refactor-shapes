{-# OPTIONS --safe --without-K #-}

-- Categories, functors between them and presheaves, as laws of given
-- operations. Equality of arrows is any equivalence relation. Composition is
-- written in the order of the arrows: f ⨾ g is f first, then g.
-- A category with one object is a monoid, and a presheaf on it is an action.
-- References: S. Mac Lane, Categories for the Working Mathematician, chapter I;
-- E. Riehl, Category Theory in Context, 2016, chapters 1 and 2,
-- https://math.jhu.edu/~eriehl/context.pdf; for `kleisli`, T. Altenkirch,
-- J. Chapman, T. Uustalu, Monads need not be endofunctors, 2015,
-- https://doi.org/10.2168/LMCS-11(1:3)2015
module Shape.Category where

open import Level using (Level; _⊔_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; cong)
open import Relation.Binary.Structures using (IsEquivalence)
open import Shape.Monad using (IsRelativeMonad)

private variable
  o o′ h h′ r r′ s t x : Level

record IsCategory {Obj : Set o} {Hom : Obj → Obj → Set h} (_≈_ : ∀ {a b} → Hom a b → Hom a b → Set r)
    (id : ∀ {a} → Hom a a) (_⨾_ : ∀ {a b c} → Hom a b → Hom b c → Hom a c) : Set (o ⊔ h ⊔ r) where
  field
    isEquivalence : ∀ {a b} → IsEquivalence (_≈_ {a} {b})
    ⨾-cong      : ∀ {a b c} {f f′ : Hom a b} {g g′ : Hom b c} → f ≈ f′ → g ≈ g′ → (f ⨾ g) ≈ (f′ ⨾ g′)
    ⨾-identityˡ : ∀ {a b} (f : Hom a b) → (id ⨾ f) ≈ f
    ⨾-identityʳ : ∀ {a b} (f : Hom a b) → (f ⨾ id) ≈ f
    ⨾-assoc     : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (k : Hom c d) → ((f ⨾ g) ⨾ k) ≈ (f ⨾ (g ⨾ k))

-- F₀ on objects and F on arrows form a functor.
record IsFunctorial {Obj : Set o} {Hom : Obj → Obj → Set h} {Obj′ : Set o′} {Hom′ : Obj′ → Obj′ → Set h′} {F₀ : Obj → Obj′}
    (_≈_ : ∀ {a b} → Hom a b → Hom a b → Set r) (id : ∀ {a} → Hom a a) (_⨾_ : ∀ {a b c} → Hom a b → Hom b c → Hom a c)
    (_≈′_ : ∀ {a b} → Hom′ a b → Hom′ a b → Set s) (id′ : ∀ {a} → Hom′ a a)
    (_⨾′_ : ∀ {a b c} → Hom′ a b → Hom′ b c → Hom′ a c)
    (F : ∀ {a b} → Hom a b → Hom′ (F₀ a) (F₀ b)) : Set (o ⊔ h ⊔ r ⊔ s) where
  field
    F-cong : ∀ {a b} {f g : Hom a b} → f ≈ g → F f ≈′ F g
    F-id   : ∀ {a} → F (id {a}) ≈′ id′
    F-⨾    : ∀ {a b c} (f : Hom a b) (g : Hom b c) → F (f ⨾ g) ≈′ (F f ⨾′ F g)

module _ {Obj : Set o} {Hom : Obj → Obj → Set h} {Obj′ : Set o′} {Hom′ : Obj′ → Obj′ → Set h′} {F₀ : Obj → Obj′}
    {_≈_ : ∀ {a b} → Hom a b → Hom a b → Set r} {id : ∀ {a} → Hom a a} {_⨾_ : ∀ {a b c} → Hom a b → Hom b c → Hom a c}
    {_≈′_ : ∀ {a b} → Hom′ a b → Hom′ a b → Set s} {id′ : ∀ {a} → Hom′ a a}
    {_⨾′_ : ∀ {a b c} → Hom′ a b → Hom′ b c → Hom′ a c}
    {F : ∀ {a b} → Hom a b → Hom′ (F₀ a) (F₀ b)}
    (E : ∀ {a b} → IsEquivalence (_≈′_ {a} {b}))
    (P : IsFunctorial {Hom = Hom} {Hom′ = Hom′} {F₀ = F₀} _≈_ id _⨾_ _≈′_ id′ _⨾′_ F) where
  open IsFunctorial P
  private module E {a b} = IsEquivalence (E {a} {b})

  -- A functor preserves one-sided inverses and commuting squares.
  F-inverse : ∀ {a b} (f : Hom a b) (g : Hom b a) → (f ⨾ g) ≈ id → (F f ⨾′ F g) ≈′ id′
  F-inverse f g e = E.trans (E.sym (F-⨾ f g)) (E.trans (F-cong e) F-id)

  F-square : ∀ {a b c d} (f : Hom a b) (g : Hom b d) (k : Hom a c) (l : Hom c d) →
    (f ⨾ g) ≈ (k ⨾ l) → (F f ⨾′ F g) ≈′ (F k ⨾′ F l)
  F-square f g k l e = E.trans (E.sym (F-⨾ f g)) (E.trans (F-cong e) (F-⨾ k l))

-- A presheaf: an arrow a → b acts from X b to X a.
record IsPresheaf {Obj : Set o} {Hom : Obj → Obj → Set h} {X : Obj → Set x} (_≈_ : ∀ {a b} → Hom a b → Hom a b → Set r)
    (id : ∀ {a} → Hom a a) (_⨾_ : ∀ {a b c} → Hom a b → Hom b c → Hom a c)
    (_~_ : ∀ {a} → X a → X a → Set s) (act : ∀ {a b} → Hom a b → X b → X a) : Set (o ⊔ h ⊔ r ⊔ x ⊔ s) where
  field
    isEquivalence : ∀ {a} → IsEquivalence (_~_ {a})
    act-cong : ∀ {a b} {f g : Hom a b} {u v : X b} → f ≈ g → u ~ v → act f u ~ act g v
    act-id   : ∀ {a} (u : X a) → act id u ~ u
    act-⨾    : ∀ {a b c} (f : Hom a b) (g : Hom b c) (u : X c) → act (f ⨾ g) u ~ act f (act g u)

module _ {Obj : Set o} {Hom : Obj → Obj → Set h} {X : Obj → Set x} {_≈_ : ∀ {a b} → Hom a b → Hom a b → Set r}
    {id : ∀ {a} → Hom a a} {_⨾_ : ∀ {a b c} → Hom a b → Hom b c → Hom a c}
    {_~_ : ∀ {a} → X a → X a → Set s} {act : ∀ {a b} → Hom a b → X b → X a}
    (P : IsPresheaf {Hom = Hom} {X = X} _≈_ id _⨾_ _~_ act) where
  open IsPresheaf P
  private module E {a} = IsEquivalence (isEquivalence {a})

  act-inverse : ∀ {a b} (f : Hom a b) (g : Hom b a) → (f ⨾ g) ≈ id → ∀ u → act f (act g u) ~ u
  act-inverse f g e u = E.trans (E.sym (act-⨾ f g u)) (E.trans (act-cong e E.refl) (act-id u))

  -- The Yoneda lemma: a natural family of maps from the arrows into k is
  -- determined by its value at the identity of k.
  yoneda-presheaf : ∀ {k} (φ : ∀ {a} → Hom a k → X a) → (∀ {a} {f g : Hom a k} → f ≈ g → φ f ~ φ g) →
    (∀ {a b} (f : Hom a b) (g : Hom b k) → φ (f ⨾ g) ~ act f (φ g)) →
    (∀ {a} (f : Hom a k) → (f ⨾ id) ≈ f) → ∀ {a} (f : Hom a k) → φ f ~ act f (φ id)
  yoneda-presheaf φ φ-cong natural identityʳ f = E.trans (E.sym (φ-cong (identityʳ f))) (natural f id)

-- Restriction along a functor F: if to : Y a → X (F₀ a) reflects equality and
-- turns act′ f into act (F f), then act′ is a presheaf. With to the identity
-- this is precomposition of a presheaf with F.
module _ {y t} {Obj : Set o} {Hom : Obj → Obj → Set h} {Obj′ : Set o′} {Hom′ : Obj′ → Obj′ → Set h′} {F₀ : Obj → Obj′}
    {X : Obj′ → Set x} {Y : Obj → Set y}
    {_≈_ : ∀ {a b} → Hom a b → Hom a b → Set r} {id : ∀ {a} → Hom a a} {_⨾_ : ∀ {a b c} → Hom a b → Hom b c → Hom a c}
    {_≈′_ : ∀ {a b} → Hom′ a b → Hom′ a b → Set r′} {id′ : ∀ {a} → Hom′ a a}
    {_⨾′_ : ∀ {a b c} → Hom′ a b → Hom′ b c → Hom′ a c}
    {F : ∀ {a b} → Hom a b → Hom′ (F₀ a) (F₀ b)}
    {_~_ : ∀ {a} → X a → X a → Set s} {act : ∀ {a b} → Hom′ a b → X b → X a}
    {_~′_ : ∀ {a} → Y a → Y a → Set t} {act′ : ∀ {a b} → Hom a b → Y b → Y a}
    (P : IsPresheaf {Hom = Hom′} {X = X} _≈′_ id′ _⨾′_ _~_ act)
    (G : IsFunctorial {Hom = Hom} {Hom′ = Hom′} {F₀ = F₀} _≈_ id _⨾_ _≈′_ id′ _⨾′_ F) where
  private
    module P = IsPresheaf P
    module G = IsFunctorial G
    module E {a} = IsEquivalence (P.isEquivalence {a})

  restrict : (∀ {a b} {f : Hom a b} → f ≈ f) → (∀ {a} → IsEquivalence (_~′_ {a})) → (to : ∀ {a} → Y a → X (F₀ a)) →
    (∀ {a} {u v : Y a} → u ~′ v → to u ~ to v) → (∀ {a} {u v : Y a} → to u ~ to v → u ~′ v) →
    (∀ {a b} (f : Hom a b) u → to (act′ f u) ~ act (F f) (to u)) →
    IsPresheaf {Hom = Hom} {X = Y} _≈_ id _⨾_ _~′_ act′
  restrict ≈-refl E′ to to-cong reflect to-act = record
    { isEquivalence = E′
    ; act-cong = λ {_} {_} {f} {g} e e′ → reflect (E.trans (to-act f _) (E.trans (P.act-cong (G.F-cong e) (to-cong e′)) (E.sym (to-act g _))))
    ; act-id   = λ u → reflect (E.trans (to-act id u) (E.trans (P.act-cong G.F-id E.refl) (P.act-id (to u))))
    ; act-⨾    = λ f g u → reflect (E.trans (to-act (f ⨾ g) u) (E.trans (P.act-cong (G.F-⨾ f g) E.refl)
        (E.trans (P.act-⨾ (F f) (F g) (to u)) (E.sym (E.trans (to-act f (act′ g u)) (P.act-cong (G.F-cong ≈-refl) (to-act g u)))))))
    }

-- A category acts on its own arrows into k.
module _ {Obj : Set o} {Hom : Obj → Obj → Set h} {_≈_ : ∀ {a b} → Hom a b → Hom a b → Set r} {id : ∀ {a} → Hom a a}
    {_⨾_ : ∀ {a b c} → Hom a b → Hom b c → Hom a c} (C : IsCategory {Hom = Hom} _≈_ id _⨾_) where
  open IsCategory C

  representable : ∀ k → IsPresheaf {Hom = Hom} {X = λ a → Hom a k} _≈_ id _⨾_ _≈_ _⨾_
  representable k = record { isEquivalence = isEquivalence ; act-cong = ⨾-cong ; act-id = ⨾-identityˡ ; act-⨾ = ⨾-assoc }

-- Squares that commute up to a relation ≤ compatible with composition paste.
-- Pasting in the other direction is the same statement for the converse of ≤.
module _ {Obj : Set o} {Hom : Obj → Obj → Set h} {_≈_ : ∀ {a b} → Hom a b → Hom a b → Set r} {id : ∀ {a} → Hom a a}
    {_⨾_ : ∀ {a b c} → Hom a b → Hom b c → Hom a c} (C : IsCategory {Hom = Hom} _≈_ id _⨾_)
    (_≤_ : ∀ {a b} → Hom a b → Hom a b → Set s) (≤-reflexive : ∀ {a b} {f g : Hom a b} → f ≈ g → f ≤ g)
    (≤-trans : ∀ {a b} {f g k : Hom a b} → f ≤ g → g ≤ k → f ≤ k)
    (⨾-mono : ∀ {a b c} {f f′ : Hom a b} {g g′ : Hom b c} → f ≤ f′ → g ≤ g′ → (f ⨾ g) ≤ (f′ ⨾ g′)) where
  open IsCategory C
  private module E {a b} = IsEquivalence (isEquivalence {a} {b})

  paste : ∀ {a b c a′ b′ c′} (m : Hom a b) (p : Hom b c) (n : Hom a′ b′) (q : Hom b′ c′) (f : Hom a a′) (g : Hom b b′) (k : Hom c c′) →
    (m ⨾ g) ≤ (f ⨾ n) → (p ⨾ k) ≤ (g ⨾ q) → ((m ⨾ p) ⨾ k) ≤ (f ⨾ (n ⨾ q))
  paste m p n q f g k s t = ≤-trans (≤-reflexive (⨾-assoc m p k)) (≤-trans (⨾-mono (≤-reflexive E.refl) t)
    (≤-trans (≤-reflexive (E.sym (⨾-assoc m g q))) (≤-trans (⨾-mono s (≤-reflexive E.refl)) (≤-reflexive (⨾-assoc f n q)))))

-- The Kleisli category of a relative monad: an arrow n → m is a map J n → T m.
module _ {j} {O : Set o} {J : O → Set j} {T : O → Set t} {_≈_ : ∀ {n} → T n → T n → Set r}
    {pure : ∀ {n} → J n → T n} {_>>=_ : ∀ {n m} → T n → (J n → T m) → T m}
    (M : IsRelativeMonad {J = J} {T = T} _≈_ pure _>>=_) where
  open IsRelativeMonad M
  private module E {n} = IsEquivalence (isEquivalence {n})

  kleisli : IsCategory {Hom = λ n m → J n → T m} (λ f g → ∀ u → f u ≈ g u) pure (λ f g u → f u >>= g)
  kleisli = record
    { isEquivalence = record { refl = λ _ → E.refl ; sym = λ e u → E.sym (e u) ; trans = λ e e′ u → E.trans (e u) (e′ u) }
    ; ⨾-cong        = λ e e′ u → >>=-cong (e u) e′
    ; ⨾-identityˡ   = λ f u → >>=-identityˡ u f
    ; ⨾-identityʳ   = λ f u → >>=-identityʳ (f u)
    ; ⨾-assoc       = λ f g k u → >>=-assoc (f u) g k
    }

  -- Maps between the J n are arrows of the Kleisli category.
  kleisli-embedding : IsFunctorial {Hom = λ n m → J n → J m} {Hom′ = λ n m → J n → T m} {F₀ = λ n → n}
    (λ f g → ∀ u → f u ≡ g u) (λ u → u) (λ f g u → g (f u))
    (λ f g → ∀ u → f u ≈ g u) pure (λ f g u → f u >>= g) (λ f u → pure (f u))
  kleisli-embedding = record
    { F-cong = λ e u → E.reflexive (cong pure (e u))
    ; F-id   = λ _ → E.refl
    ; F-⨾    = λ f g u → E.sym (>>=-identityˡ (f u) _)
    }
