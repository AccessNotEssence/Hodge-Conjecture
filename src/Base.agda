{-# OPTIONS --cubical --safe #-}

module Base where

open import Cubical.Core.Everything
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Int using (ℤ; pos; negsuc; _+_; _-_; isSetℤ; +Assoc; +Comm; minusPlus)
open import Cubical.HITs.SetQuotients using (_/_; [_]; eq/; squash/; elimProp)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)

-- ============================================================================
-- 1. Logical Primitives, Truncation Recursor & Set-Level Products
-- ============================================================================

infix 3 ¬_
¬_ : Type₀ → Type₀
¬ A = A → ⊥

record ⊤ : Type₀ where
  constructor tt

isSet⊤ : isSet ⊤
isSet⊤ _ _ _ _ _ _ = tt

record _×₀_ (A B : Type₀) : Type₀ where
  constructor _,₀_
  field
    proj₁ : A
    proj₂ : B

open _×₀_ public

pairPath : ∀ {A B : Type₀} {a₁ a₂ : A} {b₁ b₂ : B}
         → a₁ ≡ a₂ → b₁ ≡ b₂ → (a₁ ,₀ b₁) ≡ (a₂ ,₀ b₂)
pairPath p₁ p₂ i = (p₁ i ,₀ p₂ i)

isSet×₀ : ∀ {A B : Type₀} → isSet A → isSet B → isSet (A ×₀ B)
isSet×₀ setA setB x y p q i j =
  ( setA (proj₁ x) (proj₁ y) (cong proj₁ p) (cong proj₁ q) i j
  ,₀ setB (proj₂ x) (proj₂ y) (cong proj₂ p) (cong proj₂ q) i j )

truncRec : ∀ {A P : Type₀} → isProp P → (A → P) → ∥ A ∥₁ → P
truncRec propP f ∣ x ∣₁ = f x
truncRec propP f (squash₁ u v i) = propP (truncRec propP f u) (truncRec propP f v) i

-- ============================================================================
-- 2. Abelian Groups, Direct Sums, Integers ℤ & Group Homomorphisms
-- ============================================================================

record AbGroup₀ : Type₁ where
  infixl 6 _+G_ _-G_
  field
    Carrier      : Type₀
    isSetCarrier : isSet Carrier
    0G           : Carrier
    _+G_         : Carrier → Carrier → Carrier
    negG         : Carrier → Carrier
    +-assoc      : ∀ x y z → (x +G y) +G z ≡ x +G (y +G z)
    +-idl        : ∀ x → 0G +G x ≡ x
    +-idr        : ∀ x → x +G 0G ≡ x
    +-invl       : ∀ x → (negG x) +G x ≡ 0G
    +-invr       : ∀ x → x +G (negG x) ≡ 0G
    +-comm       : ∀ x y → x +G y ≡ y +G x

  _-G_ : Carrier → Carrier → Carrier
  x -G y = x +G (negG y)

  neg0≡0 : negG 0G ≡ 0G
  neg0≡0 = (sym (+-idr (negG 0G))) ∙ (+-invl 0G)

  sub0 : ∀ x → x -G 0G ≡ x
  sub0 x = (cong (λ z → x +G z) neg0≡0) ∙ (+-idr x)

  sub≡0→eq : ∀ x y → x -G y ≡ 0G → x ≡ y
  sub≡0→eq x y h =
    (sym (+-idr x))
    ∙ ((cong (λ z → x +G z) (sym (+-invl y)))
    ∙ ((sym (+-assoc x (negG y) y))
    ∙ ((cong (λ z → z +G y) h)
    ∙ (+-idl y))))

ZeroAbGroup : AbGroup₀
ZeroAbGroup = record
  { Carrier      = ⊤
  ; isSetCarrier = isSet⊤
  ; 0G           = tt
  ; _+G_         = λ _ _ → tt
  ; negG         = λ _ → tt
  ; +-assoc      = λ _ _ _ → refl
  ; +-idl        = λ _ → refl
  ; +-idr        = λ _ → refl
  ; +-invl       = λ _ → refl
  ; +-invr       = λ _ → refl
  ; +-comm       = λ _ _ → refl
  }

infixr 5 _⊕Ab_
_⊕Ab_ : AbGroup₀ → AbGroup₀ → AbGroup₀
G ⊕Ab H = record
  { Carrier      = CG ×₀ CH
  ; isSetCarrier = isSet×₀ (AbGroup₀.isSetCarrier G) (AbGroup₀.isSetCarrier H)
  ; 0G           = (0₁ ,₀ 0₂)
  ; _+G_         = λ u v → ((proj₁ u +₁ proj₁ v) ,₀ (proj₂ u +₂ proj₂ v))
  ; negG         = λ u → (neg₁ (proj₁ u) ,₀ neg₂ (proj₂ u))
  ; +-assoc      = λ u v w → pairPath (assoc₁ (proj₁ u) (proj₁ v) (proj₁ w))
                                      (assoc₂ (proj₂ u) (proj₂ v) (proj₂ w))
  ; +-idl        = λ u → pairPath (idl₁ (proj₁ u)) (idl₂ (proj₂ u))
  ; +-idr        = λ u → pairPath (idr₁ (proj₁ u)) (idr₂ (proj₂ u))
  ; +-invl       = λ u → pairPath (invl₁ (proj₁ u)) (invl₂ (proj₂ u))
  ; +-invr       = λ u → pairPath (invr₁ (proj₁ u)) (invr₂ (proj₂ u))
  ; +-comm       = λ u v → pairPath (comm₁ (proj₁ u) (proj₁ v))
                                    (comm₂ (proj₂ u) (proj₂ v))
  }
  where
    open AbGroup₀ G renaming
      ( Carrier to CG ; 0G to 0₁ ; _+G_ to _+₁_ ; negG to neg₁
      ; +-assoc to assoc₁ ; +-idl to idl₁ ; +-idr to idr₁
      ; +-invl to invl₁ ; +-invr to invr₁ ; +-comm to comm₁ )
    open AbGroup₀ H renaming
      ( Carrier to CH ; 0G to 0₂ ; _+G_ to _+₂_ ; negG to neg₂
      ; +-assoc to assoc₂ ; +-idl to idl₂ ; +-idr to idr₂
      ; +-invl to invl₂ ; +-invr to invr₂ ; +-comm to comm₂ )

0ℤ : ℤ
0ℤ = pos zero

1ℤ : ℤ
1ℤ = pos (suc zero)

negℤ : ℤ → ℤ
negℤ x = 0ℤ - x

isZeroℤ : ℤ → Type₀
isZeroℤ (pos zero)    = ⊤
isZeroℤ (pos (suc _)) = ⊥
isZeroℤ (negsuc _)    = ⊥

1ℤ≢0ℤ : ¬ (1ℤ ≡ 0ℤ)
1ℤ≢0ℤ p = transport (cong isZeroℤ (sym p)) tt

ℤAb : AbGroup₀
ℤAb = record
  { Carrier      = ℤ
  ; isSetCarrier = isSetℤ
  ; 0G           = 0ℤ
  ; _+G_         = _+_
  ; negG         = negℤ
  ; +-assoc      = λ x y z → sym (+Assoc x y z)
  ; +-idl        = λ x → +Comm 0ℤ x
  ; +-idr        = λ _ → refl
  ; +-invl       = λ x → minusPlus x 0ℤ
  ; +-invr       = λ x → (+Comm x (negℤ x)) ∙ (minusPlus x 0ℤ)
  ; +-comm       = +Comm
  }

record AbGroupHom (G H : AbGroup₀) : Type₀ where
  constructor makeAbGroupHom
  open AbGroup₀ G renaming (Carrier to CG; 0G to 0₁; _+G_ to _+₁_)
  open AbGroup₀ H renaming (Carrier to CH; 0G to 0₂; _+G_ to _+₂_)
  field
    fun   : CG → CH
    pres0 : fun 0₁ ≡ 0₂
    pres+ : ∀ x y → fun (x +₁ y) ≡ (fun x) +₂ (fun y)

presNeg : (G H : AbGroup₀) (ϕ : AbGroupHom G H) (x : AbGroup₀.Carrier G)
        → AbGroupHom.fun ϕ (AbGroup₀.negG G x) ≡ AbGroup₀.negG H (AbGroupHom.fun ϕ x)
presNeg G H ϕ x =
  (sym (idr₂ (f (neg₁ x))))
  ∙ ((cong (λ z → (f (neg₁ x)) +₂ z) (sym (invr₂ (f x))))
  ∙ ((sym (assoc₂ (f (neg₁ x)) (f x) (neg₂ (f x))))
  ∙ ((cong (λ z → z +₂ (neg₂ (f x))) cancel)
  ∙ (idl₂ (neg₂ (f x))))))
  where
    f = AbGroupHom.fun ϕ
    open AbGroup₀ G renaming (0G to 0₁; _+G_ to _+₁_; negG to neg₁; +-invl to invl₁)
    open AbGroup₀ H renaming
      ( 0G to 0₂ ; _+G_ to _+₂_ ; negG to neg₂
      ; +-assoc to assoc₂ ; +-idl to idl₂ ; +-idr to idr₂ ; +-invr to invr₂ )
    cancel : (f (neg₁ x)) +₂ (f x) ≡ 0₂
    cancel = (sym (AbGroupHom.pres+ ϕ (neg₁ x) x))
           ∙ ((cong f (invl₁ x)) ∙ (AbGroupHom.pres0 ϕ))

idAbHom : (G : AbGroup₀) → AbGroupHom G G
idAbHom G = makeAbGroupHom (λ x → x) refl (λ _ _ → refl)

zeroAbHom : (G H : AbGroup₀) → AbGroupHom G H
zeroAbHom G H = makeAbGroupHom
  (λ _ → AbGroup₀.0G H)
  refl
  (λ _ _ → sym (AbGroup₀.+-idl H (AbGroup₀.0G H)))

proj₂AbHom : (G H : AbGroup₀) → AbGroupHom (G ⊕Ab H) H
proj₂AbHom G H = makeAbGroupHom proj₂ refl (λ _ _ → refl)

inlAbHom : (G H : AbGroup₀) → AbGroupHom G (G ⊕Ab H)
inlAbHom G H = makeAbGroupHom
  (λ x → (x ,₀ AbGroup₀.0G H))
  refl
  (λ x₁ x₂ → pairPath (refl {x = AbGroup₀._+G_ G x₁ x₂})
                      (sym (AbGroup₀.+-idl H (AbGroup₀.0G H))))

inrAbHom : (G H : AbGroup₀) → AbGroupHom H (G ⊕Ab H)
inrAbHom G H = makeAbGroupHom
  (λ y → (AbGroup₀.0G G ,₀ y))
  refl
  (λ y₁ y₂ → pairPath (sym (AbGroup₀.+-idl G (AbGroup₀.0G G)))
                      (refl {x = AbGroup₀._+G_ H y₁ y₂}))

-- ============================================================================
-- 3. Chain Complexes (∂² = 0), Cycles & HIT Quotient Homology Hₙ = ker ∂ₙ / im ∂ₙ₊₁
-- ============================================================================

shiftAbGroup : (ℕ → AbGroup₀) → ℕ → AbGroup₀
shiftAbGroup _ zero    = ZeroAbGroup
shiftAbGroup C (suc n) = C n

record ChainComplex : Type₁ where
  field
    C : ℕ → AbGroup₀

  C₋₁ : ℕ → AbGroup₀
  C₋₁ = shiftAbGroup C

  Chain : ℕ → Type₀
  Chain n = AbGroup₀.Carrier (C n)

  Chain₋₁ : ℕ → Type₀
  Chain₋₁ n = AbGroup₀.Carrier (C₋₁ n)

  0c : (n : ℕ) → Chain n
  0c n = AbGroup₀.0G (C n)

  0c₋₁ : (n : ℕ) → Chain₋₁ n
  0c₋₁ n = AbGroup₀.0G (C₋₁ n)

  field
    ∂-hom : (n : ℕ) → AbGroupHom (C n) (C₋₁ n)

  ∂ : (n : ℕ) → Chain n → Chain₋₁ n
  ∂ n = AbGroupHom.fun (∂-hom n)

  field
    -- Fundamental Homological Boundary Law: ∂ₙ ∘ ∂ₙ₊₁ ≡ 0
    ∂²≡0 : (n : ℕ) (c : Chain (suc n)) → ∂ n (∂ (suc n) c) ≡ 0c₋₁ n

-- Cycles: ker(∂ₙ) = { z ∈ Cₙ | ∂ₙ(z) ≡ 0 }
record Cycle (CC : ChainComplex) (n : ℕ) : Type₀ where
  constructor makeCycle
  open ChainComplex CC
  field
    chain    : Chain n
    isClosed : ∂ n chain ≡ 0c₋₁ n

cycleExt : (CC : ChainComplex) (n : ℕ) (z₁ z₂ : Cycle CC n)
         → Cycle.chain z₁ ≡ Cycle.chain z₂
         → z₁ ≡ z₂
cycleExt CC n z₁ z₂ q i =
  makeCycle (q i)
    (isProp→PathP
      (λ j → AbGroup₀.isSetCarrier (C₋₁ n) (∂ n (q j)) (0c₋₁ n))
      (Cycle.isClosed z₁)
      (Cycle.isClosed z₂)
      i)
  where open ChainComplex CC

0Cycle : (CC : ChainComplex) (n : ℕ) → Cycle CC n
0Cycle CC n = makeCycle (0c n) (AbGroupHom.pres0 (∂-hom n))
  where open ChainComplex CC

-- Every boundary ∂ₙ₊₁(b) ∈ im(∂ₙ₊₁) is canonically a Cycle via ∂² = 0
boundaryCycle : (CC : ChainComplex) (n : ℕ) → ChainComplex.Chain CC (suc n) → Cycle CC n
boundaryCycle CC n b = makeCycle (∂ (suc n) b) (∂²≡0 n b)
  where open ChainComplex CC

-- Two n-cycles are homologous iff their difference is a boundary: z₁ - z₂ ≡ ∂ₙ₊₁(b)
Homologous : (CC : ChainComplex) (n : ℕ) → Cycle CC n → Cycle CC n → Type₀
Homologous CC n z₁ z₂ =
  Σ[ b ∈ Chain (suc n) ] (AbGroup₀._-G_ (C n) (Cycle.chain z₁) (Cycle.chain z₂) ≡ ∂ (suc n) b)
  where open ChainComplex CC

-- Higher Inductive Set-Quotient Homology: Hₙ(C) = ker(∂ₙ) / im(∂ₙ₊₁)
Homology : (CC : ChainComplex) (n : ℕ) → Type₀
Homology CC n = Cycle CC n / Homologous CC n

mkH : (CC : ChainComplex) (n : ℕ) → Cycle CC n → Homology CC n
mkH CC n z = [ z ]

0H : (CC : ChainComplex) (n : ℕ) → Homology CC n
0H CC n = mkH CC n (0Cycle CC n)

eqH : (CC : ChainComplex) (n : ℕ) (z₁ z₂ : Cycle CC n)
    → Homologous CC n z₁ z₂
    → mkH CC n z₁ ≡ mkH CC n z₂
eqH CC n z₁ z₂ r = eq/ z₁ z₂ r

homologyRec : (CC : ChainComplex) (n : ℕ) {X : Type₀}
            → isSet X
            → (f : Cycle CC n → X)
            → (∀ z₁ z₂ → Homologous CC n z₁ z₂ → f z₁ ≡ f z₂)
            → Homology CC n → X
homologyRec CC n setX f feq [ z ] = f z
homologyRec CC n setX f feq (eq/ z₁ z₂ r i) = feq z₁ z₂ r i
homologyRec CC n setX f feq (squash/ α β p q i j) =
  setX (homologyRec CC n setX f feq α)
       (homologyRec CC n setX f feq β)
       (λ k → homologyRec CC n setX f feq (p k))
       (λ k → homologyRec CC n setX f feq (q k))
       i j

homologyElimProp : (CC : ChainComplex) (n : ℕ) (B : Homology CC n → Type₀)
                 → (∀ α → isProp (B α))
                 → (∀ z → B (mkH CC n z))
                 → (α : Homology CC n) → B α
homologyElimProp CC n B propB f = elimProp propB f

-- Theorem 1 (Boundary Annihilation): [ ∂ₙ₊₁(b) ] ≡ [ 0 ] in Hₙ(C)
boundary≡0H : (CC : ChainComplex) (n : ℕ) (b : ChainComplex.Chain CC (suc n))
            → mkH CC n (boundaryCycle CC n b) ≡ 0H CC n
boundary≡0H CC n b =
  eqH CC n (boundaryCycle CC n b) (0Cycle CC n)
      (b , AbGroup₀.sub0 (C n) (∂ (suc n) b))
  where open ChainComplex CC

-- Exactness at degree n: ker(∂ₙ) ⊆ im(∂ₙ₊₁)
IsExactAt : (CC : ChainComplex) (n : ℕ) → Type₀
IsExactAt CC n =
  (z : Cycle CC n) → ∥ Σ[ b ∈ Chain (suc n) ] (Cycle.chain z ≡ ∂ (suc n) b) ∥₁
  where open ChainComplex CC

-- Theorem 2 (Exactness Collapses Homology): ker(∂ₙ) ⊆ im(∂ₙ₊₁) ⇒ ∀ α ∈ Hₙ(C), α ≡ 0
exact→trivialHomology : (CC : ChainComplex) (n : ℕ)
                      → IsExactAt CC n
                      → (α : Homology CC n) → α ≡ 0H CC n
exact→trivialHomology CC n exact =
  homologyElimProp CC n
    (λ α → α ≡ 0H CC n)
    (λ α → squash/ α (0H CC n))
    (λ z → truncRec
      (squash/ (mkH CC n z) (0H CC n))
      (λ pair →
        (cong (mkH CC n) (cycleExt CC n z (boundaryCycle CC n (fst pair)) (snd pair)))
        ∙ (boundary≡0H CC n (fst pair)))
      (exact z))
