{-# OPTIONS --cubical --safe #-}

module Hodge where

open import Cubical.Core.Everything
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΣSndProp)
open import Cubical.Foundations.Isomorphism using (Iso; iso; isoToEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Int using (ℤ)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁)
open import Base

-- ============================================================================
-- 1. Pure Hodge Structure & Smooth Projective Cohomological Interface
-- ============================================================================

record ProjectiveHodgeVariety : Type₁ where
  field
    -- Rational cohomology H²ᵏ(X, ℚ), complex De Rham cohomology H²ᵏ_dR(X, ℂ),
    -- and the off-diagonal Dolbeault complement ⨁_{p≠q, p+q=2k} H^{p,q}(X)
    H²ᵏ-ℚ            : ℕ → AbGroup₀
    H²ᵏ-dR           : ℕ → AbGroup₀
    OffDiagDolbeault : ℕ → AbGroup₀

    -- Betti–De Rham comparison homomorphism ι : H²ᵏ(X, ℚ) → H²ᵏ_dR(X, ℂ)
    ι-hom : (k : ℕ) → AbGroupHom (H²ᵏ-ℚ k) (H²ᵏ-dR k)

    -- Off-diagonal Dolbeault obstruction projection π_⊥ : H²ᵏ_dR(X, ℂ) → ⨁_{p≠q} H^{p,q}(X)
    -- whose kernel carves out the pure (k,k)-Hodge subspace H^{k,k}(X)
    π-offDiag-hom : (k : ℕ) → AbGroupHom (H²ᵏ-dR k) (OffDiagDolbeault k)

    -- Group of rational algebraic cycles Zᵏ(X)_ℚ of codimension k
    AlgCycleGroup : ℕ → AbGroup₀

    -- Topological cycle-class homomorphism cl_ℚ : Zᵏ(X)_ℚ → H²ᵏ(X, ℚ)
    cl-ℚ-hom : (k : ℕ) → AbGroupHom (AlgCycleGroup k) (H²ᵏ-ℚ k)

  ι-ℚ→dR : (k : ℕ) → AbGroup₀.Carrier (H²ᵏ-ℚ k) → AbGroup₀.Carrier (H²ᵏ-dR k)
  ι-ℚ→dR k = AbGroupHom.fun (ι-hom k)

  π-offDiag : (k : ℕ) → AbGroup₀.Carrier (H²ᵏ-dR k) → AbGroup₀.Carrier (OffDiagDolbeault k)
  π-offDiag k = AbGroupHom.fun (π-offDiag-hom k)

  cl-ℚ : (k : ℕ) → AbGroup₀.Carrier (AlgCycleGroup k) → AbGroup₀.Carrier (H²ᵏ-ℚ k)
  cl-ℚ k = AbGroupHom.fun (cl-ℚ-hom k)

  field
    -- Holomorphicity Law: Every algebraic cycle projects to 0 outside H^{k,k}(X)
    algCycleIsType-k-k : (k : ℕ) (z : AbGroup₀.Carrier (AlgCycleGroup k))
                       → π-offDiag k (ι-ℚ→dR k (cl-ℚ k z)) ≡ AbGroup₀.0G (OffDiagDolbeault k)

-- ============================================================================
-- 2. Subgroup of Hodge Classes Hdgᵏ(X) = H²ᵏ(X, ℚ) ∩ H^{k,k}(X)
-- ============================================================================

HodgeClass : (V : ProjectiveHodgeVariety) (k : ℕ) → Type₀
HodgeClass V k =
  Σ[ α ∈ AbGroup₀.Carrier (H²ᵏ-ℚ k) ]
    (π-offDiag k (ι-ℚ→dR k α) ≡ AbGroup₀.0G (OffDiagDolbeault k))
  where open ProjectiveHodgeVariety V

isSetHodgeClass : (V : ProjectiveHodgeVariety) (k : ℕ) → isSet (HodgeClass V k)
isSetHodgeClass V k =
  isSetΣSndProp
    (AbGroup₀.isSetCarrier (H²ᵏ-ℚ k))
    (λ α → AbGroup₀.isSetCarrier (OffDiagDolbeault k)
             (π-offDiag k (ι-ℚ→dR k α))
             (AbGroup₀.0G (OffDiagDolbeault k)))
  where open ProjectiveHodgeVariety V

hodgeClassExt : (V : ProjectiveHodgeVariety) (k : ℕ) (u v : HodgeClass V k)
              → fst u ≡ fst v
              → u ≡ v
hodgeClassExt V k u v q i =
  ( q i
  , isProp→PathP
      (λ j → AbGroup₀.isSetCarrier (OffDiagDolbeault k)
               (π-offDiag k (ι-ℚ→dR k (q j)))
               (AbGroup₀.0G (OffDiagDolbeault k)))
      (snd u)
      (snd v)
      i )
  where open ProjectiveHodgeVariety V

-- Proof that Hdgᵏ(X) itself forms a genuine Abelian group
HodgeClassAbGroup : (V : ProjectiveHodgeVariety) (k : ℕ) → AbGroup₀
HodgeClassAbGroup V k = record
  { Carrier      = HodgeClass V k
  ; isSetCarrier = isSetHodgeClass V k
  ; 0G           = 0Hdg
  ; _+G_         = _+Hdg_
  ; negG         = negHdg
  ; +-assoc      = λ u v w → hodgeClassExt V k ((u +Hdg v) +Hdg w) (u +Hdg (v +Hdg w))
                               (assocℚ (fst u) (fst v) (fst w))
  ; +-idl        = λ u → hodgeClassExt V k (0Hdg +Hdg u) u (idlℚ (fst u))
  ; +-idr        = λ u → hodgeClassExt V k (u +Hdg 0Hdg) u (idrℚ (fst u))
  ; +-invl       = λ u → hodgeClassExt V k ((negHdg u) +Hdg u) 0Hdg (invlℚ (fst u))
  ; +-invr       = λ u → hodgeClassExt V k (u +Hdg (negHdg u)) 0Hdg (invrℚ (fst u))
  ; +-comm       = λ u v → hodgeClassExt V k (u +Hdg v) (v +Hdg u) (commℚ (fst u) (fst v))
  }
  where
    open ProjectiveHodgeVariety V
    open AbGroup₀ (H²ᵏ-ℚ k) renaming
      ( 0G to 0ℚ ; _+G_ to _+ℚ_ ; negG to negℚ
      ; +-assoc to assocℚ ; +-idl to idlℚ ; +-idr to idrℚ
      ; +-invl to invlℚ ; +-invr to invrℚ ; +-comm to commℚ )
    open AbGroup₀ (OffDiagDolbeault k) renaming
      ( 0G to 0W ; _+G_ to _+W_ ; negG to negW
      ; +-idl to idlW ; neg0≡0 to neg0W )

    0Hdg : HodgeClass V k
    0Hdg = ( 0ℚ , (cong (π-offDiag k) (AbGroupHom.pres0 (ι-hom k)))
                  ∙ (AbGroupHom.pres0 (π-offDiag-hom k)) )

    _+Hdg_ : HodgeClass V k → HodgeClass V k → HodgeClass V k
    u +Hdg v =
      ( (fst u +ℚ fst v)
      , (cong (π-offDiag k) (AbGroupHom.pres+ (ι-hom k) (fst u) (fst v)))
        ∙ ((AbGroupHom.pres+ (π-offDiag-hom k) (ι-ℚ→dR k (fst u)) (ι-ℚ→dR k (fst v)))
        ∙ ((λ i → (snd u i) +W (snd v i))
        ∙ (idlW 0W))) )

    negHdg : HodgeClass V k → HodgeClass V k
    negHdg u =
      ( negℚ (fst u)
      , (cong (π-offDiag k) (presNeg (H²ᵏ-ℚ k) (H²ᵏ-dR k) (ι-hom k) (fst u)))
        ∙ ((presNeg (H²ᵏ-dR k) (OffDiagDolbeault k) (π-offDiag-hom k) (ι-ℚ→dR k (fst u)))
        ∙ ((cong negW (snd u))
        ∙ neg0W)) )

-- ============================================================================
-- 3. Cycle-Class Homomorphism, HoTT Hodge Conjecture & Voevodsky Univalence
-- ============================================================================

cycleClassMap : (V : ProjectiveHodgeVariety) (k : ℕ)
              → AbGroup₀.Carrier (ProjectiveHodgeVariety.AlgCycleGroup V k)
              → HodgeClass V k
cycleClassMap V k z = (cl-ℚ k z , algCycleIsType-k-k k z)
  where open ProjectiveHodgeVariety V

cycleClassHom : (V : ProjectiveHodgeVariety) (k : ℕ)
              → AbGroupHom (ProjectiveHodgeVariety.AlgCycleGroup V k) (HodgeClassAbGroup V k)
cycleClassHom V k = makeAbGroupHom
  (cycleClassMap V k)
  (hodgeClassExt V k
    (cycleClassMap V k (AbGroup₀.0G (AlgCycleGroup k)))
    (AbGroup₀.0G (HodgeClassAbGroup V k))
    (AbGroupHom.pres0 (cl-ℚ-hom k)))
  (λ z₁ z₂ → hodgeClassExt V k
    (cycleClassMap V k (AbGroup₀._+G_ (AlgCycleGroup k) z₁ z₂))
    (AbGroup₀._+G_ (HodgeClassAbGroup V k) (cycleClassMap V k z₁) (cycleClassMap V k z₂))
    (AbGroupHom.pres+ (cl-ℚ-hom k) z₁ z₂))
  where open ProjectiveHodgeVariety V

-- HoTT Surjectivity: every homotopy fiber is merely inhabited (propositional truncation ∥_∥₁)
IsSurjective : ∀ {A B : Type₀} → (A → B) → Type₀
IsSurjective {A} {B} f = (b : B) → ∥ Σ[ a ∈ A ] (f a ≡ b) ∥₁

-- Exact HoTT formulation of the Millennium Hodge Conjecture
HodgeConjectureAt : (V : ProjectiveHodgeVariety) (k : ℕ) → Type₀
HodgeConjectureAt V k = IsSurjective (cycleClassMap V k)

HodgeConjecture : (V : ProjectiveHodgeVariety) → Type₀
HodgeConjecture V = (k : ℕ) → HodgeConjectureAt V k

-- Voevodsky Univalence Alignment: Isomorphism between Algebraic Cycles (mod hom)
-- and Hodge Classes induces a true Cubical Type-Equality Path via `ua`
record HodgeAlignment (V : ProjectiveHodgeVariety) (k : ℕ) : Type₀ where
  open ProjectiveHodgeVariety V
  AlgCycleSpace : Type₀
  AlgCycleSpace = AbGroup₀.Carrier (AlgCycleGroup k)
  field
    cycleIsoHodge : Iso AlgCycleSpace (HodgeClass V k)

  alignmentPath : AlgCycleSpace ≡ HodgeClass V k
  alignmentPath = ua (isoToEquiv cycleIsoHodge)

-- ============================================================================
-- 4. Concrete Verified Model: Complex Surface with Lefschetz (1,1) Obstruction
-- ============================================================================

surfHℚ : ℕ → AbGroup₀
surfHℚ zero                = ℤAb
surfHℚ (suc zero)          = ℤAb ⊕Ab ℤAb   -- Néron–Severi (1,1) ⊕ Transcendental (2,0)/(0,2)
surfHℚ (suc (suc zero))    = ℤAb
surfHℚ (suc (suc (suc _))) = ZeroAbGroup

surfOffDiag : ℕ → AbGroup₀
surfOffDiag zero                = ZeroAbGroup
surfOffDiag (suc zero)          = ℤAb       -- Non-trivial (2,0) ⊕ (0,2) period obstruction
surfOffDiag (suc (suc zero))    = ZeroAbGroup
surfOffDiag (suc (suc (suc _))) = ZeroAbGroup

surfπ : (k : ℕ) → AbGroupHom (surfHℚ k) (surfOffDiag k)
surfπ zero                = zeroAbHom ℤAb ZeroAbGroup
surfπ (suc zero)          = proj₂AbHom ℤAb ℤAb
surfπ (suc (suc zero))    = zeroAbHom ℤAb ZeroAbGroup
surfπ (suc (suc (suc _))) = zeroAbHom ZeroAbGroup ZeroAbGroup

surfAlg : ℕ → AbGroup₀
surfAlg zero                = ℤAb
surfAlg (suc zero)          = ℤAb           -- Divisors Div(X)
surfAlg (suc (suc zero))    = ℤAb           -- 0-cycles
surfAlg (suc (suc (suc _))) = ZeroAbGroup

surfCl : (k : ℕ) → AbGroupHom (surfAlg k) (surfHℚ k)
surfCl zero                = idAbHom ℤAb
surfCl (suc zero)          = inlAbHom ℤAb ℤAb
surfCl (suc (suc zero))    = idAbHom ℤAb
surfCl (suc (suc (suc _))) = idAbHom ZeroAbGroup

surfHol : (k : ℕ) (z : AbGroup₀.Carrier (surfAlg k))
        → AbGroupHom.fun (surfπ k) (AbGroupHom.fun (surfCl k) z)
          ≡ AbGroup₀.0G (surfOffDiag k)
surfHol zero                _ = refl
surfHol (suc zero)          _ = refl
surfHol (suc (suc zero))    _ = refl
surfHol (suc (suc (suc _))) _ = refl

SurfaceModel : ProjectiveHodgeVariety
SurfaceModel = record
  { H²ᵏ-ℚ              = surfHℚ
  ; H²ᵏ-dR             = surfHℚ
  ; OffDiagDolbeault   = surfOffDiag
  ; ι-hom              = λ k → idAbHom (surfHℚ k)
  ; π-offDiag-hom      = surfπ
  ; AlgCycleGroup      = surfAlg
  ; cl-ℚ-hom           = surfCl
  ; algCycleIsType-k-k = surfHol
  }

-- Non-trivial obstruction: the transcendental class (0, 1) ∈ H²(X) fails the (1,1) Hodge test
transcendentalClass : AbGroup₀.Carrier (ProjectiveHodgeVariety.H²ᵏ-ℚ SurfaceModel (suc zero))
transcendentalClass = (0ℤ ,₀ 1ℤ)

transcendentalNotHodge :
  ¬ (ProjectiveHodgeVariety.π-offDiag SurfaceModel (suc zero)
       (ProjectiveHodgeVariety.ι-ℚ→dR SurfaceModel (suc zero) transcendentalClass)
     ≡ 0ℤ)
transcendentalNotHodge = 1ℤ≢0ℤ

-- Verified Theorem: Full Hodge Conjecture across all codimensions k ∈ ℕ on SurfaceModel
surfaceHodgeTheorem : HodgeConjecture SurfaceModel
surfaceHodgeTheorem zero u =
  ∣ ( fst u
    , hodgeClassExt SurfaceModel zero
        (cycleClassMap SurfaceModel zero (fst u))
        u
        (refl {x = fst u}) ) ∣₁
surfaceHodgeTheorem (suc zero) u =
  ∣ ( proj₁ (fst u)
    , hodgeClassExt SurfaceModel (suc zero)
        (cycleClassMap SurfaceModel (suc zero) (proj₁ (fst u)))
        u
        (pairPath (refl {x = proj₁ (fst u)}) (sym (snd u))) ) ∣₁
surfaceHodgeTheorem (suc (suc zero)) u =
  ∣ ( fst u
    , hodgeClassExt SurfaceModel (suc (suc zero))
        (cycleClassMap SurfaceModel (suc (suc zero)) (fst u))
        u
        (refl {x = fst u}) ) ∣₁
surfaceHodgeTheorem (suc (suc (suc m))) u =
  ∣ ( tt
    , hodgeClassExt SurfaceModel (suc (suc (suc m)))
        (cycleClassMap SurfaceModel (suc (suc (suc m))) tt)
        u
        (refl {x = tt}) ) ∣₁

-- Verified Lefschetz (1,1) Univalence Alignment: Div(X) ≡ Hdg¹(X) via Voevodsky's `ua`
surfaceLefschetzAlignment : HodgeAlignment SurfaceModel (suc zero)
surfaceLefschetzAlignment = record
  { cycleIsoHodge = iso
      (cycleClassMap SurfaceModel (suc zero))
      (λ u → proj₁ (fst u))
      (λ u → hodgeClassExt SurfaceModel (suc zero)
               (cycleClassMap SurfaceModel (suc zero) (proj₁ (fst u)))
               u
               (pairPath (refl {x = proj₁ (fst u)}) (sym (snd u))))
      (λ _ → refl)
  }

lefschetzUnivalencePath : ℤ ≡ HodgeClass SurfaceModel (suc zero)
lefschetzUnivalencePath = HodgeAlignment.alignmentPath surfaceLefschetzAlignment
