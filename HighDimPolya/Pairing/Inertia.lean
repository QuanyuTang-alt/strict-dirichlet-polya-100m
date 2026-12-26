/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Boundary
import Mathlib.Tactic

/-! # Schur complements and line slices -/

/-! ## Finite Negative Inertia -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace Set
open scoped Classical ComplexConjugate InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

def negativeInertiaAccept (inclusive : Bool) (value : ℝ) : Prop :=
  if inclusive then value≤0 else value<0

private theorem negativeInertiaAccept_nonpos {inclusive : Bool} {value : ℝ}
    (h : negativeInertiaAccept inclusive value) : value≤0 := by
  cases inclusive
  · exact (show value<0 from h).le
  · exact h

private theorem negativeInertiaAccept_complement (inclusive : Bool) (value : ℝ) :
    negativeInertiaAccept (!inclusive) (-value) ↔ ¬negativeInertiaAccept inclusive value := by
  cases inclusive <;> simp [negativeInertiaAccept]

section Quadratic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def finiteQuadraticReal (A : H →L[ℂ] H) (v : H) : ℝ := (⟪v,A v⟫_ℂ).re

def NegativeInertiaTrial (inclusive : Bool) (A : H →L[ℂ] H) (V : Submodule ℂ H) : Prop :=
  ∀ v∈V, v≠0 → negativeInertiaAccept inclusive (finiteQuadraticReal A v)

omit [CompleteSpace H] in
lemma finiteQuadraticReal_neg (A : H →L[ℂ] H) (v : H) :
    finiteQuadraticReal (-A) v = -finiteQuadraticReal A v := by
  simp only [finiteQuadraticReal,neg_apply,inner_neg_right,Complex.neg_re]

omit [CompleteSpace H] in
theorem finiteQuadraticReal_eigenbasis {ι : Type*} [Fintype ι] (A : H →L[ℂ] H)
    (b : OrthonormalBasis ι ℂ H) (eigs : ι → ℝ) (he : ∀ i,A (b i)=(eigs i:ℂ) • b i) (v : H) :
    finiteQuadraticReal A v = ∑ i,eigs i*‖⟪b i,v⟫_ℂ‖^2 := by
  have hdecomp : A v=∑ i,((eigs i:ℂ)*⟪b i,v⟫_ℂ) • b i := by
    calc
      _ = A (∑ i,⟪b i,v⟫_ℂ • b i) := congrArg A (b.sum_repr' v).symm
      _ = _ := by simp only [map_sum,map_smul,he,smul_smul,mul_comm]
  rw [finiteQuadraticReal,hdecomp,inner_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_smul_right,← inner_conj_symm (𝕜 := ℂ) v (b i)]
  change (((eigs i:ℂ)*⟪b i,v⟫_ℂ)*conj ⟪b i,v⟫_ℂ).re=_
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

omit [CompleteSpace H] in
private theorem negativeInertiaAccept_of_coeff_support {ι : Type*} [Fintype ι]
    (inclusive : Bool) (A : H →L[ℂ] H) (b : OrthonormalBasis ι ℂ H) (eigs : ι → ℝ)
    (he : ∀ i,A (b i)=(eigs i:ℂ) • b i) (v : H) (hv : v≠0)
    (hz : ∀ i,¬negativeInertiaAccept inclusive (eigs i) → ⟪b i,v⟫_ℂ=0) :
    negativeInertiaAccept inclusive (finiteQuadraticReal A v) := by
  rw [finiteQuadraticReal_eigenbasis A b eigs he]
  have hx (i : ι) : eigs i*‖⟪b i,v⟫_ℂ‖^2≤0 := by
    by_cases hi : negativeInertiaAccept inclusive (eigs i)
    · exact mul_nonpos_of_nonpos_of_nonneg (negativeInertiaAccept_nonpos hi) (sq_nonneg _)
    · simp only [hz i hi,norm_zero,zero_pow (by decide : 2≠0),mul_zero,le_refl]
  cases inclusive
  · change (∑ i,eigs i*‖⟪b i,v⟫_ℂ‖^2)<0
    have hsome : ∃ i,⟪b i,v⟫_ℂ≠0 := by
      by_contra hn
      push Not at hn
      apply hv
      apply b.repr.injective
      apply PiLp.ext
      intro i
      simp only [OrthonormalBasis.repr_apply_apply,hn,map_zero,PiLp.zero_apply]
    obtain ⟨i,hi⟩ := hsome
    have heig : eigs i<0 := not_not.mp fun h => hi (hz i h)
    have hlt : eigs i*‖⟪b i,v⟫_ℂ‖^2<0 :=
      mul_neg_of_neg_of_pos heig (pow_pos (norm_pos_iff.mpr hi) 2)
    have h := Finset.sum_lt_sum (s := (Finset.univ : Finset ι)) (g := fun _ => (0:ℝ))
      (fun j _ => hx j) ⟨i,Finset.mem_univ i,hlt⟩
    simpa only [Finset.sum_const_zero] using h
  · exact Finset.sum_nonpos (fun i _ => hx i)

omit [CompleteSpace H] in
theorem finiteDiagonalNegativeTrial_characterization [FiniteDimensional ℂ H]
    {ι : Type*} [Fintype ι] (inclusive : Bool) (A : H →L[ℂ] H)
    (b : OrthonormalBasis ι ℂ H) (eigs : ι → ℝ) (he : ∀ i,A (b i)=(eigs i:ℂ) • b i) :
    (∀ V : Submodule ℂ H, NegativeInertiaTrial inclusive A V →
      Module.finrank ℂ V≤Fintype.card {i // negativeInertiaAccept inclusive (eigs i)}) ∧
    ∃ V : Submodule ℂ H, NegativeInertiaTrial inclusive A V ∧
      Module.finrank ℂ V=Fintype.card {i // negativeInertiaAccept inclusive (eigs i)} := by
  let I := {i // negativeInertiaAccept inclusive (eigs i)}
  constructor
  · intro V hV
    let coordinate : V →ₗ[ℂ] (I → ℂ) :=
      { toFun := fun v i => ⟪b i.val,(v:H)⟫_ℂ
        map_add' := by intro x y; ext i; exact inner_add_right _ _ _
        map_smul' := by intro a x; ext i; exact inner_smul_right _ _ _ }
    have hInj : Function.Injective coordinate := by
      apply LinearMap.ker_eq_bot.mp
      apply le_antisymm _ bot_le
      intro w hw
      change w=0
      change coordinate w=0 at hw
      have hz (i : ι) (hi : negativeInertiaAccept inclusive (eigs i)) :
          ⟪b i,(w:H)⟫_ℂ=0 := congrFun hw ⟨i,hi⟩
      have hw0 : (w:H)=0 := by
        by_contra hn
        have hd (i : ι) : (-A) (b i)=((-eigs i:ℝ):ℂ) • b i := by
          rw [neg_apply,he,Complex.ofReal_neg,neg_smul]
        have hz' (i : ι) (hi : ¬negativeInertiaAccept (!inclusive) (-eigs i)) :
            ⟪b i,(w:H)⟫_ℂ=0 :=
          hz i (not_not.mp (fun hj => hi ((negativeInertiaAccept_complement inclusive (eigs i)).2 hj)))
        have hp := negativeInertiaAccept_of_coeff_support (!inclusive) (-A) b
          (fun i => -eigs i) hd w hn hz'
        rw [finiteQuadraticReal_neg] at hp
        exact ((negativeInertiaAccept_complement inclusive _).1 hp) (hV w w.property hn)
      exact Subtype.val_injective hw0
    simpa only [I,Module.finrank_fintype_fun_eq_card] using coordinate.finrank_le_finrank_of_injective hInj
  · let V := Submodule.span ℂ (range (fun i : I => b i.val))
    refine ⟨V,?_,?_⟩
    · intro w hw hn
      apply negativeInertiaAccept_of_coeff_support inclusive A b eigs he w hn
      intro j hj
      have hsub : V ≤ LinearMap.ker (innerSL ℂ (b j)).toLinearMap := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        change ⟪b j,b i.val⟫_ℂ=0
        exact b.orthonormal.inner_eq_zero (fun hij => hj (hij ▸ i.property))
      exact hsub hw
    · exact finrank_span_eq_card (b.orthonormal.linearIndependent.comp (fun i : I => i.val) Subtype.val_injective)

end Quadratic

section Inertia
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]

def finiteNegativeInertia (inclusive : Bool) (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) : ℕ :=
  Fintype.card {i // negativeInertiaAccept inclusive (pairedFiniteEigenvalues A hA i)}

theorem finiteNegativeInertia_characterization (inclusive : Bool) (A : H →L[ℂ] H)
    (hA : IsSelfAdjoint A) :
    (∀ V : Submodule ℂ H, NegativeInertiaTrial inclusive A V →
      Module.finrank ℂ V≤finiteNegativeInertia inclusive A hA) ∧
    ∃ V : Submodule ℂ H, NegativeInertiaTrial inclusive A V ∧
      Module.finrank ℂ V=finiteNegativeInertia inclusive A hA :=
  finiteDiagonalNegativeTrial_characterization inclusive A (pairedSelfAdjointBasis A hA)
    (pairedFiniteEigenvalues A hA)
    (fun i => (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hA).apply_eigenvectorBasis rfl i)

theorem finiteNegativeInertia_eq_of_diagonal_basis {ι : Type*} [Fintype ι]
    (inclusive : Bool) (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (b : OrthonormalBasis ι ℂ H)
    (eigs : ι → ℝ) (he : ∀ i,A (b i)=(eigs i:ℂ) • b i) :
    finiteNegativeInertia inclusive A hA=Fintype.card {i // negativeInertiaAccept inclusive (eigs i)} := by
  obtain ⟨upper₁,V,hV,hVrank⟩ := finiteNegativeInertia_characterization inclusive A hA
  obtain ⟨upper₂,W,hW,hWrank⟩ := finiteDiagonalNegativeTrial_characterization inclusive A b eigs he
  exact le_antisymm (hVrank ▸ upper₂ V hV) (hWrank ▸ upper₁ W hW)

theorem finiteNegativeInertia_le_of_quadratic_equiv (inclusive : Bool)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (B : G →L[ℂ] G) (hB : IsSelfAdjoint B)
    (P : H ≃ₗ[ℂ] G) (hP : ∀ v,finiteQuadraticReal A v=finiteQuadraticReal B (P v)) :
    finiteNegativeInertia inclusive A hA≤finiteNegativeInertia inclusive B hB := by
  obtain ⟨V,hV,hVrank⟩ := (finiteNegativeInertia_characterization inclusive A hA).2
  let W := V.map P.toLinearMap
  have hW : NegativeInertiaTrial inclusive B W := by
    intro w hw hne
    obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hw
    change negativeInertiaAccept inclusive (finiteQuadraticReal B (P v))
    rw [← hP]
    exact hV v hv (fun hz => hne (by rw [hz,map_zero]))
  have hr := (finiteNegativeInertia_characterization inclusive B hB).1 W hW
  rwa [show Module.finrank ℂ W=Module.finrank ℂ V from LinearEquiv.finrank_map_eq P V,hVrank] at hr

theorem finiteNegativeInertia_eq_of_quadratic_equiv (inclusive : Bool)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (B : G →L[ℂ] G) (hB : IsSelfAdjoint B)
    (P : H ≃ₗ[ℂ] G) (hP : ∀ v,finiteQuadraticReal A v=finiteQuadraticReal B (P v)) :
    finiteNegativeInertia inclusive A hA=finiteNegativeInertia inclusive B hB :=
  le_antisymm (finiteNegativeInertia_le_of_quadratic_equiv inclusive A hA B hB P hP)
    (finiteNegativeInertia_le_of_quadratic_equiv inclusive B hB A hA P.symm (fun w => by
      simpa only [P.apply_symm_apply] using (hP (P.symm w)).symm))

theorem finiteNegativeInertia_le_add_finrank_range_sub (inclusive : Bool)
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    finiteNegativeInertia inclusive A hA ≤
      finiteNegativeInertia inclusive B hB+Module.finrank ℂ (LinearMap.range (A-B).toLinearMap) := by
  obtain ⟨V,hV,hVr⟩ := (finiteNegativeInertia_characterization inclusive A hA).2
  let difference := (A-B).toLinearMap
  let restricted := difference.comp V.subtype
  let K := LinearMap.ker restricted
  let W := K.map V.subtype
  have hW : NegativeInertiaTrial inclusive B W := by
    intro w hw hne
    obtain ⟨v,hvk,rfl⟩ := Submodule.mem_map.mp hw
    have he : A (v:H)=B (v:H) := by
      apply sub_eq_zero.mp
      exact LinearMap.mem_ker.mp hvk
    exact (show finiteQuadraticReal A v=finiteQuadraticReal B v from by simp only [finiteQuadraticReal,he]) ▸
      hV v v.property hne
  have hWdim : Module.finrank ℂ K=Module.finrank ℂ W :=
    (Submodule.equivMapOfInjective V.subtype Subtype.val_injective K).finrank_eq
  have hK := restricted.finrank_range_add_finrank_ker
  have hRle : LinearMap.range restricted≤LinearMap.range difference := by
    rintro _ ⟨v,rfl⟩
    exact ⟨v,rfl⟩
  have hR := Submodule.finrank_mono hRle
  have hin := (finiteNegativeInertia_characterization inclusive B hB).1 W hW
  change Module.finrank ℂ (LinearMap.range restricted)+Module.finrank ℂ K=Module.finrank ℂ V at hK
  change Module.finrank ℂ (LinearMap.range restricted)≤
    Module.finrank ℂ (LinearMap.range (A-B).toLinearMap) at hR
  omega

theorem abs_sub_finiteNegativeInertia_le_finrank_range_sub (inclusive : Bool)
    (A B : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) :
    |(finiteNegativeInertia inclusive A hA:ℤ)-finiteNegativeInertia inclusive B hB| ≤
      (Module.finrank ℂ (LinearMap.range (A-B).toLinearMap):ℤ) := by
  have h₁ := finiteNegativeInertia_le_add_finrank_range_sub inclusive A B hA hB
  have h₂ := finiteNegativeInertia_le_add_finrank_range_sub inclusive B A hB hA
  have he : LinearMap.range (B-A).toLinearMap=LinearMap.range (A-B).toLinearMap := by
    rw [show B-A=-(A-B) by abel]
    exact LinearMap.range_neg _
  rw [he] at h₂
  apply abs_le.mpr
  constructor <;> omega

end Inertia
end HighDimPolya

end
end

/-! ## Paired Schur Inertia -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

section Blocks
variable {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]

local instance pairedBlockFiniteDimensional : FiniteDimensional ℂ (WithLp 2 (H × G)) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (H × G)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (H × G)).injective

def pairedHermitianBlock (A : H →L[ℂ] H) (L : G →L[ℂ] H) (J : G →L[ℂ] G) :
    WithLp 2 (H × G) →L[ℂ] WithLp 2 (H × G) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ H G).symm.toContinuousLinearMap.comp
    ((A.comp (WithLp.fstL 2 ℂ H G)+L.comp (WithLp.sndL 2 ℂ H G)).prod
      ((adjoint L).comp (WithLp.fstL 2 ℂ H G)+J.comp (WithLp.sndL 2 ℂ H G)))

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ G] in
@[simp] theorem pairedHermitianBlock_apply (A : H →L[ℂ] H) (L : G →L[ℂ] H) (J : G →L[ℂ] G)
    (v : WithLp 2 (H × G)) :
    pairedHermitianBlock A L J v =
      WithLp.toLp 2 (A (WithLp.ofLp v).1+L (WithLp.ofLp v).2,
        adjoint L (WithLp.ofLp v).1+J (WithLp.ofLp v).2) := rfl

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ G] in
theorem pairedHermitianBlock_isSelfAdjoint (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (L : G →L[ℂ] H) (J : G →L[ℂ] G) (hJ : IsSelfAdjoint J) :
    IsSelfAdjoint (pairedHermitianBlock A L J) := by
  apply isSelfAdjoint_iff_isSymmetric.mpr
  intro v w
  change ⟪pairedHermitianBlock A L J v,w⟫_ℂ=⟪v,pairedHermitianBlock A L J w⟫_ℂ
  simp only [WithLp.prod_inner_apply,pairedHermitianBlock_apply,inner_add_left,
    inner_add_right,(isSelfAdjoint_iff_isSymmetric.mp hA).apply_clm,
    (isSelfAdjoint_iff_isSymmetric.mp hJ).apply_clm,adjoint_inner_left,adjoint_inner_right]
  ring

theorem finiteNegativeInertia_blockDiagonal (inclusive : Bool)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (J : G →L[ℂ] G) (hJ : IsSelfAdjoint J) :
    finiteNegativeInertia inclusive (pairedHermitianBlock A 0 J) (pairedHermitianBlock_isSelfAdjoint A hA 0 J hJ) =
      finiteNegativeInertia inclusive A hA+finiteNegativeInertia inclusive J hJ := by
  let bA := pairedSelfAdjointBasis A hA
  let bJ := pairedSelfAdjointBasis J hJ
  let b := bA.prod bJ
  let eigA := pairedFiniteEigenvalues A hA
  let eigJ := pairedFiniteEigenvalues J hJ
  let eig := Sum.elim eigA eigJ
  have he (i : Fin (Module.finrank ℂ H) ⊕ Fin (Module.finrank ℂ G)) :
      pairedHermitianBlock A 0 J (b i)=(eig i:ℂ) • b i := by
    cases i with
    | inl i =>
      have hAi : A (bA i)=(eigA i:ℂ) • bA i := (isSelfAdjoint_iff_isSymmetric.mp hA).apply_eigenvectorBasis rfl i
      simp only [b,OrthonormalBasis.prod_apply,Sum.elim_inl,Function.comp_apply,LinearMap.inl_apply,
        pairedHermitianBlock_apply,zero_apply,map_zero,add_zero,
        eig,hAi,← WithLp.toLp_smul,Prod.smul_mk,smul_zero]
    | inr i =>
      have hJi : J (bJ i)=(eigJ i:ℂ) • bJ i := (isSelfAdjoint_iff_isSymmetric.mp hJ).apply_eigenvectorBasis rfl i
      simp only [b,OrthonormalBasis.prod_apply,Sum.elim_inr,Function.comp_apply,LinearMap.inr_apply,
        pairedHermitianBlock_apply,zero_apply,map_zero,add_zero,zero_add,
        eig,hJi,← WithLp.toLp_smul,Prod.smul_mk,smul_zero]
  rw [finiteNegativeInertia_eq_of_diagonal_basis _ _ _ b eig he]
  have hh := Fintype.card_congr (Equiv.subtypeSum (p := fun i => negativeInertiaAccept inclusive (eig i)))
  rw [Fintype.card_sum] at hh
  exact hh

def pairedSchurFirst (A : H →L[ℂ] H) (L : G →L[ℂ] H) (J : G →L[ℂ] G) : H →L[ℂ] H :=
  A-L.comp ((Ring.inverse J).comp (adjoint L))

def pairedSchurSecond (A : H →L[ℂ] H) (L : G →L[ℂ] H) (J : G →L[ℂ] G) : G →L[ℂ] G :=
  J-(adjoint L).comp ((Ring.inverse A).comp L)

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ G] in
theorem pairedSchurFirst_isSelfAdjoint (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (L : G →L[ℂ] H)
    (J : G →L[ℂ] G) (hJ : IsSelfAdjoint J) : IsSelfAdjoint (pairedSchurFirst A L J) := by
  apply hA.sub
  rw [isSelfAdjoint_iff',adjoint_comp,adjoint_comp,adjoint_adjoint,isSelfAdjoint_iff'.mp hJ.ringInverse,comp_assoc]

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ G] in
theorem pairedSchurSecond_isSelfAdjoint (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (L : G →L[ℂ] H)
    (J : G →L[ℂ] G) (hJ : IsSelfAdjoint J) : IsSelfAdjoint (pairedSchurSecond A L J) := by
  apply hJ.sub
  rw [isSelfAdjoint_iff',adjoint_comp,adjoint_comp,adjoint_adjoint,isSelfAdjoint_iff'.mp hA.ringInverse,comp_assoc]

private def lowerProdShear (M : H →L[ℂ] G) : (H × G) ≃ₗ[ℂ] (H × G) where
  toFun p := (p.1,p.2+M p.1)
  invFun p := (p.1,p.2-M p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by
    apply Prod.ext
    · rfl
    · change p.2+q.2+M (p.1+q.1)=(p.2+M p.1)+(q.2+M q.1)
      rw [map_add]
      abel
  map_smul' c p := by ext <;> simp [smul_add]

private def upperProdShear (M : G →L[ℂ] H) : (H × G) ≃ₗ[ℂ] (H × G) where
  toFun p := (p.1+M p.2,p.2)
  invFun p := (p.1-M p.2,p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  map_add' p q := by
    apply Prod.ext
    · change p.1+q.1+M (p.2+q.2)=(p.1+M p.2)+(q.1+M q.2)
      rw [map_add]
      abel
    · rfl
  map_smul' c p := by ext <;> simp [smul_add]

theorem finiteNegativeInertia_Block_eq_firstSchur_add (inclusive : Bool)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (L : G →L[ℂ] H)
    (J : G →L[ℂ] G) (hJ : IsSelfAdjoint J) (hJU : IsUnit J) :
    finiteNegativeInertia inclusive (pairedHermitianBlock A L J) (pairedHermitianBlock_isSelfAdjoint A hA L J hJ) =
      finiteNegativeInertia inclusive (pairedSchurFirst A L J) (pairedSchurFirst_isSelfAdjoint A hA L J hJ)+
        finiteNegativeInertia inclusive J hJ := by
  let M := (Ring.inverse J).comp (adjoint L)
  let transport := WithLp.linearEquiv 2 ℂ (H×G)
  let shear := transport.trans ((lowerProdShear M).trans transport.symm)
  have hJMul (x : H) : J (M x)=adjoint L x := by
    change (J*Ring.inverse J) (adjoint L x)=_
    rw [Ring.mul_inverse_cancel J hJU]; rfl
  have hSym := isSelfAdjoint_iff_isSymmetric.mp hJ
  have hcross (x : H) (y : G) : ⟪M x,J y⟫_ℂ=⟪x,L y⟫_ℂ := by
    rw [← hSym.apply_clm (M x) y,hJMul,adjoint_inner_left]
  have hquad (v : WithLp 2 (H×G)) :
      finiteQuadraticReal (pairedHermitianBlock A L J) v =
        finiteQuadraticReal (pairedHermitianBlock (pairedSchurFirst A L J) 0 J) (shear v) := by
    let x := (WithLp.ofLp v).1
    let y := (WithLp.ofLp v).2
    have hs : shear v=WithLp.toLp 2 (x,y+M x) := rfl
    rw [hs]
    simp only [finiteQuadraticReal,WithLp.prod_inner_apply,pairedHermitianBlock_apply,
      zero_apply,map_zero,add_zero,zero_add,pairedSchurFirst,sub_apply,comp_apply]
    change (⟪x,A x+L y⟫_ℂ+⟪y,adjoint L x+J y⟫_ℂ).re =
      (⟪x,A x-L (M x)⟫_ℂ+⟪y+M x,J (y+M x)⟫_ℂ).re
    simp only [map_add,inner_add_left,inner_add_right,inner_sub_right]
    rw [hcross x y,hcross x (M x),hJMul x]
    simp only [Complex.add_re,Complex.sub_re]
    ring
  exact (finiteNegativeInertia_eq_of_quadratic_equiv inclusive _ (pairedHermitianBlock_isSelfAdjoint A hA L J hJ)
    _ (pairedHermitianBlock_isSelfAdjoint _ (pairedSchurFirst_isSelfAdjoint A hA L J hJ) 0 J hJ)
    shear hquad).trans (finiteNegativeInertia_blockDiagonal inclusive _ (pairedSchurFirst_isSelfAdjoint A hA L J hJ) J hJ)

theorem finiteNegativeInertia_Block_eq_add_secondSchur (inclusive : Bool)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hAU : IsUnit A) (L : G →L[ℂ] H)
    (J : G →L[ℂ] G) (hJ : IsSelfAdjoint J) :
    finiteNegativeInertia inclusive (pairedHermitianBlock A L J) (pairedHermitianBlock_isSelfAdjoint A hA L J hJ) =
      finiteNegativeInertia inclusive A hA+
        finiteNegativeInertia inclusive (pairedSchurSecond A L J) (pairedSchurSecond_isSelfAdjoint A hA L J hJ) := by
  let M := (Ring.inverse A).comp L
  let transport := WithLp.linearEquiv 2 ℂ (H×G)
  let shear := transport.trans ((upperProdShear M).trans transport.symm)
  have hAM (y : G) : A (M y)=L y := by
    change (A*Ring.inverse A) (L y)=_
    rw [Ring.mul_inverse_cancel A hAU]; rfl
  have hSym := isSelfAdjoint_iff_isSymmetric.mp hA
  have hcross (y : G) (x : H) : ⟪M y,A x⟫_ℂ=⟪y,adjoint L x⟫_ℂ := by
    rw [← hSym.apply_clm (M y) x,hAM,adjoint_inner_right]
  have hquad (v : WithLp 2 (H×G)) :
      finiteQuadraticReal (pairedHermitianBlock A L J) v =
        finiteQuadraticReal (pairedHermitianBlock A 0 (pairedSchurSecond A L J)) (shear v) := by
    let x := (WithLp.ofLp v).1
    let y := (WithLp.ofLp v).2
    have hs : shear v=WithLp.toLp 2 (x+M y,y) := rfl
    rw [hs]
    simp only [finiteQuadraticReal,WithLp.prod_inner_apply,pairedHermitianBlock_apply,
      zero_apply,map_zero,add_zero,zero_add,pairedSchurSecond,sub_apply,comp_apply]
    change (⟪x,A x+L y⟫_ℂ+⟪y,adjoint L x+J y⟫_ℂ).re =
      (⟪x+M y,A (x+M y)⟫_ℂ+⟪y,J y-adjoint L (M y)⟫_ℂ).re
    simp only [map_add,inner_add_left,inner_add_right,inner_sub_right]
    rw [hcross y x,hcross y (M y),hAM y]
    simp only [Complex.add_re,Complex.sub_re]
    ring
  exact (finiteNegativeInertia_eq_of_quadratic_equiv inclusive _ (pairedHermitianBlock_isSelfAdjoint A hA L J hJ)
    _ (pairedHermitianBlock_isSelfAdjoint A hA 0 _ (pairedSchurSecond_isSelfAdjoint A hA L J hJ))
    shear hquad).trans (finiteNegativeInertia_blockDiagonal inclusive A hA _ (pairedSchurSecond_isSelfAdjoint A hA L J hJ))

theorem finiteNegativeInertia_schur_change (inclusive : Bool)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hAU : IsUnit A) (L : G →L[ℂ] H)
    (J : G →L[ℂ] G) (hJ : IsSelfAdjoint J) (hJU : IsUnit J) :
    (finiteNegativeInertia inclusive (pairedSchurFirst A L J) (pairedSchurFirst_isSelfAdjoint A hA L J hJ):ℤ) -
      finiteNegativeInertia inclusive A hA =
    (finiteNegativeInertia inclusive (pairedSchurSecond A L J) (pairedSchurSecond_isSelfAdjoint A hA L J hJ):ℤ) -
      finiteNegativeInertia inclusive J hJ := by
  have h := (finiteNegativeInertia_Block_eq_firstSchur_add inclusive A hA L J hJ hJU).symm.trans
    (finiteNegativeInertia_Block_eq_add_secondSchur inclusive A hA hAU L J hJ)
  omega

def pairedInertiaCoupling (L : G →L[ℂ] H) (J : G →L[ℂ] G) : H →L[ℂ] H :=
  L.comp (J.comp (adjoint L))

def pairedInertiaReduced (A : H →L[ℂ] H) (L : G →L[ℂ] H) : G →L[ℂ] G :=
  (adjoint L).comp ((Ring.inverse A).comp L)

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ G] in
theorem pairedInertiaCoupling_isSelfAdjoint (L : G →L[ℂ] H) (J : G →L[ℂ] G)
    (hJ : IsSelfAdjoint J) : IsSelfAdjoint (pairedInertiaCoupling L J) := by
  unfold pairedInertiaCoupling
  rw [isSelfAdjoint_iff',adjoint_comp,adjoint_comp,adjoint_adjoint,isSelfAdjoint_iff'.mp hJ,comp_assoc]

omit [FiniteDimensional ℂ H] [FiniteDimensional ℂ G] in
theorem pairedInertiaReduced_isSelfAdjoint (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (L : G →L[ℂ] H) : IsSelfAdjoint (pairedInertiaReduced A L) := by
  unfold pairedInertiaReduced
  rw [isSelfAdjoint_iff',adjoint_comp,adjoint_comp,adjoint_adjoint,isSelfAdjoint_iff'.mp hA.ringInverse,comp_assoc]

private theorem finiteNegativeInertia_congr_operator (inclusive : Bool)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (h : A=B) :
    finiteNegativeInertia inclusive A hA=finiteNegativeInertia inclusive B hB := by
  subst B
  rfl

theorem finiteNegativeInertia_involution_schur_change (inclusive : Bool)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hAU : IsUnit A) (L : G →L[ℂ] H)
    (J : G →L[ℂ] G) (hJ : IsSelfAdjoint J) (hJJ : J*J=1) :
    let D := pairedInertiaCoupling L J
    let Z := pairedInertiaReduced A L
    (finiteNegativeInertia inclusive (A-D) (hA.sub (pairedInertiaCoupling_isSelfAdjoint L J hJ)):ℤ) -
      finiteNegativeInertia inclusive A hA =
    (finiteNegativeInertia inclusive (J-Z) (hJ.sub (pairedInertiaReduced_isSelfAdjoint A hA L)):ℤ) -
      finiteNegativeInertia inclusive J hJ := by
  have hJU : IsUnit J := ⟨⟨J,J,hJJ,hJJ⟩,rfl⟩
  have hinv : Ring.inverse J=J := calc
    _ = (J*J)*Ring.inverse J := by rw [hJJ,one_mul]
    _ = _ := by rw [mul_assoc,Ring.mul_inverse_cancel J hJU,mul_one]
  have he : pairedSchurFirst A L J=A-pairedInertiaCoupling L J := by
    rw [pairedSchurFirst,hinv]; rfl
  have hcount := finiteNegativeInertia_congr_operator inclusive
    (pairedSchurFirst_isSelfAdjoint A hA L J hJ) (hA.sub (pairedInertiaCoupling_isSelfAdjoint L J hJ)) he
  dsimp only
  rw [← hcount]
  exact finiteNegativeInertia_schur_change inclusive A hA hAU L J hJ hJU

theorem abs_finiteNegativeInertia_involution_schur_le_cutoff (inclusive : Bool)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (hAU : IsUnit A) (L : G →L[ℂ] H)
    (J : G →L[ℂ] G) (hJ : IsSelfAdjoint J) (hJJ : J*J=1) {T : ℝ} (hT : 0≤T) :
    let D := pairedInertiaCoupling L J
    let Z := pairedInertiaReduced A L
    let hZ := pairedInertiaReduced_isSelfAdjoint A hA L
    let Z₀ := pairedSpectralCutoff T Z hZ
    let hZ₀ := pairedSpectralCutoff_isSelfAdjoint T Z hZ
    |(finiteNegativeInertia inclusive (A-D) (hA.sub (pairedInertiaCoupling_isSelfAdjoint L J hJ)):ℤ) -
      finiteNegativeInertia inclusive A hA| ≤
      ((Finset.univ.filter (fun i => T < |pairedFiniteEigenvalues Z hZ i|)).card:ℤ) +
      |(finiteNegativeInertia inclusive (J-Z₀) (hJ.sub hZ₀):ℤ) - finiteNegativeInertia inclusive J hJ| := by
  let Z := pairedInertiaReduced A L
  let hZ := pairedInertiaReduced_isSelfAdjoint A hA L
  let Z₀ := pairedSpectralCutoff T Z hZ
  let hZ₀ := pairedSpectralCutoff_isSelfAdjoint T Z hZ
  let nJ : ℤ := finiteNegativeInertia inclusive J hJ
  let nZ : ℤ := finiteNegativeInertia inclusive (J-Z) (hJ.sub hZ)
  let nZ₀ : ℤ := finiteNegativeInertia inclusive (J-Z₀) (hJ.sub hZ₀)
  have hr := abs_sub_finiteNegativeInertia_le_finrank_range_sub inclusive
    (J-Z) (J-Z₀) (hJ.sub hZ) (hJ.sub hZ₀)
  have he : LinearMap.range ((J-Z)-(J-Z₀)).toLinearMap=LinearMap.range (Z-Z₀).toLinearMap := by
    rw [show (J-Z)-(J-Z₀)=-(Z-Z₀) by abel]
    exact LinearMap.range_neg _
  rw [he,finrank_range_sub_pairedSpectralCutoff hT Z hZ] at hr
  have htriangle : |nZ-nJ|≤|nZ-nZ₀|+|nZ₀-nJ| := by
    rw [show nZ-nJ=(nZ-nZ₀)+(nZ₀-nJ) by ring]
    exact abs_add_le _ _
  have hchange := finiteNegativeInertia_involution_schur_change inclusive A hA hAU L J hJ hJJ
  dsimp only at hchange ⊢
  rw [hchange]
  exact htriangle.trans (add_le_add hr le_rfl)

end Blocks
end HighDimPolya

end
end

/-! ## Paired Edge Truncation -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {source target : Type*}
  [NormedAddCommGroup source] [InnerProductSpace ℂ source] [CompleteSpace source]
  [FiniteDimensional ℂ source]
  [NormedAddCommGroup target] [InnerProductSpace ℂ target] [CompleteSpace target]

def pairedEdgeWindowWeight (operator : source →L[ℂ] target) (cutoff : ℝ) (keep : Bool)
    (idx : PairedPositiveSingularIndex operator) : ℝ :=
  if decide (pairedEdgeSingularValue operator idx.val ≤ cutoff) = keep
  then pairedEdgeSingularValue operator idx.val else 0

theorem pairedEdgeWindowWeight_nonneg (operator : source →L[ℂ] target) (cutoff : ℝ) (keep : Bool)
    (idx : PairedPositiveSingularIndex operator) :
    0 ≤ pairedEdgeWindowWeight operator cutoff keep idx := by
  unfold pairedEdgeWindowWeight
  split <;> first | exact idx.property.le | exact le_rfl

def pairedEdgeWindowLeft (operator : source →L[ℂ] target) (cutoff : ℝ) (keep : Bool) :
    PairedEdgeAuxiliary operator →L[ℂ] target :=
  pairedEdgeWeightedColumns operator (pairedEdgeWindowWeight operator cutoff keep)
    (pairedLeftSingularVector operator)

def pairedEdgeWindowRight (operator : source →L[ℂ] target) (cutoff : ℝ) (keep : Bool) :
    PairedEdgeAuxiliary operator →L[ℂ] source :=
  pairedEdgeWeightedColumns operator (pairedEdgeWindowWeight operator cutoff keep)
    (fun idx => pairedRightSingularBasis operator idx.val)

def pairedEdgeWindow (operator : source →L[ℂ] target) (cutoff : ℝ) (keep : Bool) :
    source →L[ℂ] target :=
  (pairedEdgeWindowLeft operator cutoff keep).comp (adjoint (pairedEdgeWindowRight operator cutoff keep))

theorem pairedEdgeWindow_eq_rankOne_sum (operator : source →L[ℂ] target) (cutoff : ℝ) (keep : Bool) :
    pairedEdgeWindow operator cutoff keep =
      ∑ idx : PairedPositiveSingularIndex operator, (pairedEdgeWindowWeight operator cutoff keep idx:ℂ) •
        rankOne ℂ (pairedLeftSingularVector operator idx) (pairedRightSingularBasis operator idx.val) :=
  pairedEdgeWeightedColumns_comp_adjoint_right operator _ (pairedEdgeWindowWeight_nonneg operator cutoff keep)

theorem pairedEdgeWindow_add_complement (operator : source →L[ℂ] target) (cutoff : ℝ) :
    pairedEdgeWindow operator cutoff true + pairedEdgeWindow operator cutoff false = operator := by
  rw [pairedEdgeWindow_eq_rankOne_sum,pairedEdgeWindow_eq_rankOne_sum,← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl fun idx _ => ?_).trans (pairedEdge_rankOne_sum operator).symm
  by_cases hsmall : pairedEdgeSingularValue operator idx.val ≤ cutoff <;>
    simp [pairedEdgeWindowWeight,hsmall]

theorem pairedEdgeWindow_small_norm_sq (operator : source →L[ℂ] target) {cutoff : ℝ} (hcut : 0 ≤ cutoff) :
    ‖pairedEdgeWindowLeft operator cutoff true‖ ^ 2 ≤ cutoff ∧
      ‖pairedEdgeWindowRight operator cutoff true‖ ^ 2 ≤ cutoff := by
  have hbound (idx : PairedPositiveSingularIndex operator) :
      pairedEdgeWindowWeight operator cutoff true idx ≤ cutoff := by
    by_cases hsmall : pairedEdgeSingularValue operator idx.val ≤ cutoff <;>
      simp [pairedEdgeWindowWeight,hsmall,hcut]
  exact ⟨pairedEdgeWeightedColumns_norm_sq_le operator _
      (pairedEdgeWindowWeight_nonneg operator cutoff true) _ (orthonormal_pairedLeftSingularVector operator) hcut hbound,
    pairedEdgeWeightedColumns_norm_sq_le operator _ (pairedEdgeWindowWeight_nonneg operator cutoff true) _
      ((pairedRightSingularBasis operator).orthonormal.comp _ Subtype.val_injective) hcut hbound⟩

theorem pairedEdgeWindow_small_norm (operator : source →L[ℂ] target) {cutoff : ℝ} (hcut : 0 ≤ cutoff) :
    ‖pairedEdgeWindow operator cutoff true‖ ≤ cutoff := by
  obtain ⟨hleft,hright⟩ := pairedEdgeWindow_small_norm_sq operator hcut
  let left := pairedEdgeWindowLeft operator cutoff true
  let right := pairedEdgeWindowRight operator cutoff true
  have hleft' : ‖left‖ ≤ Real.sqrt cutoff :=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hcut])
  have hright' : ‖right‖ ≤ Real.sqrt cutoff :=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rwa [Real.sq_sqrt hcut])
  change ‖left.comp (adjoint right)‖ ≤ cutoff
  calc
    _ ≤ ‖left‖ * ‖adjoint right‖ := opNorm_comp_le _ _
    _ = ‖left‖ * ‖right‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ Real.sqrt cutoff * Real.sqrt cutoff :=
      mul_le_mul hleft' hright' (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hcut

theorem pairedEdgeWindow_energy {ι κ : Type*} (operator : source →L[ℂ] target)
    (cutoff : ℝ) (keep : Bool) (leftBasis : HilbertBasis ι ℂ (PairedEdgeAuxiliary operator))
    (rightBasis : HilbertBasis κ ℂ (PairedEdgeAuxiliary operator)) :
    (hilbertSchmidtEnergy (pairedEdgeWindowLeft operator cutoff keep) leftBasis).toReal =
        (∑ idx, pairedEdgeWindowWeight operator cutoff keep idx) ∧
      (hilbertSchmidtEnergy (pairedEdgeWindowRight operator cutoff keep) rightBasis).toReal =
        (∑ idx, pairedEdgeWindowWeight operator cutoff keep idx) :=
  ⟨hilbertSchmidtEnergy_pairedEdgeWeightedColumns_toReal operator _
    (pairedEdgeWindowWeight_nonneg operator cutoff keep) _
    (orthonormal_pairedLeftSingularVector operator) leftBasis,
  hilbertSchmidtEnergy_pairedEdgeWeightedColumns_toReal operator _
    (pairedEdgeWindowWeight_nonneg operator cutoff keep) _
    ((pairedRightSingularBasis operator).orthonormal.comp _ Subtype.val_injective) rightBasis⟩

theorem pairedEdgeWindow_sum_weight_le_traceNorm (operator : source →L[ℂ] target)
    (cutoff : ℝ) (keep : Bool) :
    (∑ idx, pairedEdgeWindowWeight operator cutoff keep idx) ≤ (extendedTraceNorm operator).toReal := by
  refine le_trans (Finset.sum_le_sum fun idx _ => ?_) (pairedEdge_sum_singularValue_le_traceNorm operator)
  unfold pairedEdgeWindowWeight
  split <;> first | exact le_rfl | exact idx.property.le

theorem pairedEdge_energy_eq_sum_singular_sq {ι : Type*} (operator : source →L[ℂ] target)
    (basis : HilbertBasis ι ℂ source) :
    (hilbertSchmidtEnergy operator basis).toReal =
      ∑ idx : PairedPositiveSingularIndex operator, pairedEdgeSingularValue operator idx.val ^ 2 := by
  rw [hilbertSchmidtEnergy_basis_independent operator basis (pairedRightSingularBasis operator).toHilbertBasis,
    hilbertSchmidtEnergy,tsum_fintype,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  simp only [OrthonormalBasis.coe_toHilbertBasis, ENNReal.toReal_ofReal (sq_nonneg _),
    ← pairedEdgeSingularValue_eq_norm]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun idx => 0 < pairedEdgeSingularValue operator idx)
    (fun idx => pairedEdgeSingularValue operator idx ^ 2)]
  have hzero : ∑ idx : {idx // ¬ 0 < pairedEdgeSingularValue operator idx},
      pairedEdgeSingularValue operator idx.val ^ 2 = 0 := Finset.sum_eq_zero fun idx _ => by
    rw [le_antisymm (le_of_not_gt idx.property) (pairedEdgeSingularValue_nonneg operator idx.val)]
    norm_num
  rw [hzero,add_zero]

theorem pairedEdgeWindow_large_sum_weight_le {ι : Type*} (operator : source →L[ℂ] target)
    (basis : HilbertBasis ι ℂ source) {cutoff : ℝ} (hcut : 0 < cutoff) :
    (∑ idx, pairedEdgeWindowWeight operator cutoff false idx) ≤
      (hilbertSchmidtEnergy operator basis).toReal / cutoff := by
  rw [pairedEdge_energy_eq_sum_singular_sq,Finset.sum_div]
  apply Finset.sum_le_sum
  intro idx _
  by_cases hsmall : pairedEdgeSingularValue operator idx.val ≤ cutoff
  · simp [pairedEdgeWindowWeight,hsmall,div_nonneg (sq_nonneg _) hcut.le]
  · simp only [pairedEdgeWindowWeight,hsmall,decide_false,ite_true]
    apply (le_div_iff₀ hcut).2
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) idx.property.le

theorem finiteOperatorTrace_comp_adjoint_energy {aux work ι : Type*}
    [NormedAddCommGroup aux] [InnerProductSpace ℂ aux] [CompleteSpace aux]
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    (column : aux →L[ℂ] work) (basis : HilbertBasis ι ℂ aux) :
    (finiteOperatorTraceCLM (column.comp (adjoint column))).re =
      (hilbertSchmidtEnergy column basis).toReal := by
  rw [← hilbertSchmidtEnergy_adjoint column basis (stdOrthonormalBasis ℂ work).toHilbertBasis,
    finiteOperatorTraceCLM_sum,Complex.re_sum,hilbertSchmidtEnergy,tsum_fintype,
    ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro idx _
  simp only [comp_apply,OrthonormalBasis.coe_toHilbertBasis,
    ENNReal.toReal_ofReal (sq_nonneg _)]
  rw [← adjoint_inner_left]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) _

theorem pairedEdgeWindow_large_diagonal_trace {ι : Type*} [FiniteDimensional ℂ target]
    (operator : source →L[ℂ] target) (basis : HilbertBasis ι ℂ source) {cutoff : ℝ} (hcut : 0 < cutoff) :
    let left := pairedEdgeWindowLeft operator cutoff false
    let right := pairedEdgeWindowRight operator cutoff false
    (finiteOperatorTraceCLM (left.comp (adjoint left))).re +
      (finiteOperatorTraceCLM (right.comp (adjoint right))).re ≤
      2 * ((hilbertSchmidtEnergy operator basis).toReal / cutoff) := by
  let standard := (EuclideanSpace.basisFun (PairedPositiveSingularIndex operator) ℂ).toHilbertBasis
  dsimp only
  rw [finiteOperatorTrace_comp_adjoint_energy _ standard,finiteOperatorTrace_comp_adjoint_energy _ standard,
    (pairedEdgeWindow_energy operator cutoff false standard standard).1,
    (pairedEdgeWindow_energy operator cutoff false standard standard).2]
  linarith only [pairedEdgeWindow_large_sum_weight_le operator basis hcut]

theorem pairedHermitianBlock_columns_isPositive {aux work other : Type*}
    [NormedAddCommGroup aux] [InnerProductSpace ℂ aux] [CompleteSpace aux]
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    [NormedAddCommGroup other] [InnerProductSpace ℂ other] [CompleteSpace other] [FiniteDimensional ℂ other]
    (left : aux →L[ℂ] work) (right : aux →L[ℂ] other) :
    (pairedHermitianBlock (left.comp (adjoint left)) (left.comp (adjoint right))
      (right.comp (adjoint right))).IsPositive := by
  have hleft : (left.comp (adjoint left)).IsPositive := by
    simpa only [adjoint_adjoint] using isPositive_adjoint_comp_self (adjoint left)
  have hright : (right.comp (adjoint right)).IsPositive := by
    simpa only [adjoint_adjoint] using isPositive_adjoint_comp_self (adjoint right)
  refine (isPositive_iff' _).2
    ⟨pairedHermitianBlock_isSelfAdjoint _ hleft.isSelfAdjoint _ _ hright.isSelfAdjoint, ?_⟩
  intro point
  let first := adjoint left (WithLp.ofLp point).1
  let second := adjoint right (WithLp.ofLp point).2
  have hinner :
      ⟪pairedHermitianBlock (left.comp (adjoint left)) (left.comp (adjoint right))
          (right.comp (adjoint right)) point,point⟫_ℂ = ⟪first+second,first+second⟫_ℂ := by
    simp only [pairedHermitianBlock_apply,WithLp.prod_inner_apply,
      adjoint_comp,adjoint_adjoint,comp_apply,inner_add_left,inner_add_right,first,second]
    simp only [← adjoint_inner_right left,← adjoint_inner_right right]
  rw [hinner,inner_self_eq_norm_sq_to_K]
  exact Complex.sq_nonneg_iff.mpr (Complex.ofReal_im _)

theorem pairedHermitianBlock_columns_bracket {aux work other : Type*}
    [NormedAddCommGroup aux] [InnerProductSpace ℂ aux] [CompleteSpace aux]
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    [NormedAddCommGroup other] [InnerProductSpace ℂ other] [CompleteSpace other] [FiniteDimensional ℂ other]
    (left : aux →L[ℂ] work) (right : aux →L[ℂ] other) :
    let diagonal := pairedHermitianBlock (left.comp (adjoint left)) 0 (right.comp (adjoint right))
    let offDiagonal := pairedHermitianBlock 0 (left.comp (adjoint right)) 0;
    (-diagonal) ≤ offDiagonal ∧ offDiagonal ≤ diagonal := by
  intro diagonal offDiagonal
  have hplus : offDiagonal - (-diagonal) =
      pairedHermitianBlock (left.comp (adjoint left)) (left.comp (adjoint right)) (right.comp (adjoint right)) := by
    apply ContinuousLinearMap.ext
    intro point
    apply WithLp.ofLp_injective
    simp [diagonal,offDiagonal,pairedHermitianBlock_apply, sub_eq_add_neg,add_comm]
  have hminus : diagonal - offDiagonal =
      pairedHermitianBlock ((-left).comp (adjoint (-left))) ((-left).comp (adjoint right))
        (right.comp (adjoint right)) := by
    apply ContinuousLinearMap.ext
    intro point
    apply WithLp.ofLp_injective
    simp [diagonal,offDiagonal,pairedHermitianBlock_apply,sub_eq_add_neg,adjoint_comp,adjoint_adjoint,add_comm]
  constructor
  · rw [ContinuousLinearMap.le_def,hplus]
    exact pairedHermitianBlock_columns_isPositive left right
  · rw [ContinuousLinearMap.le_def,hminus]
    exact pairedHermitianBlock_columns_isPositive (-left) right

theorem pairedEdgeWindow_large_bracket [FiniteDimensional ℂ target]
    (operator : source →L[ℂ] target) (cutoff : ℝ) :
    let left := pairedEdgeWindowLeft operator cutoff false
    let right := pairedEdgeWindowRight operator cutoff false
    let diagonal := pairedHermitianBlock (left.comp (adjoint left)) 0 (right.comp (adjoint right))
    let offDiagonal := pairedHermitianBlock 0 (pairedEdgeWindow operator cutoff false) 0;
    (-diagonal) ≤ offDiagonal ∧ offDiagonal ≤ diagonal :=
  pairedHermitianBlock_columns_bracket (pairedEdgeWindowLeft operator cutoff false)
    (pairedEdgeWindowRight operator cutoff false)

end HighDimPolya

end
end

/-! ## Finite Shift Density Pieces -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory
open scoped ContDiff Manifold Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

theorem exists_finite_smooth_density_pieces {E ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hn : ∀ x,0≤φ x)
    (U : ι → Set E) (ho : ∀ i, IsOpen (U i)) (hcover : tsupport φ ⊆ ⋃ i,U i) :
    ∃ (indices : Finset ι) (piece : ↥indices → E → ℝ),
      (∀ i, ContDiff ℝ ∞ (piece i) ∧ HasCompactSupport (piece i) ∧
        tsupport (piece i) ⊆ tsupport φ ∩ U i.1 ∧ ∀ x,0≤piece i x) ∧
      ∀ x, (∑ i, piece i x)=φ x := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨indices,hindices⟩ := hc.elim_finite_subcover U ho hcover
  let W := fun i : ↥indices => U i.1
  have hwcover : tsupport φ ⊆ ⋃ i,W i := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp (hindices hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hxi⟩
  obtain ⟨ψ,hψ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ,E)) (isClosed_tsupport φ) W (fun i => ho i.1) hwcover
  let piece := fun (i : ↥indices) (x : E) => φ x*ψ i x
  refine ⟨indices,piece,?_,?_⟩
  · intro i
    have hsmooth : ContDiff ℝ ∞ (fun x => ψ i x) := (ψ i).contMDiff.contDiff
    have hcompact : HasCompactSupport (piece i) := hc.mul_right
    have hleft : tsupport (piece i) ⊆ tsupport φ := tsupport_mul_subset_left
    have hright : tsupport (piece i) ⊆ tsupport (ψ i) := tsupport_mul_subset_right
    exact ⟨hφ.mul hsmooth,hcompact,subset_inter hleft (hright.trans (hψ i)),
      fun x => mul_nonneg (hn x) (ψ.nonneg i x)⟩
  · intro x
    by_cases hx : x∈tsupport φ
    · have hs := ψ.sum_eq_one hx
      rw [finsum_eq_sum_of_fintype] at hs
      change ∑ i : ↥indices,φ x*ψ i x=φ x
      rw [← Finset.mul_sum,hs,mul_one]
    · have hz : φ x=0 := by
        by_contra! hne
        exact hx (subset_tsupport φ hne)
      simp [piece,hz]

theorem integral_density_split {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (φ : X → ℝ) (piece : ι → X → ℝ)
    (hφ : ∀ x, (∑ i,piece i x)=φ x) (F : X → ℂ)
    (hint : ∀ i, Integrable (fun x => (piece i x:ℂ)*F x) μ) :
    Integrable (fun x => (φ x:ℂ)*F x) μ ∧
      (∫ x,(φ x:ℂ)*F x ∂μ) = ∑ i,∫ x,(piece i x:ℂ)*F x ∂μ := by
  have he : (fun x => (φ x:ℂ)*F x)=(fun x => ∑ i,(piece i x:ℂ)*F x) := by
    funext x
    rw [← hφ x,Complex.ofReal_sum,Finset.sum_mul]
  rw [he]
  exact ⟨integrable_finsetSum _ (fun i _ => hint i),integral_finsetSum _ (fun i _ => hint i)⟩

end HighDimPolya

end
end

/-! ## Shift Direction Volume -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

def LocalSignedPairDirection.normalized {d : ℕ} {left right : Set (Ambient d)}
    {sl sr : Bool} {center : Ambient d} (dir : LocalSignedPairDirection left right sl sr center) :
    LocalSignedPairDirection left right sl sr center := by
  let k := ‖dir.direction‖⁻¹
  let v := k • dir.direction
  have hk : 0<k := inv_pos.mpr (norm_pos_iff.mpr dir.direction_ne)
  have hloc (shift : Ambient d) (h : |⟪shift-center,v⟫_ℝ|≤k*dir.radius) :
      |⟪shift-center,dir.direction⟫_ℝ|≤dir.radius := by
    dsimp only [v] at h
    rw [real_inner_smul_right,abs_mul,abs_of_pos hk] at h
    exact (mul_le_mul_iff_of_pos_left hk).mp h
  have hs {support : Set (Ambient d)} {sign : Bool}
      (h : SignedDirectionMargin support sign dir.direction dir.margin dir.upper) :
      SignedDirectionMargin support sign v (k*dir.margin) (k*dir.upper) := by
    intro x hx
    have hb := h x hx
    simp only [v,real_inner_smul_right,abs_mul,abs_of_pos hk]
    constructor
    · have hh := mul_le_mul_of_nonneg_left hb.1 hk.le
      nlinarith only [hh]
    · exact mul_le_mul_of_nonneg_left hb.2 hk.le
  exact ⟨v,smul_ne_zero hk.ne' dir.direction_ne,k*dir.radius,mul_pos hk dir.radius_pos,
    k*dir.margin,mul_pos hk dir.margin_pos,k*dir.upper,
    fun r h => hs (dir.left_margin r (hloc r h)),fun r h => hs (dir.right_margin r (hloc r h))⟩

@[simp] theorem LocalSignedPairDirection.normalized_direction {d : ℕ} {left right : Set (Ambient d)}
    {sl sr : Bool} {center : Ambient d} (dir : LocalSignedPairDirection left right sl sr center) :
    dir.normalized.direction=‖dir.direction‖⁻¹ • dir.direction := rfl

theorem LocalSignedPairDirection.normalized_norm {d : ℕ} {left right : Set (Ambient d)}
    {sl sr : Bool} {center : Ambient d} (dir : LocalSignedPairDirection left right sl sr center) :
    ‖dir.normalized.direction‖=1 := by
  have h : 0<‖dir.direction‖ := norm_pos_iff.mpr dir.direction_ne
  rw [LocalSignedPairDirection.normalized_direction,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr h.le),inv_mul_cancel₀ h.ne']

section Coordinates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def unitLineIsometry (v : E) (hv : ‖v‖=1) : ℝ ≃ₗᵢ[ℝ] (ℝ ∙ v) := by
  let F : ℝ →ₗ[ℝ] (ℝ ∙ v) := (LinearMap.toSpanSingleton ℝ E v).codRestrict _ (fun x =>
    (ℝ ∙ v).smul_mem x (Submodule.subset_span (by simp)))
  have hv₀ : v≠0 := by
    intro he
    simp [he] at hv
  have hinj : Function.Injective F := by
    intro a b hab
    have he : a • v=b • v := congrArg Subtype.val hab
    have hz : (a-b) • v=0 := by rw [sub_smul,he,sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv₀)
  have hsurj : Function.Surjective F := by
    intro y
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp y.property
    exact ⟨a,Subtype.ext ha⟩
  exact { __ := LinearEquiv.ofBijective F ⟨hinj,hsurj⟩
          norm_map' := by intro a; change ‖a • v‖=‖a‖; rw [norm_smul,hv,mul_one] }

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
@[simp] lemma unitLineIsometry_val (v : E) (hv : ‖v‖=1) (x : ℝ) :
    ((unitLineIsometry v hv x : (ℝ ∙ v)) : E)=x • v := rfl

def unitLineCoordinates (v : E) (hv : ‖v‖=1) : (ℝ × (ℝ ∙ v)ᗮ) ≃ᵐ E :=
  ((unitLineIsometry v hv).toMeasurableEquiv.prodCongr (MeasurableEquiv.refl _)).trans
    ((MeasurableEquiv.toLp 2 ((ℝ ∙ v) × (ℝ ∙ v)ᗮ)).trans
      ((ℝ ∙ v).orthogonalDecomposition.symm.toMeasurableEquiv))

@[simp] lemma unitLineCoordinates_apply (v : E) (hv : ‖v‖=1) (x : ℝ) (y : (ℝ ∙ v)ᗮ) :
    unitLineCoordinates v hv (x,y)=x • v+(y:E) := by
  change (ℝ ∙ v).orthogonalDecomposition.symm (WithLp.toLp 2 (unitLineIsometry v hv x,y))=_
  change ((unitLineIsometry v hv x : (ℝ ∙ v)):E)+(y:E)=_
  rw [unitLineIsometry_val]

theorem unitLineCoordinates_measurePreserving (v : E) (hv : ‖v‖=1) :
    MeasurePreserving (unitLineCoordinates v hv) volume volume := by
  let K := ℝ ∙ v
  have h₁ : MeasurePreserving (fun p : ℝ × Kᗮ => (unitLineIsometry v hv p.1,p.2))
      (volume : Measure (ℝ × Kᗮ)) (volume : Measure (K × Kᗮ)) := by
    simp only [Measure.volume_eq_prod]
    exact (unitLineIsometry v hv).measurePreserving.prod (MeasurePreserving.id volume)
  exact ((K.orthogonalDecomposition.symm.measurePreserving).comp
    (WithLp.volume_preserving_toLp K Kᗮ)).comp h₁

theorem integral_unitLineCoordinates (v : E) (hv : ‖v‖=1) (F : E → ℂ)
    (hF : Integrable F volume) :
    (∫ x,F x) = ∫ y : (ℝ ∙ v)ᗮ,∫ x : ℝ,F (x • v+(y:E)) := by
  let P := unitLineCoordinates v hv
  have hp : MeasurePreserving P volume volume := unitLineCoordinates_measurePreserving v hv
  have hi : Integrable (fun q : ℝ × (ℝ ∙ v)ᗮ => F (P q)) volume :=
    (hp.integrable_comp_emb P.measurableEmbedding).2 hF
  have he := hp.integral_comp' F
  rw [Measure.volume_eq_prod] at he hi
  rw [← he,integral_prod_symm _ hi]
  simp only [P,unitLineCoordinates_apply]

end Coordinates
end HighDimPolya

end
end

/-! ## Shift Local Line Patch -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Complex Set Metric
open scoped ContDiff Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

def strictFrequencyShiftBox {d : ℕ} (width : Fin d → ℝ) : Set (Ambient d) :=
  {r | ∀ i, |r i|<width i}

theorem strictFrequencyShiftBox_isOpen {d : ℕ} (width : Fin d → ℝ) :
    IsOpen (strictFrequencyShiftBox width) := by
  have he : strictFrequencyShiftBox width=⋂ i,{r : Ambient d | |r i|<width i} := by
    ext r; simp [strictFrequencyShiftBox]
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (PiLp.continuous_apply 2 _ i).abs continuous_const

theorem LocalSignedPairDirection.exists_uniform_rectangle {d : ℕ}
    {left right : Set (Ambient d)} {sl sr : Bool} {center : Ambient d}
    (dir : LocalSignedPairDirection left right sl sr center)
    (width : Fin d → ℝ) (hbox : center∈strictFrequencyShiftBox width) :
    let q := dir.normalized
    ∃ ε > 0, ∃ u₀ > 0, u₀≤1 ∧ ∀ offset : Ambient d, ‖offset‖≤ε →
      Icc (-ε) ε ×ℂ Icc 0 u₀ ⊆
        directionalParameterStrip width (center+offset) center q.direction q.radius q.upper := by
  let q := dir.normalized
  have hv : ‖q.direction‖=1 := dir.normalized_norm
  obtain ⟨δ,hδ,hδbox⟩ := Metric.isOpen_iff.mp (strictFrequencyShiftBox_isOpen width) center hbox
  let ε := min (δ/4) (q.radius/4)
  have hε : 0<ε := lt_min (by positivity) (by positivity [q.radius_pos])
  let h := directionalStripHeight q.direction q.upper
  have hh : 0<h := directionalStripHeight_pos _ _
  let u₀ := min (1/2:ℝ) (h/2)
  have hu : 0<u₀ := lt_min (by norm_num) (half_pos hh)
  have hu' : u₀≤1 := (min_le_left _ _).trans (by norm_num)
  refine ⟨ε,hε,u₀,hu,hu',?_⟩
  intro offset hoff z hz
  have hx : |z.re|≤ε := abs_le.mpr hz.1
  have hmove : ‖offset+z.re • q.direction‖≤2*ε := by
    have hn := norm_add_le offset (z.re • q.direction)
    rw [norm_smul,Real.norm_eq_abs,hv,mul_one] at hn
    linarith only [hn,hoff,hx]
  have hr : center+offset+z.re • q.direction-center=offset+z.re • q.direction := by abel
  have heδ : 2*ε<δ := by
    have he : ε≤δ/4 := min_le_left _ _
    linarith only [he,hδ]
  have heRadius : 2*ε<q.radius := by
    have he : ε≤q.radius/4 := min_le_right _ _
    linarith only [he,q.radius_pos]
  have hscaled : |⟪center+offset+z.re • q.direction-center,q.direction⟫_ℝ|<q.radius := by
    rw [hr]
    have hinner := norm_inner_le_norm (𝕜 := ℝ) (offset+z.re • q.direction) q.direction
    rw [Real.norm_eq_abs,hv,mul_one] at hinner
    exact (hinner.trans hmove).trans_lt heRadius
  have hball : center+offset+z.re • q.direction∈ball center δ := by
    rw [mem_ball_iff_norm,hr]
    exact hmove.trans_lt heδ
  have hheight : u₀<h := (min_le_right _ _).trans_lt (by linarith)
  exact ⟨hδbox hball,hscaled,(by rw [abs_of_nonneg hz.2.1]; exact hz.2.2.trans_lt hheight)⟩

theorem LocalSignedPairDirection.exists_holomorphic_line_patch {d K : ℕ}
    {left right : Set (Ambient d)} {sl sr : Bool} {center : Ambient d}
    (dir : LocalSignedPairDirection left right sl sr center)
    (hlmeas : MeasurableSet left) (hrmeas : MeasurableSet right)
    (width : Fin d → ℝ) (ha : ∀ i,0≤width i) (hbox : center∈strictFrequencyShiftBox width) :
    let q := dir.normalized
    ∃ ε > 0, ∃ u₀ > 0, u₀≤1 ∧ ∀ offset : Ambient d, ‖offset‖≤ε →
      let r := center+offset
      let T := directionalParameterStrip width r center q.direction q.radius q.upper
      IsOpen T ∧ Icc (-ε) ε ×ℂ Icc 0 u₀ ⊆ T ∧
      ∀ (E t R : ℝ) {l : ℝ} (_hl : 0<l) (γ : ℝ) (_hγ : |γ| * (1+4/l)≤1/2)
        (e : Fin K → Fin d) {M : ℕ} (_hM : 2≤M),
        let f := fun z ξ => actualDirectionalNormalizedProfile E t R l γ e M width r ξ q.direction z
        let rate := directionalSectorRate t q.margin
        0 < rate ∧ Nonempty (SupportedDirectionalMultiplierPath left f T sl rate) ∧
          Nonempty (SupportedDirectionalMultiplierPath right f T sr rate) := by
  let q := dir.normalized
  obtain ⟨ε,hε,u₀,hu₀,hu₁,hrect⟩ := dir.exists_uniform_rectangle width hbox
  refine ⟨ε,hε,u₀,hu₀,hu₁,?_⟩
  intro offset hoff
  let r := center+offset
  let T := directionalParameterStrip width r center q.direction q.radius q.upper
  have hT : IsOpen T := directionalParameterStrip_isOpen _ _ _ _ _ _
  have hR : Icc (-ε) ε ×ℂ Icc 0 u₀ ⊆ T := hrect offset hoff
  have hbase : (0:ℂ)∈T := hR (mem_reProdIm.mpr (by
    simpa only [Complex.zero_re,Complex.zero_im] using
      (show (0:ℝ)∈Icc (-ε) ε ∧ (0:ℝ)∈Icc 0 u₀ from ⟨⟨by linarith,hε.le⟩,le_rfl,hu₀.le⟩)))
  refine ⟨hT,hR,?_⟩
  intro E t R l hl γ hγ e M hM
  exact ⟨directionalSectorRate_pos t q.margin_pos,
    actualDirectionalNormalizedProfile_holomorphicMultiplier E t R hl γ hγ e hM width ha
      r center q.direction hlmeas sl q.margin_pos q.left_margin hbase,
    actualDirectionalNormalizedProfile_holomorphicMultiplier E t R hl γ hγ e hM width ha
      r center q.direction hrmeas sr q.margin_pos q.right_margin hbase⟩

theorem compact_smooth_unit_line_derivatives_bounded {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    ∃ C ≥ 0, ∀ (v : E), ‖v‖=1 → ∀ (r : E) (k : ℕ), k≤6 → ∀ x : ℝ,
      |iteratedDeriv k (fun u : ℝ => φ (r+u • v)) x|≤C := by
  have hbound (k : ℕ) : ∃ C ≥ 0, ∀ x, ‖iteratedFDeriv ℝ k φ x‖≤C := by
    obtain ⟨C,hC⟩ := (hφ.continuous_iteratedFDeriv (m := k) (by simp)).bounded_above_of_compact_support
      (hc.iteratedFDeriv k)
    exact ⟨C,(norm_nonneg _).trans (hC 0),hC⟩
  choose B hB hb using hbound
  refine ⟨∑ k ∈ Finset.range 7,B k,Finset.sum_nonneg (fun k _ => hB k),?_⟩
  intro v hv r k hk x
  let g := fun y : E => φ (r+y)
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hg : ContDiff ℝ ∞ g := hφ.comp (by fun_prop)
  have hL (u : ℝ) : L u=u • v := rfl
  have hf : (fun u : ℝ => φ (r+u • v))=g ∘ L := rfl
  have he : iteratedDeriv k (fun u : ℝ => φ (r+u • v)) x =
      iteratedFDeriv ℝ k φ (r+x • v) (fun _ : Fin k => v) := by
    rw [hf,iteratedDeriv_eq_iteratedFDeriv,L.iteratedFDeriv_comp_right hg x (by simp)]
    simp only [g,iteratedFDeriv_comp_add_left,ContinuousMultilinearMap.compContinuousLinearMap_apply,
      hL,one_smul]
  rw [he,← Real.norm_eq_abs]
  have hn := (iteratedFDeriv ℝ k φ (r+x • v)).le_opNorm (fun _ : Fin k => v)
  simp only [hv,Finset.prod_const_one,mul_one] at hn
  exact (hn.trans (hb k _)).trans
    (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range.mpr (by omega)))

end HighDimPolya

end
end

/-! ## Paired Density Slice Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Complex MeasureTheory Set Metric
open scoped ENNReal Topology ContDiff InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

theorem unit_line_tsupport_subset_of_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (center v : E) (hv : ‖v‖=1) (y : (ℝ ∙ v)ᗮ)
    {δ : ℝ} (hφ : tsupport φ ⊆ ball center δ) :
    tsupport (fun x : ℝ => φ (center+(y:E)+x • v)) ⊆ Icc (-δ) δ := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  let r := center+(y:E)+x • v
  have hφne : φ r≠0 := hx
  have hball : r∈ball center δ := hφ (subset_tsupport φ hφne)
  have hy : ⟪(y:E),v⟫_ℝ=0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp y.property
  have hin : ⟪r-center,v⟫_ℝ=x := by
    rw [show r-center=(y:E)+x • v by dsimp only [r]; abel,inner_add_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq,hv,one_pow,mul_one,hy,zero_add]
  have hn := norm_inner_le_norm (𝕜 := ℝ) (r-center) v
  rw [Real.norm_eq_abs,hin,hv,mul_one] at hn
  exact abs_le.mp (hn.trans (mem_ball_iff_norm.mp hball).le)

theorem unit_line_fiber_data {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (center v : E) (hv : ‖v‖=1) (y : (ℝ ∙ v)ᗮ)
    {ε : ℝ} (hε : 0<ε) (hφsupp : tsupport φ ⊆ ball center (ε/2)) :
    let ψ := fun x : ℝ => φ (center+(y:E)+x • v)
    ContDiff ℝ ∞ ψ ∧ -ε∉tsupport ψ ∧ ε∉tsupport ψ := by
  let ψ := fun x : ℝ => φ (center+(y:E)+x • v)
  have hc : ContDiff ℝ ∞ ψ := hφ.comp (by
    show ContDiff ℝ ∞ (fun x : ℝ => center+(y:E)+x • v)
    fun_prop)
  have hψsupp : tsupport ψ ⊆ Icc (-(ε/2)) (ε/2) :=
    unit_line_tsupport_subset_of_ball φ center v hv y hφsupp
  refine ⟨hc,?_,?_⟩
  · intro hx
    have hh := (hψsupp hx).1
    linarith only [hh,hε]
  · intro hx
    have hh := (hψsupp hx).2
    linarith only [hh,hε]

theorem paired_product_trace_density_slice_bound {d : ℕ}
    {left right : Set (Ambient d)} {sl sr : Bool} {fl fr : ℂ → Ambient d → ℂ}
    {T : Set ℂ} {rate₁ rate₂ : ℝ}
    (p₁ : SupportedDirectionalMultiplierPath left fl T sl rate₁)
    (p₂ : SupportedDirectionalMultiplierPath right fr T sr rate₂) (hT : IsOpen T)
    {H₁ H₂ G₁ G₂ ι₁ ι₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [FiniteDimensional ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [FiniteDimensional ℂ H₂]
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁] [FiniteDimensional ℂ G₁]
    [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂] [FiniteDimensional ℂ G₂]
    (V₁ : H₁ →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict left))
    (V₂ : H₂ →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict right))
    (S₁ : H₁ →L[ℂ] H₁) (hS₁ : IsSelfAdjoint S₁) (L₁ : G₁ →L[ℂ] H₁) (b₁ : HilbertBasis ι₁ ℂ G₁)
    (S₂ : H₂ →L[ℂ] H₂) (hS₂ : IsSelfAdjoint S₂) (L₂ : G₂ →L[ℂ] H₂) (b₂ : HilbertBasis ι₂ ℂ G₂)
    (J : G₂ →L[ℂ] G₁) {l a : ℝ} (hl : 0<l) (hr₁ : 0<rate₁) (hr₂ : 0<rate₂) (ha : 0≤a)
    (φ : Ambient d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (center v : Ambient d) (hv : ‖v‖=1) (y : (ℝ ∙ v)ᗮ)
    {ε u₀ : ℝ} (hε : 0<ε) (hu₀ : 0<u₀) (hu₁ : u₀≤1)
    (hφsupp : tsupport φ ⊆ ball center (ε/2))
    (hrect : Icc (-ε) ε ×ℂ Icc 0 u₀ ⊆ T)
    {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hCb : ∀ (r : Ambient d) (k : ℕ), k≤6 → ∀ x : ℝ,
      |iteratedDeriv k (fun u : ℝ => φ (r+u • v)) x|≤C)
    (hDb : ∀ x, |deriv (densityVerticalBump : ℝ → ℝ) x|≤D) :
    let F := fun x : ℝ => (φ (center+(y:Ambient d)+x • v):ℂ)*
      pairedBlockTrace J (p₁.sectionY V₁ S₁ L₁ l a (x:ℂ)) (p₂.sectionY V₂ S₂ L₂ l a (x:ℂ))
    IntegrableOn F (Icc (-ε) ε) volume ∧
      ‖∫ x in Icc (-ε) ε,F x‖ ≤
        (a^2*‖L₁‖^2*(hilbertSchmidtEnergy L₂ b₂).toReal*‖J‖^2/(l^2*rate₁*rate₂))*
          (C+192*C*D/u₀^6)*(2*ε)*u₀ := by
  let r := center+(y:Ambient d)
  let fiber := fun x : ℝ => φ (r+x • v)
  have hfdata : ContDiff ℝ ∞ fiber ∧ -ε∉tsupport fiber ∧ ε∉tsupport fiber :=
    unit_line_fiber_data φ hφ center v hv y hε hφsupp
  obtain ⟨hf,hfleft,hfright⟩ := hfdata
  have hxx : -ε≤ε := by linarith only [hε]
  have h := paired_sectionY_product_trace_average_bound p₁ p₂ hT V₁ V₂ S₁ hS₁ L₁ b₁
    S₂ hS₂ L₂ b₂ J hl hr₁ hr₂ ha (φ := fiber) hf hC hD (hCb r) hDb
    (x₀ := -ε) (x₁ := ε) (u₀ := u₀) hxx hu₀ hu₁ hfleft hfright hrect
  have he : ε - -ε = 2*ε := by ring
  simpa only [fiber,pairedBlockTrace,finiteOperatorTraceCLM_apply,he] using h

end HighDimPolya

end
end

/-! ## Physical Shift Section -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set Filter InnerProductSpace
open scoped ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

def physicalShiftSymbol {d K : ℕ} (E t R threshold γ : ℝ)
    (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ) (r ξ : Ambient d) : ℂ :=
  ((realCorrectedProfile threshold ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩ γ
    (liftedTrialSymbol E t R e r ξ) / sourceShiftMajorant E t R e M width ξ:ℝ):ℂ)

theorem physicalShiftSymbol_joint_measurable {d K : ℕ} (E t R threshold γ : ℝ)
    (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ) (hwidth : ∀ j,0≤width j) :
    Measurable (fun p : Ambient d × Ambient d => physicalShiftSymbol E t R threshold γ e M width p.1 p.2) := by
  let B := fun p : Ambient d × Ambient d =>
    (⟨gradientLiftWeight R e p.2,gradientLiftWeight_pos R e p.2⟩ : {b : ℝ // 0<b})
  let q := fun p : Ambient d × Ambient d => liftedTrialSymbol E t R e p.1 p.2
  have hB : Measurable (fun p => (B p).val) :=
    (continuous_gradientLiftWeight R e).measurable.comp measurable_snd
  have hq : Measurable q := measurable_liftedProfile t B _
    hB ((show Continuous (fun p : Ambient d × Ambient d => ‖p.2+p.1‖^2-E) by fun_prop).measurable)
  have hΓ := (continuous_sourceShiftMajorant E t R e M width hwidth).measurable.comp
    (measurable_snd : Measurable (fun p : Ambient d × Ambient d => p.2))
  have hc : Measurable (fun p => realCorrectedProfile threshold (B p) γ (q p)) := by
    unfold realCorrectedProfile realRationalCorrection
    fun_prop
  exact Complex.continuous_ofReal.measurable.comp (hc.div hΓ)

lemma physicalShiftSymbol_of_directional_real {d K : ℕ} (E t R threshold γ : ℝ)
    (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ) (r ξ v : Ambient d) (x : ℝ) :
    actualDirectionalNormalizedProfile E t R threshold γ e M width r ξ v (x:ℂ) =
      physicalShiftSymbol E t R threshold γ e M width (r+x • v) ξ :=
  actualDirectionalNormalizedProfile_ofReal E t R threshold γ e M width r ξ v x

lemma physicalShiftSymbol_norm_le {d K : ℕ} (E t R : ℝ) {threshold : ℝ} (ht : 0<threshold)
    (γ : ℝ) (hγ : |γ| * (1+4/threshold)≤1/2) (e : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
    (width : Fin d → ℝ) (hwidth : ∀ j,0≤width j) (r : Ambient d) (hr : r∈allowedFrequencyShifts width)
    (ξ : Ambient d) : ‖physicalShiftSymbol E t R threshold γ e M width r ξ‖≤6*Real.exp 8 := by
  have h := actualDirectionalNormalizedProfile_norm_le E t R ht γ hγ e hM width hwidth
    r ξ (0 : Ambient d) (upper := 0) (z := 0)
    (by simpa only [Complex.zero_re,zero_smul,add_zero] using hr)
    (by simp only [inner_zero_right,abs_zero,le_refl])
    (by simpa only [Complex.zero_im,abs_zero] using (directionalStripHeight_pos (0:Ambient d) 0).le)
  rw [← Complex.ofReal_zero,physicalShiftSymbol_of_directional_real,zero_smul,add_zero] at h
  exact h

lemma physicalShiftSymbol_positive {d K : ℕ} (E t R : ℝ) {threshold : ℝ} (ht : 0<threshold)
    (γ : ℝ) (hγ : |γ| * (1+4/threshold)≤1/2) (e : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
    (width : Fin d → ℝ) (hwidth : ∀ j,0≤width j) (r : Ambient d) (hr : r∈allowedFrequencyShifts width)
    (ξ : Ambient d) :
    ∃ b : ℝ, 0<b ∧ physicalShiftSymbol E t R threshold γ e M width r ξ=(b:ℂ) := by
  have h := actualDirectionalNormalizedProfile_real_positive E t R ht γ hγ e hM width hwidth r ξ 0 0
    (by simpa only [zero_smul,add_zero] using hr)
  simpa only [physicalShiftSymbol_of_directional_real,zero_smul,add_zero] using h

section SectionMap
variable {d K : ℕ} {support : Set (Ambient d)} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
  (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))

def physicalShiftSectionEntry (E t R threshold γ : ℝ)
    (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ) (r : Ambient d)
    (i j : Fin (Module.finrank ℂ H)) : ℂ :=
  let b := stdOrthonormalBasis ℂ H
  ∫ ξ, conj (V (b i) ξ)*(physicalShiftSymbol E t R threshold γ e M width r ξ*V (b j) ξ)
    ∂(angularFrequencyMeasure d).restrict support

def physicalShiftSection (E t R threshold γ : ℝ) (e : Fin K → Fin d)
    (M : ℕ) (width : Fin d → ℝ) (r : Ambient d) : H →L[ℂ] H :=
  let b := stdOrthonormalBasis ℂ H
  ∑ i,∑ j, physicalShiftSectionEntry V E t R threshold γ e M width r i j • rankOne ℂ (b i) (b j)

omit [CompleteSpace H] in
theorem physicalShiftSectionEntry_measurable (E t R threshold γ : ℝ)
    (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ) (hwidth : ∀ j,0≤width j)
    (i j : Fin (Module.finrank ℂ H)) :
    Measurable (fun r => physicalShiftSectionEntry V E t R threshold γ e M width r i j) := by
  let b := stdOrthonormalBasis ℂ H
  have hu (k : Fin (Module.finrank ℂ H)) :
      Measurable (fun p : Ambient d × Ambient d => V (b k) p.2) :=
    (Lp.stronglyMeasurable (V (b k))).measurable.comp measurable_snd
  have hq := physicalShiftSymbol_joint_measurable E t R threshold γ e M width hwidth
  have h := (Complex.continuous_conj.measurable.comp (hu i)).mul (hq.mul (hu j))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := (angularFrequencyMeasure d).restrict support)).measurable

theorem physicalShiftSection_stronglyMeasurable (E t R threshold γ : ℝ) (e : Fin K → Fin d)
    (M : ℕ) (width : Fin d → ℝ) (hwidth : ∀ j,0≤width j) :
    StronglyMeasurable (physicalShiftSection V E t R threshold γ e M width) := by
  let b := stdOrthonormalBasis ℂ H
  change StronglyMeasurable (fun r => ∑ i,∑ j,
    physicalShiftSectionEntry V E t R threshold γ e M width r i j • rankOne ℂ (b i) (b j))
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ => Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    (physicalShiftSectionEntry_measurable V E t R threshold γ e M width hwidth i j).stronglyMeasurable.smul
      (stronglyMeasurable_const (b := rankOne ℂ (b i) (b j)))

omit [CompleteSpace H] in
private theorem physicalShiftSectionEntry_conj (E t R threshold γ : ℝ)
    (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ) (r : Ambient d)
    (i j : Fin (Module.finrank ℂ H)) :
    conj (physicalShiftSectionEntry V E t R threshold γ e M width r j i) =
      physicalShiftSectionEntry V E t R threshold γ e M width r i j := by
  unfold physicalShiftSectionEntry
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards with ξ
  have hr : conj (physicalShiftSymbol E t R threshold γ e M width r ξ) =
      physicalShiftSymbol E t R threshold γ e M width r ξ := Complex.conj_ofReal _
  simp only [map_mul,Complex.conj_conj,hr]
  ring

theorem physicalShiftSection_isSelfAdjoint (E t R threshold γ : ℝ)
    (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ) (r : Ambient d) :
    IsSelfAdjoint (physicalShiftSection V E t R threshold γ e M width r) := by
  rw [isSelfAdjoint_iff,physicalShiftSection]
  let b := stdOrthonormalBasis ℂ H
  let m := physicalShiftSectionEntry V E t R threshold γ e M width r
  change star (∑ i,∑ j,m i j • rankOne ℂ (b i) (b j)) =
    ∑ i,∑ j,m i j • rankOne ℂ (b i) (b j)
  simp only [star_sum,star_smul,star_eq_adjoint,adjoint_rankOne]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change conj (m j i) • rankOne ℂ (b i) (b j) = m i j • rankOne ℂ (b i) (b j)
  rw [physicalShiftSectionEntry_conj V E t R threshold γ e M width r i j]

theorem physicalShiftSection_eq_compression (E t R threshold γ : ℝ)
    (e : Fin K → Fin d) (M : ℕ) (width : Fin d → ℝ) (r : Ambient d)
    (Q : Lp ℂ ⊤ ((angularFrequencyMeasure d).restrict support))
    (hQ : (Q : Ambient d→ℂ)=ᵐ[(angularFrequencyMeasure d).restrict support]
      physicalShiftSymbol E t R threshold γ e M width r) :
    physicalShiftSection V E t R threshold γ e M width r =
      isometricCompression V (boundedMultiplier _ Q) := by
  let b := stdOrthonormalBasis ℂ H
  let U := boundedMultiplier ((angularFrequencyMeasure d).restrict support) Q
  let A := isometricCompression V U
  let m := physicalShiftSectionEntry V E t R threshold γ e M width r
  have he (i j : Fin (Module.finrank ℂ H)) : m i j=⟪b i,A (b j)⟫_ℂ := by
    rw [isometricCompression_inner]
    change m i j=⟪V (b i),U (V (b j))⟫_ℂ
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hQ,boundedMultiplier_coeFn _ Q (V (b j))] with ξ hξ hrow
    change _=⟪V (b i) ξ,U (V (b j)) ξ⟫_ℂ
    rw [hrow,hξ,RCLike.inner_apply']
  apply hilbertBasis_ext_operator b.toHilbertBasis
  intro j
  simp only [OrthonormalBasis.coe_toHilbertBasis]
  change physicalShiftSection V E t R threshold γ e M width r (b j)=A (b j)
  calc
    _ = ∑ i, m i j • b i := by
      change (∑ i,∑ k,m i k • rankOne ℂ (b i) (b k)) (b j)=_
      simp only [sum_apply,smul_apply,rankOne_apply,
        orthonormal_iff_ite.mp b.orthonormal,ite_smul,zero_smul]
      simp
    _ = _ := by simp only [he,b.sum_repr']

theorem SupportedDirectionalMultiplierPath.sectionOperator_eq_physicalShift {T : Set ℂ}
    {sign : Bool} {rate : ℝ} (E t R threshold γ : ℝ) (e : Fin K → Fin d)
    (M : ℕ) (width : Fin d → ℝ) (r v : Ambient d)
    (path : SupportedDirectionalMultiplierPath support
      (fun z ξ => actualDirectionalNormalizedProfile E t R threshold γ e M width r ξ v z) T sign rate)
    {x : ℝ} (hx : (x:ℂ)∈T) :
    path.sectionOperator V (x:ℂ)=physicalShiftSection V E t R threshold γ e M width (r+x • v) := by
  apply (physicalShiftSection_eq_compression V E t R threshold γ e M width _ (path.symbol (x:ℂ)) ?_).symm
  exact (path.agrees _ hx).mono (fun ξ hξ => hξ.trans (physicalShiftSymbol_of_directional_real E t R threshold γ e M width r ξ v x))

theorem SupportedDirectionalMultiplierPath.physicalShiftSection_positive {T : Set ℂ}
    {sign : Bool} {rate : ℝ} (E t R threshold γ : ℝ) (e : Fin K → Fin d)
    (M : ℕ) (width : Fin d → ℝ) (r v : Ambient d)
    (path : SupportedDirectionalMultiplierPath support
      (fun z ξ => actualDirectionalNormalizedProfile E t R threshold γ e M width r ξ v z) T sign rate)
    {x : ℝ} (hx : (x:ℂ)∈T) :
    (physicalShiftSection V E t R threshold γ e M width (r+x • v)).IsPositive := by
  rw [← path.sectionOperator_eq_physicalShift V E t R threshold γ e M width r v hx]
  exact (path.finite_pencil_real V 0 (by simp) (1 : H →L[ℂ] H) 1 hx (by simp)).2.1

end SectionMap
end HighDimPolya

end
end

/-! ## Physical Shift Response -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

private theorem measurable_ringInverse {R : Type*} [NormedRing R] [CompleteSpace R]
    [MeasurableSpace R] [BorelSpace R] : Measurable (Ring.inverse : R → R) := by
  let U : Set R := {x | IsUnit x}
  apply measurable_of_restrict_of_restrict_compl (s := U) Units.isOpen.measurableSet
  · apply Continuous.measurable
    apply ContinuousOn.domRestrict
    intro x hx
    have hu : IsUnit x := hx
    have h := NormedRing.inverse_continuousAt hu.unit
    rw [hu.unit_spec] at h
    exact h.continuousWithinAt
  · have he : Uᶜ.domRestrict Ring.inverse = fun _ => 0 := by
      funext x
      exact Ring.inverse_non_unit x.val x.property
    rw [he]
    exact measurable_const

section Response
variable {X H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

def pairedPhysicalPencil (S : H →L[ℂ] H) (l : ℝ) (U : H →L[ℂ] H) : H →L[ℂ] H :=
  (l:ℂ) • Ring.inverse U-S

def pairedPhysicalZ (S : H →L[ℂ] H) (L : G →L[ℂ] H) (l : ℝ) (U : H →L[ℂ] H) :
    G →L[ℂ] G :=
  (adjoint L).comp ((Ring.inverse (pairedPhysicalPencil S l U)).comp L)

theorem pairedPhysicalZ_isSelfAdjoint (S U : H →L[ℂ] H) (hS : IsSelfAdjoint S)
    (hU : IsSelfAdjoint U) (L : G →L[ℂ] H) (l : ℝ) :
    IsSelfAdjoint (pairedPhysicalZ S L l U) := by
  have hInv := hU.ringInverse
  have hscale : IsSelfAdjoint ((l:ℂ) • Ring.inverse U) := by
    rw [isSelfAdjoint_iff,star_smul,hInv.star_eq]
    change conj (l:ℂ) • Ring.inverse U = (l:ℂ) • Ring.inverse U
    rw [Complex.conj_ofReal]
  have hA : IsSelfAdjoint (pairedPhysicalPencil S l U) := hscale.sub hS
  rw [pairedPhysicalZ,isSelfAdjoint_iff',adjoint_comp,adjoint_comp,adjoint_adjoint,
    isSelfAdjoint_iff'.mp hA.ringInverse,comp_assoc]

theorem pairedPhysicalZ_response_norm_le [FiniteDimensional ℂ G]
    (S U : H →L[ℂ] H) (hS : IsSelfAdjoint S) (hU : IsSelfAdjoint U) (L : G →L[ℂ] H)
    (l : ℝ) (sign : Bool) {a : ℝ} (ha : 0≤a) :
    ‖pairedDampedResponse (primaryLabelSign sign) a (pairedPhysicalZ S L l U)‖≤2 := by
  have hZ := pairedPhysicalZ_isSelfAdjoint S U hS hU L l
  exact (pairedDampedResponse_norms _ (abs_primaryLabelSign sign) ha _
    (fun v => by rw [selfAdjoint_im_inner_zero _ hZ,mul_zero])).1

local instance operatorMeasurableSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    MeasurableSpace (F →L[ℂ] F) := borel _

local instance operatorBorelSpace (F : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] :
    BorelSpace (F →L[ℂ] F) := ⟨rfl⟩

theorem pairedPhysicalPencil_stronglyMeasurable [MeasurableSpace X] [FiniteDimensional ℂ H]
    {U : X → H →L[ℂ] H} (hU : StronglyMeasurable U) (S : H →L[ℂ] H) (l : ℝ) :
    StronglyMeasurable (fun x => pairedPhysicalPencil S l (U x)) := by
  exact (((measurable_ringInverse.comp hU.measurable).const_smul (l:ℂ)).sub_const S).stronglyMeasurable

theorem pairedPhysicalPencil_measurableSet_regular [MeasurableSpace X] [FiniteDimensional ℂ H]
    {U : X → H →L[ℂ] H} (hU : StronglyMeasurable U) (S : H →L[ℂ] H) (l : ℝ) :
    MeasurableSet {x | IsUnit (pairedPhysicalPencil S l (U x))} :=
  (pairedPhysicalPencil_stronglyMeasurable hU S l).measurable Units.isOpen.measurableSet

theorem pairedPhysicalZ_stronglyMeasurable [MeasurableSpace X] [FiniteDimensional ℂ H]
    {U : X → H →L[ℂ] H} (hU : StronglyMeasurable U) (S : H →L[ℂ] H) (L : G →L[ℂ] H)
    (l : ℝ) : StronglyMeasurable (fun x => pairedPhysicalZ S L l (U x)) := by
  have hcont : Continuous (fun A : H →L[ℂ] H => (adjoint L).comp (A.comp L)) :=
    (continuous_id.clm_comp_const L).const_clm_comp (adjoint L)
  exact hcont.comp_stronglyMeasurable
    (measurable_ringInverse.comp (pairedPhysicalPencil_stronglyMeasurable hU S l).measurable).stronglyMeasurable

theorem pairedDampedResponse_stronglyMeasurable [MeasurableSpace X] [FiniteDimensional ℂ G]
    {Z : X → G →L[ℂ] G} (hZ : StronglyMeasurable Z) (sign a : ℝ) :
    StronglyMeasurable (fun x => pairedDampedResponse sign a (Z x)) := by
  have hD : Measurable (fun x => pairedDamping sign a (Z x)) := by
    change Measurable (fun x => 1+((sign:ℂ)*Complex.I*(a:ℂ)) • Z x)
    exact (hZ.measurable.const_smul ((sign:ℂ)*Complex.I*(a:ℂ))).const_add 1
  exact ((hZ.measurable.mul (measurable_ringInverse.comp hD)).const_smul (a:ℂ)).stronglyMeasurable

theorem pairedBlockTrace_measurable [MeasurableSpace X] [FiniteDimensional ℂ H]
    (J : G →L[ℂ] H) {P : X → H →L[ℂ] H} {Q : X → G →L[ℂ] G}
    (hP : StronglyMeasurable P) (hQ : StronglyMeasurable Q) :
    Measurable (fun x => pairedBlockTrace J (P x) (Q x)) := by
  have hcont : Continuous (fun A : G →L[ℂ] G => J.comp (A.comp (adjoint J))) :=
    (continuous_id.clm_comp_const (adjoint J)).const_clm_comp J
  exact finiteOperatorTraceCLM.continuous.measurable.comp
    (hP.measurable.mul (hcont.comp_stronglyMeasurable hQ).measurable)

theorem pairedBlockTrace_norm_le_of_responses [FiniteDimensional ℂ H]
    (J : G →L[ℂ] H) (P : H →L[ℂ] H) (Q : G →L[ℂ] G)
    (hP : ‖P‖≤2) (hQ : ‖Q‖≤2) :
    ‖pairedBlockTrace J P Q‖≤(Module.finrank ℂ H:ℝ)*4*‖J‖^2 := by
  let A := P.comp (J.comp (Q.comp (adjoint J)))
  have ha : ‖A‖≤‖P‖*(‖J‖*(‖Q‖*‖J‖)) := calc
    _ ≤ ‖P‖*‖J.comp (Q.comp (adjoint J))‖ := opNorm_comp_le _ _
    _ ≤ ‖P‖*(‖J‖*‖Q.comp (adjoint J)‖) :=
      mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ ‖P‖*(‖J‖*(‖Q‖*‖J‖)) := by
      have hh : ‖Q.comp (adjoint J)‖≤‖Q‖*‖J‖ := by
        simpa only [LinearIsometryEquiv.norm_map] using opNorm_comp_le Q (adjoint J)
      gcongr
  have h4 : ‖A‖≤2*(‖J‖*(2*‖J‖)) := ha.trans (by gcongr)
  change ‖finiteOperatorTraceCLM A‖≤_
  exact (finiteOperatorTrace_norm_le_dim_mul A).trans
    ((mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)).trans_eq (by ring))

end Response

theorem SupportedDirectionalMultiplierPath.sectionY_eq_physicalShift {d K : ℕ}
    {support : Set (Ambient d)} {T : Set ℂ} {sign : Bool} {rate : ℝ}
    {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (S : H →L[ℂ] H) (L : G →L[ℂ] H) (E t R threshold γ : ℝ) (e : Fin K → Fin d)
    (M : ℕ) (width : Fin d → ℝ) (r v : Ambient d) (l a : ℝ)
    (path : SupportedDirectionalMultiplierPath support
      (fun z ξ => actualDirectionalNormalizedProfile E t R threshold γ e M width r ξ v z) T sign rate)
    {x : ℝ} (hx : (x:ℂ)∈T) :
    path.sectionY V S L l a (x:ℂ) =
      pairedDampedResponse (primaryLabelSign sign) a
        (pairedPhysicalZ S L l (physicalShiftSection V E t R threshold γ e M width (r+x • v))) := by
  exact congrArg (fun U => pairedDampedResponse (primaryLabelSign sign) a (pairedPhysicalZ S L l U))
    (path.sectionOperator_eq_physicalShift V E t R threshold γ e M width r v hx)

end HighDimPolya

end
end

/-! ## Paired Weighted Inertia -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

def finiteAboveAccept (inclusive : Bool) (level value : ℝ) : Prop :=
  if inclusive then level≤value else level<value

def finiteEigenCountAbove (inclusive : Bool) (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (level : ℝ) : ℕ :=
  Fintype.card {i // finiteAboveAccept inclusive level (pairedFiniteEigenvalues B hB i)}

omit [FiniteDimensional ℂ H] in
theorem pairedRealScalarIdentity_isSelfAdjoint (level : ℝ) :
    IsSelfAdjoint ((level:ℂ) • (1:H →L[ℂ] H)) := by
  rw [isSelfAdjoint_iff,star_smul,star_one]
  change conj (level:ℂ) • (1:H →L[ℂ] H)=(level:ℂ) • 1
  rw [Complex.conj_ofReal]

theorem finiteNegativeInertia_scalar_sub_eq_countAbove (inclusive : Bool) (B : H →L[ℂ] H)
    (hB : IsSelfAdjoint B) (level : ℝ) :
    finiteNegativeInertia inclusive ((level:ℂ) • 1-B)
      ((pairedRealScalarIdentity_isSelfAdjoint level).sub hB)=finiteEigenCountAbove inclusive B hB level := by
  let b := pairedSelfAdjointBasis B hB
  let eigs := pairedFiniteEigenvalues B hB
  have he (i : Fin (Module.finrank ℂ H)) :
      ((level:ℂ) • 1-B) (b i)=((level-eigs i:ℝ):ℂ) • b i := by
    have hi : B (b i)=(eigs i:ℂ) • b i :=
      (isSelfAdjoint_iff_isSymmetric.mp hB).apply_eigenvectorBasis rfl i
    change (level:ℂ) • b i-B (b i)=_
    rw [hi,Complex.ofReal_sub,sub_smul]
  rw [finiteNegativeInertia_eq_of_diagonal_basis _ _ _ b (fun i => level-eigs i) he]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro i
  cases inclusive <;> simp [negativeInertiaAccept,finiteAboveAccept,eigs]

def pairedWeightedOperator (U S : H →L[ℂ] H) : H →L[ℂ] H :=
  CFC.sqrt U*S*CFC.sqrt U

omit [FiniteDimensional ℂ H] in
private theorem pairedSqrt_isSelfAdjoint (U : H →L[ℂ] H) :
    IsSelfAdjoint (CFC.sqrt U) :=
  (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg U)).isSelfAdjoint

omit [FiniteDimensional ℂ H] in
theorem pairedWeightedOperator_isSelfAdjoint (U S : H →L[ℂ] H) (_hU : U.IsPositive)
    (hS : IsSelfAdjoint S) : IsSelfAdjoint (pairedWeightedOperator U S) := by
  rw [isSelfAdjoint_iff,pairedWeightedOperator,star_mul,star_mul,
    (pairedSqrt_isSelfAdjoint U).star_eq,hS.star_eq,mul_assoc]

omit [FiniteDimensional ℂ H] in
theorem pairedPhysicalPencil_isSelfAdjoint (S U : H →L[ℂ] H)
    (hS : IsSelfAdjoint S) (hU : IsSelfAdjoint U) (level : ℝ) :
    IsSelfAdjoint (pairedPhysicalPencil S level U) := by
  have hi := hU.ringInverse
  have hs : IsSelfAdjoint ((level:ℂ) • Ring.inverse U) := by
    rw [isSelfAdjoint_iff,star_smul,hi.star_eq]
    change conj (level:ℂ) • Ring.inverse U=(level:ℂ) • Ring.inverse U
    rw [Complex.conj_ofReal]
  exact hs.sub hS

theorem finiteEigenCountAbove_pairedWeightedOperator_eq_pencil_inertia (inclusive : Bool)
    (U S : H →L[ℂ] H) (hU : U.IsPositive) (hUi : IsUnit U) (hS : IsSelfAdjoint S) (level : ℝ) :
    finiteEigenCountAbove inclusive (pairedWeightedOperator U S) (pairedWeightedOperator_isSelfAdjoint U S hU hS) level =
      finiteNegativeInertia inclusive (pairedPhysicalPencil S level U)
        (pairedPhysicalPencil_isSelfAdjoint S U hS hU.isSelfAdjoint level) := by
  let W := CFC.sqrt U
  let P := pairedPhysicalPencil S level U
  let B := pairedWeightedOperator U S
  have hW : IsSelfAdjoint W := pairedSqrt_isSelfAdjoint U
  have hWW : W*W=U := CFC.sqrt_mul_sqrt_self U (nonneg_iff_isPositive.mpr hU)
  have hWi : IsUnit W := (CFC.isUnit_sqrt_iff U (nonneg_iff_isPositive.mpr hU)).2 hUi
  have hInv : Ring.inverse U=(Ring.inverse W)^2 := by
    rw [Ring.inverse_pow,pow_two,hWW]
  have hI : W*Ring.inverse U*W=1 := calc
    _ = W*(Ring.inverse W*Ring.inverse W)*W := by rw [hInv,pow_two]
    _ = (W*Ring.inverse W)*(Ring.inverse W*W) := by noncomm_ring
    _ = _ := by rw [Ring.mul_inverse_cancel W hWi,Ring.inverse_mul_cancel W hWi,one_mul]
  have hComp : W*P*W=(level:ℂ) • 1-B := by
    change W*((level:ℂ) • Ring.inverse U-S)*W=(level:ℂ) • 1-W*S*W
    rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,hI]
  let transport := LinearEquiv.ofBijective W.toLinearMap (ContinuousLinearMap.isUnit_iff_bijective.mp hWi)
  have hquad (v : H) : finiteQuadraticReal ((level:ℂ) • 1-B) v=finiteQuadraticReal P (transport v) := by
    rw [← hComp]
    change (⟪v,W (P (W v))⟫_ℂ).re=(⟪W v,P (W v)⟫_ℂ).re
    rw [← (isSelfAdjoint_iff_isSymmetric.mp hW).apply_clm v (P (W v))]
  let hB := pairedWeightedOperator_isSelfAdjoint U S hU hS
  let hP := pairedPhysicalPencil_isSelfAdjoint S U hS hU.isSelfAdjoint level
  exact (finiteNegativeInertia_scalar_sub_eq_countAbove inclusive B hB level).symm.trans
    (finiteNegativeInertia_eq_of_quadratic_equiv inclusive _ ((pairedRealScalarIdentity_isSelfAdjoint level).sub hB)
      P hP transport hquad)

theorem abs_finiteWeightedCount_involution_cutoff_bound {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G] [FiniteDimensional ℂ G]
    (inclusive : Bool) (U S : H →L[ℂ] H) (hU : U.IsPositive) (hUi : IsUnit U)
    (hS : IsSelfAdjoint S) (level : ℝ) (hAU : IsUnit (pairedPhysicalPencil S level U))
    (L : G →L[ℂ] H) (J : G →L[ℂ] G) (hJ : IsSelfAdjoint J) (hJJ : J*J=1)
    {T : ℝ} (hT : 0≤T) :
    let D := pairedInertiaCoupling L J
    let hD := pairedInertiaCoupling_isSelfAdjoint L J hJ
    let A := pairedPhysicalPencil S level U
    let hA := pairedPhysicalPencil_isSelfAdjoint S U hS hU.isSelfAdjoint level
    let Z := pairedInertiaReduced A L
    let hZ := pairedInertiaReduced_isSelfAdjoint A hA L
    let Z₀ := pairedSpectralCutoff T Z hZ
    let hZ₀ := pairedSpectralCutoff_isSelfAdjoint T Z hZ
    |(finiteEigenCountAbove inclusive (pairedWeightedOperator U (S+D))
        (pairedWeightedOperator_isSelfAdjoint U (S+D) hU (hS.add hD)) level:ℤ) -
      finiteEigenCountAbove inclusive (pairedWeightedOperator U S)
        (pairedWeightedOperator_isSelfAdjoint U S hU hS) level| ≤
      ((Finset.univ.filter (fun i => T < |pairedFiniteEigenvalues Z hZ i|)).card:ℤ) +
        |(finiteNegativeInertia inclusive (J-Z₀) (hJ.sub hZ₀):ℤ) - finiteNegativeInertia inclusive J hJ| := by
  let D := pairedInertiaCoupling L J
  let hD := pairedInertiaCoupling_isSelfAdjoint L J hJ
  let A := pairedPhysicalPencil S level U
  let hA := pairedPhysicalPencil_isSelfAdjoint S U hS hU.isSelfAdjoint level
  have hp : pairedPhysicalPencil (S+D) level U=A-D := by
    simp only [A,pairedPhysicalPencil]
    abel
  have hinertia := finiteNegativeInertia_eq_of_quadratic_equiv inclusive
    (pairedPhysicalPencil (S+D) level U)
    (pairedPhysicalPencil_isSelfAdjoint (S+D) U (hS.add hD) hU.isSelfAdjoint level)
    (A-D) (hA.sub hD) (LinearEquiv.refl ℂ H) (fun v => by
      rw [LinearEquiv.refl_apply,hp])
  dsimp only
  rw [finiteEigenCountAbove_pairedWeightedOperator_eq_pencil_inertia inclusive U (S+D) hU hUi (hS.add hD),
    finiteEigenCountAbove_pairedWeightedOperator_eq_pencil_inertia inclusive U S hU hUi hS,hinertia]
  exact abs_finiteNegativeInertia_involution_schur_le_cutoff inclusive A hA hAU L J hJ hJJ hT

end HighDimPolya

end
end
