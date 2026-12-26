/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Masks
public import HighDimPolya.Pairing.Single
import Mathlib.Tactic

/-! # Tail and center comparisons -/

/-! ## Primary Grafted Tail Envelope -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set InnerProductSpace
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8300000

private theorem primary_abs_axis_le_norm {d : ℕ} (ξ : Ambient d) (axis : Fin d) :
    |ξ axis| ≤ ‖ξ‖ := by
  have hnorm : ‖coordinate axis‖=1 := EuclideanSpace.orthonormal_single.norm_eq_one axis
  simpa only [inner_primary_axis,Real.norm_eq_abs,hnorm,mul_one] using
    norm_inner_le_norm (𝕜 := ℝ) ξ (coordinate axis)

theorem primaryGraftedTail_norm_sq_ge {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (hcount : d≤count^2) (ρ : ℝ) (hρ : 0<ρ) (hr : ρ≤1/200)
    (retained : Fin K → Fin d) (masks : List (SourceCellMask K))
    (leaf : PrimaryGraftedLeaf coords count J₂ ρ hρ retained masks) (label : PrimaryGlobalLabel)
    (hcode : primaryGlobalLeafCode coords count ρ hρ 0 leaf.1=some label) (htail : label.2.1=count)
    {ξ : Ambient d} (hξ : ξ∈primaryGraftedOutputSupport coords count J₂ ρ hρ retained masks leaf) :
    (d:ℝ)≤‖ξ‖^2 := by
  let T := primaryGlobalFlatTree coords count ρ hρ
  let G := primaryCellGraft coords count J₂ ρ hρ retained masks
  have hparent : T.fromOne.program.evaluate.output ξ (T.fromOne.leaves leaf.1) ≠ 0 := by
    change (T.bind G).fromOne.program.evaluate.output ξ (T.graftOutputEquiv G leaf)≠0 at hξ
    rw [T.graftOutputEquiv_weight G leaf.1 leaf.2] at hξ
    exact (mul_ne_zero_iff.mp hξ).1
  have haxis : ∃ axis : Fin d, (count:ℝ)≤primaryLabelSign label.1.2*ξ axis := by
    cases ht : label.2.2
    · obtain ⟨_,axis,_,_,_,hgeo⟩ := primaryGlobalBuffer_support coords count ρ hρ leaf.1 label hcode ht
      refine ⟨axis,?_⟩
      have hlo := (hgeo ξ hparent).2.1
      rw [htail] at hlo
      linarith only [hlo,hr]
    · obtain ⟨_,axis,_,_,_,_,hgeo⟩ := primaryGlobalMain_support coords count ρ hρ leaf.1 label hcode ht
      refine ⟨axis,?_⟩
      have hlo := (hgeo ξ hparent).2.1
      rw [htail] at hlo
      linarith only [hlo,hρ]
  obtain ⟨axis,hlo⟩ := haxis
  have hsign : primaryLabelSign label.1.2*ξ axis ≤ |ξ axis| := by
    rcases primaryLabelSign_cases label.1.2 with h | h
    · simpa only [h,one_mul] using le_abs_self (ξ axis)
    · simpa only [h,neg_mul,one_mul] using neg_le_abs (ξ axis)
  have hcount' : (d:ℝ)≤(count:ℝ)^2 := by exact_mod_cast hcount
  exact hcount'.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ((hlo.trans hsign).trans (primary_abs_axis_le_norm ξ axis)) 2)

def primaryTailMajorantConstant (t : ℝ) (M : ℕ) (S : ℝ) : ℝ :=
  shiftMajorantConstant t M*fixedPowerShellConstant M*
    Real.exp (shiftMajorantLiftExponent t M/2+(((M:ℝ)+4)*S)^2)

theorem sourceShiftMajorant_tail_uniform_bound {d K : ℕ}
    (t R : ℝ) (M : ℕ) (retained : Fin K → Fin d)
    (hK : 0<K) (hR : R^2=(K:ℝ)/2) (he : Function.Injective retained)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (width : Fin d → ℝ) (hw : ∀ coord,0≤width coord) (S : ℝ) (hS : ∑ coord,width coord≤S)
    (ξ : Ambient d) (htail : (d:ℝ)≤‖ξ‖^2) :
    sourceShiftMajorant ((d:ℝ)/2) t R retained M width ξ ≤ primaryTailMajorantConstant t M S*Real.exp (-(d:ℝ)/2) := by
  let L := shiftMajorantLiftExponent t M
  let A := (M:ℝ)+4
  let s := ‖ξ‖^2-(d:ℝ)/2
  let B := gradientLiftWeight R retained ξ
  let Γ := sourceShiftMajorant ((d:ℝ)/2) t R retained M width ξ
  have hL : 0 ≤ L := shiftMajorantLiftExponent_nonneg _ _
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK' : 0<(K:ℝ) := by exact_mod_cast hK
  have hs : 0 ≤ s := by dsimp only [s]; linarith only [htail,Nat.cast_nonneg (α := ℝ) d]
  have hratio : L/(K:ℝ)≤1/16 := (div_le_iff₀ hK').2 (by linarith only [hscale])
  have hB : L*B≤L/2+‖ξ‖^2/16 := by
    have hproject : B≤1/2+‖ξ‖^2/(K:ℝ) := by
      have hh := gradientLiftWeight_le_norm R retained he ξ
      rwa [hR,show (2:ℝ)*((K:ℝ)/2)=K by ring] at hh
    calc
      _ ≤ L*(1/2+‖ξ‖^2/(K:ℝ)) := mul_le_mul_of_nonneg_left hproject hL
      _ = L/2+(L/(K:ℝ))*‖ξ‖^2 := by ring
      _ ≤ _ := add_le_add le_rfl (by
        have hh := mul_le_mul_of_nonneg_right hratio (sq_nonneg ‖ξ‖)
        linarith only [hh])
  have hsum : (∑ coord,width coord*|ξ coord|)≤S*‖ξ‖ := by
    calc
      _ ≤ ∑ coord,width coord*‖ξ‖ :=
        Finset.sum_le_sum fun coord _ => mul_le_mul_of_nonneg_left (primary_abs_axis_le_norm ξ coord) (hw coord)
      _ = (∑ coord,width coord)*‖ξ‖ := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)
  have hbox : A*boxLinearLoss width ξ≤‖ξ‖^2+(A*S)^2 := by
    unfold boxLinearLoss
    have hh := mul_le_mul_of_nonneg_left hsum (show 0≤A*2 by positivity)
    nlinarith only [hh,sq_nonneg (‖ξ‖-A*S)]
  have hshell : fixedPowerShell M s≤fixedPowerShellConstant M*Real.exp (-(15/4)*s) := by
    have hh := mul_le_mul_of_nonneg_right (fixedPowerShell_polynomial M s) (Real.exp_pos (-4*max s 0)).le
    unfold fixedPowerShell
    rw [abs_of_nonneg hs,max_eq_left hs,mul_assoc,← Real.exp_add,show s/4+ -4*s=-(15/4)*s by ring] at hh
    rw [abs_of_nonneg hs,max_eq_left hs]
    exact hh
  have hexponent : L*B+A*boxLinearLoss width ξ-(15/4)*s ≤ L/2+(A*S)^2-(d:ℝ)/2 := by
    dsimp only [s]
    linarith only [hB,hbox,htail,sq_nonneg ‖ξ‖]
  let C := shiftMajorantConstant t M
  let D := fixedPowerShellConstant M
  have hCD : 0≤C*D := mul_nonneg (shiftMajorantConstant_nonneg t M) (fixedPowerShellConstant_pos M).le
  calc
    Γ ≤ C*Real.exp (L*B+A*boxLinearLoss width ξ)*fixedPowerShell M s :=
      sourceShiftMajorant_common_bound ((d:ℝ)/2) t R retained M width hw ξ
    _ ≤ C*Real.exp (L*B+A*boxLinearLoss width ξ)*(D*Real.exp (-(15/4)*s)) :=
      mul_le_mul_of_nonneg_left hshell (mul_nonneg (shiftMajorantConstant_nonneg t M) (Real.exp_pos _).le)
    _ = C*D*Real.exp (L*B+A*boxLinearLoss width ξ-(15/4)*s) := by
      rw [show -(15/4:ℝ)*s=-((15/4:ℝ)*s) by ring, sub_eq_add_neg,
        Real.exp_add (L*B+A*boxLinearLoss width ξ) (-((15/4:ℝ)*s))]
      ring
    _ ≤ C*D*Real.exp (L/2+(A*S)^2-(d:ℝ)/2) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexponent) hCD
    _ = _ := by
      rw [show L/2+(A*S)^2-(d:ℝ)/2=L/2+(A*S)^2+(-(d:ℝ)/2) by ring,Real.exp_add]
      simp only [primaryTailMajorantConstant,C,D,L,A,mul_assoc]

end HighDimPolya

end
end

/-! ## The signed position factorization is the weighted projection

Whenever the frequency weights also have bounded representatives, the
factorization agrees with the original Fourier conjugation of the position
multiplier. For the domain indicator this is the existing domain projection.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem SignedPositionData.fourierProduct_eq_weightedPosition {d : ℕ}
    (r : SignedPositionData d)
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient d)))
    (hσ : (σ : Ambient d → ℂ)=ᵐ[volume] fun x => (r.value x:ℂ))
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (g f : Lp ℂ 2 (angularFrequencyMeasure d))
    (hG : (G : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] g)
    (hF : (F : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] f) :
    r.fourierProduct g f=angularWeightedPositionOperator σ G F := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_left ℂ
  intro v
  rw [r.fourierProduct_inner_inverse,
    angularWeightedPositionOperator_inner σ G F g f hG hF]
  apply integral_congr_ae
  filter_upwards [hσ] with x hx
  rw [hx]
  ring

theorem domainPositionData_fourierProduct_eq_projection {d : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤)
    (G F : Lp ℂ ⊤ (angularFrequencyMeasure d))
    (g f : Lp ℂ 2 (angularFrequencyMeasure d))
    (hG : (G : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] g)
    (hF : (F : Ambient d → ℂ)=ᵐ[angularFrequencyMeasure d] f) :
    (domainPositionData hs hf).fourierProduct g f=
      (adjoint (boundedMultiplier (angularFrequencyMeasure d) G)).comp
        ((domainFourierProjection hs).comp (boundedMultiplier (angularFrequencyMeasure d) F)) := by
  rw [domainFourierProjection_eq_positionOperator]
  apply SignedPositionData.fourierProduct_eq_weightedPosition _ _ _ G F g f hG hF
  filter_upwards [positionIndicatorClass_coeFn (volume : Measure (Ambient d)) hs] with x hx
  rw [hx]
  dsimp only [domainPositionData]
  by_cases hmem : x∈Ω <;> simp [hmem]

end HighDimPolya

end
end

/-! ## Fourier Unit Row Product Norm -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap InnerProductSpace Set Filter
open scoped Classical ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9100000

theorem FourierUnitRowData.domain_product_selfAdjoint_and_norm_le {d N : ℕ} {Ω : Set (Ambient d)}
    (hs : MeasurableSet Ω) (hf : volume Ω<⊤) (A : FourierUnitRowData d N) {cap : ℝ}
    (hcap : 0≤cap) (hweight : ∀ᵐ ξ ∂angularFrequencyMeasure d, (A.weight ξ)^2≤cap) :
    IsSelfAdjoint ((domainPositionData hs hf).unitRowProduct A A) ∧
      ‖(domainPositionData hs hf).unitRowProduct A A‖ ≤ cap := by
  let μ := angularFrequencyMeasure d
  let Freq := Lp ℂ 2 μ
  let P := domainFourierProjection hs
  let S := (domainPositionData hs hf).unitRowProduct A A
  have hbound (idx : Fin N) : ∀ᵐ ξ ∂μ, ‖A.component idx ξ‖≤Real.sqrt cap := by
    filter_upwards [A.component_coeFn idx,hweight] with ξ hξ hw
    rw [hξ,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (A.row_component_norm_le idx ξ)).trans
      ((Real.le_sqrt (abs_nonneg _) hcap).2 (by rw [sq_abs]; exact hw))
  let mem (idx : Fin N) : MemLp (A.component idx : Ambient d→ℂ) ⊤ μ :=
    memLp_top_of_bound (Lp.aestronglyMeasurable (A.component idx)) (Real.sqrt cap) (hbound idx)
  let symbol (idx : Fin N) : Lp ℂ ⊤ μ := (mem idx).toLp (A.component idx)
  let M (idx : Fin N) : Freq →L[ℂ] Freq := boundedMultiplier μ (symbol idx)
  have hsymbol (idx : Fin N) : (symbol idx : Ambient d→ℂ)=ᵐ[μ] A.component idx :=
    (mem idx).coeFn_toLp
  have hS : S = ∑ idx, (adjoint (M idx)).comp (P.comp (M idx)) := by
    unfold S SignedPositionData.unitRowProduct SignedPositionData.rowProduct
    apply Finset.sum_congr rfl
    intro idx _
    exact domainPositionData_fourierProduct_eq_projection hs hf (symbol idx) (symbol idx)
      (A.component idx) (A.component idx) (hsymbol idx) (hsymbol idx)
  have hP : ‖P‖≤1 := selfAdjoint_projection_norm_le _ (domainFourierProjection_isSelfAdjoint hs)
    (domainFourierProjection_idempotent hs)
  have hEnergy (v : Freq) : (∑ idx,‖M idx v‖^2) ≤ cap*‖v‖^2 := by
    have hInt (idx : Fin N) : Integrable (fun ξ => ‖M idx v ξ‖^2) μ :=
      (Lp.memLp (M idx v)).integrable_norm_pow (by decide : (2:ℕ)≠0)
    have hIntV : Integrable (fun ξ => ‖v ξ‖^2) μ :=
      (Lp.memLp v).integrable_norm_pow (by decide : (2:ℕ)≠0)
    have hAE : ∀ᵐ ξ ∂μ, ∀ idx, M idx v ξ = ((A.weight ξ:ℂ)*A.row ξ idx)*v ξ := by
      apply ae_all_iff.mpr
      intro idx
      filter_upwards [boundedMultiplier_coeFn μ (symbol idx) v,hsymbol idx,A.component_coeFn idx] with ξ hm hG hA
      rw [hm,hG,hA]
    have hsq (val : Freq) : ‖val‖^2 = ∫ ξ,‖val ξ‖^2 ∂μ := sq_norm_L2_eq_integral μ val
    simp only [hsq]
    change (∑ idx,∫ ξ,‖M idx v ξ‖^2 ∂μ) ≤ cap*(∫ ξ,‖v ξ‖^2 ∂μ)
    rw [← integral_finsetSum _ (fun idx _ => hInt idx),← integral_const_mul]
    apply integral_mono_ae (integrable_finsetSum _ (fun idx _ => hInt idx)) (hIntV.const_mul cap)
    filter_upwards [hAE,hweight] with ξ hξ hw
    simp_rw [hξ,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    rw [← Finset.sum_mul,← Finset.mul_sum,← PiLp.norm_sq_eq_of_L2,A.row_norm_sq,mul_one]
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  have hroot (v : Freq) : Real.sqrt (∑ idx,‖M idx v‖^2) ≤ Real.sqrt cap*‖v‖ := by
    exact (Real.sqrt_le_sqrt (hEnergy v)).trans_eq (by
      rw [Real.sqrt_mul hcap,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)])
  have hpair (u v : Freq) : ‖⟪v,S u⟫_ℂ‖ ≤ cap*‖v‖*‖u‖ := by
    rw [hS,sum_apply,inner_sum]
    calc
      _ ≤ ∑ idx,‖⟪v,((adjoint (M idx)).comp (P.comp (M idx))) u⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ idx,‖M idx v‖*‖M idx u‖ := by
        apply Finset.sum_le_sum
        intro idx _
        rw [comp_apply,comp_apply,adjoint_inner_right]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          ((P.le_opNorm _).trans (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right hP (norm_nonneg (M idx u)))) (norm_nonneg _))
      _ ≤ Real.sqrt (∑ idx,‖M idx v‖^2)*Real.sqrt (∑ idx,‖M idx u‖^2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ (Real.sqrt cap*‖v‖)*(Real.sqrt cap*‖u‖) :=
        mul_le_mul (hroot v) (hroot u) (Real.sqrt_nonneg _) (by positivity)
      _ = _ := by
        rw [show (Real.sqrt cap*‖v‖)*(Real.sqrt cap*‖u‖)=(Real.sqrt cap)^2*‖v‖*‖u‖ by ring,
          Real.sq_sqrt hcap]
  refine ⟨?_,?_⟩
  · exact isSelfAdjoint_iff'.mpr ((domainPositionData hs hf).unitRowProduct_adjoint A A)
  · change ‖S‖≤cap
    apply opNorm_le_bound _ hcap
    intro u
    by_cases hu : S u=0
    · rw [hu,norm_zero]
      positivity
    · have hb := hpair u (S u)
      rw [inner_self_eq_norm_sq_to_K] at hb
      change ‖((‖S u‖:ℝ):ℂ)^2‖≤_ at hb
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at hb
      have hmul : ‖S u‖*‖S u‖≤(cap*‖u‖)*‖S u‖ := by nlinarith only [hb]
      exact le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hu)

end HighDimPolya

end
end

/-! ## Paired Tail Finite Count -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped Classical ComplexOrder ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9200000

section Finite
variable {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
  [FiniteDimensional ℂ work]

theorem finiteEigenCountAbove_mul_gap_le_gram_energy (inclusive : Bool)
    (operator reference column : work →L[ℂ] work) (hop : IsSelfAdjoint operator)
    (hdom : operator≤reference+column.comp (adjoint column))
    (level : ℝ) (hnorm : ‖reference‖≤level/2) :
    (finiteEigenCountAbove inclusive operator hop level:ℝ)*(level/2) ≤
      (hilbertSchmidtEnergy column (stdOrthonormalBasis ℂ work).toHilbertBasis).toReal := by
  let pencil := (level:ℂ) • (1:work →L[ℂ] work)-operator
  have hself : IsSelfAdjoint pencil := (pairedRealScalarIdentity_isSelfAdjoint level).sub hop
  obtain ⟨trial,htrial,hrank⟩ := (finiteNegativeInertia_characterization inclusive pencil hself).2
  let localBasis := stdOrthonormalBasis ℂ trial
  let inclusion := trial.subtypeₗᵢ
  let u := fun idx => inclusion (localBasis idx)
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro first second
    change ⟪inclusion (localBasis first),inclusion (localBasis second)⟫_ℂ = _
    rw [inclusion.inner_map_map]
    exact (orthonormal_iff_ite.mp localBasis.orthonormal) first second
  have hone (idx : Fin (Module.finrank ℂ trial)) : ‖u idx‖=1 := hu.norm_eq_one idx
  have hrow (idx : Fin (Module.finrank ℂ trial)) : level/2≤‖adjoint column (u idx)‖^2 := by
    have hn : u idx≠0 := by
      intro he
      have hh := hone idx
      rw [he,norm_zero] at hh
      norm_num at hh
    have hx := htrial (u idx) (localBasis idx).property hn
    have hform : finiteQuadraticReal pencil (u idx) = level-(⟪u idx,operator (u idx)⟫_ℂ).re := by
      change (⟪u idx,(level:ℂ) • u idx-operator (u idx)⟫_ℂ).re=_
      rw [inner_sub_right,inner_smul_right,inner_self_eq_norm_sq_to_K,hone idx]
      simp
    have hhigh : level≤(⟪u idx,operator (u idx)⟫_ℂ).re := by
      rw [hform] at hx
      cases inclusive <;> simp only [negativeInertiaAccept,Bool.false_eq_true,ite_false,ite_true] at hx <;> linarith only [hx]
    have href : (⟪u idx,reference (u idx)⟫_ℂ).re≤level/2 := by
      calc
        _ ≤ ‖⟪u idx,reference (u idx)⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖u idx‖*‖reference (u idx)‖ := norm_inner_le_norm _ _
        _ ≤ ‖reference‖ := by simpa only [hone idx,one_mul,mul_one] using reference.le_opNorm (u idx)
        _ ≤ _ := hnorm
    have horder := (ContinuousLinearMap.le_def.mp hdom).re_inner_nonneg_right (u idx)
    simp only [sub_apply,add_apply,comp_apply,inner_sub_right,inner_add_right,
      RCLike.re_eq_complex_re,Complex.sub_re,Complex.add_re] at horder
    have hgram : (⟪u idx,column (adjoint column (u idx))⟫_ℂ).re = ‖adjoint column (u idx)‖^2 := by
      rw [← adjoint_inner_left,inner_self_eq_norm_sq_to_K]
      change (((‖adjoint column (u idx)‖:ℝ):ℂ)^2).re = _
      rw [← Complex.ofReal_pow,Complex.ofReal_re]
    rw [hgram] at horder
    linarith only [horder,hhigh,href]
  let basis := (stdOrthonormalBasis ℂ work).toHilbertBasis
  have hE : hilbertSchmidtEnergy (adjoint column) basis<⊤ := by
    rw [hilbertSchmidtEnergy,tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  have hsum := ENNReal.toReal_mono hE.ne (orthonormal_image_energy_le (adjoint column) basis hu)
  rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    hilbertSchmidtEnergy_adjoint column basis basis] at hsum
  have hcard : Module.finrank ℂ trial = finiteEigenCountAbove inclusive operator hop level :=
    hrank.trans (finiteNegativeInertia_scalar_sub_eq_countAbove inclusive operator hop level)
  rw [← hcard]
  calc
    _ = ∑ _idx : Fin (Module.finrank ℂ trial), level/2 := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ ∑ idx, ‖adjoint column (u idx)‖^2 := Finset.sum_le_sum fun idx _ => hrow idx
    _ ≤ _ := hsum

theorem pairedFinitePencilLoss_le_of_small_reference (inclusive : Bool)
    (weight reference changeOp : work →L[ℂ] work) (hw : weight.IsPositive) (hunit : IsUnit weight)
    (href : IsSelfAdjoint reference) (hchange : IsSelfAdjoint changeOp)
    {level : ℝ} (hl : 0<level) (hsmall : ‖weight‖*‖reference‖≤level/2) :
    pairedFinitePencilAbsDifference inclusive (reference+changeOp) reference (href.add hchange) href level
      weight hw.isSelfAdjoint ≤ 2*‖weight‖*(extendedTraceNorm changeOp).toReal/level := by
  let root := CFC.sqrt weight
  let weightedRef := pairedWeightedOperator weight reference
  let weighted := pairedWeightedOperator weight (reference+changeOp)
  let column := pairedHermitianColumn changeOp hchange
  let sign := pairedHermitianSign changeOp hchange
  let adjusted := root.comp column
  let basis := (stdOrthonormalBasis ℂ work).toHilbertBasis
  have hroot : IsSelfAdjoint root := (nonneg_iff_isPositive.mp (CFC.sqrt_nonneg weight)).isSelfAdjoint
  have hn : ‖weightedRef‖≤level/2 := by
    have he := (norm_pairedWeightedOperator_sub_le weight reference 0 hw).trans (by simpa using hsmall)
    simpa only [weightedRef,pairedWeightedOperator,mul_zero,zero_mul,sub_zero] using he
  have hrefW : IsSelfAdjoint weightedRef := pairedWeightedOperator_isSelfAdjoint weight reference hw href
  have hW : IsSelfAdjoint weighted := pairedWeightedOperator_isSelfAdjoint weight (reference+changeOp) hw (href.add hchange)
  obtain ⟨hsign,hinv,hfactor⟩ := pairedHermitianFactors_data changeOp hchange
  have hAdj : pairedWeightedOperator weight changeOp = pairedInertiaCoupling adjusted sign := by
    conv_lhs => rw [← hfactor]
    unfold pairedWeightedOperator pairedInertiaCoupling
    dsimp only [adjusted]
    rw [adjoint_comp,isSelfAdjoint_iff'.mp hroot]
    rfl
  have hWsum : weighted = weightedRef+pairedWeightedOperator weight changeOp := by
    simp only [weighted,weightedRef,pairedWeightedOperator,mul_add,add_mul]
  have hdom : weighted≤weightedRef+adjusted.comp (adjoint adjusted) := by
    rw [hWsum,hAdj]
    exact add_le_add le_rfl (pairedInertiaCoupling_bracket adjusted sign hsign hinv).2
  have hcount := finiteEigenCountAbove_mul_gap_le_gram_energy inclusive weighted weightedRef adjusted hW hdom level hn
  have hz : (finiteEigenCountAbove inclusive weightedRef hrefW level:ℝ)=0 := by
    have hb := finiteEigenCountAbove_mul_gap_le_gram_energy inclusive weightedRef weightedRef 0 hrefW (by simp) level hn
    have h0 : (hilbertSchmidtEnergy (0:work →L[ℂ] work) basis).toReal=0 := by simp [hilbertSchmidtEnergy]
    change (finiteEigenCountAbove inclusive weightedRef hrefW level:ℝ)*(level/2)≤
      (hilbertSchmidtEnergy (0:work →L[ℂ] work) basis).toReal at hb
    rw [h0] at hb
    apply le_antisymm _ (Nat.cast_nonneg _)
    by_contra hn
    exact (not_lt_of_ge hb) (mul_pos (lt_of_not_ge hn) (half_pos hl))
  have hfinite : hilbertSchmidtEnergy column basis<⊤ := by
    rw [hilbertSchmidtEnergy,tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.ofReal_lt_top
  have henergy : (hilbertSchmidtEnergy adjusted basis).toReal ≤ ‖weight‖*(extendedTraceNorm changeOp).toReal := by
    have hE := hilbertSchmidtEnergy_comp_left root column basis
    have hH := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite.ne) hE
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _),
      show ‖root‖^2=‖weight‖ by
        dsimp only [root]
        rw [CFC.norm_sqrt weight (nonneg_iff_isPositive.mpr hw),Real.sq_sqrt (norm_nonneg _)]] at hH
    exact hH.trans (mul_le_mul_of_nonneg_left (pairedHermitianColumn_energy_le_traceNorm changeOp hchange basis)
      (norm_nonneg _))
  unfold pairedFinitePencilAbsDifference
  rw [pairedFinitePencilCount_eq_weightedCount inclusive (reference+changeOp) (href.add hchange) level weight hw hunit,
    pairedFinitePencilCount_eq_weightedCount inclusive reference href level weight hw hunit]
  change |(finiteEigenCountAbove inclusive weighted hW level:ℝ) -
    (finiteEigenCountAbove inclusive weightedRef hrefW level:ℝ)| ≤ _
  rw [hz,sub_zero,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (le_div_iff₀ hl).2
  have hh := hcount.trans henergy
  linarith only [hh]

end Finite
end HighDimPolya

end
end

/-! ## Primary Grafted Tail Reference -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9700000

theorem norm_isometricCompression_le_operator {work ambient : Type*}
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
    [NormedAddCommGroup ambient] [InnerProductSpace ℂ ambient] [CompleteSpace ambient]
    (V : work →ₗᵢ[ℂ] ambient) (operator : ambient →L[ℂ] ambient) :
    ‖isometricCompression V operator‖ ≤ ‖operator‖ := by
  have hn : ‖V.toContinuousLinearMap‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro point
    change ‖V point‖ ≤ 1*‖point‖
    rw [V.norm_map,one_mul]
  unfold isometricCompression
  refine (opNorm_comp_le _ _).trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact (mul_le_of_le_one_left (norm_nonneg _) hn).trans
    ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hn))

theorem exists_primaryTail_reference_dimension (t : ℝ) (M : ℕ) (S : ℝ) {gap : ℝ} (hgap : 0<gap) :
    ∃ d₀ : ℕ, ∀ d≥d₀,
      (6*Real.exp 8)*(primaryTailMajorantConstant t M S*Real.exp (-(d:ℝ)/2))≤gap/2 := by
  have hdiv : Tendsto (fun d : ℕ => (d:ℝ)/2) atTop atTop := by
    apply tendsto_atTop.2
    intro bound
    obtain ⟨cut,hcut⟩ := exists_nat_gt (bound*2)
    refine eventually_atTop.2 ⟨cut,?_⟩
    intro d hd
    have hcast : (cut:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).2 (hcut.le.trans hcast)
  have hexp : Tendsto (fun d : ℕ => Real.exp (-(d:ℝ)/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hdiv
  have hbound : Tendsto (fun d : ℕ =>
      (6*Real.exp 8)*(primaryTailMajorantConstant t M S*Real.exp (-(d:ℝ)/2))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (hexp.const_mul (primaryTailMajorantConstant t M S)).const_mul (6*Real.exp 8)
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.1 ((tendsto_order.1 hbound).2 (gap/2) (half_pos hgap))
  exact ⟨d₀,fun d hd => (hd₀ d hd).le⟩

section Reference
variable {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ)
  (retained : Fin K → Fin d) (masks : List (SourceCellMask K))
  (leaf : PrimaryGraftedLeaf coords count J₂ ρ hρ retained masks)
  (t R : ℝ) (hRnz : R≠0) (M : ℕ) (width : Fin d → ℝ)
  (hmem : MemLp (fun ξ => Real.sqrt (sourceShiftMajorant ((d:ℝ)/2) t R retained M width ξ))
    2 (angularFrequencyMeasure d))

local notation "tree" => (primaryCellRefinedTree coords count J₂ ρ hρ retained masks)
local notation "row" => (primaryCellOutputEquiv coords count J₂ ρ hρ retained masks leaf)
local notation "support" => (primaryGraftedOutputSupport coords count J₂ ρ hρ retained masks leaf)
local notation "rootMajorant" => (fun ξ => Real.sqrt (sourceShiftMajorant ((d:ℝ)/2) t R retained M width ξ))

def primaryGraftedReferenceOperator {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω) (hfinite : volume Ω<⊤) :=
  let U := tree
  let A := U.fromOne.program.evaluate.referenceFourierRow rootMajorant hmem R hRnz retained row
  (domainPositionData hΩ hfinite).unitRowProduct A A

theorem primaryGraftedTail_reference_selfAdjoint_and_norm_le {Ω : Set (Ambient d)}
    (hΩ : MeasurableSet Ω) (hfinite : volume Ω<⊤)
    (hK : 0<K) (hR : R^2=(K:ℝ)/2) (he : Function.Injective retained)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hw : ∀ coord,0≤width coord)
    (S : ℝ) (hS : ∑ coord,width coord≤S) (hcount : d≤count^2) (hρ' : ρ≤1/200)
    (label : PrimaryGlobalLabel) (hcode : primaryGlobalLeafCode coords count ρ hρ 0 leaf.1=some label)
    (htail : label.2.1=count) :
    let reference := primaryGraftedReferenceOperator coords count J₂ ρ hρ retained masks leaf t R hRnz M width hmem
      hΩ hfinite
    IsSelfAdjoint reference ∧ ‖reference‖ ≤ primaryTailMajorantConstant t M S*Real.exp (-(d:ℝ)/2) := by
  intro reference
  let U := tree
  let P := U.fromOne.program.evaluate
  let A := P.referenceFourierRow rootMajorant hmem R hRnz retained row
  let cap := primaryTailMajorantConstant t M S*Real.exp (-(d:ℝ)/2)
  have hcap : 0≤cap := by
    dsimp only [cap,primaryTailMajorantConstant]
    exact mul_nonneg (mul_nonneg
      (mul_nonneg (shiftMajorantConstant_nonneg _ _) (fixedPowerShellConstant_pos _).le) (Real.exp_pos _).le)
      (Real.exp_pos _).le
  have hweight : ∀ᵐ ξ ∂angularFrequencyMeasure d, (A.weight ξ)^2≤cap := by
    filter_upwards with ξ
    change (rootMajorant ξ * P.output ξ row)^2≤cap
    by_cases hzero : P.output ξ row=0
    · simp only [hzero,mul_zero,zero_pow (by norm_num : (2:ℕ)≠0)]
      exact hcap
    · have hsupport : ξ∈support := hzero
      have ht := primaryGraftedTail_norm_sq_ge coords count J₂ hcount ρ hρ hρ' retained masks
        leaf label hcode htail hsupport
      have hΓ := sourceShiftMajorant_tail_uniform_bound t R M retained hK hR he hscale width hw S hS ξ ht
      have hΓ0 := sourceShiftMajorant_nonneg ((d:ℝ)/2) t R retained M width hw ξ
      have hout := P.output_bounds ξ row
      rw [mul_pow,Real.sq_sqrt hΓ0]
      have hpow : (P.output ξ row)^2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ hout.1 hout.2 2
      exact (mul_le_of_le_one_right hΓ0 hpow).trans hΓ
  exact A.domain_product_selfAdjoint_and_norm_le hΩ hfinite hcap hweight

theorem primaryGraftedTail_finite_count_loss_le {Ω : Set (Ambient d)}
    (hΩ : MeasurableSet Ω) (hfinite : volume Ω<⊤)
    (hK : 0<K) (hR : R^2=(K:ℝ)/2) (he : Function.Injective retained)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hw : ∀ coord,0≤width coord)
    (S : ℝ) (hS : ∑ coord,width coord≤S) (hcount : d≤count^2) (hρ' : ρ≤1/200)
    (label : PrimaryGlobalLabel) (hcode : primaryGlobalLeafCode coords count ρ hρ 0 leaf.1=some label)
    (htail : label.2.1=count)
    {threshold : ℝ} (ht : 0<threshold) (gamma : ℝ) (hgamma : |gamma| * (1+4/threshold)≤1/2)
    (hM : 2≤M) (r : Ambient d) (hr : r∈allowedFrequencyShifts width)
    {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
    [FiniteDimensional ℂ work]
    (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (changeOp : work →L[ℂ] work) (hchange : IsSelfAdjoint changeOp)
    (inclusive : Bool) {level : ℝ} (hl : 0<level)
    (hsmall : (6*Real.exp 8)*(primaryTailMajorantConstant t M S*Real.exp (-(d:ℝ)/2))≤level/2) :
    let extendSupport := zeroExtendL2 (μ := angularFrequencyMeasure d)
      (primaryGraftedOutputSupport_measurable coords count J₂ ρ hρ retained masks leaf)
    let fullReference := primaryGraftedReferenceOperator coords count J₂ ρ hρ retained masks leaf t R hRnz M width hmem
      hΩ hfinite
    let reference := isometricCompression (extendSupport.comp V) fullReference
    let weight := physicalShiftSection V ((d:ℝ)/2) t R threshold gamma retained M width r
    ∃ href : IsSelfAdjoint reference,
      pairedFinitePencilAbsDifference inclusive (reference+changeOp) reference (href.add hchange) href level
        weight (physicalShiftSection_isSelfAdjoint V ((d:ℝ)/2) t R threshold gamma retained M width r) ≤
        (12*Real.exp 8)*(extendedTraceNorm changeOp).toReal/level := by
  intro extendSupport fullReference reference weight
  obtain ⟨hfull, hfullNorm⟩ := primaryGraftedTail_reference_selfAdjoint_and_norm_le coords count J₂ ρ hρ retained masks leaf
    t R hRnz M width hmem hΩ hfinite hK hR he hscale hw S hS hcount hρ' label hcode htail
  have href : IsSelfAdjoint reference := by
    have h := hfull.conj_adjoint (adjoint (extendSupport.comp V).toContinuousLinearMap)
    rw [adjoint_adjoint] at h
    exact h
  have hnormRef : ‖reference‖≤primaryTailMajorantConstant t M S*Real.exp (-(d:ℝ)/2) :=
    (norm_isometricCompression_le_operator (extendSupport.comp V) fullReference).trans hfullNorm
  let W := physicalShiftFullWeight support ((d:ℝ)/2) t R ht gamma hgamma retained hM width hw r hr
  have hew : isometricCompression V W=weight :=
    physicalShiftFullWeight_compression_eq_section support ((d:ℝ)/2) t R ht gamma hgamma retained hM width hw r hr V
  have hnW : ‖weight‖≤6*Real.exp 8 := by
    rw [← hew]
    exact (norm_isometricCompression_le_operator V W).trans
      (physicalShiftFullWeight_norm_le support ((d:ℝ)/2) t R ht gamma hgamma retained hM width hw r hr)
  obtain ⟨hpos,hunit⟩ := physicalShiftSection_positive_unit_of_allowed V ((d:ℝ)/2) t R ht gamma hgamma
    retained hM width hw r hr
  have hgap : ‖weight‖*‖reference‖≤level/2 :=
    (mul_le_mul hnW hnormRef (norm_nonneg _) (by positivity)).trans hsmall
  refine ⟨href,?_⟩
  have h := pairedFinitePencilLoss_le_of_small_reference inclusive weight reference changeOp hpos hunit href hchange hl hgap
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hnW]) ENNReal.toReal_nonneg) hl.le)

end Reference
end HighDimPolya

end
end

/-! ## Physical Joint Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem physicalCenter_joint_bound {d : ℕ} (hd : 0<d) {lower threshold : ℝ}
    (hl : 0<lower) (hlt : lower≤threshold) (hdim : 4*(1+4/lower)≤(d:ℝ))
    (width : Fin d → ℝ) (hw : ∀ coord,0<width coord) (sign : Bool)
    (f : Ambient d × ℝ → ℝ)
    (hi : Integrable f ((pairedCoordinateIndependentLaw width).prod (pairedCoordinateLaw 1)))
    {B : ℝ}
    (hb : ∀ x : ℝ, |physicalCenterRealGamma d sign x| * (1+4/threshold)≤1/2 →
      (∫ r,f (r,x) ∂pairedCoordinateIndependentLaw width) ≤ B) :
    (∫ p,f p ∂(pairedCoordinateIndependentLaw width).prod (pairedCoordinateLaw 1)) ≤ B := by
  let : IsProbabilityMeasure (pairedCoordinateIndependentLaw width) :=
    pairedCoordinateIndependentLaw_isProbability width hw
  let : IsProbabilityMeasure (pairedCoordinateLaw 1) :=
    pairedCoordinateLaw_isProbability (by norm_num : (0:ℝ)<1)
  have h := ae_physicalCenterProduct_parameters hd hl hlt hdim width hw sign
  rw [integral_prod_symm _ hi]
  refine (integral_mono_ae hi.integral_prod_right (integrable_const B) ?_).trans (by simp)
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h)]
    with x hx
  exact hb x hx.exists.choose_spec.1

theorem physicalCenter_joint_row_integrable {d K : ℕ} {support : Set (Ambient d)}
    {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
    [FiniteDimensional ℂ work]
    (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (t R threshold : ℝ) (retained : Fin K → Fin d) (M : ℕ)
    (width : Fin d → ℝ) (hw : ∀ coord,0<width coord) (sign : Bool)
    (reference changeOp : work →L[ℂ] work) (href : IsSelfAdjoint reference)
    (hchange : IsSelfAdjoint changeOp) (inclusive : Bool) (level : ℝ) :
    let weight := fun p : Ambient d × ℝ => physicalShiftSection V ((d:ℝ)/2) t R threshold
      (physicalCenterRealGamma d sign p.2) retained M width p.1
    let hweight := fun p : Ambient d × ℝ => physicalShiftSection_isSelfAdjoint V ((d:ℝ)/2) t R threshold
      (physicalCenterRealGamma d sign p.2) retained M width p.1
    Integrable (fun p => pairedFinitePencilAbsDifference inclusive (reference+changeOp) reference
      (href.add hchange) href level (weight p) (hweight p))
      ((pairedCoordinateIndependentLaw width).prod (pairedCoordinateLaw 1)) := by
  let : IsProbabilityMeasure (pairedCoordinateIndependentLaw width) :=
    pairedCoordinateIndependentLaw_isProbability width hw
  let : IsProbabilityMeasure (pairedCoordinateLaw 1) :=
    pairedCoordinateLaw_isProbability (by norm_num : (0:ℝ)<1)
  intro weight hweight
  apply integrable_pairedFinitePencilAbsDifference _ _ _ _ _ _ _ weight _ hweight
  exact physicalShiftSection_param_stronglyMeasurable V _ _ _ _ retained M width (fun i => (hw i).le)
    (fun p : Ambient d × ℝ => physicalCenterRealGamma d sign p.2) Prod.fst
    ((show Continuous (physicalCenterRealGamma d sign) by unfold physicalCenterRealGamma; fun_prop).measurable.comp
      measurable_snd) measurable_fst

theorem physicalCenter_joint_tail_bound {d K : ℕ} {support : Set (Ambient d)}
    {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
    [FiniteDimensional ℂ work]
    (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
    (t R threshold : ℝ) (retained : Fin K → Fin d) (M : ℕ)
    (width : Fin d → ℝ) (hw : ∀ coord,0<width coord) (sign : Bool)
    (reference changeOp : work →L[ℂ] work) (href : IsSelfAdjoint reference)
    (hchange : IsSelfAdjoint changeOp) (inclusive : Bool) {level : ℝ}
    (hl : 0<level) (ht : 0<threshold) (hM : 2≤M)
    (hsmall : (6*Real.exp 8)*‖reference‖≤level/2)
    (p : Ambient d × ℝ)
    (hg : |physicalCenterRealGamma d sign p.2| * (1+4/threshold)≤1/2)
    (hr : p.1∈allowedFrequencyShifts width) :
    let weight := fun p : Ambient d × ℝ => physicalShiftSection V ((d:ℝ)/2) t R threshold
      (physicalCenterRealGamma d sign p.2) retained M width p.1
    let hweight := fun p : Ambient d × ℝ => physicalShiftSection_isSelfAdjoint V ((d:ℝ)/2) t R threshold
      (physicalCenterRealGamma d sign p.2) retained M width p.1
    pairedFinitePencilAbsDifference inclusive (reference+changeOp) reference
      (href.add hchange) href level (weight p) (hweight p) ≤
      (12*Real.exp 8)*(extendedTraceNorm changeOp).toReal/level := by
  intro weight hweight
  let gamma := physicalCenterRealGamma d sign p.2
  let hwidth := fun i => (hw i).le
  let W := physicalShiftFullWeight support ((d:ℝ)/2) t R ht gamma hg retained hM width hwidth p.1 hr
  have hew : isometricCompression V W=weight p :=
    physicalShiftFullWeight_compression_eq_section support ((d:ℝ)/2) t R ht gamma hg retained hM width hwidth p.1 hr V
  have hnW : ‖weight p‖≤6*Real.exp 8 := by
    rw [← hew]
    exact (norm_isometricCompression_le_operator V W).trans
      (physicalShiftFullWeight_norm_le support ((d:ℝ)/2) t R ht gamma hg retained hM width hwidth p.1 hr)
  obtain ⟨hpos,hunit⟩ := physicalShiftSection_positive_unit_of_allowed V ((d:ℝ)/2) t R ht gamma hg
    retained hM width hwidth p.1 hr
  have hgap := (mul_le_mul_of_nonneg_right hnW (norm_nonneg reference)).trans hsmall
  have h := pairedFinitePencilLoss_le_of_small_reference inclusive (weight p) reference changeOp hpos hunit href hchange hl hgap
  exact h.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith only [hnW]) ENNReal.toReal_nonneg) hl.le)

end HighDimPolya

end
end

/-! ## Primary Retained Coordinate Count Cost -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem exists_primaryGrafted_regular_retained_count_average (t : ℝ) :
    ∃ C ≥ 0, ∀ {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ) (ρ : ℝ)
      (hρ : 0 < ρ) (_ : ρ ≤ 1/200) (retained : Fin K → Fin d) (masks : List (SourceCellMask K))
      (leaf : PrimaryGraftedLeaf coords count J₂ ρ hρ retained masks) (label : PrimaryGlobalLabel)
      (_ : primaryGlobalLeafCode coords count ρ hρ 0 leaf.1=some label) (_ : label.2.1<count)
      (_ : ∀ (pre suffix : List (Fin d)) (axis : Fin d), coords=pre++axis::suffix →
         label.1.1=pre.length → axis∈range retained)
      (az : ℝ), 0 < az → az ≤ 1/1000 →
      let support := primaryGraftedOutputSupport coords count J₂ ρ hρ retained masks leaf
      let width := primaryPairedManuscriptWidths coords retained az
      ∀ (E R : ℝ) {threshold : ℝ}, 0<threshold → ∀ γ : ℝ, |γ| * (1+4/threshold)≤1/2 →
        ∀ {M : ℕ}, 2≤M →
        ∀ {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work]
          [CompleteSpace work] [FiniteDimensional ℂ work]
          (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
          (reference : work →L[ℂ] work) (href : IsSelfAdjoint reference)
          (changeOp : work →L[ℂ] work) (hchange : IsSelfAdjoint changeOp) (inclusive : Bool)
          {level : ℝ}, 0 < level →
          let law := pairedCoordinateIndependentLaw width
          let weight := physicalShiftSection V E t R threshold γ retained M width
          let hweight := physicalShiftSection_isSelfAdjoint V E t R threshold γ retained M width
          let loss := fun point => pairedFinitePencilAbsDifference inclusive (reference+changeOp) reference
            (href.add hchange) href level (weight point) (hweight point)
          Integrable loss law ∧
            (∫ point,loss point ∂law) ≤ C*(1+(label.2.1:ℝ))^6*(extendedTraceNorm changeOp).toReal/(level*az) := by
  obtain ⟨B,D,hB,hD,hbound⟩ := exists_physical_single_coordinate_count_average_bound
  obtain ⟨P,hP,hpolynomial⟩ := exists_primaryCoordinate_rectangleCost_invWidth_bound t hB hD
  refine ⟨4*P,by positivity,?_⟩
  intro d K coords count J₂ ρ hρ hρsmall retained masks leaf label hcode hn hz az haz hazSmall support width
    E R threshold ht γ hγ M hM work _ _ _ _ V reference href changeOp hchange inclusive level hl law weight hweight loss
  obtain ⟨pre,axis,suffix,hshape,hindex,hband⟩ :=
    primaryGraftedRegular_signedBand coords count J₂ ρ hρ hρsmall retained masks leaf label hcode hn
  have hw (coord : Fin d) : 0 < width coord := primaryPairedManuscriptWidths_pos coords retained (az := az) haz coord
  have hwa : width axis = az := by
    obtain ⟨idx,haxis⟩ := hz pre suffix axis hshape hindex
    rw [← haxis]
    exact primaryPairedManuscriptWidths_retained coords retained az idx
  have hlo : width axis < (label.2.1:ℝ)+1/20 := by
    rw [hwa]
    linarith only [hazSmall,Nat.cast_nonneg (α := ℝ) label.2.1]
  have hs := primaryGraftedOutputSupport_measurable coords count J₂ ρ hρ retained masks leaf
  let height := directionalStripHeight (physicalSingleCoordinateDirection axis label.1.2 (width axis))
    (width axis*((label.2.1:ℝ)+2+width axis))/2
  let rate := directionalSectorRate t (width axis*((label.2.1:ℝ)+1/20-width axis))
  have hp : physicalSingleCoordinateRectangleCost B D height/rate ≤ P*(1+(label.2.1:ℝ))^6/az := by
    rw [← hwa]
    exact hpolynomial axis label.1.2 label.2.1 (width axis) (hw axis) (hwa.le.trans hazSmall)
  obtain ⟨hi,havg⟩ := hbound hs axis label.1.2 width hw hlo hband E t R ht γ hγ retained hM
    V reference href changeOp hchange inclusive hl
  refine ⟨hi,havg.trans ?_⟩
  calc
    _ = (4*(extendedTraceNorm changeOp).toReal/level) *
        (physicalSingleCoordinateRectangleCost B D height/rate) := by
      change (4*(extendedTraceNorm changeOp).toReal/(level*rate))*physicalSingleCoordinateRectangleCost B D height = _
      ring
    _ ≤ (4*(extendedTraceNorm changeOp).toReal/level)*(P*(1+(label.2.1:ℝ))^6/az) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = _ := by ring

end HighDimPolya

end
end

/-! ## Primary Grafted Center Geometry -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7900000

private theorem sum_coordinate_sq_le_of_quarter {ι : Type*} [Fintype ι] (value : ι→ℝ)
    (h : ∀ index, |value index|≤1/4) :
    (∑ index, value index^2)≤(Fintype.card ι:ℝ)/16 := by
  calc
    _ ≤ ∑ _index : ι, (1/4:ℝ)^2 := by
      apply Finset.sum_le_sum
      intro index _
      rw [← sq_abs (value index)]
      exact pow_le_pow_left₀ (abs_nonneg _) (h index) 2
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring

theorem primaryGraftedCenter_profile_lower {d K : ℕ} (hK : 0<K)
    (coords : List (Fin d)) (hnd : coords.Nodup) (hlen : coords.length=d) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (retained : Fin K → Fin d) (masks : List (SourceCellMask K))
    (leaf : PrimaryGraftedLeaf coords count J₂ ρ hρ retained masks)
    (hcode : primaryGlobalLeafCode coords count ρ hρ 0 leaf.1=none)
    (t R : ℝ) (hR : R^2=(K:ℝ)/2) (width : Fin d → ℝ) (hw : ∀ coord, width coord≤1/10)
    (r : Ambient d) (hr : r∈allowedFrequencyShifts width) {ξ : Ambient d}
    (hξ : ξ∈primaryGraftedOutputSupport coords count J₂ ρ hρ retained masks leaf) :
    gradientLiftWeight R retained ξ≤1 ∧
      profileSlope t*(d:ℝ)/4 ≤ liftedTrialSymbol ((d:ℝ)/2) t R retained r ξ := by
  let T := primaryGlobalFlatTree coords count ρ hρ
  let G := primaryCellGraft coords count J₂ ρ hρ retained masks
  have hout : T.fromOne.program.evaluate.output ξ (T.fromOne.leaves leaf.1) ≠ 0 := by
    change (T.bind G).fromOne.program.evaluate.output ξ (T.graftOutputEquiv G leaf)≠0 at hξ
    rw [T.graftOutputEquiv_weight G leaf.1 leaf.2] at hξ
    exact (mul_ne_zero_iff.mp hξ).1
  have hcard : coords.toFinset.card = Fintype.card (Fin d) := by
    rw [List.toFinset_card_of_nodup hnd,hlen,Fintype.card_fin]
  have hcover (coord : Fin d) : coord∈coords :=
    List.mem_toFinset.mp (by rw [coords.toFinset.eq_univ_of_card hcard]; exact Finset.mem_univ _)
  have hcenter (coord : Fin d) : |ξ coord|≤3/40 := by
    have h := primaryGlobalCenter_support coords count ρ hρ leaf.1 hcode ξ hout coord (hcover coord)
    linarith only [h,hρ]
  have hshift (coord : Fin d) : |(ξ+r) coord|≤1/4 := by
    rw [PiLp.add_apply]
    have h := (abs_add_le (ξ coord) (r coord)).trans (add_le_add (hcenter coord) ((hr coord).trans (hw coord)))
    linarith only [h]
  have hnorm : ‖ξ+r‖^2≤(d:ℝ)/16 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs,sq_abs]
    simpa only [Fintype.card_fin] using sum_coordinate_sq_le_of_quarter (fun coord => (ξ+r) coord) hshift
  have hB : gradientLiftWeight R retained ξ≤1 := by
    have hK' : 0<(K:ℝ) := by exact_mod_cast hK
    have hsq (idx : Fin K) : |⟪ξ,coordinate (retained idx)⟫_ℝ|≤1/4 := by
      rw [inner_primary_axis]
      exact (hcenter (retained idx)).trans (by norm_num)
    have hsum : ∑ idx : Fin K, ⟪ξ,coordinate (retained idx)⟫_ℝ^2 ≤ (K:ℝ)/16 := by
      simpa only [Fintype.card_fin] using sum_coordinate_sq_le_of_quarter _ hsq
    unfold gradientLiftWeight
    rw [hR,show (2:ℝ)*((K:ℝ)/2)=K by ring]
    have hh : (∑ idx : Fin K, ⟪ξ,coordinate (retained idx)⟫_ℝ^2)/(K:ℝ) ≤ 1/16 :=
      (div_le_iff₀ hK').2 (by linarith only [hsum])
    linarith only [hh]
  refine ⟨hB,?_⟩
  let B := (⟨gradientLiftWeight R retained ξ,gradientLiftWeight_pos R retained ξ⟩ : {b : ℝ // 0<b})
  let s := ‖ξ+r‖^2-(d:ℝ)/2
  let q := liftedTrialSymbol ((d:ℝ)/2) t R retained r ξ
  have hb : B.val≤1 := hB
  have hq : 0<q := liftedTrialSymbol_pos _ _ _ _ _ _
  have hs : (d:ℝ)/4≤-s := by dsimp only [s]; linarith only [hnorm,Nat.cast_nonneg (α := ℝ) d]
  have ht := liftedProfile_tangent t B s
  have ht' : profileSlope t*(-s)≤B.val*(q-profile t) := by
    change -profileSlope t*s ≤ B.val*(q-profile t) at ht
    simpa only [mul_neg,neg_mul] using ht
  have htop : B.val*(q-profile t)≤q :=
    (mul_le_mul_of_nonneg_left (sub_le_self _ (profile_pos t).le) B.property.le).trans
      (mul_le_of_le_one_left hq.le hb)
  have h := (mul_le_mul_of_nonneg_left hs (profileSlope_pos t).le).trans (ht'.trans htop)
  calc
    _ = profileSlope t*((d:ℝ)/4) := by ring
    _ ≤ _ := h

theorem exists_primaryGraftedCenter_profile_large (t upperThreshold : ℝ) :
    ∃ d₀ ≥ 8, ∀ {d K : ℕ}, d₀≤d → 0<K →
      ∀ (coords : List (Fin d)), coords.Nodup → coords.length=d → ∀ (count J₂ : ℕ) (ρ : ℝ)
        (hρ : 0<ρ) (retained : Fin K → Fin d) (masks : List (SourceCellMask K))
        (leaf : PrimaryGraftedLeaf coords count J₂ ρ hρ retained masks),
        primaryGlobalLeafCode coords count ρ hρ 0 leaf.1=none →
        ∀ (R : ℝ), R^2=(K:ℝ)/2 → ∀ (width : Fin d → ℝ), (∀ coord, width coord≤1/10) →
        ∀ r∈allowedFrequencyShifts width, ∀ threshold≤upperThreshold,
          ∀ ξ∈primaryGraftedOutputSupport coords count J₂ ρ hρ retained masks leaf,
            1≤liftedTrialSymbol ((d:ℝ)/2) t R retained r ξ ∧
            2*threshold≤liftedTrialSymbol ((d:ℝ)/2) t R retained r ξ ∧
            gradientLiftWeight R retained ξ≤1 := by
  obtain ⟨cut, hcut⟩ := exists_nat_gt (4*max 1 (2*upperThreshold)/profileSlope t)
  refine ⟨max cut 8,le_max_right _ _,?_⟩
  intro d K hd hK coords hnd hlen count J₂ ρ hρ retained masks leaf hcode R hR width hw r hr threshold ht ξ hξ
  obtain ⟨hB,hq⟩ :=
    primaryGraftedCenter_profile_lower hK coords hnd hlen count J₂ ρ hρ retained masks leaf hcode t R hR width hw r hr hξ
  have hcut' : (cut:ℝ)≤d := by exact_mod_cast ((le_max_left cut 8).trans hd)
  have h := (div_lt_iff₀ (profileSlope_pos t)).1 (hcut.trans_le hcut')
  have hq' : max 1 (2*upperThreshold)≤liftedTrialSymbol ((d:ℝ)/2) t R retained r ξ := by
    linarith only [h,hq]
  exact ⟨(le_max_left _ _).trans hq', (by linarith only [ht] : 2*threshold≤2*upperThreshold).trans
    ((le_max_right _ _).trans hq'),hB⟩

end HighDimPolya

end
end

/-! ## Physical Center Count Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Filter Set
open scoped Classical Complex ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9700000

private theorem center_loss_eq_of_weight {work : Type*}
    [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work] [FiniteDimensional ℂ work]
    (inclusive : Bool) (left right : work →L[ℂ] work) (hl : IsSelfAdjoint left) (hr : IsSelfAdjoint right)
    (level : ℝ) {first second : work →L[ℂ] work} (hf : IsSelfAdjoint first) (hs : IsSelfAdjoint second)
    (he : first=second) :
    pairedFinitePencilAbsDifference inclusive left right hl hr level first hf =
      pairedFinitePencilAbsDifference inclusive left right hl hr level second hs := by
  subst second
  rfl

theorem exists_physicalCenter_count_average_bound :
    ∃ C ≥ 0, ∀ {d K : ℕ} (_hd : 8≤d) {support : Set (Ambient d)}
      (_hs : MeasurableSet support) (E t R : ℝ) {threshold : ℝ}, 0<threshold →
      ∀ (retained : Fin K → Fin d) {M : ℕ}, 2≤M →
      ∀ (width : Fin d → ℝ), (∀ coord,0≤width coord) →
      ∀ r∈allowedFrequencyShifts width, ∀ (sign : Bool),
        (∀ ξ∈support, 1≤liftedTrialSymbol E t R retained r ξ ∧
          2*threshold≤liftedTrialSymbol E t R retained r ξ ∧ gradientLiftWeight R retained ξ≤1) →
        ∀ {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
          [FiniteDimensional ℂ work]
          (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
          (reference : work →L[ℂ] work) (href : IsSelfAdjoint reference)
          (changeOp : work →L[ℂ] work) (hchange : IsSelfAdjoint changeOp) (inclusive : Bool)
          {level : ℝ}, 0<level →
          let law := pairedCoordinateLaw 1
          let weight := fun x => physicalShiftSection V E t R threshold (physicalCenterRealGamma d sign x)
            retained M width r
          let hweight := fun x => physicalShiftSection_isSelfAdjoint V E t R threshold
            (physicalCenterRealGamma d sign x) retained M width r
          let loss := fun x => pairedFinitePencilAbsDifference inclusive (reference+changeOp) reference
            (href.add hchange) href level (weight x) (hweight x)
          Integrable loss law ∧ (∫ x,loss x ∂law) ≤ C*(d:ℝ)*(extendedTraceNorm changeOp).toReal/level := by
  let φ := pairedCoordinateDensity 1
  have hφ : ContDiff ℝ ∞ φ := pairedCoordinateDensity_contDiff 1
  have hφc : HasCompactSupport φ := pairedCoordinateDensity_compactSupport (by norm_num : (0:ℝ)<1)
  have hφsupp : tsupport φ ⊆ {x : ℝ | |x|≤1/2} :=
    closure_minimal (fun x hx => (pairedCoordinateDensity_support (by norm_num : (0:ℝ)<1) hx).le)
      (isClosed_le continuous_abs continuous_const)
  obtain ⟨B,hB,hBd⟩ := density_derivatives_bounded hφ hφc
  obtain ⟨D,hD,hDd⟩ := densityVerticalBump_derivative_bounded
  let rectangle := physicalSingleCoordinateRectangleCost B D (1/2)
  have hrectangle : 0≤rectangle := by dsimp only [rectangle,physicalSingleCoordinateRectangleCost]; positivity
  refine ⟨576*rectangle,by positivity,?_⟩
  intro d K hd support hs E t R threshold ht retained M hM width hw r hr sign hcenter work _ _ _ _
    V reference href changeOp hchange inclusive level hl law weight hweight loss
  let : IsProbabilityMeasure law := pairedCoordinateLaw_isProbability (by norm_num : (0:ℝ)<1)
  let interval := Icc (-(3/4):ℝ) (3/4)
  let trim := fun x : ℝ => max (-(3/4):ℝ) (min (3/4) x)
  let rate := 1/(144*(d:ℝ))
  have hd' : 0<(d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hrate : 0<rate := by dsimp only [rate]; positivity
  have htrim (x : ℝ) : trim x∈interval :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have htrimEq (x : ℝ) (hx : x∈interval) : trim x=x := by dsimp only [trim]; rw [min_eq_right hx.2,max_eq_right hx.1]
  have hreal (x : ℝ) (hx : x∈interval) : (x:ℂ)∈physicalCenterAuxiliaryStrip :=
    physicalCenterAuxiliaryStrip_rectangle (Complex.mem_reProdIm.mpr (by
      simpa only [Complex.ofReal_re,Complex.ofReal_im] using
        (show x∈interval ∧ (0:ℝ)∈Icc 0 (1/2) from ⟨hx,le_rfl,by norm_num⟩)))
  obtain ⟨path⟩ := physicalCenterShift_holomorphicPath hd hs E t R ht retained hM width hw r hr sign hcenter
  let U := fun x => path.sectionOperator V (trim x:ℂ)
  have hUeq (x : ℝ) (hx : x∈interval) : U x=path.sectionOperator V (x:ℂ) := by dsimp only [U]; rw [htrimEq x hx]
  have htrimCont : Continuous trim := continuous_const.max (continuous_const.min continuous_id)
  have hUcont : Continuous U := (path.sectionOperator_holomorphic V).continuousOn.comp_continuous
    (Complex.continuous_ofReal.comp htrimCont) (fun x => hreal _ (htrim x))
  have hU : StronglyMeasurable U := hUcont.stronglyMeasurable
  have hData (x : ℝ) := path.finite_pencil_real V reference href (0:work→L[ℂ] work) level
    (hreal (trim x) (htrim x)) (Complex.ofReal_im _)
  have hUpos (x : ℝ) : (U x).IsPositive := (hData x).2.1
  have hUself (x : ℝ) : IsSelfAdjoint (U x) := (hUpos x).isSelfAdjoint
  have hUnit (x : ℝ) : IsUnit (U x) := (hData x).1
  have hInside : ∀ᵐ x ∂law, x∈interval := by
    change ∀ᵐ x ∂(volume.withDensity (fun x => ENNReal.ofReal (φ x))), _
    apply (ae_withDensity_iff hφ.continuous.measurable.ennreal_ofReal).2
    filter_upwards with x hx
    have hne : φ x≠0 := fun he => hx (by rw [he,ENNReal.ofReal_zero])
    have h := abs_lt.mp (pairedCoordinateDensity_support (by norm_num : (0:ℝ)<1) hne)
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have hRegular : ∀ᵐ x ∂law, (U x).IsPositive ∧ IsUnit (U x) ∧
      IsUnit (pairedPhysicalPencil reference level (U x)) := by
    have hAlmost : ∀ᵐ x ∂law, x∈interval → IsUnit (path.sectionPencil V reference level (x:ℂ)) := by
      change ∀ᵐ x ∂(volume.withDensity (fun x => ENNReal.ofReal (φ x))), _
      apply (ae_withDensity_iff hφ.continuous.measurable.ennreal_ofReal).2
      exact (path.sectionPencil_real_ae_regular_on_compact V physicalCenterAuxiliaryStrip_isOpen reference href
        hl hrate isCompact_Icc hreal).mono fun _ hx _ => hx
    filter_upwards [hInside,hAlmost] with x hx hgood
    refine ⟨hUpos x,hUnit x,?_⟩
    rw [hUeq x hx]
    exact hgood hx
  let column := pairedHermitianColumn changeOp hchange
  let basis := (stdOrthonormalBasis ℂ work).toHilbertBasis
  let Z := fun x => pairedPhysicalZ reference column level (U x)
  let F := fun x => finiteOperatorTraceCLM (pairedDampedResponse 1 2 (Z x))
  let cost := (2*(hilbertSchmidtEnergy column basis).toReal/(level*rate))*rectangle
  have hZ (x : ℝ) : IsSelfAdjoint (Z x) :=
    pairedPhysicalZ_isSelfAdjoint reference (U x) href (hUself x) column level
  have hF : Measurable F := (finiteOperatorTraceCLM.continuous.comp_stronglyMeasurable
    (pairedDampedResponse_stronglyMeasurable (pairedPhysicalZ_stronglyMeasurable hU reference column level) 1 2)).measurable
  have hFbound (x : ℝ) : ‖F x‖≤(Module.finrank ℂ work:ℝ)*2 :=
    (finiteOperatorTrace_norm_le_dim_mul _).trans (mul_le_mul_of_nonneg_left
       (pairedPhysicalZ_response_norm_le reference (U x) href (hUself x) column level true (by norm_num))
       (Nat.cast_nonneg _))
  have hFint : Integrable F law :=
    (integrable_const ((Module.finrank ℂ work:ℝ)*2)).mono' hF.aestronglyMeasurable (Eventually.of_forall hFbound)
  have hleft : (-(3/4):ℝ)∉tsupport φ := fun hm => by have hn := hφsupp hm; norm_num at hn
  have hright : (3/4:ℝ)∉tsupport φ := fun hm => by have hn := hφsupp hm; norm_num at hn
  have havg := (path.sectionY_trace_average_bound physicalCenterAuxiliaryStrip_isOpen V reference href
    column basis hl hrate (by norm_num : (0:ℝ)≤2) hφ hB hD hBd hDd (by norm_num) (by norm_num) (by norm_num)
    hleft hright physicalCenterAuxiliaryStrip_rectangle).2
  have hIntegral : (∫ x,F x ∂law) =
      ∫ x in interval,(φ x:ℂ)*LinearMap.trace ℂ work (path.sectionY V reference column level 2 (x:ℂ)).toLinearMap := by
    have hfull : (∫ x,F x ∂law) = ∫ x,φ x • F x := by
      change (∫ x,F x ∂(volume.withDensity fun x => ENNReal.ofReal (φ x))) = _
      rw [integral_withDensity_eq_integral_toReal_smul hφ.continuous.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards with x
      change (ENNReal.ofReal (φ x)).toReal • F x = φ x • F x
      rw [ENNReal.toReal_ofReal (show 0≤φ x from pairedCoordinateDensity_nonneg (by norm_num : (0:ℝ)<1) x)]
    have htrunc : (∫ x in interval,φ x • F x) = ∫ x,φ x • F x := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      have hzero : φ x=0 := by
        by_contra hn
        have hh : |x|≤1/2 := hφsupp (subset_tsupport φ hn)
        have h := abs_le.mp hh
        exact hx ⟨by linarith only [h.1],by linarith only [h.2]⟩
      rw [hzero,zero_smul]
    rw [hfull,← htrunc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    change φ x • finiteOperatorTraceCLM (pairedDampedResponse 1 2
      (pairedPhysicalZ reference column level (U x))) =
      (φ x:ℂ)*LinearMap.trace ℂ work (path.sectionY V reference column level 2 (x:ℂ)).toLinearMap
    rw [hUeq x hx,Complex.real_smul,finiteOperatorTraceCLM_apply]
    rfl
  have hbound : ‖∫ x,F x ∂law‖≤cost := by
    rw [hIntegral]
    simpa only [cost,rectangle,physicalSingleCoordinateRectangleCost,show (3/4:ℝ)-(-(3/4))=3/2 by norm_num,
      mul_assoc] using havg
  let value := fun x => (finiteOperatorTraceCLM (pairedRealFilter 2 (Z x))).re
  have he : value=fun x => -(F x).im := funext fun x =>
    pairedRealFilter_trace_re_eq_neg_im (by norm_num) (Z x) (hZ x)
  have hvalue : Integrable value law := he ▸ hFint.im.neg
  have hvalueBound : (∫ x,value x ∂law)≤cost := by
    have hm : (∫ x,(F x).im ∂law)=(∫ x,F x ∂law).im := integral_im (𝕜 := ℂ) hFint
    rw [he,integral_neg,hm]
    exact (neg_le_abs _).trans ((Complex.abs_im_le_norm _).trans hbound)
  have hcount := integral_abs_pairedFinitePencilCount_le_single_filter law inclusive U hU hUself
    reference changeOp href hchange level hRegular hvalue
  let trimmedLoss := fun x => pairedFinitePencilAbsDifference inclusive (reference+changeOp) reference
    (href.add hchange) href level (U x) (hUself x)
  have hsame : loss =ᵐ[law] trimmedLoss := by
    filter_upwards [hInside] with x hx
    have hw' : U x = weight x := (hUeq x hx).trans (path.sectionOperator_eq_physicalCenterShift V (hreal x hx))
    exact center_loss_eq_of_weight inclusive _ _ _ _ level (hweight x) (hUself x) hw'.symm
  refine ⟨hcount.1.congr hsame.symm, (integral_congr_ae hsame).trans_le (hcount.2.trans ?_)⟩
  calc
    _ ≤ 2*cost := mul_le_mul_of_nonneg_left hvalueBound (by norm_num)
    _ = (4*(hilbertSchmidtEnergy column basis).toReal/(level*rate))*rectangle := by dsimp only [cost]; ring
    _ ≤ (4*(extendedTraceNorm changeOp).toReal/(level*rate))*rectangle :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pairedHermitianColumn_energy_le_traceNorm changeOp hchange basis) (by norm_num))
        (mul_nonneg hl.le hrate.le)) hrectangle
    _ = _ := by dsimp only [rate]; field_simp [hl.ne',hd'.ne']; ring

end HighDimPolya

end
end

/-! ## Primary Grafted Center Count Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

theorem exists_primaryGraftedCenter_count_average (t upperThreshold : ℝ) :
    ∃ C ≥ 0, ∃ d₀ ≥ 8, ∀ {d K : ℕ}, d₀≤d → 0<K →
      ∀ (coords : List (Fin d)), coords.Nodup → coords.length=d →
      ∀ (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (retained : Fin K → Fin d) (masks : List (SourceCellMask K))
        (leaf : PrimaryGraftedLeaf coords count J₂ ρ hρ retained masks),
        primaryGlobalLeafCode coords count ρ hρ 0 leaf.1=none →
        ∀ (R : ℝ), R^2=(K:ℝ)/2 → ∀ (width : Fin d → ℝ), (∀ coord,0<width coord) →
          (∀ coord,width coord≤1/10) →
        ∀ {threshold : ℝ}, 0<threshold → threshold≤upperThreshold → ∀ {M : ℕ}, 2≤M →
        ∀ (sign : Bool),
        let support := primaryGraftedOutputSupport coords count J₂ ρ hρ retained masks leaf
        ∀ {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
          [FiniteDimensional ℂ work]
          (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
          (reference : work →L[ℂ] work) (href : IsSelfAdjoint reference)
          (changeOp : work →L[ℂ] work) (hchange : IsSelfAdjoint changeOp) (inclusive : Bool)
          {level : ℝ}, 0<level →
          let lawR := pairedCoordinateIndependentLaw width
          let lawX := pairedCoordinateLaw 1
          let law := lawR.prod lawX
          let weight := fun p : Ambient d × ℝ => physicalShiftSection V ((d:ℝ)/2) t R threshold
            (physicalCenterRealGamma d sign p.2) retained M width p.1
          let hweight := fun p : Ambient d × ℝ => physicalShiftSection_isSelfAdjoint V ((d:ℝ)/2) t R threshold
            (physicalCenterRealGamma d sign p.2) retained M width p.1
          let loss := fun p => pairedFinitePencilAbsDifference inclusive (reference+changeOp) reference
            (href.add hchange) href level (weight p) (hweight p)
          Integrable loss law ∧ (∫ p,loss p ∂law) ≤ C*(d:ℝ)*(extendedTraceNorm changeOp).toReal/level := by
  obtain ⟨C,hC,hcount⟩ := exists_physicalCenter_count_average_bound
  obtain ⟨d₀,hd₀,hlarge⟩ := exists_primaryGraftedCenter_profile_large t upperThreshold
  refine ⟨C,hC,d₀,hd₀,?_⟩
  intro d K hd hK coords hnd hlen count J₂ ρ hρ retained masks leaf hcode R hR width hw hsmall threshold ht hupper
    M hM sign support work _ _ _ _ V reference href changeOp hchange inclusive level hl lawR lawX law weight hweight loss
  let : IsProbabilityMeasure lawR := pairedCoordinateIndependentLaw_isProbability width hw
  let : IsProbabilityMeasure lawX := pairedCoordinateLaw_isProbability (by norm_num : (0:ℝ)<1)
  let : IsProbabilityMeasure law := inferInstanceAs (IsProbabilityMeasure (lawR.prod lawX))
  have hgamma : Measurable (fun p : Ambient d × ℝ => physicalCenterRealGamma d sign p.2) :=
    (show Continuous (physicalCenterRealGamma d sign) by unfold physicalCenterRealGamma; fun_prop).measurable.comp
      measurable_snd
  have hweightMeas : StronglyMeasurable weight :=
    physicalShiftSection_param_stronglyMeasurable V ((d:ℝ)/2) t R threshold retained M width
      (fun coord => (hw coord).le) _ Prod.fst hgamma measurable_fst
  have hi : Integrable loss law := by
    have hleft := integrable_pairedFinitePencilCount law inclusive (reference+changeOp) (href.add hchange) level
      hweightMeas hweight
    have hright := integrable_pairedFinitePencilCount law inclusive reference href level hweightMeas hweight
    exact (hleft.sub hright).abs
  refine ⟨hi,?_⟩
  have hpoint : ∀ᵐ r ∂lawR, (∫ x,loss (r,x) ∂lawX) ≤ C*(d:ℝ)*(extendedTraceNorm changeOp).toReal/level := by
    filter_upwards [ae_pairedCoordinateIndependentLaw_allowed width hw] with r hr
    have hdata := hlarge hd hK coords hnd hlen count J₂ ρ hρ retained masks leaf hcode R hR width hsmall
      r hr threshold hupper
    exact (hcount (hd₀.trans hd) (primaryGraftedOutputSupport_measurable coords count J₂ ρ hρ retained masks leaf)
      ((d:ℝ)/2) t R ht retained hM width (fun coord => (hw coord).le)
      r hr sign hdata V reference href changeOp hchange inclusive hl).2
  rw [show law=lawR.prod lawX from rfl,integral_prod loss hi]
  have h := integral_mono_ae hi.integral_prod_left (integrable_const _) hpoint
  simpa only [integral_const,probReal_univ,one_smul] using h

end HighDimPolya

end
end

/-! ## Primary Joint Row Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 250000

/-- The same charge on the joint law covers central, terminal, ordinary and retained
rows. Its constant is chosen before the angular net and the retained width. -/
theorem exists_primaryJointRowAverage (t upperThreshold : ℝ) :
    ∃ C ≥ 0, ∃ d₀ ≥ 8, ∀ {d K : ℕ}, d₀≤d → 0<K →
      ∀ (coords : List (Fin d)), coords.Nodup → coords.length=d →
      ∀ (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ), ρ≤1/200 →
      ∀ (retained : Fin K → Fin d),
        (∀ (pre suffix : List (Fin d)) (axis : Fin d), coords=pre++axis::suffix →
          (axis∈range retained ↔ d-K≤pre.length)) →
      ∀ (masks : List (SourceCellMask K)) (leaf : PrimaryGraftedLeaf coords count J₂ ρ hρ retained masks)
        (R : ℝ), R^2=(K:ℝ)/2 → ∀ (az : ℝ), 0<az → az≤1/1000 → az⁻¹≤(d:ℝ) →
      ∀ {lower threshold : ℝ}, 0<lower → lower≤threshold → 4*(1+4/lower)≤(d:ℝ) →
        threshold≤upperThreshold → ∀ {M : ℕ}, 2≤M → ∀ (sign : Bool),
      let support := primaryGraftedOutputSupport coords count J₂ ρ hρ retained masks leaf
      let code := primaryGlobalLeafCode coords count ρ hρ 0 leaf.1
      let width := primaryPairedManuscriptWidths coords retained az
      ∀ {work : Type*} [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]
        [FiniteDimensional ℂ work]
        (V : work →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict support))
        (reference : work →L[ℂ] work) (href : IsSelfAdjoint reference)
        (changeOp : work →L[ℂ] work) (hchange : IsSelfAdjoint changeOp) (inclusive : Bool)
        {level : ℝ}, 0<level →
        (∀ label : PrimaryGlobalLabel, code=some label → label.2.1=count →
          (6*Real.exp 8)*‖reference‖≤level/2) →
        let law := (pairedCoordinateIndependentLaw width).prod (pairedCoordinateLaw 1)
        let weight := fun p : Ambient d × ℝ => physicalShiftSection V ((d:ℝ)/2) t R threshold
          (physicalCenterRealGamma d sign p.2) retained M width p.1
        let hweight := fun p : Ambient d × ℝ => physicalShiftSection_isSelfAdjoint V ((d:ℝ)/2) t R threshold
          (physicalCenterRealGamma d sign p.2) retained M width p.1
        let loss := fun p => pairedFinitePencilAbsDifference inclusive (reference+changeOp) reference
          (href.add hchange) href level (weight p) (hweight p)
        (∫ p,loss p ∂law) ≤ C/level*primaryJointChargeFactor d K count code*(extendedTraceNorm changeOp).toReal := by
  obtain ⟨Y,hY,hy⟩ := exists_primaryGrafted_regular_y_count_average t
  obtain ⟨Z,hZ,hz⟩ := exists_primaryGrafted_regular_retained_count_average t
  obtain ⟨B,hB,d₀,h₀,hb⟩ := exists_primaryGraftedCenter_count_average t upperThreshold
  let C := Y+Z+B+12*Real.exp 8
  have hT : 0≤12*Real.exp 8 := by positivity
  refine ⟨C,by unfold C; positivity,d₀,h₀,?_⟩
  intro d K hd hK coords hnd hlen count J₂ ρ hρ hρ' retained haxes masks leaf R hR az ha ha' had
    lower threshold hlo hlt hdim htu M hM sign support code width work _ _ _ _ V reference href changeOp
    hchange inclusive level hl htail law weight hweight loss
  have hd' : 0<d := by omega
  have ht := hlo.trans_le hlt
  have hw : ∀ i,0<width i := primaryPairedManuscriptWidths_pos coords retained ha
  let : IsProbabilityMeasure (pairedCoordinateIndependentLaw width) :=
    pairedCoordinateIndependentLaw_isProbability width hw
  let : IsProbabilityMeasure (pairedCoordinateLaw 1) :=
    pairedCoordinateLaw_isProbability (by norm_num : (0:ℝ)<1)
  have hi : Integrable loss law := physicalCenter_joint_row_integrable V t R threshold retained M width hw sign
    reference changeOp href hchange inclusive level
  have hnorm : 0≤(extendedTraceNorm changeOp).toReal := ENNReal.toReal_nonneg
  cases he : code with
  | none =>
    have h := hb hd hK coords hnd hlen count J₂ ρ hρ retained masks leaf he R hR width hw
      (primaryPairedManuscriptWidths_bound coords retained (by norm_num) (ha'.trans (by norm_num)))
      ht htu hM sign V reference href changeOp hchange inclusive hl
    exact h.2.trans (primaryJointCharge_le (by positivity) (primaryJointChargeFactor_center d K count)
      hB (by unfold C; linarith) hnorm hl)
  | some label =>
    have hn := primaryGlobalLeaf_band_le coords count ρ hρ leaf.1 label he
    rcases hn.eq_or_lt with heq | hreg
    · have hp := ae_physicalCenterProduct_parameters hd' hlo hlt hdim width hw sign
      have hpoint : ∀ᵐ p ∂law, loss p ≤ (12*Real.exp 8)*(extendedTraceNorm changeOp).toReal/level := by
        filter_upwards [hp] with p h
        exact physicalCenter_joint_tail_bound V t R threshold retained M width hw sign reference changeOp
          href hchange inclusive hl ht hM (htail label he heq) p h.1 h.2
      have h := integral_mono_ae hi (integrable_const _) hpoint
      rw [integral_const,probReal_univ,one_smul] at h
      refine h.trans ?_
      simpa only [mul_one] using primaryJointCharge_le zero_le_one
        (primaryJointChargeFactor_basic d K count (some label)) hT (show 12*Real.exp 8≤C by unfold C; linarith) hnorm hl
    apply physicalCenter_joint_bound hd' hlo hlt hdim width hw sign loss hi
    intro x hx
    by_cases hpos : d-K≤label.1.1
    · have h := hz coords count J₂ ρ hρ hρ' retained masks leaf label he hreg
        (fun pre suffix axis h e => (haxes pre suffix axis h).2 (e ▸ hpos)) az ha ha' ((d:ℝ)/2) R ht
        _ hx hM V reference href changeOp hchange inclusive hl
      refine h.2.trans ?_
      rw [show Z*(1+(label.2.1:ℝ))^6*(extendedTraceNorm changeOp).toReal/(level*az) =
        Z*((1+(label.2.1:ℝ))^6/az)*(extendedTraceNorm changeOp).toReal/level by ring]
      exact primaryJointCharge_le (by positivity) (primaryJointChargeFactor_z d K count label hpos ha had)
        hZ (by unfold C; linarith) hnorm hl
    · have h := hy coords hnd count J₂ ρ hρ hρ' retained masks leaf label he hreg
        (fun pre suffix axis h e mem => hpos (e.symm ▸ (haxes pre suffix axis h).1 mem)) az ha ((d:ℝ)/2) R ht
        _ hx hM V reference href changeOp hchange inclusive hl
      exact h.2.trans (primaryJointCharge_le (by positivity) (primaryJointChargeFactor_y d K count label)
        hY (by unfold C; linarith) hnorm hl)

end HighDimPolya

end
end
