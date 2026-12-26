/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Frame.Cyclic
public import HighDimPolya.Pairing.Aggregation
import Mathlib.Tactic

/-! # Localized traces on the grafted partition -/

/-! ## Flat Domain Signed Energy -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

namespace FlatPartitionSystem
variable {d K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  (P : FlatPartitionSystem d ι)

theorem domainSignedKernel_measurable {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (b : Ambient d → ℝ) (hb : Measurable b)
    (R : ℝ) (e : Fin K → Fin d) (i j : ι) :
    Measurable (fun z : Ambient d × Ambient d => P.domainSignedKernel Ω b R e i j z.1 z.2) := by
  have hout (l : ι) : Measurable (fun x => b x*P.output x l) := hb.mul (P.output_measurable l)
  have hdot : Measurable (fun z : Ambient d × Ambient d => P.rowDotDefect i j z.1 z.2) :=
    (Finset.measurable_sum _ fun l _ =>
      ((P.rotation_measurable i l).comp measurable_fst).mul
        ((P.rotation_measurable j l).comp measurable_snd)).sub measurable_const
  have hdir := (continuous_gradientLiftDirection R e).measurable
  have hinner : Measurable (fun z : Ambient d × Ambient d =>
      ⟪gradientLiftDirection R e z.1,gradientLiftDirection R e z.2⟫_ℂ) :=
    (hdir.comp measurable_fst).inner (hdir.comp measurable_snd)
  unfold domainSignedKernel
  exact ((((Complex.continuous_ofReal.measurable.comp
    (((hout i).comp measurable_fst).mul ((hout j).comp measurable_snd))).mul
      (Complex.continuous_ofReal.measurable.comp hdot)).mul hinner).mul
        ((domainFourierIndicator_continuous hΩ hf).measurable.comp (by fun_prop)))

theorem signedBlock_domain_energy_le {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω)
    (hf : volume Ω < ⊤) (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (hbmeas : Measurable b) (R : ℝ) (hR : R ≠ 0) (e : Fin K → Fin d) (i j : ι)
    {κ : Type*} (basis : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure d)))
    (hfin : (∫⁻ ξ,∫⁻ η,ENNReal.ofReal (‖P.domainSignedKernel Ω b R e i j ξ η‖^2)
      ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d) < ⊤) :
    hilbertSchmidtEnergy (P.signedBlock (domainPositionData hΩ hf) b hb R hR e i j) basis ≤
      ∫⁻ ξ,∫⁻ η,ENNReal.ofReal (‖P.domainSignedKernel Ω b R e i j ξ η‖^2)
        ∂angularFrequencyMeasure d ∂angularFrequencyMeasure d := by
  let μ := angularFrequencyMeasure d
  let kernel := fun z : Ambient d × Ambient d => P.domainSignedKernel Ω b R e i j z.1 z.2
  have hm : Measurable kernel := P.domainSignedKernel_measurable hΩ hf b hbmeas R e i j
  have ht := lintegral_prod (μ := μ) (ν := μ) (fun z => ENNReal.ofReal (‖kernel z‖^2))
    (hm.norm.pow_const 2).ennreal_ofReal.aemeasurable
  have hk : MemLp kernel 2 (μ.prod μ) := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    refine ⟨hm.norm.pow_const 2 |>.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => sq_nonneg _),ht]
    exact hfin
  rw [← ht]
  exact hilbertSchmidtEnergy_le_pairedL2Kernel _ basis basis kernel hk
    (fun u v => P.signedBlock_domain_kernel hΩ hf b hb R hR e i j u v)

end FlatPartitionSystem

theorem sourceActualPartitionBlock_domain_energy_projection_le {n K N k : ℕ} {κ : Type*}
    (hK : 1 ≤ K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 32*shiftMajorantLiftExponent t M ≤ (K:ℝ))
    (hd : 4*K*(K+3) ≤ (n+K)+1) (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ i,0≤a i) (S : ℝ) (hS : 0<S) (hsum : ∑ i,a i≤S)
    {Ω : Set (Ambient ((n+K)+1))} (hΩ : MeasurableSet Ω) (hp : 0<volume Ω) (hf : volume Ω<⊤)
    (p : FlatSplitProgram ((n+K)+1) N) (i j : FlatPartitionIndex N)
    (proj : Fin k → Fin ((n+K)+1)) (hproj : Function.Injective proj) (B : ℝ) (hB : 0≤B)
    (hrow : ∀ ξ η,p.evaluate.rowDistanceSq j ξ η≤B*(∑ l,((η-ξ) (proj l))^2))
    (basis : HilbertBasis κ ℂ (Lp ℂ 2 (angularFrequencyMeasure ((n+K)+1)))) :
    let hs : 16*shiftMajorantLiftExponent t M≤(K:ℝ) :=
      le_trans (by nlinarith only [shiftMajorantLiftExponent_nonneg t M]) hscale
    hilbertSchmidtEnergy
      (sourceActualPartitionBlock hK t R M hR hs hd e he a ha S hS hsum
        p (domainPositionData hΩ hf) i j) basis ≤
      ENNReal.ofReal (B*(radialWeylDensity ((n+K)+1)*sourceShiftMidpointConstant t M S*realVolume Ω*
        (∫ v,coordinateGaussianProjection (3/32) proj v ∂fourierIntensityMeasure Ω))) := by
  dsimp only
  have hd' : 4*K*(K+2) ≤ (n+K)+1 := le_trans (Nat.mul_le_mul_left _ (by omega)) hd
  have hb := sourceShift_domainSignedKernel_sq_integral_of_rowDistance
    p.evaluate i j hK t R M hR hscale hd' e he a ha S hS hsum hΩ hp hf proj hproj B hB hrow
  dsimp only at hb
  have hfin := hb.trans_lt ENNReal.ofReal_lt_top
  unfold sourceActualPartitionBlock
  refine (p.evaluate.signedBlock_domain_energy_le hΩ hf _ _ ?_ R _ e i j basis hfin).trans hb
  exact Real.continuous_sqrt.measurable.comp
    (continuous_sourceShiftMajorant _ t R e M a ha).measurable

end HighDimPolya

end
end

/-! ## Primary Grafted Endpoint Lift -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e) (a : Fin ((n+K)+1) → ℝ)
  (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hlen : coords.length=(n+K)+1)
  (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (ss : List (SourceCellMask K))

local notation "d" => ((n+K)+1)
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e ss
local notation "row" => primaryCellOutputEquiv coords count J₂ ρ hρ e ss
local notation "dcy" => (fun i : I =>
  primaryGraftedSliceDecay d (primaryGlobalLeafCode coords count ρ hρ 0 (Sigma.fst i)))
local notation "C" => (angularSliceDensity d*supportedShiftSliceConstant (primaryGatedSliceConstant M) t M S)

def graftedShiftMajorantLiftWeight (i : I) (k : Fin d) (c : ℝ) (x : Ambient (n+K))
    (sy : Ambient 1 × Ambient (n+K)) : ℂ :=
  ((U).fromOne.program.evaluate.output ((coordinateFrequencySplit k).symm sy) (row i):ℂ)*
    shiftMajorantLiftWeight t R e M a k c x sy

include ha in
theorem graftedShiftMajorantLiftWeight_norm_sq (i : I) (k : Fin d) (c : ℝ) (x : Ambient (n+K))
    (s : Ambient 1) (y : Ambient (n+K)) :
    ‖graftedShiftMajorantLiftWeight t R M e a coords count J₂ ρ hρ ss i k c x (s,y)‖^2 =
      ((U).fromOne.program.evaluate.output ((coordinateFrequencySplit k).symm (s,y)) (row i))^2*
        sourceShiftMajorant (((d:ℕ):ℝ)/2) t R e M a ((coordinateFrequencySplit k).symm (s,y))*
          Real.exp (2*c*(s 0)^2) := by
  rw [graftedShiftMajorantLiftWeight,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    shiftMajorantLiftWeight_norm_sq t R e M a ha]
  ring

include hn hK hR hscale hd he ha hS hsum hnd hlen hρ' in
def graftedShiftMajorantCoordinateWeight (i : I) (k : Fin d) (c : ℝ) (hc : 2*c≤1/2) (x : Ambient (n+K)) :
    CoordinateSliceWeight (n+K) where
  weight := graftedShiftMajorantLiftWeight t R M e a coords count J₂ ρ hρ ss i k c x
  measurable_weight := by
    apply Measurable.mul
    · apply Complex.continuous_ofReal.measurable.comp
      exact ((U).fromOne.program.evaluate.output_measurable (row i)).comp
        (coordinateFrequencySplit k).symm.continuous.measurable
    · exact (shiftMajorantLiftWeight_continuous t R e M a ha k c x).measurable
  bound := Real.sqrt (C*Real.exp (-dcy i))
  bound_nonneg := Real.sqrt_nonneg _
  slice_integrable := fun s => by
    simp_rw [graftedShiftMajorantLiftWeight_norm_sq t R M e a ha coords count J₂ ρ hρ ss]
    exact (primaryGraftedOutput_coordinate_slice hn hK t R M hR hscale hd e he a ha S hS hsum
      coords hnd hlen count J₂ ρ hρ hρ' ss i k s).1.mul_const _
  slice_mass_le := fun s => by
    simp_rw [graftedShiftMajorantLiftWeight_norm_sq t R M e a ha coords count J₂ ρ hρ ss]
    have hC : 0≤C := mul_nonneg (angularSliceDensity_nonneg (by omega))
      (supportedShiftSliceConstant_nonneg (primaryGatedSliceConstant_nonneg M) t M S)
    rw [integral_mul_const,Real.sq_sqrt (mul_nonneg hC (Real.exp_pos _).le)]
    have hh := mul_le_mul_of_nonneg_right
      (primaryGraftedOutput_coordinate_slice hn hK t R M hR hscale hd e he a ha S hS hsum
        coords hnd hlen count J₂ ρ hρ hρ' ss i k s).2 (Real.exp_pos (2*c*(s 0)^2)).le
    apply hh.trans
    rw [mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hC
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (s 0))]

end
end HighDimPolya

end
end

/-! ## Primary Grafted Coordinate Trace -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped ENNReal InnerProductSpace SchwartzMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

/-- A weak integral inherits an integrable trace-norm bound. Only the scalar
matrix coefficients are integrated, so no measurability of the operator-valued
map in the trace norm is needed. -/
lemma extendedTraceNorm_le_of_weakIntegral
    {X H G : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    (T : H →L[ℂ] G) (D : X → H →L[ℂ] G) (B : X → ℝ)
    (hB : ∀ x, 0 ≤ B x) (hBi : Integrable B μ)
    (htrace : ∀ᵐ x ∂μ, extendedTraceNorm (D x) ≤ ENNReal.ofReal (B x))
    (hidentity : ∀ u v, ⟪v,T u⟫_ℂ = ∫ x, ⟪v,D x u⟫_ℂ ∂μ)
    (hint : ∀ u v, Integrable (fun x => ⟪v,D x u⟫_ℂ) μ) :
    extendedTraceNorm T ≤ ENNReal.ofReal (∫ x, B x ∂μ) := by
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro N v hv w hw
  apply ENNReal.ofReal_le_ofReal
  have hfinite : ∀ᵐ x ∂μ, (∑ r : Fin N, ‖⟪w r,D x (v r)⟫_ℂ‖) ≤ B x := by
    filter_upwards [htrace] with x hx
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((finite_orthonormal_trace_le (D x) hv hw).trans hx)
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ENNReal.toReal_ofReal (hB x)] using hh
  calc
    _ ≤ ∑ r : Fin N, ∫ x, ‖⟪w r,D x (v r)⟫_ℂ‖ ∂μ := by
      apply Finset.sum_le_sum
      intro r _
      rw [hidentity]
      exact norm_integral_le_integral_norm _
    _ = ∫ x, ∑ r : Fin N, ‖⟪w r,D x (v r)⟫_ℂ‖ ∂μ := by
      rw [integral_finsetSum _ (fun r _ => (hint (v r) (w r)).norm)]
    _ ≤ ∫ x, B x ∂μ := integral_mono_ae
      (integrable_finsetSum _ (fun r _ => (hint (v r) (w r)).norm)) hBi hfinite

/-- Moving the two endpoint multipliers across the lifted operator is an
identity of continuous linear maps. The input multiplier moves through the
adjoint in reverse order. -/
lemma liftedSmoothPositionCommutator_mul_masks {N : ℕ}
    (A B U : CoordinateSliceWeight N) (k : Fin (N+1))
    (a b p q : EndpointUnitMask (N+1))
    (G F Θ : Lp ℂ ⊤ (angularFrequencyMeasure 1))
    (σ : Lp ℂ ⊤ (volume : Measure (Ambient 1)))
    (hA : A.lift k = a.multiplier.comp (U.lift k))
    (hB : B.lift k = b.multiplier.comp (U.lift k)) :
    p.multiplier.comp ((liftedSmoothPositionCommutator A B k k G F Θ σ).comp
      (adjoint q.multiplier)) =
    (p.mul a).multiplier.comp ((liftedSmoothPositionCommutator U U k k G F Θ σ).comp
      (adjoint (q.mul b).multiplier)) := by
  simp only [liftedSmoothPositionCommutator,hA,hB,EndpointUnitMask.multiplier_mul,adjoint_comp]
  ext v : 1
  rfl

theorem CoordinateSliceWeight.lift_eq_endpoint_mul {N : ℕ}
    (A B : CoordinateSliceWeight N) (m : EndpointUnitMask (N+1)) (k : Fin (N+1))
    (h : ∀ sy, A.weight sy=m.weight ((coordinateFrequencySplit k).symm sy)*B.weight sy) :
    A.lift k=m.multiplier.comp (B.lift k) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [A.lift_coeFn k f,B.lift_coeFn k f,m.multiplier_actual (B.lift k f)] with ξ hA hB hm
  change A.lift k f ξ = m.multiplier (B.lift k f) ξ
  rw [hA,hm,hB,h,(coordinateFrequencySplit k).symm_apply_apply,mul_assoc]

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e) (a : Fin ((n+K)+1) → ℝ)
  (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hlen : coords.length=(n+K)+1)
  (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (ss : List (SourceCellMask K))

local notation "d" => ((n+K)+1)
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e ss
local notation "row" => primaryCellOutputEquiv coords count J₂ ρ hρ e ss
def graftedOutputMask (i : I) : EndpointUnitMask d :=
  (U).fromOne.program.evaluate.outputMask (row i)

local notation "mask" => graftedOutputMask e coords count J₂ ρ hρ ss
local notation "dcy" => (fun i : I =>
  primaryGraftedSliceDecay d (primaryGlobalLeafCode coords count ρ hρ 0 (Sigma.fst i)))
local notation "C" => (angularSliceDensity d*supportedShiftSliceConstant (primaryGatedSliceConstant M) t M S)
local notation "W" => (fun i : I => Real.sqrt (C*Real.exp (-dcy i)))

include hn hK hR hscale hd he ha hS hsum hnd hlen hρ' in
theorem primaryGrafted_smooth_coordinate_masked_traceNorm
    (i j : I) (k : Fin d) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2)
    (θ : ℝ → ℝ) (hθ : Continuous θ) (hb : ∀ s, ‖θ s‖≤1)
    (φ : 𝓢(ℝ,ℂ)) (hφ : ∀ s, HasDerivAt (fun x => (θ x:ℂ)) (φ s) s)
    (left right : EndpointUnitMask d) (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤) :
    let T := actualShiftSmoothCommutator hK t R M hR hd e he a ha S hS hsum k θ hθ hb hscale Ω hf
    extendedTraceNorm ((left.mul (mask i)).multiplier.comp (T.comp (adjoint (right.mul (mask j)).multiplier)))≤
      ENNReal.ofReal (W i*W j*
        ((∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖)*
          (∫ x,|smoothHeatGradient Ω x k|)) := by
  dsimp only
  let T₀ := actualShiftSmoothCommutator hK t R M hR hd e he a ha S hS hsum k θ hθ hb hscale Ω hf
  let T := (left.mul (mask i)).multiplier.comp (T₀.comp (adjoint (right.mul (mask j)).multiplier))
  have hscale' : 8*shiftMajorantLiftExponent t M≤(K:ℝ) := by
    linarith only [hscale,shiftMajorantLiftExponent_nonneg t M]
  let A₀ := fun x : Ambient (n+K) =>
    actualShiftMajorantCoordinateWeight hn hK t R M hR hscale' hd e he a ha S hS hsum k c hc' x
  let A := fun l : I => graftedShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss l k c hc'
  let D₀ := fun x : Ambient (n+K) =>
    actualShiftSmoothLineCommutator hn hK t R M hR hscale' hd e he a ha S hS hsum
      k c hc hc' θ hθ hb x (smoothHeatLineClass Ω hf k x)
  let D := fun x : Ambient (n+K) => left.multiplier.comp
    ((liftedSmoothPositionCommutator (A i x) (A j x) k k (lineGaussianClass c hc) (lineGaussianClass c hc)
      (lineRealUnitClass θ hθ hb) (smoothHeatLineClass Ω hf k x)).comp (adjoint right.multiplier))
  have hLift (l : I) (x : Ambient (n+K)) : (A l x).lift k=(mask l).multiplier.comp ((A₀ x).lift k) :=
    CoordinateSliceWeight.lift_eq_endpoint_mul (A l x) (A₀ x) (mask l) k (fun _ => rfl)
  have hD (x : Ambient (n+K)) : D x=(left.mul (mask i)).multiplier.comp
      ((D₀ x).comp (adjoint (right.mul (mask j)).multiplier)) := by
    exact liftedSmoothPositionCommutator_mul_masks (A i x) (A j x) (A₀ x) k
      (mask i) (mask j) left right (lineGaussianClass c hc) (lineGaussianClass c hc)
      (lineRealUnitClass θ hθ hb) (smoothHeatLineClass Ω hf k x) (hLift i x) (hLift j x)
  let Cφ := W i*W j*
    ((∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖)
  let B := fun x : Ambient (n+K) => Cφ*(∫ s,‖smoothHeatLineDerivative Ω k x s‖)
  have hB : ∀ x, 0≤B x := fun _ => by dsimp only [B,Cφ]; positivity
  have hBi : Integrable B := (smoothHeatLineDerivative_joint_integrable hΩ hf k).norm.integral_prod_right.const_mul Cφ
  have htrace : ∀ᵐ x ∂volume,extendedTraceNorm (D x)≤ENNReal.ofReal (B x) := by
    filter_upwards [smoothHeatLine_integrable_ae hΩ hf k] with x hx
    exact liftedSmoothPositionPrimitive_masked_traceNorm_le (A i x) (A j x) k k left right
      _ _ (lineRealUnitClass θ hθ hb) _ _
      (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
      (lineGaussianClass_coordinate_memLp_top c hc) (lineGaussianClass_coordinate_memLp_top c hc)
      (fun s => (θ s:ℂ)) (lineRealUnitClass_coeFn _ _ _) φ hφ
      (smoothHeatLineClass Ω hf k x) _ _
      (smoothHeatLineClass_actual Ω hf k x) hx.1 hx.2 (smoothHeatLine_hasDerivAt hf k x)
  let MaskIn := adjoint (right.mul (mask j)).multiplier
  let MaskOut := adjoint (left.mul (mask i)).multiplier
  have hidentity (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
      ⟪v,T u⟫_ℂ=∫ x,⟪v,D x u⟫_ℂ := by
    simp only [T,hD,comp_apply,← adjoint_inner_left (left.mul (mask i)).multiplier]
    exact actualShiftSmoothCommutator_transverse_inner hn hK t R M hR hscale' hd e he a ha S hS hsum
      k c hc hc' θ hθ hb hscale Ω hf (MaskIn u) (MaskOut v)
  have hint (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
      Integrable (fun x => ⟪v,D x u⟫_ℂ) := by
    simp only [hD,comp_apply,← adjoint_inner_left (left.mul (mask i)).multiplier]
    exact actualShiftSmoothLineCommutator_inner_integrable hn hK t R M hR hscale' hd e he a ha S hS hsum
      k c hc hc' θ hθ hb hscale Ω hf (MaskIn u) (MaskOut v)
  refine (extendedTraceNorm_le_of_weakIntegral T D B hB hBi htrace hidentity hint).trans_eq ?_
  apply congrArg ENNReal.ofReal
  change (∫ x : Ambient (n+K),Cφ*(∫ s,‖smoothHeatLineDerivative Ω k x s‖)) =
    Cφ*(∫ x,|smoothHeatGradient Ω x k|)
  rw [integral_const_mul,smoothHeatLineDerivative_L1_identity hΩ hf k]

include hn hK hR hscale hd he ha hS hsum hnd hlen hρ' in
theorem primaryGrafted_smooth_coordinate_traceNorm
    (i j : I) (k : Fin d) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2)
    (θ : ℝ → ℝ) (hθ : Continuous θ) (hb : ∀ s, ‖θ s‖≤1)
    (φ : 𝓢(ℝ,ℂ)) (hφ : ∀ s, HasDerivAt (fun x => (θ x:ℂ)) (φ s) s)
    (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤) :
    let T := actualShiftSmoothCommutator hK t R M hR hd e he a ha S hS hsum k θ hθ hb hscale Ω hf
    extendedTraceNorm ((mask i).multiplier.comp (T.comp (adjoint (mask j).multiplier)))≤
      ENNReal.ofReal (W i*W j*
        ((∫ τ,‖lineAngularFourierCoefficient φ τ‖)*‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖)*
          (∫ x,|smoothHeatGradient Ω x k|)) := by
  have hOne (T : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)) :
      (1 : Lp ℂ 2 (angularFrequencyMeasure d) →L[ℂ] Lp ℂ 2 (angularFrequencyMeasure d)).comp T = T := by
    apply ContinuousLinearMap.ext
    intro u
    rfl
  simpa only [EndpointUnitMask.multiplier_mul,EndpointUnitMask.multiplier_one,hOne] using
    primaryGrafted_smooth_coordinate_masked_traceNorm hn hK t R M hR hscale hd e he a ha
      S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss i j k c hc hc' θ hθ hb φ hφ
      EndpointUnitMask.one EndpointUnitMask.one Ω hΩ hf

end
end HighDimPolya

end
end

/-! ## Primary Grafted Exponential Trace -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped InnerProductSpace ENNReal ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e) (a : Fin ((n+K)+1) → ℝ)
  (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hlen : coords.length=(n+K)+1)
  (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (ss : List (SourceCellMask K))

local notation "d" => ((n+K)+1)
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e ss
local notation "mask" => graftedOutputMask e coords count J₂ ρ hρ ss
local notation "dcy" => (fun i : I =>
  primaryGraftedSliceDecay d (primaryGlobalLeafCode coords count ρ hρ 0 (Sigma.fst i)))
local notation "C" => (angularSliceDensity d*supportedShiftSliceConstant (primaryGatedSliceConstant M) t M S)
local notation "W" => (fun i : I => Real.sqrt (C*Real.exp (-dcy i)))
local notation "H" => Lp ℂ 2 (angularFrequencyMeasure d)

def graftedExponentialTraceMass (i j : I) (c : ℝ) (hc : 0<c) : ℝ :=
  W i*W j*(‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖)

theorem graftedExponentialTraceMass_nonneg (i j : I) (c : ℝ) (hc : 0<c) :
    0≤graftedExponentialTraceMass t M e S coords count J₂ ρ hρ ss i j c hc := by
  unfold graftedExponentialTraceMass
  positivity

def graftedSmoothPositionProduct (i j : I)
    (Ω : Set (Ambient d)) (hf : volume Ω<⊤) : H →L[ℂ] H :=
  let f := sourceShiftMajorantSqrtL2 hK t R M hR hd e he a ha S hS hsum hscale
  (mask i).multiplier.comp
    (((smoothHeatPositionData Ω hf).fourierProduct f f).comp (adjoint (mask j).multiplier))

def graftedMaskedExponentialCommutator (i j : I) (k : Fin d) (τ : ℝ)
    (φ ψ : EndpointUnitMask d) (Ω : Set (Ambient d)) (hf : volume Ω<⊤) : H →L[ℂ] H :=
  let T := actualShiftComplexSmoothCommutator hK t R M hR hd e he a ha S hS hsum
    (coordinateExponentialMask k τ).linfty hscale Ω hf
  (φ.mul (mask i)).multiplier.comp (T.comp (adjoint (ψ.mul (mask j)).multiplier))

include hn hnd hlen hρ' in
theorem primaryGrafted_smooth_exponential_traceNorm
    (i j : I) (k : Fin d) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2)
    (τ : ℝ) (φ ψ : EndpointUnitMask d) (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (graftedMaskedExponentialCommutator hK t R M hR hscale hd e he a ha
      S hS hsum coords count J₂ ρ hρ ss i j k τ φ ψ Ω hf)≤
      ENNReal.ofReal (graftedExponentialTraceMass t M e S coords count J₂ ρ hρ ss i j c hc*
        |τ| * (∫ x,|smoothHeatGradient Ω x k|)) := by
  let T := graftedMaskedExponentialCommutator hK t R M hR hscale hd e he a ha
    S hS hsum coords count J₂ ρ hρ ss i j k τ φ ψ Ω hf
  have hscale' : 8*shiftMajorantLiftExponent t M≤(K:ℝ) := by
    linarith only [hscale,shiftMajorantLiftExponent_nonneg t M]
  let A₀ := fun x : Ambient (n+K) =>
    actualShiftMajorantCoordinateWeight hn hK t R M hR hscale' hd e he a ha S hS hsum k c hc' x
  let A := fun l : I => graftedShiftMajorantCoordinateWeight hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss l k c hc'
  let D₀ := fun x : Ambient (n+K) =>
    actualShiftComplexSmoothLineCommutator hn hK t R M hR hscale' hd e he a ha S hS hsum
      k c hc hc' (lineExponentialClass τ) x (smoothHeatLineClass Ω hf k x)
  let D := fun x : Ambient (n+K) => φ.multiplier.comp
    ((liftedSmoothPositionCommutator (A i x) (A j x) k k (lineGaussianClass c hc)
      (lineGaussianClass c hc) (lineExponentialClass τ) (smoothHeatLineClass Ω hf k x)).comp
      (adjoint ψ.multiplier))
  have hLift (l : I) (x : Ambient (n+K)) : (A l x).lift k=(mask l).multiplier.comp ((A₀ x).lift k) :=
    CoordinateSliceWeight.lift_eq_endpoint_mul (A l x) (A₀ x) (mask l) k (fun _ => rfl)
  have hD (x : Ambient (n+K)) : D x=(φ.mul (mask i)).multiplier.comp
      ((D₀ x).comp (adjoint (ψ.mul (mask j)).multiplier)) := by
    exact liftedSmoothPositionCommutator_mul_masks (A i x) (A j x) (A₀ x) k
      (mask i) (mask j) φ ψ (lineGaussianClass c hc) (lineGaussianClass c hc)
      (lineExponentialClass τ) (smoothHeatLineClass Ω hf k x) (hLift i x) (hLift j x)
  let Cτ := graftedExponentialTraceMass t M e S coords count J₂ ρ hρ ss i j c hc*|τ|
  let B := fun x : Ambient (n+K) => Cτ*(∫ s,‖smoothHeatLineDerivative Ω k x s‖)
  have hB : ∀ x, 0≤B x := fun _ => by dsimp only [B,Cτ,graftedExponentialTraceMass]; positivity
  have hBi : Integrable B := (smoothHeatLineDerivative_joint_integrable hΩ hf k).norm.integral_prod_right.const_mul Cτ
  have htrace : ∀ᵐ x ∂volume,extendedTraceNorm (D x)≤ENNReal.ofReal (B x) := by
    filter_upwards [smoothHeatLine_integrable_ae hΩ hf k] with x hx
    have hh := liftedSmoothPositionExponential_masked_traceNorm_le (A i x) (A j x) k k φ ψ
      _ _ _ _ (lineGaussianClass_eq_L2 c hc) (lineGaussianClass_eq_L2 c hc)
      τ (smoothHeatLineClass Ω hf k x) _ _ (smoothHeatLineClass_actual Ω hf k x)
      hx.1 hx.2 (smoothHeatLine_hasDerivAt hf k x)
    apply hh.trans_eq
    congr 1
    change W i*W j*(|τ| * ‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖)*
      (∫ s,‖smoothHeatLineDerivative Ω k x s‖)=_
    dsimp only [B,Cτ,graftedExponentialTraceMass]
    ring
  let MaskIn := adjoint (ψ.mul (mask j)).multiplier
  let MaskOut := adjoint (φ.mul (mask i)).multiplier
  have hidentity (u v : H) : ⟪v,T u⟫_ℂ=∫ x,⟪v,D x u⟫_ℂ := by
    simp only [T,graftedMaskedExponentialCommutator,hD,comp_apply,
      ← adjoint_inner_left (φ.mul (mask i)).multiplier]
    exact actualShiftComplexSmoothCommutator_transverse_inner hn hK t R M hR hscale' hd e he a ha S hS hsum
      k c hc hc' (lineExponentialClass τ) (coordinateExponentialMask k τ).linfty
      (fun s => Complex.exp ((τ*s:ℝ)*Complex.I)) (lineExponentialClass_coeFn τ)
      (coordinateExponentialMask k τ).linfty_actual hscale Ω hf (MaskIn u) (MaskOut v)
  have hint (u v : H) : Integrable (fun x => ⟪v,D x u⟫_ℂ) := by
    simp only [hD,comp_apply,← adjoint_inner_left (φ.mul (mask i)).multiplier]
    exact actualShiftComplexSmoothLineCommutator_inner_integrable hn hK t R M hR hscale' hd e he a ha S hS hsum
      k c hc hc' (lineExponentialClass τ) (coordinateExponentialMask k τ).linfty
      (fun s => Complex.exp ((τ*s:ℝ)*Complex.I)) (lineExponentialClass_coeFn τ)
      (coordinateExponentialMask k τ).linfty_actual hscale Ω hf (MaskIn u) (MaskOut v)
  refine (extendedTraceNorm_le_of_weakIntegral T D B hB hBi htrace hidentity hint).trans_eq ?_
  apply congrArg ENNReal.ofReal
  change (∫ x : Ambient (n+K),Cτ*(∫ s,‖smoothHeatLineDerivative Ω k x s‖)) =
    Cτ*(∫ x,|smoothHeatGradient Ω x k|)
  rw [integral_const_mul,smoothHeatLineDerivative_L1_identity hΩ hf k]

end
end HighDimPolya

end
end

/-! ## Primary Grafted Compact Trace -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap FourierTransform Set
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7300000

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e) (a : Fin ((n+K)+1) → ℝ)
  (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hlen : coords.length=(n+K)+1)
  (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (ss : List (SourceCellMask K))

local notation "d" => ((n+K)+1)
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e ss
local notation "mask" => graftedOutputMask e coords count J₂ ρ hρ ss
local notation "H" => Lp ℂ 2 (angularFrequencyMeasure d)
local notation "product" => graftedSmoothPositionProduct hK t R M hR hscale hd e he a ha S hS hsum
  coords count J₂ ρ hρ ss
local notation "mass" => graftedExponentialTraceMass t M e S coords count J₂ ρ hρ ss

theorem graftedEndpoint_operator_of_mask
    (i j : I) (Θ φ ψ : EndpointUnitMask d)
    (Ω : Set (Ambient d)) (hf : volume Ω<⊤) :
    EndpointDifferenceTerm.operator (product i j Ω hf) ⟨φ,Θ,ψ⟩ =
      -((φ.mul (mask i)).multiplier.comp
        ((actualShiftComplexSmoothCommutator hK t R M hR hd e he a ha S hS hsum Θ.linfty
          hscale Ω hf).comp (adjoint (ψ.conjugate.mul (mask j)).multiplier))) := by
  let Z := Θ.multiplier
  let X := (mask i).multiplier
  let Y := adjoint (mask j).multiplier
  let f := sourceShiftMajorantSqrtL2 hK t R M hR hd e he a ha S hS hsum hscale
  let P := (smoothHeatPositionData Ω hf).fourierProduct f f
  have hXu (u : H) : Z (X u)=X (Z u) :=
    congrArg (fun T : H →L[ℂ] H => T u)
      (EndpointUnitMask.multiplier_commute Θ (mask i))
  have hYu (u : H) : Z (Y u)=Y (Z u) := by
    dsimp only [Y]
    rw [← EndpointUnitMask.multiplier_conjugate]
    exact congrArg (fun T : H →L[ℂ] H => T u)
      (EndpointUnitMask.multiplier_commute Θ (mask j).conjugate)
  simp only [EndpointDifferenceTerm.operator,graftedSmoothPositionProduct,
    actualShiftComplexSmoothCommutator,EndpointUnitMask.multiplier_mul,adjoint_comp,
    EndpointUnitMask.multiplier_conjugate,adjoint_adjoint]
  apply ContinuousLinearMap.ext
  intro u
  simp only [comp_apply,sub_apply,neg_apply]
  change φ.multiplier (X (P (Y (Z (ψ.multiplier u))))-Z (X (P (Y (ψ.multiplier u))))) =
    -(φ.multiplier (X (Z (P (Y (ψ.multiplier u)))-P (Z (Y (ψ.multiplier u))))))
  rw [hXu,hYu]
  simp only [map_sub]
  abel

theorem graftedExponential_endpoint_operator
    (i j : I) (k : Fin d) (τ : ℝ) (φ ψ : EndpointUnitMask d)
    (Ω : Set (Ambient d)) (hf : volume Ω<⊤) :
    EndpointDifferenceTerm.operator (product i j Ω hf) ⟨φ,coordinateExponentialMask k τ,ψ⟩ =
      -(graftedMaskedExponentialCommutator hK t R M hR hscale hd e he a ha S hS hsum
        coords count J₂ ρ hρ ss i j k τ φ ψ.conjugate Ω hf) :=
  graftedEndpoint_operator_of_mask hK t R M hR hscale hd e he a ha S hS hsum
    coords count J₂ ρ hρ ss i j (coordinateExponentialMask k τ) φ ψ Ω hf

include hn hnd hlen hρ' in
theorem graftedExponential_endpoint_traceNorm
    (i j : I) (k : Fin d) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2)
    (τ : ℝ) (φ ψ : EndpointUnitMask d) (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (EndpointDifferenceTerm.operator (product i j Ω hf)
      ⟨φ,coordinateExponentialMask k τ,ψ⟩) ≤
      ENNReal.ofReal (mass i j c hc*|τ| * (∫ x,|smoothHeatGradient Ω x k|)) := by
  rw [graftedExponential_endpoint_operator,extendedTraceNorm_neg]
  exact primaryGrafted_smooth_exponential_traceNorm hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss i j k c hc hc' τ φ ψ.conjugate Ω hΩ hf

include hn hnd hlen hρ' in
theorem graftedExponentialProduct_endpoint_traceNorm
    (i j : I) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2) (qs : List (Fin d × ℝ))
    (φ ψ : EndpointUnitMask d) (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (EndpointDifferenceTerm.operator (product i j Ω hf)
      ⟨φ,coordinateExponentialProduct qs,ψ⟩) ≤
      ENNReal.ofReal (primaryCoordinateGradientCost Ω (exponentialProductCoefficients (mass i j c hc) qs)) := by
  let C := mass i j c hc
  have hC : 0 ≤ C := graftedExponentialTraceMass_nonneg t M e S coords count J₂ ρ hρ ss i j c hc
  rw [exponentialProductCoefficients_cost]
  change _ ≤ ENNReal.ofReal ((qs.map fun q => C*|q.2| * (∫ x,|smoothHeatGradient Ω x q.1|)).sum)
  induction qs generalizing φ ψ with
  | nil =>
    have hzero : EndpointDifferenceTerm.operator (product i j Ω hf)
        ⟨φ,coordinateExponentialProduct [],ψ⟩=0 := by
      apply ContinuousLinearMap.ext
      intro u
      simp [coordinateExponentialProduct,EndpointUnitMask.product,EndpointDifferenceTerm.operator,
        EndpointUnitMask.multiplier_one,comp_apply]
    rw [hzero,extendedTraceNorm_zero]
    simp
  | cons q qs ih =>
    change extendedTraceNorm (EndpointDifferenceTerm.operator _
      ⟨φ,EndpointUnitMask.product ((coordinateExponentialMask q.1 q.2)::
        (qs.map fun q => coordinateExponentialMask q.1 q.2)),ψ⟩) ≤ _
    rw [EndpointDifferenceTerm.product_cons_operator]
    apply (extendedTraceNorm_add_le _ _).trans
    have hfirst := graftedExponential_endpoint_traceNorm hn hK t R M hR hscale hd e he a ha
      S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss i j q.1 c hc hc' q.2
      (φ.mul (coordinateExponentialProduct qs)) ψ Ω hΩ hf
    change _ ≤ ENNReal.ofReal (C*|q.2| * (∫ x,|smoothHeatGradient Ω x q.1|)) at hfirst
    apply (add_le_add hfirst (ih φ ((coordinateExponentialMask q.1 q.2).mul ψ))).trans_eq
    rw [← ENNReal.ofReal_add (by positivity [hC])
      (List.sum_nonneg (by
        intro x hx
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
        positivity [hC]))]
    rfl

include hn hnd hlen hρ' in
theorem graftedCoordinateFourierSynthesis_traceNorm
    (i j : I) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2)
    (μ : Ambient K → ℂ) (hμ : Integrable μ)
    (hm : ∀ k,Integrable (fun ν : Ambient K => ‖μ ν‖*|2*Real.pi*ν k|))
    (φ ψ : EndpointUnitMask d) (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (maskedMultiplierDifference (product i j Ω hf)
      (boundedMultiplier (angularFrequencyMeasure d) (coordinateFourierSynthesisClass e μ hμ)) φ ψ) ≤
      ENNReal.ofReal (primaryCoordinateGradientCost Ω (coordinateFourierCoefficients (mass i j c hc) e μ)) := by
  let T := product i j Ω hf
  let C := mass i j c hc
  have hC : 0 ≤ C := graftedExponentialTraceMass_nonneg t M e S coords count J₂ ρ hρ ss i j c hc
  let A := fun ν : Ambient K => maskedMultiplierDifference T (coordinateFourierPhase e ν).multiplier φ ψ
  let B := fun ν : Ambient K => ∑ k,(‖μ ν‖*|2*Real.pi*ν k|)*(C*(∫ x,|smoothHeatGradient Ω x (e k)|))
  have hBi : Integrable B := integrable_finsetSum _ (fun k _ => (hm k).mul_const _)
  apply (extendedTraceNorm_le_iff _ _).mpr
  intro ntest u hu v hv
  apply ENNReal.ofReal_le_ofReal
  have hi (r : Fin ntest) := maskedCoordinateFourierPhase_inner_integrable e hμ T φ ψ (u r) (v r)
  have hfinite (ν : Ambient K) : (∑ r : Fin ntest,‖μ ν*⟪v r,A ν (u r)⟫_ℂ‖) ≤ B ν := by
    have ht := graftedExponentialProduct_endpoint_traceNorm hn hK t R M hR hscale hd e he a ha
      S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss i j c hc hc' (coordinateFourierParameters e ν) φ ψ Ω hΩ hf
    have hop : A ν=EndpointDifferenceTerm.operator T
        ⟨φ,coordinateExponentialProduct (coordinateFourierParameters e ν),ψ⟩ := by
      simp only [A,maskedMultiplierDifference,EndpointDifferenceTerm.operator,coordinateFourierPhase_eq_product]
    rw [← hop] at ht
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((finite_orthonormal_trace_le (A ν) hu hv).trans ht)
    change (ENNReal.ofReal (∑ r : Fin ntest,‖⟪v r,A ν (u r)⟫_ℂ‖)).toReal ≤
      (ENNReal.ofReal (primaryCoordinateGradientCost Ω
        (exponentialProductCoefficients C (coordinateFourierParameters e ν)))).toReal at hreal
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      ENNReal.toReal_ofReal (primaryCoordinateGradientCost_nonneg Ω _
        (exponentialProductCoefficients_nonneg C hC _))] at hreal
    simp only [norm_mul,← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left hreal (norm_nonneg _)).trans_eq
    rw [coordinateFourierParameters_cost,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    dsimp only [B]
    ring
  calc
    _ ≤ ∑ r : Fin ntest,∫ ν,‖μ ν*⟪v r,A ν (u r)⟫_ℂ‖ := by
      apply Finset.sum_le_sum
      intro r _
      rw [maskedCoordinateFourierSynthesis_inner]
      exact norm_integral_le_integral_norm _
    _ = ∫ ν,∑ r : Fin ntest,‖μ ν*⟪v r,A ν (u r)⟫_ℂ‖ := by
      rw [integral_finsetSum _ (fun r _ => (hi r).norm)]
    _ ≤ ∫ ν,B ν := integral_mono
      (integrable_finsetSum _ (fun r _ => (hi r).norm)) hBi hfinite
    _ = primaryCoordinateGradientCost Ω (coordinateFourierCoefficients C e μ) := by
      dsimp only [B]
      rw [integral_finsetSum _ (fun k _ => (hm k).mul_const _),coordinateFourierCoefficients_cost]
      apply Finset.sum_congr rfl
      intro k _
      rw [integral_mul_const]
      rfl

include hn hnd hlen hρ' in
theorem graftedCompactSplitEntry_coefficients
    (i j : I) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2)
    (v : Ambient K → ℝ) (hv : ContDiff ℝ ∞ v) (hcv : HasCompactSupport v)
    (b δ : ℝ) (p q : Fin 2) :
    ∃ β : Fin d → ℝ,(∀ k,0≤β k) ∧
      (∑ k,β k)=mass i j c hc*(∑ k,coordinateFourierMoment
        (𝓕 (compactSplitEntrySchwartz v hv hcv b δ p q) : 𝓢(Ambient K,ℂ)) k) ∧
      ∀ (φ ψ : EndpointUnitMask d) (Ω : Set (Ambient d)) (_hΩ : MeasurableSet Ω) (hf : volume Ω<⊤),
        extendedTraceNorm (EndpointDifferenceTerm.operator (product i j Ω hf)
          ⟨φ,compactSplitEntryMask e v hv b δ p q,ψ⟩) ≤ ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  let f := compactSplitEntrySchwartz v hv hcv b δ p q
  let C := mass i j c hc
  refine ⟨coordinateFourierCoefficients C e (𝓕 f : 𝓢(Ambient K,ℂ)),
    coordinateFourierCoefficients_nonneg C (graftedExponentialTraceMass_nonneg t M e S coords count J₂ ρ hρ ss
      i j c hc) e _,coordinateFourierCoefficients_mass C e _,?_⟩
  intro φ ψ Ω hΩ hf
  rw [← maskedMultiplierDifference_endpoint,
    compactDifference_multiplier_difference e (compactSplitEntry v b δ p q)
      (flatSplitRotation b δ 0 p q:ℂ) (compactSplitEntry_smooth v hv b δ p q)
      (compactSplitEntry_hasCompactDifference v hcv b δ p q)
      (compactSplitEntryMask e v hv b δ p q) (fun _ => rfl),
    coordinateSchwartzClass_eq_synthesis]
  exact graftedCoordinateFourierSynthesis_traceNorm hn hK t R M hR hscale hd e he a ha S hS hsum
    coords hnd hlen count J₂ ρ hρ hρ' ss i j c hc hc' _ (𝓕 f).integrable
    (coordinateFourierCoefficient_coordinate_moment f) φ ψ Ω hΩ hf

end
end HighDimPolya

end
end

/-! ## Primary Grafted Mixed Factors -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped ENNReal SchwartzMap Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000

def graftedRotationMoment (δ : ℝ) (hδ : 0<δ) : ℝ :=
  ∑ ε : Bool,∑ p : Fin 2,∑ q : Fin 2,
    ∫ τ,‖lineAngularFourierCoefficient (signedFlatRotationDerivativeSchwartz ε 0 δ hδ p q) τ‖

lemma graftedRotationMoment_nonneg (δ : ℝ) (hδ : 0<δ) : 0≤graftedRotationMoment δ hδ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => norm_nonneg _

lemma graftedRotationMoment_entry_le (δ : ℝ) (hδ : 0<δ) (ε : Bool) (p q : Fin 2) :
    (∫ τ,‖lineAngularFourierCoefficient (signedFlatRotationDerivativeSchwartz ε 0 δ hδ p q) τ‖)≤
      graftedRotationMoment δ hδ := by
  let A := fun (ε : Bool) (p q : Fin 2) =>
    ∫ τ,‖lineAngularFourierCoefficient (signedFlatRotationDerivativeSchwartz ε 0 δ hδ p q) τ‖
  have h (ε p q) : 0 ≤ A ε p q := integral_nonneg fun _ => norm_nonneg _
  change A ε p q ≤ ∑ ε,∑ p,∑ q,A ε p q
  calc
    _ ≤ ∑ q,A ε p q := Finset.single_le_sum (fun q _ => h ε p q) (Finset.mem_univ q)
    _ ≤ ∑ p,∑ q,A ε p q := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 2)))
      (f := fun l => ∑ r : Fin 2,A ε l r)
      (fun l _ => Finset.sum_nonneg fun r _ => h ε l r) (Finset.mem_univ p)
    _ ≤ _ := Finset.single_le_sum (s := (Finset.univ : Finset Bool))
      (f := fun b => ∑ p : Fin 2,∑ q : Fin 2,A b p q)
      (fun b _ => Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => h b p q) (Finset.mem_univ ε)

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e) (a : Fin ((n+K)+1) → ℝ)
  (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hlen : coords.length=(n+K)+1)
  (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (ss : List (SourceCellMask K))

local notation "d" => ((n+K)+1)
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e ss
local notation "product" => graftedSmoothPositionProduct hK t R M hR hscale hd e he a ha S hS hsum
  coords count J₂ ρ hρ ss
local notation "mass" => graftedExponentialTraceMass t M e S coords count J₂ ρ hρ ss

include hn hnd hlen hρ' in
theorem graftedRotation_endpoint_traceNorm
    (i j : I) (k : Fin d) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2)
    (ε : Bool) (b δ : ℝ) (hδ : 0<δ) (p q : Fin 2) (φ ψ : EndpointUnitMask d)
    (Ω : Set (Ambient d)) (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤) :
    extendedTraceNorm (EndpointDifferenceTerm.operator (product i j Ω hf)
      ⟨φ,coordinateRotationMask k ε b δ p q,ψ⟩) ≤
      ENNReal.ofReal (mass i j c hc*graftedRotationMoment δ hδ*(∫ x,|smoothHeatGradient Ω x k|)) := by
  let θ := signedFlatRotationEntry ε b δ p q
  let hθ := (contDiff_signedFlatRotationEntry ε b δ p q (n := 0)).continuous
  let hb := fun s => signedFlatRotationEntry_norm_le_one ε b δ s p q
  have hOp : actualShiftComplexSmoothCommutator hK t R M hR hd e he a ha S hS hsum
      (coordinateRotationMask k ε b δ p q).linfty hscale Ω hf =
      actualShiftSmoothCommutator hK t R M hR hd e he a ha S hS hsum k θ hθ hb hscale Ω hf := by
    unfold actualShiftComplexSmoothCommutator actualShiftSmoothCommutator
    have hm := coordinateRotationMask_multiplier (n := n) (K := K) (i := k) ε b δ p q
    change (coordinateRotationMask k ε b δ p q).multiplier =
      boundedMultiplier (angularFrequencyMeasure d) (coordinateRealUnitClass k θ hθ hb) at hm
    rw [← hm]
    rfl
  rw [graftedEndpoint_operator_of_mask,extendedTraceNorm_neg,hOp]
  have ht := primaryGrafted_smooth_coordinate_masked_traceNorm hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss i j k c hc hc' θ hθ hb
    (signedFlatRotationDerivativeSchwartz ε b δ hδ p q)
    (signedFlatRotationDerivativeSchwartz_hasDerivAt ε b δ hδ p q) φ ψ.conjugate Ω hΩ hf
  rw [signedFlatRotationDerivativeSchwartz_fourier_mass] at ht
  calc
    _ ≤ ENNReal.ofReal (mass i j c hc*
        (∫ τ,‖lineAngularFourierCoefficient (signedFlatRotationDerivativeSchwartz ε 0 δ hδ p q) τ‖)*
        (∫ x,|smoothHeatGradient Ω x k|)) := by
      apply ht.trans_eq
      congr 1
      unfold graftedExponentialTraceMass
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (graftedRotationMoment_entry_le δ hδ ε p q)
        (graftedExponentialTraceMass_nonneg t M e S coords count J₂ ρ hρ ss i j c hc))
      (integral_nonneg fun _ => abs_nonneg _))

include hn hnd hlen hρ' in
theorem graftedMixedFactor_coefficients
    (i j : I) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2)
    (δ : ℝ) (hδ : 0<δ) (splits : List (CompactFlatSplit K))
    (r : EndpointDifferenceTerm d) (hr : IsMixedRotationFactor e splits δ r.active) :
    ∃ β : Fin d → ℝ,(∀ k,0≤β k) ∧
      (∑ k,β k) ≤ mass i j c hc*(graftedRotationMoment δ hδ+compactSplitMomentMass splits) ∧
      ∀ (Ω : Set (Ambient d)) (_hΩ : MeasurableSet Ω) (hf : volume Ω<⊤),
        extendedTraceNorm (r.operator (product i j Ω hf))≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  let C := mass i j c hc
  let Cr := C*graftedRotationMoment δ hδ
  have hC : 0≤C := graftedExponentialTraceMass_nonneg t M e S coords count J₂ ρ hρ ss i j c hc
  have hCr : 0≤Cr := mul_nonneg hC (graftedRotationMoment_nonneg δ hδ)
  have hRt : Cr≤C*(graftedRotationMoment δ hδ+compactSplitMomentMass splits) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (compactSplitMomentMass_nonneg splits)) hC
  rcases hr with hr | ⟨s,hs,p,q,heq⟩
  · rcases hr with hz | ⟨k,ε,b,p,q,heq⟩
    · refine ⟨fun _ => 0,fun _ => le_rfl,by simpa using hCr.trans hRt,?_⟩
      intro Ω hΩ hf
      have hm : r.active.multiplier=0 := by
        rw [← EndpointUnitMask.multiplier_zero]
        exact r.active.multiplier_eq_of_weight_eq EndpointUnitMask.zero hz
      simp [EndpointDifferenceTerm.operator,hm,extendedTraceNorm_zero,primaryCoordinateGradientCost]
    · let β : Fin d → ℝ := fun l => if l=k then Cr else 0
      refine ⟨β,fun l => by dsimp only [β]; split <;> positivity,?_ ,?_⟩
      · have hsum : (∑ l,β l)=Cr := by simp [β]
        exact hsum.le.trans hRt
      · intro Ω hΩ hf
        have hm := r.active.multiplier_eq_of_weight_eq (coordinateRotationMask k ε b δ p q) heq
        have hop : r.operator (product i j Ω hf)=EndpointDifferenceTerm.operator (product i j Ω hf)
            ⟨r.left,coordinateRotationMask k ε b δ p q,r.right⟩ := by
          simp only [EndpointDifferenceTerm.operator,hm]
        rw [hop]
        have hh := graftedRotation_endpoint_traceNorm hn hK t R M hR hscale hd e he a ha S hS hsum
          coords hnd hlen count J₂ ρ hρ hρ' ss i j k c hc hc' ε b δ hδ p q r.left r.right Ω hΩ hf
        exact hh.trans_eq (by congr 1; simp [primaryCoordinateGradientCost,β,Cr,C])
  · obtain ⟨β,hβ,hβsum,htrace⟩ := graftedCompactSplitEntry_coefficients hn hK t R M hR hscale hd e he a ha
      S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss i j c hc hc' s.mask s.smooth s.compact s.level s.width p q
    refine ⟨β,hβ,?_ ,?_⟩
    · rw [hβsum]
      exact (mul_le_mul_of_nonneg_left
        ((s.entry_moment_le p q).trans (compactSplitMomentMass_member_le splits s hs)) hC).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (graftedRotationMoment_nonneg δ hδ)) hC)
    · intro Ω hΩ hf
      have hm := r.active.multiplier_eq_of_weight_eq
        (compactSplitEntryMask e s.mask s.smooth s.level s.width p q) heq
      have hop : r.operator (product i j Ω hf)=EndpointDifferenceTerm.operator (product i j Ω hf)
          ⟨r.left,compactSplitEntryMask e s.mask s.smooth s.level s.width p q,r.right⟩ := by
        simp only [EndpointDifferenceTerm.operator,hm]
      rw [hop]
      exact htrace r.left r.right Ω hΩ hf

end
end HighDimPolya

end
end

/-! ## Primary Grafted Row Coefficients -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory ContinuousLinearMap Set
open scoped ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem FlatPartitionSystem.outputMask_adjoint {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : FlatPartitionSystem d ι) (i : ι) :
    adjoint (P.outputMask i).multiplier=(P.outputMask i).multiplier := by
  rw [← EndpointUnitMask.multiplier_conjugate]
  apply EndpointUnitMask.multiplier_eq_of_weight_eq
  intro ξ
  exact Complex.conj_ofReal (P.output ξ i)

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e) (a : Fin ((n+K)+1) → ℝ)
  (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hlen : coords.length=(n+K)+1)
  (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (ss : List (SourceCellMask K))

local notation "d" => ((n+K)+1)
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e ss
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss
local notation "row" => primaryCellOutputEquiv coords count J₂ ρ hρ e ss
local notation "product" => graftedSmoothPositionProduct hK t R M hR hscale hd e he a ha S hS hsum
  coords count J₂ ρ hρ ss
local notation "mass" => graftedExponentialTraceMass t M e S coords count J₂ ρ hρ ss

theorem sourceActualGraftedSmoothBlock_eq (i j : I)
    (Ω : Set (Ambient d)) (hf : volume Ω<⊤) :
    sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (smoothHeatPositionData Ω hf) (row i) (row j) =
      (U).fromOne.program.rowPairCommutator (row i) (row j)
        (gradientDirectionCompression R (primaryBlock_radius_ne_zero hK R hR) e (product i j Ω hf)) := by
  let p := (U).fromOne.program
  let f := sourceShiftMajorantSqrtL2 hK t R M hR hd e he a ha S hS hsum hscale
  rw [sourceActualPartitionBlock,p.signedBlock_eq_rowPairCommutator _ _ R
    (primaryBlock_radius_ne_zero hK R hR) e f
    (sourceShiftMajorantSqrtL2_coeFn hK t R M hR hd e he a ha S hS hsum hscale)]
  rw [(smoothHeatPositionData Ω hf).fourierProduct_endpoints
    (p.evaluate.outputMask (row i)) (p.evaluate.outputMask (row j)) f f]
  simp only [graftedSmoothPositionProduct,graftedOutputMask,FlatPartitionSystem.outputMask_adjoint]; rfl

section
variable (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2)
  (δ : ℝ) (hδ : 0<δ) (splits : List (CompactFlatSplit K))

local notation "B" => (fun left right : I =>
  mass left right c hc*(graftedRotationMoment δ hδ+compactSplitMomentMass splits))

private theorem mixedMass_nonneg (i j : I) : 0≤B i j :=
  mul_nonneg (graftedExponentialTraceMass_nonneg t M e S coords count J₂ ρ hρ ss i j c hc)
    (add_nonneg (graftedRotationMoment_nonneg δ hδ) (compactSplitMomentMass_nonneg splits))

include hn hnd hlen hρ' hc' in
theorem graftedFactorList_coefficients (i j : I) (rs : List (EndpointDifferenceTerm d))
    (hrs : ∀ r∈rs,IsMixedRotationFactor e splits δ r.active) :
    ∃ β : Fin d → ℝ,(∀ k,0≤β k) ∧ (∑ k,β k)≤(rs.length:ℝ)*(B i j) ∧
      ∀ (Ω : Set (Ambient d)) (_hΩ : MeasurableSet Ω) (hf : volume Ω<⊤),
        (rs.map fun r => extendedTraceNorm (r.operator (product i j Ω hf))).sum≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  induction rs with
  | nil =>
    refine ⟨fun _ => 0,fun _ => le_rfl,by simp,?_⟩
    intro Ω hΩ hf
    simp [primaryCoordinateGradientCost]
  | cons r rs ih =>
    obtain ⟨β,hβ,hβsum,hβtrace⟩ := graftedMixedFactor_coefficients hn hK t R M hR hscale hd e he a ha
      S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss i j c hc hc' δ hδ splits r (hrs r List.mem_cons_self)
    obtain ⟨γ,hγ,hγsum,hγtrace⟩ := ih (fun r hr => hrs r (List.mem_cons_of_mem _ hr))
    refine ⟨fun k => β k+γ k,fun k => add_nonneg (hβ k) (hγ k),?_ ,?_⟩
    · rw [Finset.sum_add_distrib]
      apply (add_le_add hβsum hγsum).trans_eq
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
    · intro Ω hΩ hf
      simp only [List.map_cons,List.sum_cons]
      apply (add_le_add (hβtrace Ω hΩ hf) (hγtrace Ω hΩ hf)).trans_eq
      rw [← ENNReal.ofReal_add (primaryCoordinateGradientCost_nonneg Ω β hβ)
        (primaryCoordinateGradientCost_nonneg Ω γ hγ),primaryCoordinateGradientCost_add]

include hn hnd hlen hρ' hc' in
theorem graftedRowColumn_coefficients (i j : I) {N : ℕ} (p : FlatSplitProgram d N)
    (hp : p.UsesMixedSplits e splits δ) (k l : FlatPartitionIndex N) (φ ψ : EndpointUnitMask d) :
    ∃ β : Fin d → ℝ,(∀ z,0≤β z) ∧ (∑ z,β z)≤(p.rowActiveFactorCount k l:ℝ)*(B i j) ∧
      ∀ (Ω : Set (Ambient d)) (_hΩ : MeasurableSet Ω) (hf : volume Ω<⊤),
        let T := product i j Ω hf
        extendedTraceNorm (φ.multiplier.comp
          ((T.comp (p.rowMultiplier k l)-(p.rowMultiplier k l).comp T).comp ψ.multiplier))≤
          ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  cases hactive : p.rowColumnActive k l with
  | false =>
    refine ⟨fun _ => 0,fun _ => le_rfl,by simp [FlatSplitProgram.rowActiveFactorCount,hactive],?_⟩
    intro Ω hΩ hf
    dsimp only
    rw [p.rowMultiplier_inactive k l hactive]
    simp [extendedTraceNorm_zero,primaryCoordinateGradientCost]
  | true =>
    let rs := (p.rowDifferenceTerms k l).map fun r => r.masked φ ψ
    have hrs : ∀ r∈rs,IsMixedRotationFactor e splits δ r.active := by
      intro r hr
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
      exact p.rowFactors_mixed e splits δ hp k l s.active
        (EndpointUnitMask.differenceTerms_active_mem _ s hs)
    obtain ⟨β,hβ,hβsum,hβtrace⟩ := graftedFactorList_coefficients hn hK t R M hR hscale hd e he a ha
      S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss c hc hc' δ hδ splits i j rs hrs
    refine ⟨β,hβ,?_ ,?_⟩
    · simpa only [rs,List.length_map,FlatSplitProgram.rowDifferenceTerms,
        EndpointUnitMask.differenceTerms_length,FlatSplitProgram.rowActiveFactorCount,hactive,ite_true] using hβsum
    · intro Ω hΩ hf
      dsimp only
      let T := product i j Ω hf
      have heq : φ.multiplier.comp
          ((T.comp (p.rowMultiplier k l)-(p.rowMultiplier k l).comp T).comp ψ.multiplier)=
          ((rs.map fun r => r.operator T).sum) := by
        have hdifference := p.row_position_difference k l T
        change T.comp (p.rowMultiplier k l)-(p.rowMultiplier k l).comp T=
          ((p.rowDifferenceTerms k l).map fun r => r.operator T).sum at hdifference
        rw [hdifference]
        simp only [rs,List.map_map]
        induction p.rowDifferenceTerms k l with
        | nil => simp
        | cons r rs ih =>
          simp only [List.map_cons,List.sum_cons,add_comp,comp_add,ih]
          congr 1
          exact (r.masked_operator φ ψ T).symm
      rw [heq]
      apply le_trans _ (hβtrace Ω hΩ hf)
      induction rs with
      | nil => simp [extendedTraceNorm_zero]
      | cons r rs ih =>
        simp only [List.map_cons,List.sum_cons]
        exact (extendedTraceNorm_add_le _ _).trans (add_le_add le_rfl ih)

include hn hnd hlen hρ' hc' in
theorem graftedRowPair_coefficients (i j : I) {N : ℕ} (p : FlatSplitProgram d N)
    (hp : p.UsesMixedSplits e splits δ) (k l : FlatPartitionIndex N) (φ ψ : EndpointUnitMask d) :
    ∃ β : Fin d → ℝ,(∀ z,0≤β z) ∧
      (∑ z,β z)≤(p.rowDepth l:ℝ)*((p.rowDepth l:ℝ)+1)*(B i j) ∧
      ∀ (Ω : Set (Ambient d)) (_hΩ : MeasurableSet Ω) (hf : volume Ω<⊤),
        extendedTraceNorm (φ.multiplier.comp ((p.rowPairCommutator k l
          (product i j Ω hf)).comp ψ.multiplier))≤ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  have hcol (r : FlatPartitionIndex N) := graftedRowColumn_coefficients hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss c hc hc' δ hδ splits i j p hp l r
    (φ.mul (EndpointUnitMask.product (p.rowFactors k r))) ψ
  choose β hβ hβsum hβtrace using hcol
  let γ : Fin d → ℝ := fun z => ∑ r,β r z
  have hγ (z : Fin d) : 0≤γ z := Finset.sum_nonneg fun r _ => hβ r z
  refine ⟨γ,hγ,?_ ,?_⟩
  · dsimp only [γ]
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum fun r _ => hβsum r).trans
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (mixedMass_nonneg t M e S coords count J₂ ρ hρ ss c hc δ hδ splits i j)
    exact_mod_cast p.rowActiveFactorCount_total_le l
  · intro Ω hΩ hf
    let T := product i j Ω hf
    have heq : φ.multiplier.comp ((p.rowPairCommutator k l T).comp ψ.multiplier)=
        ∑ r,(φ.mul (EndpointUnitMask.product (p.rowFactors k r))).multiplier.comp
          ((T.comp (p.rowMultiplier l r)-(p.rowMultiplier l r).comp T).comp ψ.multiplier) := by
      simp only [FlatSplitProgram.rowPairCommutator,EndpointUnitMask.multiplier_mul]
      apply ContinuousLinearMap.ext
      intro u
      simp only [comp_apply,sum_apply,map_sum]
      rfl
    change extendedTraceNorm (φ.multiplier.comp ((p.rowPairCommutator k l T).comp ψ.multiplier))≤_
    rw [heq]
    apply (extendedTraceNorm_sum_le _ _).trans
    apply (Finset.sum_le_sum fun r _ => hβtrace r Ω hΩ hf).trans_eq
    rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => primaryCoordinateGradientCost_nonneg Ω (β r) (hβ r))]
    congr 1
    dsimp only [primaryCoordinateGradientCost,γ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]

end

include hn hnd hlen hρ' in
theorem primaryGrafted_smoothBlock_coefficients (i j : I) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2) :
    let depth := (U).fromOne.program.rowDepth (row j)
    let hδ : 0<ρ/8 := by positivity
    let splits := ss.map SourceCellMask.split
    ∃ β : Fin d → ℝ,(∀ z,0≤β z) ∧
      (∑ z,β z)≤((K:ℝ)+1)*(depth:ℝ)*((depth:ℝ)+1)*
        (mass i j c hc*(graftedRotationMoment (ρ/8) hδ+compactSplitMomentMass splits)) ∧
      ∀ (Ω : Set (Ambient d)) (_hΩ : MeasurableSet Ω) (hf : volume Ω<⊤),
        extendedTraceNorm (sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
          (U).fromOne.program (smoothHeatPositionData Ω hf) (row i) (row j))≤
            ENNReal.ofReal (primaryCoordinateGradientCost Ω β) := by
  dsimp only
  let p := (U).fromOne.program
  let splits := ss.map SourceCellMask.split
  have hδ : 0<ρ/8 := by positivity
  have hp := primaryCellRefinedTree_mixed coords count J₂ ρ hρ e ss
  let hR₀ := primaryBlock_radius_ne_zero hK R hR
  let A := gradientDirectionMask R hR₀ e
  have hcol (z : Fin (K+1)) := graftedRowPair_coefficients hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss c hc hc' (ρ/8) hδ splits i j p hp
    (row i) (row j) (A z).conjugate (A z)
  choose β hβ hβsum hβtrace using hcol
  let γ : Fin d → ℝ := fun k => ∑ z,β z k
  have hγ (k : Fin d) : 0≤γ k := Finset.sum_nonneg fun z _ => hβ z k
  refine ⟨γ,hγ,?_ ,?_⟩
  · dsimp only [γ]
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum fun z _ => hβsum z).trans_eq
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  · intro Ω hΩ hf
    rw [sourceActualGraftedSmoothBlock_eq]
    rw [gradientDirectionCompression,p.rowPairCommutator_column]
    apply (extendedTraceNorm_sum_le _ _).trans
    apply (Finset.sum_le_sum fun z _ => hβtrace z Ω hΩ hf).trans_eq
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ => primaryCoordinateGradientCost_nonneg Ω (β z) (hβ z))]
    congr 1
    dsimp only [primaryCoordinateGradientCost,γ]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]

end
end HighDimPolya

end
end

/-! ## Primary Grafted Smooth Total -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter Set
open scoped ENNReal Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000

def graftedSmoothMomentConstant {K : ℕ} (t : ℝ) (M : ℕ) (S : ℝ)
    (ρ : ℝ) (hρ : 0<ρ) (ss : List (SourceCellMask K)) (c : ℝ) (hc : 0<c) : ℝ :=
  ((K:ℝ)+1)*((2*Real.pi)/Real.sqrt Real.pi)*
    supportedShiftSliceConstant (primaryGatedSliceConstant M) t M S*
    (‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖)*
    (graftedRotationMoment (ρ/8) (by positivity)+compactSplitMomentMass (ss.map SourceCellMask.split))

theorem graftedSmoothMomentConstant_nonneg {K : ℕ} (t : ℝ) (M : ℕ) (S : ℝ)
    (ρ : ℝ) (hρ : 0<ρ) (ss : List (SourceCellMask K)) (c : ℝ) (hc : 0<c) :
    0≤graftedSmoothMomentConstant t M S ρ hρ ss c hc := by
  unfold graftedSmoothMomentConstant
  positivity [Real.pi_pos,supportedShiftSliceConstant_nonneg (primaryGatedSliceConstant_nonneg M) t M S,
    graftedRotationMoment_nonneg (ρ/8) (by positivity),compactSplitMomentMass_nonneg (ss.map SourceCellMask.split)]

def graftedSmoothSumBound {K : ℕ} (t : ℝ) (M : ℕ) (S : ℝ)
    (ρ : ℝ) (hρ : 0<ρ) (ss : List (SourceCellMask K)) (c : ℝ) (hc : 0<c) (A d : ℕ) : ℝ :=
  (graftedSmoothMomentConstant t M S ρ hρ ss c hc*((2:ℝ)^A*((5+ss.length:ℕ):ℝ)^2))*
    ((((ss.length+1:ℕ):ℝ)*graftedSlicePolynomialBound (A+2) d)^2)

theorem graftedSmoothSumBound_eventually {K : ℕ} (t : ℝ) (M : ℕ) (S : ℝ)
    (ρ : ℝ) (hρ : 0<ρ) (ss : List (SourceCellMask K)) (c : ℝ) (hc : 0<c) (A : ℕ) :
    ∃ C≥0, ∃ d₀ : ℕ,∀ d≥d₀,graftedSmoothSumBound t M S ρ hρ ss c hc A d≤C := by
  let p := 4*primaryPolynomialTotalMass (1/32) (A+2)
  let F := graftedSmoothMomentConstant t M S ρ hρ ss c hc*((2:ℝ)^A*((5+ss.length:ℕ):ℝ)^2)
  have hF : 0≤F := by dsimp only [F]; positivity [graftedSmoothMomentConstant_nonneg t M S ρ hρ ss c hc]
  let m : ℝ := ((ss.length+1:ℕ):ℝ)
  have hlim : Tendsto (graftedSmoothSumBound t M S ρ hρ ss c hc A) atTop (𝓝 (F*(m*p)^2)) :=
    (((graftedSlicePolynomialBound_tendsto (A+2)).const_mul m).pow 2).const_mul F
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (F*(m*p)^2+1) (by linarith))
  exact ⟨F*(m*p)^2+1,by positivity,d₀,fun d hd => (hd₀ d hd).le⟩

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e) (a : Fin ((n+K)+1) → ℝ)
  (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hlen : coords.length=(n+K)+1)
  (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (ss : List (SourceCellMask K))

local notation "d" => ((n+K)+1)
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e ss
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss
local notation "row" => primaryCellOutputEquiv coords count J₂ ρ hρ e ss
local notation "label" => primaryGlobalLeafCode coords count ρ hρ 0

include hn hnd hlen hρ' in
theorem primaryGrafted_allSmooth_coefficients (A : ℕ) (c : ℝ) (hc : 0<c) (hc' : 2*c≤1/2) :
    let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
    ∃ β : Fin d → ℝ,(∀ k,0≤β k) ∧
      (∑ k,β k)≤graftedSmoothSumBound t M S ρ hρ ss c hc A d ∧
      ∀ (Ω : Set (Ambient d)) (_hΩ : MeasurableSet Ω) (hf : volume Ω<⊤),
        let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
          (U).fromOne.program (smoothHeatPositionData Ω hf) (row i) (row j)
        (∀ i j,IsTraceClass (D i j)) ∧
        (∑ i : I,∑ j : I,(L i+L j)^A*(extendedTraceNorm (D i j)).toReal)≤
          radialWeylDensity d*primaryCoordinateGradientCost Ω β := by
  dsimp only
  let L := fun i : I => primaryGlobalLengthCost d 1 (label i.1)
  let weight := fun i j : I => (L i+L j)^A
  let depth := fun j : I => ((U).fromOne.program.rowDepth (row j):ℝ)
  let E₀ := fun i : I => Real.exp (-primaryGraftedSliceDecay d (label i.1)/2)
  let E := fun i : I => L i^(A+2)*E₀ i
  let w := radialWeylDensity d
  let F := graftedSmoothMomentConstant t M S ρ hρ ss c hc
  let bound := ((2:ℝ)^A*((5+ss.length:ℕ):ℝ)^2)
  let B := ((ss.length+1:ℕ):ℝ)*graftedSlicePolynomialBound (A+2) d
  have hL (i : I) : 1≤L i := primaryGlobalLengthCost_one_le _ _
  have hE (i : I) : 0≤E i := mul_nonneg (pow_nonneg (by linarith only [hL i]) _) (Real.exp_pos _).le
  have hweight (i j : I) : 0≤weight i j :=
    pow_nonneg (add_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (primaryGlobalLengthCost_nonneg _ _ _)) _
  have hw : 0<w := radialWeylDensity_pos (by omega)
  have hF : 0≤F := graftedSmoothMomentConstant_nonneg t M S ρ hρ ss c hc
  have hBound : 0≤bound := by dsimp only [bound]; positivity
  have hblocks (i j : I) := primaryGrafted_smoothBlock_coefficients hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hlen count J₂ ρ hρ hρ' ss i j c hc hc'
  dsimp only at hblocks
  choose α hα hαmass hαtrace using hblocks
  have hδ : 0<ρ/8 := by positivity
  have hfactor (i j : I) :
      ((K:ℝ)+1)*(graftedExponentialTraceMass t M e S coords count J₂ ρ hρ ss i j c hc*
        (graftedRotationMoment (ρ/8) hδ+compactSplitMomentMass (ss.map SourceCellMask.split))) =
          (w*F)*(E₀ i*E₀ j) := by
    have hC : 0≤angularSliceDensity d*supportedShiftSliceConstant (primaryGatedSliceConstant M) t M S :=
      mul_nonneg (angularSliceDensity_nonneg (by omega))
        (supportedShiftSliceConstant_nonneg (primaryGatedSliceConstant_nonneg M) t M S)
    have hsq := Real.sq_sqrt hC
    simp only [graftedExponentialTraceMass,Real.sqrt_mul hC,← Real.exp_half]
    dsimp only [F,w,E₀,graftedSmoothMomentConstant,angularSliceDensity] at hsq ⊢
    linear_combination ((K:ℝ)+1)*(‖lineGaussianL2 c hc‖*‖lineGaussianL2 c hc‖)*
      (graftedRotationMoment (ρ/8) hδ+compactSplitMomentMass (ss.map SourceCellMask.split))*
      Real.exp (-primaryGraftedSliceDecay d (primaryGlobalLeafCode coords count ρ hρ 0 i.1)/2)*
      Real.exp (-primaryGraftedSliceDecay d (primaryGlobalLeafCode coords count ρ hρ 0 j.1)/2)*hsq
  have hpair (i j : I) :
      weight i j*(∑ k,α i j k)≤(w*F*bound)*(E i*E j) := by
    apply (mul_le_mul_of_nonneg_left (hαmass i j) (hweight i j)).trans
    calc
      _ = (weight i j*(depth j*(depth j+1)))*((w*F)*(E₀ i*E₀ j)) := by rw [← hfactor]; dsimp only [depth]; ring
      _ ≤ (bound*(L i^(A+2)*L j^(A+2)))*((w*F)*(E₀ i*E₀ j)) := by
        have hdepth : depth j+1≤((5+ss.length:ℕ):ℝ)*L j :=
          primaryGrafted_rowDepth_succ_le coords hlen.le count J₂ ρ hρ e ss j
        exact mul_le_mul_of_nonneg_right (weighted_depth_product_le (hL i) (hL j)
          (by dsimp only [depth]; positivity) hdepth A)
          (mul_nonneg (mul_nonneg hw.le hF) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      _ = _ := by dsimp only [E]; ring
  let γ : Fin d → ℝ := fun k => ∑ i : I,∑ j : I,weight i j*α i j k
  have hγ (k : Fin d) : 0≤γ k := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hweight i j) (hα i j k)
  have hEbound : (∑ i,E i)≤B := by
    simpa only [E,L,E₀,primaryGlobalLengthCost_pow] using
      primaryGrafted_sliceEnvelope_weighted_sum coords hlen.le count J₂ (A+2) ρ hρ e ss
  have hγmass : (∑ k,γ k)≤w*graftedSmoothSumBound t M S ρ hρ ss c hc A d := by
    calc
      (∑ k,γ k) = ∑ i : I,∑ j : I,weight i j*(∑ k,α i j k) := by
        dsimp only [γ]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
      _ ≤ ∑ i : I,∑ j : I,(w*F*bound)*(E i*E j) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
      _ = (w*F*bound)*(∑ i,E i)^2 := by
        calc
          _ = ∑ i : I,((w*F*bound)*E i)*(∑ j : I,E j) := by
            simp only [Finset.mul_sum,mul_assoc]
          _ = _ := by rw [← Finset.sum_mul,← Finset.mul_sum,pow_two]; ring
      _ ≤ (w*F*bound)*B^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hE i) hEbound 2) (mul_nonneg (mul_nonneg hw.le hF) hBound)
      _ = _ := by dsimp only [graftedSmoothSumBound,F,B,bound]; ring
  refine ⟨fun k => γ k/w,fun k => div_nonneg (hγ k) hw.le,?_ ,?_⟩
  · rw [← Finset.sum_div]
    exact (div_le_iff₀ hw).mpr (hγmass.trans_eq (mul_comm _ _))
  · intro Ω hΩ hf
    let D := fun i j : I => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      (U).fromOne.program (smoothHeatPositionData Ω hf) (row i) (row j)
    have htrace (i j : I) : extendedTraceNorm (D i j)≤ENNReal.ofReal (primaryCoordinateGradientCost Ω (α i j)) :=
      hαtrace i j Ω hΩ hf
    refine ⟨fun i j => (htrace i j).trans_lt ENNReal.ofReal_lt_top,?_⟩
    have hreal (i j : I) : (extendedTraceNorm (D i j)).toReal≤primaryCoordinateGradientCost Ω (α i j) := by
      have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (htrace i j)
      rwa [ENNReal.toReal_ofReal (primaryCoordinateGradientCost_nonneg Ω _ (hα i j))] at hh
    have hcost :
        (∑ i : I,∑ j : I,weight i j*primaryCoordinateGradientCost Ω (α i j))=primaryCoordinateGradientCost Ω γ := by
      unfold primaryCoordinateGradientCost
      simp only [γ,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      calc
        _ = ∑ i : I,∑ k : Fin d,∑ j : I,weight i j*(α i j k*(∫ x,|smoothHeatGradient Ω x k|)) := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = _ := Finset.sum_comm
    apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hreal i j) (hweight i j)).trans_eq
    rw [hcost]
    unfold primaryCoordinateGradientCost
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    field_simp [hw.ne']; rfl

end
end HighDimPolya

end
end
