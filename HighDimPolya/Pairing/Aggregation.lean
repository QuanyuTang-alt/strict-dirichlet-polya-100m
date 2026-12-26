/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.FrozenY
public import HighDimPolya.Pairing.Single
import Mathlib.Tactic

/-! # Aggregated bounds for good pairs -/

/-! ## Paired Cutoff Rank Integral -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Filter MeasureTheory
open scoped Classical ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

private def cutoffRatioProfile (n : ℕ) (x : ℝ) : ℝ := x^n/(1+x^n)

private lemma cutoffRatioProfile_below {x : ℝ} (hx : 0≤x) (h : x<1) :
    Tendsto (fun n => cutoffRatioProfile n x) atTop (𝓝 0) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := x) (by rwa [abs_of_nonneg hx])
  have hd : Tendsto (fun n : ℕ => 1+x^n) atTop (𝓝 (1+0:ℝ)) := tendsto_const_nhds.add hp
  have he : (fun n => cutoffRatioProfile n x)=((fun n : ℕ => x^n)/(fun n => 1+x^n)) := by
    funext n
    simp only [cutoffRatioProfile,Pi.div_apply]
  rw [he]
  simpa only [add_zero,zero_div] using hp.div hd (by norm_num)

private lemma cutoffRatioProfile_above {x : ℝ} (h : 1<x) :
    Tendsto (fun n => cutoffRatioProfile n x) atTop (𝓝 1) := by
  have hx : 0<x := zero_lt_one.trans h
  have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (show |x⁻¹|<1 from by rw [abs_of_nonneg (inv_nonneg.mpr hx.le)]; exact inv_lt_one_of_one_lt₀ h)
  have hd : Tendsto (fun n : ℕ => 1+(x⁻¹)^n) atTop (𝓝 (1+0:ℝ)) := tendsto_const_nhds.add hp
  have he : (fun n => cutoffRatioProfile n x)=((fun _ : ℕ => (1:ℝ))/(fun n => 1+(x⁻¹)^n)) := by
    funext n
    rw [cutoffRatioProfile,Pi.div_apply,inv_pow]
    have hxn : 0<x^n := pow_pos hx n
    field_simp [hxn.ne']; ring
  rw [he]
  simpa only [add_zero,div_one] using
    ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1)).div hd (by norm_num))

private lemma cutoffRatioProfile_polynomial_limit (x : ℝ) (hx : 0≤x) :
    Tendsto (fun n => 2*(cutoffRatioProfile n x)^2-cutoffRatioProfile n x) atTop
      (𝓝 (if 1<x then (1:ℝ) else 0)) := by
  rcases lt_trichotomy x 1 with hl | he | hg
  · have h := cutoffRatioProfile_below hx hl
    have hp : Tendsto (fun n => 2*(cutoffRatioProfile n x)^2-cutoffRatioProfile n x) atTop
        (𝓝 (2*(0:ℝ)^2-0)) := ((h.pow 2).const_mul 2).sub h
    simpa [not_lt_of_ge hl.le] using hp
  · subst x
    norm_num [cutoffRatioProfile]
  · have h := cutoffRatioProfile_above hg
    have hp : Tendsto (fun n => 2*(cutoffRatioProfile n x)^2-cutoffRatioProfile n x) atTop
        (𝓝 (2*(1:ℝ)^2-1)) := ((h.pow 2).const_mul 2).sub h
    simpa only [hg,ite_true,one_pow,mul_one,show (2:ℝ)-1=1 by norm_num] using hp

section Operators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

private def cutoffScaledPower (T : ℝ) (n : ℕ) (Z : H →L[ℂ] H) : H →L[ℂ] H :=
  (((T⁻¹:ℝ):ℂ) • Z)^n

omit [FiniteDimensional ℂ H] in
private lemma cutoffScaledPower_selfAdjoint (T : ℝ) (n : ℕ) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) :
    IsSelfAdjoint (cutoffScaledPower T n Z) := by
  have h : star (((T⁻¹:ℝ):ℂ) • Z)=((T⁻¹:ℝ):ℂ) • Z := by
    rw [star_smul,hZ.star_eq]
    change conj ((T⁻¹:ℝ):ℂ) • Z=((T⁻¹:ℝ):ℂ) • Z
    rw [Complex.conj_ofReal]
  rw [isSelfAdjoint_iff,cutoffScaledPower,star_pow,h]

private def cutoffRankMoment (T : ℝ) (n : ℕ) (Z : H →L[ℂ] H) : ℝ :=
  let A := pairedRealFilter 1 (cutoffScaledPower T n Z)
  (finiteOperatorTraceCLM ((2:ℂ) • (A*A)-A)).re

private theorem cutoffRankMoment_eigenvalues (T : ℝ) (n : ℕ) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) :
    cutoffRankMoment T n Z =
      ∑ i, let p := cutoffRatioProfile n ((pairedFiniteEigenvalues Z hZ i/T)^2)
        2*p^2-p := by
  let b := pairedSelfAdjointBasis Z hZ
  let eig := pairedFiniteEigenvalues Z hZ
  let ratio := fun i => eig i/T
  let W : H →L[ℂ] H := ((T⁻¹:ℝ):ℂ) • Z
  let A := pairedRealFilter 1 (cutoffScaledPower T n Z)
  let profile := fun i => cutoffRatioProfile n ((ratio i)^2)
  have hW (i : Fin (Module.finrank ℂ H)) : W (b i)=(ratio i:ℂ) • b i := by
    have h := (isSelfAdjoint_iff_isSymmetric.mp hZ).apply_eigenvectorBasis rfl i
    change Z (b i)=(eig i:ℂ) • b i at h
    dsimp only [W]
    rw [smul_apply,h,smul_smul,← Complex.ofReal_mul,← div_eq_inv_mul]
  have hPow (i : Fin (Module.finrank ℂ H)) (m : ℕ) : (W^m) (b i)=(((ratio i)^m:ℝ):ℂ) • b i := by
    induction m with
    | zero => simp
    | succ m hm =>
      rw [pow_succ]
      change (W^m) (W (b i))=(((ratio i)^(m+1):ℝ):ℂ) • b i
      have hre : ratio i*(ratio i)^m=(ratio i)^(m+1) := by rw [pow_succ,mul_comm]
      rw [hW,map_smul,hm,smul_smul,← Complex.ofReal_mul,hre]
  have hA (i : Fin (Module.finrank ℂ H)) : A (b i)=(profile i:ℂ) • b i := by
    have he : cutoffScaledPower T n Z (b i)=(((ratio i)^n:ℝ):ℂ) • b i := hPow i n
    have hh := pairedRealFilter_on_eigenvector zero_le_one (cutoffScaledPower T n Z)
      (cutoffScaledPower_selfAdjoint T n Z hZ) (b i) ((ratio i)^n) he
    have hpow : ((ratio i)^n)^2=((ratio i)^2)^n := by rw [← pow_mul,Nat.mul_comm n 2,pow_mul]
    simpa only [A,profile,cutoffRatioProfile,one_mul,hpow] using hh
  have hdiag (i : Fin (Module.finrank ℂ H)) :
      LinearMap.toMatrix b.toBasis b.toBasis ((2:ℂ) • (A*A)-A).toLinearMap i i =
        ((2*(profile i)^2-profile i:ℝ):ℂ) := by
    rw [LinearMap.toMatrix_apply]
    change b.toBasis.repr ((2:ℂ) • A (A (b i))-A (b i)) i=_
    rw [hA,map_smul,hA,smul_smul,smul_smul,← sub_smul,map_smul]
    have hrepr : b.toBasis.repr (b i) i=1 := by simp
    simp only [smul_apply,smul_eq_mul,hrepr,mul_one,
      Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_ofNat,pow_two,mul_assoc]
  change (finiteOperatorTraceCLM ((2:ℂ) • (A*A)-A)).re=_
  rw [finiteOperatorTraceCLM_apply,LinearMap.trace_eq_matrix_trace ℂ b.toBasis,Matrix.trace]
  simp only [Matrix.diag_apply,hdiag,Complex.re_sum,Complex.ofReal_re,profile,ratio,eig]

private theorem cutoffRankMoment_measurable {X : Type*} [MeasurableSpace X] {Z : X → H →L[ℂ] H}
    (hZ : StronglyMeasurable Z) (hself : ∀ x,IsSelfAdjoint (Z x)) (T : ℝ) (n : ℕ) :
    Measurable (fun x => cutoffRankMoment T n (Z x)) := by
  let W := fun x => cutoffScaledPower T n (Z x)
  have hcont : Continuous (cutoffScaledPower T n : (H →L[ℂ] H) → (H →L[ℂ] H)) :=
    (continuous_id.const_smul ((T⁻¹:ℝ):ℂ)).pow n
  have hW : StronglyMeasurable W := hcont.comp_stronglyMeasurable hZ
  have hminus := pairedDampedResponse_stronglyMeasurable hW (-1) 1
  have hplus := pairedDampedResponse_stronglyMeasurable hW 1 1
  have hdiff : (fun x => ((2:ℂ)*Complex.I)⁻¹ • (pairedDampedResponse (-1) 1 (W x)-
      pairedDampedResponse 1 1 (W x)))=fun x => pairedRealFilter 1 (W x) := by
    funext x
    exact pairedRealFilter_eq_damped_difference zero_le_one _ (cutoffScaledPower_selfAdjoint T n _ (hself x))
  have hF : StronglyMeasurable (fun x => pairedRealFilter 1 (W x)) := by
    rw [← hdiff]
    exact (hminus.sub hplus).const_smul (((2:ℂ)*Complex.I)⁻¹)
  have hpoly : Continuous (fun A : H →L[ℂ] H =>
      (finiteOperatorTraceCLM ((2:ℂ) • (A*A)-A)).re) := by fun_prop
  exact (hpoly.comp_stronglyMeasurable hF).measurable

private theorem cutoffRankMoment_tendsto {T : ℝ} (hT : 0<T) (Z : H →L[ℂ] H) (hZ : IsSelfAdjoint Z) :
    Tendsto (fun n => cutoffRankMoment T n Z) atTop
      (𝓝 (Module.finrank ℂ (LinearMap.range (Z-pairedSpectralCutoff T Z hZ).toLinearMap):ℝ)) := by
  let eig := pairedFiniteEigenvalues Z hZ
  have hiff (x : ℝ) : (1 < (x/T)^2) ↔ T < |x| := by
    rw [← sq_abs (x/T),one_lt_sq_iff₀ (abs_nonneg _),abs_div,abs_of_pos hT,lt_div_iff₀ hT,one_mul]
  have hlim := tendsto_finsetSum (Finset.univ : Finset (Fin (Module.finrank ℂ H))) (fun i _ => by
    simpa only [hiff] using cutoffRatioProfile_polynomial_limit ((eig i/T)^2) (sq_nonneg _))
  have hcard : (∑ i,if T < |eig i| then (1:ℝ) else 0) =
      (Module.finrank ℂ (LinearMap.range (Z-pairedSpectralCutoff T Z hZ).toLinearMap):ℝ) := by
    rw [finrank_range_sub_pairedSpectralCutoff hT.le Z hZ]
    exact Finset.sum_boole (R := ℝ) (fun i => T < |eig i|) _
  have he : (fun n => cutoffRankMoment T n Z) = fun n =>
      ∑ i,(2*(cutoffRatioProfile n ((eig i/T)^2))^2-cutoffRatioProfile n ((eig i/T)^2)) :=
    funext fun n => cutoffRankMoment_eigenvalues T n Z hZ
  rw [he,← hcard]
  exact hlim

theorem measurable_pairedSpectralCutoff_rank {X : Type*} [MeasurableSpace X] {Z : X → H →L[ℂ] H}
    (hZ : StronglyMeasurable Z) (hself : ∀ x,IsSelfAdjoint (Z x)) {T : ℝ} (hT : 0<T) :
    Measurable (fun x => (Module.finrank ℂ
      (LinearMap.range (Z x-pairedSpectralCutoff T (Z x) (hself x)).toLinearMap):ℝ)) :=
  measurable_of_tendsto_metrizable (fun n => cutoffRankMoment_measurable hZ hself T n)
    (tendsto_pi_nhds.mpr fun x => cutoffRankMoment_tendsto hT (Z x) (hself x))

theorem integral_pairedSpectralCutoff_rank_le_filter {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {Z : X → H →L[ℂ] H} (hZ : StronglyMeasurable Z) (hself : ∀ x,IsSelfAdjoint (Z x))
    {T : ℝ} (hT : 0<T)
    (hfiltr : Integrable (fun x => (finiteOperatorTraceCLM (pairedRealFilter T⁻¹ (Z x))).re) μ) :
    let removed := fun x => (Module.finrank ℂ
      (LinearMap.range (Z x-pairedSpectralCutoff T (Z x) (hself x)).toLinearMap):ℝ)
    Integrable removed μ ∧ (∫ x,removed x ∂μ)≤2*(∫ x,(finiteOperatorTraceCLM (pairedRealFilter T⁻¹ (Z x))).re ∂μ) := by
  let removed := fun x => (Module.finrank ℂ
    (LinearMap.range (Z x-pairedSpectralCutoff T (Z x) (hself x)).toLinearMap):ℝ)
  let filtr := fun x => (finiteOperatorTraceCLM (pairedRealFilter T⁻¹ (Z x))).re
  have hb (x : X) : removed x≤2*filtr x := by
    simpa only [removed,filtr,finiteOperatorTraceCLM_apply] using
      finrank_range_sub_pairedSpectralCutoff_le_filter_trace hT (Z x) (hself x)
  have hi : Integrable removed μ := (hfiltr.const_mul 2).mono'
    (measurable_pairedSpectralCutoff_rank hZ hself hT).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp only [removed]; positivity)]
      exact hb x)
  refine ⟨hi,?_⟩
  change (∫ x,removed x ∂μ)≤2*(∫ x,filtr x ∂μ)
  rw [← integral_const_mul]
  exact integral_mono hi (hfiltr.const_mul 2) hb

end Operators
end HighDimPolya

end
end

/-! ## Primary Good Pair Manuscript Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Complex ContDiff ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000

private theorem sourcePairedActiveWidths_pos {J K : ℕ} {az : ℝ} (haz : 0<az)
    (i : Fin ((J+1)+K)) : 0<sourceShiftWidths (J+1) K az i := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [sourceShiftWidths,Fin.addCases_left] using sourceYShiftWidth_pos j.val
  · simpa only [sourceShiftWidths,Fin.addCases_right] using haz

private theorem sourcePairedActiveWidths_clearance {J K : ℕ} (az : ℝ)
    (i : Fin ((J+1)+K)) :
    min (sourceYShiftWidth J/4) (az/4) ≤ sourceShiftWidths (J+1) K az i/4 := by
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [sourceShiftWidths,Fin.addCases_left]
    exact (min_le_left _ _).trans (div_le_div_of_nonneg_right
      (sourceYShiftWidth_antitone (Nat.le_of_lt_succ j.isLt)) (by norm_num))
  · simpa only [sourceShiftWidths,Fin.addCases_right] using
      (min_le_right (sourceYShiftWidth J/4) (az/4))

private theorem measurableSet_positive_unit_of_stronglyMeasurable {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
    (U : X → H →L[ℂ] H) (hU : StronglyMeasurable U) :
    MeasurableSet {r | (U r).IsPositive ∧ IsUnit (U r)} := by
  let : MeasurableSpace (H →L[ℂ] H) := borel _
  let : BorelSpace (H →L[ℂ] H) := ⟨rfl⟩
  have hpos : MeasurableSet {A : H →L[ℂ] H | 0≤A} := CStarAlgebra.isClosed_nonneg.measurableSet
  have hunit : MeasurableSet {A : H →L[ℂ] H | IsUnit A} := Units.isOpen.measurableSet
  have hh : MeasurableSet {r | 0≤U r ∧ IsUnit (U r)} := hU.measurable (hpos.inter hunit)
  simpa only [ContinuousLinearMap.nonneg_iff_isPositive] using hh

theorem exists_primaryGoodPair_manuscript_trace_average {K : ℕ} {ρ τ R S : ℝ}
    (J : ℕ) (t : ℝ) (hK : 0<K) (hρ : 0<ρ) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R)
    (hS : (1:ℝ)/1000≤S) (hTau : ((J:ℝ)+2+S)*(2*τ)≤ρ/8)
    (P : SourceAngularNet K (τ/2)) (m : ↥P.sites × SourceRadialBand → SourceCellMask K)
    (hm : ∀ q,tsupport (m q).mask ⊆ P.conical ((1-τ)*R) ((1+τ)*R) q) :
    ∃ az > 0, az≤1/(K:ℝ) ∧ ∃ C ≥ 0,
      ∀ {d : ℕ} (coords : List (Fin d)) (_ : coords.Nodup) (_ : J+1≤coords.length)
        (count J₂ : ℕ) (_ : J<count) (e : Fin K → Fin d) (_ : Function.Injective e)
        (_ : ∀ k∈coords.take (J+1),∀ j,e j≠k)
        (i j : PrimaryGraftedLeaf coords count J₂ ρ hρ e (SourceCellMask.familyList m)),
        primaryGraftedGoodPair coords count J₂ ρ hρ e m P.opposite
          (fun p => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ p)) i j →
        let left := primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) i
        let right := primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) j
        ∀ (E : ℝ) {threshold : ℝ}, 0<threshold → ∀ γ : ℝ, |γ| * (1+4/threshold)≤1/2 →
          ∀ {M : ℕ}, 2≤M →
          ∀ {H₁ H₂ G₁ G₂ ι₁ ι₂ : Type*}
            [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [FiniteDimensional ℂ H₁]
            [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [FiniteDimensional ℂ H₂]
            [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁] [FiniteDimensional ℂ G₁]
            [NormedAddCommGroup G₂] [InnerProductSpace ℂ G₂] [CompleteSpace G₂] [FiniteDimensional ℂ G₂],
            ∀ (V₁ : H₁ →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict left))
              (V₂ : H₂ →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict right))
              (S₁ : H₁ →L[ℂ] H₁) (hS₁ : IsSelfAdjoint S₁) (L₁ : G₁ →L[ℂ] H₁) (b₁ : HilbertBasis ι₁ ℂ G₁)
              (S₂ : H₂ →L[ℂ] H₂) (hS₂ : IsSelfAdjoint S₂) (L₂ : G₂ →L[ℂ] H₂) (b₂ : HilbertBasis ι₂ ℂ G₂)
              (Q : G₂ →L[ℂ] G₁) {l a : ℝ}, 0<l → 0≤a →
              let width := primaryPairedManuscriptWidths coords e az
              let law := pairedCoordinateIndependentLaw width
              let U₁ := physicalShiftSection V₁ E t R threshold γ e M width
              let U₂ := physicalShiftSection V₂ E t R threshold γ e M width
              let Z₁ := fun r => pairedPhysicalZ S₁ L₁ l (U₁ r)
              let Z₂ := fun r => pairedPhysicalZ S₂ L₂ l (U₂ r)
              let F := fun r => (pairedBlockTrace Q (pairedRealFilter a (Z₁ r)) (pairedRealFilter a (Z₂ r))).re
              Integrable F law ∧ 0≤∫ r,F r ∂law ∧
                (∫ r,F r ∂law)≤(a^2*‖L₁‖^2*(hilbertSchmidtEnergy L₂ b₂).toReal*‖Q‖^2/l^2)*C ∧
                (∀ᵐ r ∂law, ((U₁ r).IsPositive ∧ IsUnit (U₁ r)) ∧ ((U₂ r).IsPositive ∧ IsUnit (U₂ r)) ∧
                  IsUnit (pairedPhysicalPencil S₁ l (U₁ r)) ∧ IsUnit (pairedPhysicalPencil S₂ l (U₂ r))) ∧
                ∀ T>0,
                  let self₁ := fun r => pairedPhysicalZ_isSelfAdjoint S₁ (U₁ r) hS₁
                    (physicalShiftSection_isSelfAdjoint V₁ E t R threshold γ e M width r) L₁ l
                  let self₂ := fun r => pairedPhysicalZ_isSelfAdjoint S₂ (U₂ r) hS₂
                    (physicalShiftSection_isSelfAdjoint V₂ E t R threshold γ e M width r) L₂ l
                  let removed₁ := fun r => (Module.finrank ℂ
                    (LinearMap.range (Z₁ r-pairedSpectralCutoff T (Z₁ r) (self₁ r)).toLinearMap):ℝ)
                  let removed₂ := fun r => (Module.finrank ℂ
                    (LinearMap.range (Z₂ r-pairedSpectralCutoff T (Z₂ r) (self₂ r)).toLinearMap):ℝ)
                  let single₁ := fun r => (finiteOperatorTraceCLM (pairedRealFilter T⁻¹ (Z₁ r))).re
                  let single₂ := fun r => (finiteOperatorTraceCLM (pairedRealFilter T⁻¹ (Z₂ r))).re
                  Integrable removed₁ law ∧ Integrable removed₂ law ∧
                    (∫ r,removed₁ r ∂law)≤(2*(T⁻¹*(hilbertSchmidtEnergy L₁ b₁).toReal/l))*C ∧
                    (∫ r,removed₂ r ∂law)≤(2*(T⁻¹*(hilbertSchmidtEnergy L₂ b₂).toReal/l))*C ∧
                    Integrable single₁ law ∧ Integrable single₂ law ∧
                    (∫ r,single₁ r ∂law)≤(T⁻¹*(hilbertSchmidtEnergy L₁ b₁).toReal/l)*C ∧
                    (∫ r,single₂ r ∂law)≤(T⁻¹*(hilbertSchmidtEnergy L₂ b₂).toReal/l)*C := by
  have hSpos : 0<S := (by norm_num : (0:ℝ)<1/1000).trans_le hS
  obtain ⟨az₀,haz₀,lo,hlo,hi,hhi,hmodel⟩ :=
    primaryGoodPair_uniform_model_paths (A := (J+1)+K) J hρ hτ hτ' hR hSpos.le hTau P m hm
  have hKr : (0:ℝ)<K := Nat.cast_pos.mpr hK
  let az := min (1/(K:ℝ)) (min S (az₀/((K:ℝ)+1)))
  have haz : 0<az := lt_min (by positivity) (lt_min hSpos (by positivity))
  have hazK : az≤1/(K:ℝ) := min_le_left _ _
  have hazS : az≤S := (min_le_right _ _).trans (min_le_left _ _)
  have hazNorm : (K:ℝ)*(az/2)≤az₀ := by
    have hb : az≤az₀/((K:ℝ)+1) := (min_le_right _ _).trans (min_le_right _ _)
    have hc := (le_div_iff₀ (by positivity : (0:ℝ)<(K:ℝ)+1)).mp hb
    nlinarith only [hc,haz.le,mul_nonneg hKr.le haz.le]
  let α := sourceShiftWidths (J+1) K az
  let φ := pairedCoordinateProductDensity α
  let δ := min (sourceYShiftWidth J/4) (az/4)
  have hδ : 0<δ := lt_min (div_pos (sourceYShiftWidth_pos J) (by norm_num)) (by positivity)
  have hα (i : Fin ((J+1)+K)) : 0<α i := sourcePairedActiveWidths_pos haz i
  obtain ⟨hε,hu₀,hu₁⟩ := uniformActivePair_dimensions_pos hδ hlo hhi
  let rate := directionalSectorRate t (lo/hi)
  have hrate : 0<rate := directionalSectorRate_pos t (div_pos hlo hhi)
  obtain ⟨C,hC,havg⟩ := exists_physical_paired_probability_average_bound φ
    (pairedCoordinateProductDensity_contDiff α) (pairedCoordinateProductDensity_compactSupport α hα)
    (pairedCoordinateProductDensity_nonneg α hα) (integral_pairedCoordinateProductDensity α hα)
    hε hu₀ hu₁
  obtain ⟨C₁,_,havgLeft⟩ := exists_physical_single_filter_probability_average_bound φ
    (pairedCoordinateProductDensity_contDiff α) (pairedCoordinateProductDensity_compactSupport α hα)
    (pairedCoordinateProductDensity_nonneg α hα) (integral_pairedCoordinateProductDensity α hα)
    hε hu₀ hu₁
  obtain ⟨C₂,_,havgRight⟩ := exists_physical_single_filter_probability_average_bound φ
    (pairedCoordinateProductDensity_contDiff α) (pairedCoordinateProductDensity_compactSupport α hα)
    (pairedCoordinateProductDensity_nonneg α hα) (integral_pairedCoordinateProductDensity α hα)
    hε hu₀ hu₁
  let pairC := C/(rate*rate)
  let singleC := max (C₁/rate) (C₂/rate)
  let uniformC := max pairC singleC
  have hpairC : 0≤pairC := div_nonneg hC (mul_nonneg hrate.le hrate.le)
  have hpair_le : pairC≤uniformC := le_max_left _ _
  have hsingle_le₁ : C₁/rate≤uniformC := (le_max_left _ _).trans (le_max_right _ _)
  have hsingle_le₂ : C₂/rate≤uniformC := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨az,haz,hazK,uniformC,hpairC.trans hpair_le,?_⟩
  intro d coords hnd hlen count J₂ hcut e he hY i j hg
  dsimp only
  intro E threshold ht γ hγ M hM H₁ H₂ G₁ G₂ ι₁ ι₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    V₁ V₂ S₁ hS₁ L₁ b₁ S₂ hS₂ L₂ b₂ Q l a hl ha
  let width := primaryPairedManuscriptWidths coords e az
  let model := primaryPairedOrderedModel coords hnd hlen e he hY
  let embed := selectedDirectionIsometry model
  have hw (k : Fin d) : 0<width k := primaryPairedManuscriptWidths_pos coords e haz k
  have hrange : range model = {k | k∈coords.take (J+1)} ∪ range e :=
    primaryPairedOrderedModel_range coords hnd hlen e he hY
  have hyearly (k : Fin d) (hk : k∈coords.take (J+1)) : k∈range model := by
    rw [hrange]
    exact Or.inl hk
  have hretained : range e ⊆ range model := by
    rw [hrange]
    exact subset_union_right
  have hwidth : width ∘ model=α := primaryPairedOrderedModel_comp_widths coords hnd hlen e he hY az
  have hmatch (k : Fin ((J+1)+K)) : width (model k)=α k := congrFun hwidth k
  have happly (x : Ambient ((J+1)+K)) (k : Fin ((J+1)+K)) : embed x (model k)=x k :=
    selectedDirection_apply_selected model model.injective x k
  have hcenter (x : Ambient ((J+1)+K)) (hx : x∈tsupport φ) (k : Fin d) :
      |embed x k|≤width k/2 := by
    by_cases hk : k∈range model
    · obtain ⟨k,rfl⟩ := hk
      rw [happly,hmatch]
      exact pairedCoordinateProductDensity_tsupport α hα hx k
    · have hz : embed x k=0 := selectedDirection_apply_notMem model x hk
      rw [hz,abs_zero]
      exact (div_pos (hw k) (by norm_num)).le
  let left := primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) i
  let right := primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) j
  have hpaths (sl sr : Bool) (x : Ambient ((J+1)+K)) (hx : x∈tsupport φ) :
      ∃ v : Ambient ((J+1)+K), ‖v‖=1 ∧
        HasFrozenPairPaths (range model) embed x v left right sl sr E t R threshold γ e M width
          (uniformActivePairHalfWidth δ lo hi) (uniformActivePairHeight lo hi) rate := by
    have hcen (k : Fin d) : |embed x k|≤S := by
      have hwS := primaryPairedManuscriptWidths_bound coords e hS hazS k
      have hh := hcenter x hx k
      have hp := (hw k).le
      linarith only [hh,hp,hwS]
    have hZ : ‖selectedCoordinates e (embed x)‖≤az₀ := calc
      _ ≤ ∑ k : Fin K, |embed x (e k)| := euclidean_norm_le_coordinate_abs_sum _
      _ ≤ ∑ _ : Fin K,az/2 := by
        apply Finset.sum_le_sum
        intro k _
        have hk := hcenter x hx (e k)
        rw [show width (e k)=az from primaryPairedManuscriptWidths_retained coords e az k] at hk
        exact hk
      _ = (K:ℝ)*(az/2) := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      _ ≤ az₀ := hazNorm
    have hclear (k : Fin ((J+1)+K)) : |x k|+δ<width (model k) := by
      rw [hmatch]
      have ha := pairedCoordinateProductDensity_tsupport α hα hx k
      have hd := sourcePairedActiveWidths_clearance (J:=J) (K:=K) az k
      linarith only [ha,hd,hα k]
    exact hmodel coords count J₂ hcut e he hY i j hg model hyearly hretained sl sr x hcen hZ
      width (fun k => (hw k).le) hδ hclear E t ht γ hγ hM
  let ν := pairedFrozenCoordinateLaw model width
  have : IsProbabilityMeasure ν := pairedFrozenCoordinateLaw_isProbability model width hw
  have hν := ae_pairedFrozenCoordinateLaw_admissible model width hw
  have hlocal := havg (left := left) (right := right) (range model) embed E t R threshold γ e M width
    (fun k => (hw k).le) hrate hpaths ν hν V₁ V₂ S₁ hS₁ L₁ b₁ S₂ hS₂ L₂ b₂ Q hl ha
  have hlaw : pairedShiftProbabilityLaw φ embed ν=pairedCoordinateIndependentLaw width := by
    change pairedShiftProbabilityLaw (pairedCoordinateProductDensity α) (selectedDirectionIsometry model)
      (pairedFrozenCoordinateLaw model width)=_
    rw [← hwidth]
    exact pairedShiftProbabilityLaw_eq_independent model width hw
  let U₁ := physicalShiftSection V₁ E t R threshold γ e M width
  let U₂ := physicalShiftSection V₂ E t R threshold γ e M width
  let positiveUnits := {r | ((U₁ r).IsPositive ∧ IsUnit (U₁ r)) ∧ ((U₂ r).IsPositive ∧ IsUnit (U₂ r))}
  have hmeas : MeasurableSet positiveUnits :=
    (measurableSet_positive_unit_of_stronglyMeasurable U₁
      (physicalShiftSection_stronglyMeasurable V₁ E t R threshold γ e M width (fun k => (hw k).le))).inter
    (measurableSet_positive_unit_of_stronglyMeasurable U₂
      (physicalShiftSection_stronglyMeasurable V₂ E t R threshold γ e M width (fun k => (hw k).le)))
  have hpos : ∀ᵐ r ∂pairedCoordinateIndependentLaw width, r∈positiveUnits := by
    rw [← hlaw]
    apply ae_pairedShiftProbabilityLaw_of_frozen φ (pairedCoordinateProductDensity_contDiff α).continuous.measurable
      embed ν positiveUnits hmeas
    filter_upwards [hν] with frozen hf
    filter_upwards with x hx
    obtain ⟨v,_,hp⟩ := hpaths false false x (subset_tsupport φ hx)
    obtain ⟨T,_,hrect,⟨pl⟩,⟨pr⟩⟩ := hp frozen hf.1 hf.2 0 (by simpa only [norm_zero] using hε.le)
    have hzero : ((0:ℝ):ℂ)∈T := hrect (Complex.mem_reProdIm.mpr (by
      simp only [Complex.ofReal_re,Complex.ofReal_im,mem_Icc]
      exact ⟨⟨neg_nonpos.mpr hε.le,hε.le⟩,le_rfl,hu₀.le⟩))
    let r₀ := frozen+embed (x+(0:Ambient ((J+1)+K)))
    have h₁ : pl.sectionOperator V₁ ((0:ℝ):ℂ)=U₁ (frozen+embed x) := by
      simpa only [r₀,U₁,zero_smul,add_zero] using
        pl.sectionOperator_eq_physicalShift V₁ E t R threshold γ e M width r₀ (embed v) hzero
    have h₂ : pr.sectionOperator V₂ ((0:ℝ):ℂ)=U₂ (frozen+embed x) := by
      simpa only [r₀,U₂,zero_smul,add_zero] using
        pr.sectionOperator_eq_physicalShift V₂ E t R threshold γ e M width r₀ (embed v) hzero
    change ((U₁ (frozen+embed x)).IsPositive ∧ IsUnit (U₁ (frozen+embed x))) ∧
      ((U₂ (frozen+embed x)).IsPositive ∧ IsUnit (U₂ (frozen+embed x)))
    rw [← h₁,← h₂]
    have hp₁ := pl.finite_pencil_real V₁ S₁ hS₁ L₁ l hzero (by simp)
    have hp₂ := pr.finite_pencil_real V₂ S₂ hS₂ L₂ l hzero (by simp)
    exact ⟨⟨hp₁.2.1,hp₁.1⟩,hp₂.2.1,hp₂.1⟩
  dsimp only at hlocal
  rw [hlaw] at hlocal
  refine ⟨hlocal.1,hlocal.2.1,?_,?_,?_⟩
  · apply hlocal.2.2.1.trans
    let numerator := a^2*‖L₁‖^2*(hilbertSchmidtEnergy L₂ b₂).toReal*‖Q‖^2
    calc
      numerator/(l^2*rate*rate)*C = (numerator/l^2)*pairC := by
        dsimp only [pairC]
        field_simp [hl.ne',hrate.ne']
      _ ≤ (numerator/l^2)*uniformC := mul_le_mul_of_nonneg_left hpair_le (by
        dsimp only [numerator]
        positivity)
  · filter_upwards [hpos,hlocal.2.2.2] with r hu hpencil
    exact ⟨hu.1,hu.2,hpencil⟩
  · intro T hT
    have hpath₁ (x : Ambient ((J+1)+K)) (hx : x∈tsupport φ) : ∃ v : Ambient ((J+1)+K), ‖v‖=1 ∧
        HasFrozenSinglePath (range model) embed x v left true E t R threshold γ e M width
          (uniformActivePairHalfWidth δ lo hi) (uniformActivePairHeight lo hi) rate := by
      obtain ⟨v,hv,hp⟩ := hpaths true true x hx
      exact ⟨v,hv,hp.left_path⟩
    have hpath₂ (x : Ambient ((J+1)+K)) (hx : x∈tsupport φ) : ∃ v : Ambient ((J+1)+K), ‖v‖=1 ∧
        HasFrozenSinglePath (range model) embed x v right true E t R threshold γ e M width
          (uniformActivePairHalfWidth δ lo hi) (uniformActivePairHeight lo hi) rate := by
      obtain ⟨v,hv,hp⟩ := hpaths true true x hx
      exact ⟨v,hv,hp.right_path⟩
    have htinv : 0≤T⁻¹ := inv_nonneg.mpr hT.le
    have hsingle₁ := havgLeft (support := left) (range model) embed E t R threshold γ e M width
      (fun k => (hw k).le) hrate hpath₁ ν hν V₁ S₁ hS₁ L₁ b₁ hl htinv
    have hsingle₂ := havgRight (support := right) (range model) embed E t R threshold γ e M width
      (fun k => (hw k).le) hrate hpath₂ ν hν V₂ S₂ hS₂ L₂ b₂ hl htinv
    dsimp only at hsingle₁ hsingle₂
    rw [hlaw] at hsingle₁ hsingle₂
    let law := pairedCoordinateIndependentLaw width
    let Z₁ := fun r => pairedPhysicalZ S₁ L₁ l (U₁ r)
    let Z₂ := fun r => pairedPhysicalZ S₂ L₂ l (U₂ r)
    let self₁ (r : Ambient d) : IsSelfAdjoint (Z₁ r) := pairedPhysicalZ_isSelfAdjoint S₁ (U₁ r) hS₁
      (physicalShiftSection_isSelfAdjoint V₁ E t R threshold γ e M width r) L₁ l
    let self₂ (r : Ambient d) : IsSelfAdjoint (Z₂ r) := pairedPhysicalZ_isSelfAdjoint S₂ (U₂ r) hS₂
      (physicalShiftSection_isSelfAdjoint V₂ E t R threshold γ e M width r) L₂ l
    have hZ₁ : StronglyMeasurable Z₁ := pairedPhysicalZ_stronglyMeasurable
      (physicalShiftSection_stronglyMeasurable V₁ E t R threshold γ e M width (fun k => (hw k).le)) S₁ L₁ l
    have hZ₂ : StronglyMeasurable Z₂ := pairedPhysicalZ_stronglyMeasurable
      (physicalShiftSection_stronglyMeasurable V₂ E t R threshold γ e M width (fun k => (hw k).le)) S₂ L₂ l
    obtain ⟨hInt₁,hRank₁⟩ := integral_pairedSpectralCutoff_rank_le_filter law hZ₁ self₁ hT hsingle₁.1
    obtain ⟨hInt₂,hRank₂⟩ := integral_pairedSpectralCutoff_rank_le_filter law hZ₂ self₂ hT hsingle₂.1
    have hscale (energy localC : ℝ) (henergy : 0≤energy) (hC : localC/rate≤uniformC) :
        T⁻¹*energy/(l*rate)*localC≤(T⁻¹*energy/l)*uniformC := calc
      _ = (T⁻¹*energy/l)*(localC/rate) := by
        field_simp [hl.ne',hrate.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
    have htrace₁ := hsingle₁.2.2.trans (hscale _ _ ENNReal.toReal_nonneg hsingle_le₁)
    have htrace₂ := hsingle₂.2.2.trans (hscale _ _ ENNReal.toReal_nonneg hsingle_le₂)
    exact ⟨hInt₁,hInt₂,
      hRank₁.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left htrace₁ (by norm_num : (0:ℝ)≤2)),
      hRank₂.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left htrace₂ (by norm_num : (0:ℝ)≤2)),
      hsingle₁.1,hsingle₂.1,htrace₁,htrace₂⟩

end HighDimPolya

end
end

/-! ## Primary Good Family Count Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 220000

universe u

local instance {label : Type*} [Fintype label] {family : label → Type*}
    [∀ idx, NormedAddCommGroup (family idx)]
    [∀ idx, InnerProductSpace ℂ (family idx)] [∀ idx, FiniteDimensional ℂ (family idx)] :
    FiniteDimensional ℂ (PiLp 2 family) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).injective

theorem exists_primaryGoodFamily_manuscript_count_average {K : ℕ} {ρ τ R S : ℝ}
    (J : ℕ) (t : ℝ) (hK : 0<K) (hρ : 0<ρ) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R)
    (hS : (1:ℝ)/1000≤S) (hTau : ((J:ℝ)+2+S)*(2*τ)≤ρ/8)
    (net : SourceAngularNet K (τ/2)) (masks : ↥net.sites × SourceRadialBand → SourceCellMask K)
    (hm : ∀ cell,tsupport (masks cell).mask ⊆ net.conical ((1-τ)*R) ((1+τ)*R) cell) :
    ∃ az > 0, az≤1/(K:ℝ) ∧ ∃ C ≥ 0,
      ∀ {d : ℕ} (coords : List (Fin d)) (_ : coords.Nodup) (_ : J+1≤coords.length)
        (count J₂ : ℕ) (_ : J<count) (retained : Fin K → Fin d) (_ : Function.Injective retained)
        (_ : ∀ coord∈coords.take (J+1),∀ idx,retained idx≠coord)
        {label : Type*} [Fintype label]
        (leaf : label → PrimaryGraftedLeaf coords count J₂ ρ hρ retained (SourceCellMask.familyList masks)),
        let good := fun row col => primaryGraftedGoodPair coords count J₂ ρ hρ retained masks net.opposite
          (fun point => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ point)) (leaf row) (leaf col)
        let support := fun idx => primaryGraftedOutputSupport coords count J₂ ρ hρ retained
          (SourceCellMask.familyList masks) (leaf idx)
        (∀ row,∃ col,good row col) →
        ∀ (E : ℝ) {threshold : ℝ}, 0<threshold → ∀ γ : ℝ, |γ| * (1+4/threshold)≤1/2 →
          ∀ {M : ℕ}, 2≤M →
          ∀ {spaces auxiliary : label → Type u}
            [∀ idx,NormedAddCommGroup (spaces idx)] [∀ idx,InnerProductSpace ℂ (spaces idx)]
            [∀ idx,CompleteSpace (spaces idx)] [∀ idx,FiniteDimensional ℂ (spaces idx)]
            [∀ idx,NormedAddCommGroup (auxiliary idx)] [∀ idx,InnerProductSpace ℂ (auxiliary idx)]
            [∀ idx,CompleteSpace (auxiliary idx)] [∀ idx,FiniteDimensional ℂ (auxiliary idx)],
            ∀ (sectionMap : ∀ idx,spaces idx →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict (support idx)))
              (reference : ∀ idx,spaces idx →L[ℂ] spaces idx) (href : ∀ idx,IsSelfAdjoint (reference idx))
              (maps : ∀ idx,auxiliary idx →L[ℂ] spaces idx)
              (sign : PiLp 2 auxiliary →L[ℂ] PiLp 2 auxiliary) (hsign : IsSelfAdjoint sign)
              (_ : sign*sign=1) (_ : ∀ idx,pairedFiniteBlockEntry sign idx idx=0)
              (_ : ∀ row col,pairedFiniteBlockEntry sign row col≠0 → good row col)
              (inclusive : Bool) {level cutoff : ℝ}, 0<level → 0<cutoff →
              let width := primaryPairedManuscriptWidths coords retained az
              let law := pairedCoordinateIndependentLaw width
              let weight := fun point idx => physicalShiftSection (sectionMap idx) E t R threshold γ retained M width point
              let global := fun point => pairedFiniteBlockDiagonal (weight point)
              let hglobal := fun point => pairedFiniteBlockDiagonal_isSelfAdjoint (weight point)
                (fun idx => physicalShiftSection_isSelfAdjoint (sectionMap idx) E t R threshold γ retained M width point)
              let base := pairedFiniteBlockDiagonal reference
              let hbase := pairedFiniteBlockDiagonal_isSelfAdjoint reference href
              let perturbation := pairedInertiaCoupling (pairedFiniteBlockMap maps) sign
              let hpert := pairedInertiaCoupling_isSelfAdjoint (pairedFiniteBlockMap maps) sign hsign
              let energy := fun idx => (hilbertSchmidtEnergy (maps idx)
                (stdOrthonormalBasis ℂ (auxiliary idx)).toHilbertBasis).toReal
              let loss := fun point =>
                |(pairedFinitePencilCount inclusive (base+perturbation) (hbase.add hpert) level
                    (global point) (hglobal point):ℝ) -
                  pairedFinitePencilCount inclusive base hbase level (global point) (hglobal point)|
              Integrable loss law ∧
                (∫ point,loss point ∂law) ≤
                  2*(∑ idx,(cutoff⁻¹*energy idx/level)*C) +
                  (1+cutoff^2)^2*(∑ row,∑ col,
                    (‖maps row‖^2*energy col*‖pairedFiniteBlockEntry sign row col‖^2/level^2)*C) ∧
                (∀ᵐ point ∂law,∀ idx,(weight point idx).IsPositive ∧ IsUnit (weight point idx)) ∧
                ∀ (idx : label) (changeOp : spaces idx →L[ℂ] spaces idx) (hchange : IsSelfAdjoint changeOp),
                  let diagonalLoss := fun point =>
                    |(pairedFinitePencilCount inclusive (reference idx+changeOp) ((href idx).add hchange) level
                        (weight point idx)
                        (physicalShiftSection_isSelfAdjoint (sectionMap idx) E t R threshold γ retained M width point):ℝ) -
                      pairedFinitePencilCount inclusive (reference idx) (href idx) level (weight point idx)
                        (physicalShiftSection_isSelfAdjoint (sectionMap idx) E t R threshold γ retained M width point)|
                  Integrable diagonalLoss law ∧ (∫ point,diagonalLoss point ∂law) ≤
                    (4*(extendedTraceNorm changeOp).toReal/level)*C := by
  obtain ⟨az,haz,hazK,C,hC,havg⟩ :=
    exists_primaryGoodPair_manuscript_trace_average J t hK hρ hτ hτ' hR hS hTau net masks hm
  refine ⟨az,haz,hazK,C,hC,?_⟩
  intro d coords hnodup hlength count J₂ hcount retained hretained hdisjoint label _ leaf good support
    hpartners E threshold hthreshold γ hγ M hM spaces auxiliary _ _ _ _ _ _ _ _
    sectionMap reference href maps sign hsign hinvol hzero hgood inclusive level cutoff hl hcut
    width law weight global hglobal base hbase perturbation hpert energy loss
  have hw (idx : Fin d) : 0<width idx := primaryPairedManuscriptWidths_pos coords retained haz idx
  let : IsProbabilityMeasure law := pairedCoordinateIndependentLaw_isProbability width hw
  let basis := fun idx => (stdOrthonormalBasis ℂ (auxiliary idx)).toHilbertBasis
  let reduced := fun point idx => pairedPhysicalZ (reference idx) (maps idx) level (weight point idx)
  let single := fun idx point => (finiteOperatorTraceCLM (pairedRealFilter cutoff⁻¹ (reduced point idx))).re
  let pair := fun row col point => (pairedBlockTrace (pairedFiniteBlockEntry sign row col)
    (pairedRealFilter 1 (reduced point row)) (pairedRealFilter 1 (reduced point col))).re
  have hpairEstimate (row col : label) (hpair : good row col) :=
    havg coords hnodup hlength count J₂ hcount retained hretained hdisjoint (leaf row) (leaf col) hpair
      E hthreshold γ hγ hM (sectionMap row) (sectionMap col)
      (reference row) (href row) (maps row) (basis row)
      (reference col) (href col) (maps col) (basis col) (pairedFiniteBlockEntry sign row col) hl
      (zero_le_one : (0:ℝ)≤1)
  have hdata (row : label) :
      (∀ᵐ point ∂law,(weight point row).IsPositive ∧ IsUnit (weight point row) ∧
        IsUnit (pairedPhysicalPencil (reference row) level (weight point row))) ∧
      Integrable (single row) law ∧ (∫ point,single row point ∂law)≤(cutoff⁻¹*energy row/level)*C := by
    obtain ⟨col,hpair⟩ := hpartners row
    obtain ⟨_,_,_,hregular,htail⟩ := hpairEstimate row col hpair
    obtain ⟨_,_,_,_,hint,_,hbound,_⟩ := htail cutoff hcut
    refine ⟨?_,hint,hbound⟩
    filter_upwards [hregular] with point hp
    exact ⟨hp.1.1,hp.1.2,hp.2.2.1⟩
  have hpair (row col : label) : Integrable (pair row col) law ∧
      (∫ point,pair row col point ∂law)≤(‖maps row‖^2*energy col*
        ‖pairedFiniteBlockEntry sign row col‖^2/level^2)*C := by
    by_cases hq : pairedFiniteBlockEntry sign row col=0
    · have he : pair row col=0 := by
        funext point
        simp [pair,hq,pairedBlockTrace]
      simp [he,hq]
    · obtain ⟨hint,_,hbound,_,_⟩ := hpairEstimate row col (hgood row col hq)
      exact ⟨hint,by simpa using hbound⟩
  have hregular : ∀ᵐ point ∂law,∀ idx,(weight point idx).IsPositive ∧ IsUnit (weight point idx) ∧
      IsUnit (pairedPhysicalPencil (reference idx) level (weight point idx)) :=
    ae_all_iff.mpr fun idx => (hdata idx).1
  have hmeas (idx : label) : StronglyMeasurable (fun point => weight point idx) :=
    physicalShiftSection_stronglyMeasurable (sectionMap idx) E t R threshold γ retained M width (fun coord => (hw coord).le)
  have hself (point : Ambient d) (idx : label) : IsSelfAdjoint (weight point idx) :=
    physicalShiftSection_isSelfAdjoint (sectionMap idx) E t R threshold γ retained M width point
  have hcompare := integral_abs_pairedFinitePencilCount_le_filter_sums law inclusive weight hmeas hself
    reference href level hregular maps sign hsign hinvol hzero hcut
  have hav := hcompare (fun idx => (hdata idx).2.1) (fun row col _ => (hpair row col).1)
  refine ⟨hav.1,hav.2.trans ?_,?_,?_⟩
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ => (hdata idx).2.2) (by norm_num)
    · exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun row _ =>
          (Finset.sum_le_sum fun col _ => (hpair row col).2).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun col _ _ => by
              have he : 0 ≤ energy col := ENNReal.toReal_nonneg
              positivity))) (sq_nonneg _)
  · filter_upwards [hregular] with point hp idx
    exact ⟨(hp idx).1,(hp idx).2.1⟩
  · intro row changeOp hchange diagonalLoss
    let column := pairedHermitianColumn changeOp hchange
    let localBasis := (stdOrthonormalBasis ℂ (spaces row)).toHilbertBasis
    let localFilter := fun point =>
      (finiteOperatorTraceCLM (pairedRealFilter 2 (pairedPhysicalZ (reference row)
        column level (weight point row)))).re
    obtain ⟨col,hneighbor⟩ := hpartners row
    have hfilterData := havg coords hnodup hlength count J₂ hcount retained hretained hdisjoint
      (leaf row) (leaf col) hneighbor E hthreshold γ hγ hM (sectionMap row) (sectionMap col)
      (reference row) (href row) column localBasis (reference col) (href col) (maps col) (basis col)
      (0 : auxiliary col →L[ℂ] spaces row) hl (le_refl (0:ℝ))
    obtain ⟨_,_,_,_,htail⟩ := hfilterData
    obtain ⟨_,_,_,_,hifilter,_,hbfilter,_⟩ := htail (1/2) (by norm_num)
    have hfilter : Integrable localFilter law ∧
        (∫ point,localFilter point ∂law)≤(2*(hilbertSchmidtEnergy column localBasis).toReal/level)*C := by
      simpa only [localFilter,show ((1/2:ℝ)⁻¹) = 2 by norm_num] using And.intro hifilter hbfilter
    have hcount := integral_abs_pairedFinitePencilCount_le_single_filter law inclusive
      (fun point => weight point row) (hmeas row) (fun point => hself point row)
      (reference row) changeOp (href row) hchange level (hdata row).1 hfilter.1
    have henergy := pairedHermitianColumn_energy_le_traceNorm changeOp hchange localBasis
    refine ⟨hcount.1,hcount.2.trans ?_⟩
    calc
      2*(∫ point,localFilter point ∂law) ≤ 2*((2*(hilbertSchmidtEnergy column localBasis).toReal/level)*C) :=
        mul_le_mul_of_nonneg_left hfilter.2 (by norm_num)
      _ = (4*(hilbertSchmidtEnergy column localBasis).toReal/level)*C := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left henergy (by norm_num)) hl.le) hC

end HighDimPolya

end
end

/-! ## Primary Good Count Average -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000
set_option synthInstance.maxHeartbeats 220000

universe u

local instance {label : Type*} [Fintype label] {family : label → Type*}
    [∀ idx, NormedAddCommGroup (family idx)]
    [∀ idx, InnerProductSpace ℂ (family idx)] [∀ idx, FiniteDimensional ℂ (family idx)] :
    FiniteDimensional ℂ (PiLp 2 family) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).injective

theorem primaryGraftedGoodPair_symmetric {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (retained : Fin K → Fin d)
    {ν : Type*} [Fintype ν] (masks : ν × SourceRadialBand → SourceCellMask K)
    (opposite : ν → ν) (hopposite : Function.Involutive opposite)
    (first : PrimarySelectedLeaf coords count J₂ ρ hρ → Prop) :
    (∀ ⦃i j⦄, (primaryGraftedGoodPair coords count J₂ ρ hρ retained masks opposite first) i j → (primaryGraftedGoodPair coords count J₂ ρ hρ retained masks opposite first) j i) := by
  intro left right hgood
  obtain ⟨outer,inner,ho,hi,hpair⟩ := hgood
  refine ⟨inner,outer,hi,ho,?_⟩
  rcases hpair with ⟨hne,hopp⟩ | ⟨hsame,hp,hq,hfirst,hsecond,hne⟩
  · refine Or.inl ⟨hne.symm,?_⟩
    intro he
    apply hopp
    rw [he,hopposite]
  · exact Or.inr ⟨hsame.symm,hq,hp,hsecond,hfirst,hne.symm⟩

theorem exists_primaryGoodFamily_manuscript_actual_count_average {K : ℕ} {ρ τ R S : ℝ}
    (J : ℕ) (t : ℝ) (hK : 0<K) (hρ : 0<ρ) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R)
    (hS : (1:ℝ)/1000≤S) (hTau : ((J:ℝ)+2+S)*(2*τ)≤ρ/8)
    (net : SourceAngularNet K (τ/2)) (masks : ↥net.sites × SourceRadialBand → SourceCellMask K)
    (hm : ∀ cell,tsupport (masks cell).mask ⊆ net.conical ((1-τ)*R) ((1+τ)*R) cell) :
    ∃ az > 0, az≤1/(K:ℝ) ∧ ∃ C ≥ 0,
      ∀ {d : ℕ} (coords : List (Fin d)) (_ : coords.Nodup) (_ : J+1≤coords.length)
        (count J₂ : ℕ) (_ : J<count) (retained : Fin K → Fin d) (_ : Function.Injective retained)
        (_ : ∀ coord∈coords.take (J+1),∀ idx,retained idx≠coord)
        {label : Type u} [Fintype label] [LinearOrder label]
        (leaf : label → PrimaryGraftedLeaf coords count J₂ ρ hρ retained (SourceCellMask.familyList masks)),
        let good := fun row col => primaryGraftedGoodPair coords count J₂ ρ hρ retained masks net.opposite
          (fun point => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ point)) (leaf row) (leaf col)
        let support := fun idx => primaryGraftedOutputSupport coords count J₂ ρ hρ retained
          (SourceCellMask.familyList masks) (leaf idx)
        (∀ row,∃ col,good row col) →
        ∀ (E : ℝ) {threshold : ℝ}, 0<threshold → ∀ γ : ℝ, |γ| * (1+4/threshold)≤1/2 →
          ∀ {M : ℕ}, 2≤M →
          ∀ {spaces : label → Type u}
            [∀ idx,NormedAddCommGroup (spaces idx)] [∀ idx,InnerProductSpace ℂ (spaces idx)]
            [∀ idx,CompleteSpace (spaces idx)] [∀ idx,FiniteDimensional ℂ (spaces idx)],
            ∀ (sectionMap : ∀ idx,spaces idx →ₗᵢ[ℂ] Lp ℂ 2 ((angularFrequencyMeasure d).restrict (support idx)))
              (reference : ∀ idx,spaces idx →L[ℂ] spaces idx) (href : ∀ idx,IsSelfAdjoint (reference idx))
              (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hop : IsSelfAdjoint operator)
              (_ : ∀ row col,¬good row col → pairedFiniteBlockEntry operator row col=0)
              (inclusive : Bool) {level ε cutoff : ℝ}, 0<level → 0<ε → 0<cutoff →
              let width := primaryPairedManuscriptWidths coords retained az
              let law := pairedCoordinateIndependentLaw width
              let weight := fun point idx => physicalShiftSection (sectionMap idx) E t R threshold γ retained M width point
              let global := fun point => pairedFiniteBlockDiagonal (weight point)
              let hglobal := fun point => pairedFiniteBlockDiagonal_isSelfAdjoint (weight point)
                (fun idx => physicalShiftSection_isSelfAdjoint (sectionMap idx) E t R threshold γ retained M width point)
              let base := pairedFiniteBlockDiagonal reference
              let hbase := pairedFiniteBlockDiagonal_isSelfAdjoint reference href
              let loss := fun point => pairedFinitePencilAbsDifference inclusive (base+operator) base
                (hbase.add hop) hbase level (global point) (hglobal point)
              Integrable loss law ∧
                (∫ point,loss point ∂law) ≤
                   ((4*cutoff⁻¹/level + 2*(1+cutoff^2)^2*(Fintype.card label:ℝ)^2*ε/level^2) *
                       pairedActualEdgeTraceBudget operator good +
                     8*(pairedActualEdgeSquareBudget operator good/ε)/level)*C ∧
                (∀ᵐ point ∂law,∀ idx,(weight point idx).IsPositive ∧ IsUnit (weight point idx)) := by
  obtain ⟨az,haz,hazK,C,hC,havg⟩ :=
    exists_primaryGoodFamily_manuscript_count_average J t hK hρ hτ hτ' hR hS hTau net masks hm
  refine ⟨az,haz,hazK,C,hC,?_⟩
  intro d coords hnodup hlength count J₂ hcount retained hretained hdisjoint label _ _ leaf good support
    hpartners E threshold hthreshold γ hγ M hM spaces _ _ _ _ sectionMap reference href operator hop hzero
    inclusive level ε cutoff hl hε hcut width law weight global hglobal base hbase loss
  let first := fun point => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ point)
  have hsymm : (∀ ⦃i j⦄, good i j → good j i) := fun _ _ hp =>
    primaryGraftedGoodPair_symmetric coords count J₂ ρ hρ retained masks net.opposite net.opposite_opposite first hp
  have hloop (row : label) : ¬good row row := fun hp =>
    primaryGraftedGoodPair_ne coords count J₂ ρ hρ retained masks net.opposite first hp rfl
  have hw (idx : Fin d) : 0 < width idx := primaryPairedManuscriptWidths_pos coords retained haz idx
  let : IsProbabilityMeasure law := pairedCoordinateIndependentLaw_isProbability width hw
  let maps := pairedActualEdgeRow operator good ε true
  let sign := pairedActualEdgeSign operator hsymm
  have hsign : IsSelfAdjoint sign := pairedActualEdgeSign_isSelfAdjoint operator hsymm
  have hinvol : sign*sign=1 := pairedActualEdgeSign_involution operator hsymm
  have hsignZero (row : label) : pairedFiniteBlockEntry sign row row=0 :=
    pairedActualEdgeSign_entry_zero operator hsymm (hloop row)
  have hgood (row col : label) : pairedFiniteBlockEntry sign row col≠0 → good row col := by
    intro hne
    by_contra hbad
    exact hne (pairedActualEdgeSign_entry_zero operator hsymm hbad)
  let small := pairedActualEdgeCoupling operator hsymm ε true
  let hsmall := pairedActualEdgeCoupling_isSelfAdjoint operator hsymm ε true
  let shifted := fun upper idx => reference idx+pairedActualEdgeSignedGram operator good ε upper idx
  let hshifted := fun upper idx => (href idx).add (pairedActualEdgeSignedGram_isSelfAdjoint operator good ε upper idx)
  let shiftDiag := fun upper => pairedFiniteBlockDiagonal (shifted upper)
  let hshiftDiag := fun upper => pairedFiniteBlockDiagonal_isSelfAdjoint (shifted upper) (hshifted upper)
  let hself := fun point idx => physicalShiftSection_isSelfAdjoint (sectionMap idx) E t R threshold γ retained M width point
  let retainedLoss := fun upper point => pairedFinitePencilAbsDifference inclusive (shiftDiag upper+small)
    (shiftDiag upper) ((hshiftDiag upper).add hsmall) (hshiftDiag upper) level (global point) (hglobal point)
  let diagonalLoss := fun upper idx point => pairedFinitePencilAbsDifference inclusive (shifted upper idx)
    (reference idx) (hshifted upper idx) (href idx) level (weight point idx) (hself point idx)
  have hraw (family : ∀ idx,spaces idx →L[ℂ] spaces idx) (hfamily : ∀ idx,IsSelfAdjoint (family idx)) :=
    havg coords hnodup hlength count J₂ hcount retained hretained hdisjoint leaf hpartners E hthreshold γ hγ hM
      (auxiliary := PairedActualEdgeRows operator good)
      sectionMap family hfamily maps sign hsign hinvol hsignZero hgood inclusive hl hcut
  have hunit : ∀ᵐ point ∂law,∀ idx, IsUnit (weight point idx) := by
    filter_upwards [(hraw reference href).2.2.1] with point hp idx
    exact (hp idx).2
  let budget := ((2*cutoff⁻¹/level+(1+cutoff^2)^2*(Fintype.card label:ℝ)^2*ε/level^2)*
    pairedActualEdgeTraceBudget operator good)*C
  let diagBudget := (4*(pairedActualEdgeSquareBudget operator good/ε)/level)*C
  have hret (upper : Bool) :
      Integrable (retainedLoss upper) law ∧ (∫ point,retainedLoss upper point ∂law) ≤ budget := by
    have hh := hraw (shifted upper) (hshifted upper)
    have hc := pairedActualEdge_retained_average_cost_le operator hop hsymm hε.le hcut hl hC
    dsimp only at hc
    exact ⟨hh.1,hh.2.1.trans hc⟩
  have hrow (upper : Bool) (idx : label) : Integrable (diagonalLoss upper idx) law ∧
      (∫ point,diagonalLoss upper idx point ∂law)≤
        (4*(extendedTraceNorm (pairedActualEdgeSignedGram operator good ε upper idx)).toReal/level)*C :=
    (hraw reference href).2.2.2 idx _ (pairedActualEdgeSignedGram_isSelfAdjoint operator good ε upper idx)
  have hdiag (upper : Bool) : (∑ idx,∫ point,diagonalLoss upper idx point ∂law) ≤ diagBudget := by
    let gramNorm := fun idx => (extendedTraceNorm (pairedActualEdgeSignedGram operator good ε upper idx)).toReal
    calc
      _ ≤ ∑ idx,(4*gramNorm idx/level)*C := Finset.sum_le_sum fun idx _ => (hrow upper idx).2
      _ = (4*(∑ idx,gramNorm idx)/level)*C := by
        rw [← Finset.sum_mul,← Finset.sum_div,← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pairedActualEdgeSignedGram_sum_traceNorm_le operator hop good hε upper)
          (by norm_num)) hl.le) hC
  have hmeas (idx : label) : StronglyMeasurable (fun point => weight point idx) :=
    physicalShiftSection_stronglyMeasurable (sectionMap idx) E t R threshold γ retained M width
      (fun coord => (hw coord).le)
  have hh := integral_pairedActualEdgeLoss_le_four_terms (adjacent := good) law inclusive weight hmeas
    hself hunit reference href operator hop hsymm hloop hzero level ε
  have hbound := hh (fun upper => (hret upper).1) (fun upper idx => (hrow upper idx).1)
  refine ⟨hbound.1,hbound.2.trans ?_,(hraw reference href).2.2.1⟩
  calc
    _ ≤ budget+diagBudget+budget+diagBudget :=
      add_le_add (add_le_add (add_le_add (hret false).2 (hdiag false)) (hret true).2) (hdiag true)
    _ = _ := by dsimp only [budget,diagBudget]; ring

end HighDimPolya

end
end

/-! ## Paired Block Restriction -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {label : Type*} [Fintype label] {spaces : label → Type*}
  [∀ idx, NormedAddCommGroup (spaces idx)] [∀ idx, InnerProductSpace ℂ (spaces idx)]
  [∀ idx, CompleteSpace (spaces idx)] [∀ idx, FiniteDimensional ℂ (spaces idx)]

abbrev PairedBlockSubspace (spaces : label → Type*) (active : label → Prop) :=
  PiLp 2 (fun idx : {idx // active idx} => spaces idx.val)

def pairedBlockInactive (active : label → Prop) (idx : label) : Prop := ¬active idx

theorem pairedBlock_subtype_sum_split {value : Type*} [AddCommMonoid value]
    (active : label → Prop) (term : label → value) :
    (∑ idx : {idx // active idx},term idx.val) +
      (∑ idx : {idx // pairedBlockInactive active idx},term idx.val) = ∑ idx,term idx := by
  rw [← Finset.sum_subtype (Finset.univ.filter active) (fun idx => by simp) term,
    ← Finset.sum_subtype (Finset.univ.filter (pairedBlockInactive active)) (fun idx => by simp) term]
  have hdis : Disjoint (Finset.univ.filter active) (Finset.univ.filter (pairedBlockInactive active)) := by
    rw [Finset.disjoint_left]
    intro idx h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.sum_union hdis]
  congr 1
  ext idx
  simp [pairedBlockInactive,Classical.em (active idx)]

def pairedBlockRestrict (active : label → Prop) : PiLp 2 spaces →L[ℂ] PairedBlockSubspace spaces active :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun idx : {idx // active idx} => spaces idx.val)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun idx : {idx // active idx} => PiLp.proj 2 spaces idx.val)

omit [Fintype label] [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
@[simp] theorem pairedBlockRestrict_apply (active : label → Prop) (point : PiLp 2 spaces)
    (idx : {idx // active idx}) : pairedBlockRestrict active point idx = point idx.val := rfl

def pairedBlockExtend (active : label → Prop) : PairedBlockSubspace spaces active →L[ℂ] PiLp 2 spaces :=
  (PiLp.continuousLinearEquiv 2 ℂ spaces).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun idx => if hidx : active idx then
      PiLp.proj 2 (fun col : {col // active col} => spaces col.val) ⟨idx,hidx⟩ else 0)

omit [Fintype label] [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedBlockExtend_apply_of_mem (active : label → Prop) (point : PairedBlockSubspace spaces active)
    {idx : label} (hidx : active idx) : pairedBlockExtend active point idx = point ⟨idx,hidx⟩ := by
  simp [pairedBlockExtend,hidx]

omit [Fintype label] [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedBlockExtend_apply_of_not_mem (active : label → Prop) (point : PairedBlockSubspace spaces active)
    {idx : label} (hidx : ¬active idx) : pairedBlockExtend active point idx = 0 := by
  simp [pairedBlockExtend,hidx]

omit [Fintype label] [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedBlockRestrict_extend (active : label → Prop) (point : PairedBlockSubspace spaces active) :
    pairedBlockRestrict active (pairedBlockExtend active point) = point := by
  ext idx
  exact pairedBlockExtend_apply_of_mem active point idx.property

omit [Fintype label] [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedBlockExtend_single (active : label → Prop) (idx : {idx // active idx})
    (point : spaces idx.val) :
    pairedBlockExtend active (@PiLp.single 2 {i // active i} (fun col => spaces col.val)
        (fun left right => Classical.propDecidable (left=right)) _ idx point) = PiLp.single 2 idx.val point := by
  let : DecidableEq {i // active i} := fun left right => Classical.propDecidable (left=right)
  ext col
  by_cases hcol : col=idx.val
  · subst col
    rw [pairedBlockExtend_apply_of_mem active _ idx.property,PiLp.single_eq_same,PiLp.single_eq_same]
  · rw [PiLp.single_eq_of_ne 2 hcol]
    by_cases hp : active col
    · rw [pairedBlockExtend_apply_of_mem active _ hp,PiLp.single_eq_of_ne 2
        (show (⟨col,hp⟩ : {i // active i}) ≠ idx from fun he => hcol (congrArg Subtype.val he))]
    · exact pairedBlockExtend_apply_of_not_mem active _ hp

omit [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem adjoint_pairedBlockRestrict (active : label → Prop) :
    adjoint (pairedBlockRestrict (spaces := spaces) active) = pairedBlockExtend active := by
  apply ContinuousLinearMap.ext
  intro point
  apply ext_inner_left ℂ
  intro vector
  rw [adjoint_inner_right,PiLp.inner_apply,PiLp.inner_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype active
    (fun idx => ⟪vector idx,pairedBlockExtend active point idx⟫_ℂ)]
  have hz : (∑ idx : {idx // ¬active idx},⟪vector idx.val,pairedBlockExtend active point idx.val⟫_ℂ) = 0 := by
    apply Finset.sum_eq_zero
    intro idx _
    rw [pairedBlockExtend_apply_of_not_mem active _ idx.property,inner_zero_right]
  rw [hz,add_zero]
  apply Finset.sum_congr rfl
  intro idx _
  rw [pairedBlockRestrict_apply,pairedBlockExtend_apply_of_mem active _ idx.property]

def pairedBlockCompress (active : label → Prop) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) :
    PairedBlockSubspace spaces active →L[ℂ] PairedBlockSubspace spaces active :=
  (pairedBlockRestrict active).comp (operator.comp (pairedBlockExtend active))

omit [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedBlockCompress_isSelfAdjoint (active : label → Prop) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hself : IsSelfAdjoint operator) : IsSelfAdjoint (pairedBlockCompress active operator) := by
  have hp := hself.conj_adjoint (pairedBlockRestrict (spaces := spaces) active)
  rw [adjoint_pairedBlockRestrict] at hp
  exact hp

omit [Fintype label] [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedBlockCompress_entry (active : label → Prop) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (row col : {idx // active idx}) :
    pairedFiniteBlockEntry (pairedBlockCompress active operator) row col =
      pairedFiniteBlockEntry operator row.val col.val := by
  apply ContinuousLinearMap.ext
  intro point
  simp only [pairedFiniteBlockEntry_apply,pairedBlockCompress,comp_apply,pairedBlockRestrict_apply]
  exact congrArg (fun vector : PiLp 2 spaces => operator vector row.val) (pairedBlockExtend_single active col point)

def pairedBlockSplit (active : label → Prop) :
    PiLp 2 spaces ≃ₗᵢ[ℂ] WithLp 2 (PairedBlockSubspace spaces active × PairedBlockSubspace spaces (pairedBlockInactive active)) where
  toLinearEquiv :=
    { toFun := fun point => WithLp.toLp 2 (pairedBlockRestrict active point,pairedBlockRestrict (pairedBlockInactive active) point)
      invFun := fun point => pairedBlockExtend active (WithLp.ofLp point).1 +
        pairedBlockExtend (pairedBlockInactive active) (WithLp.ofLp point).2
      left_inv := by
        intro point
        ext idx
        change pairedBlockExtend active (pairedBlockRestrict active point) idx +
          pairedBlockExtend (pairedBlockInactive active) (pairedBlockRestrict (pairedBlockInactive active) point) idx = point idx
        by_cases hidx : active idx
        · rw [pairedBlockExtend_apply_of_mem active _ hidx,pairedBlockRestrict_apply,
            pairedBlockExtend_apply_of_not_mem (pairedBlockInactive active) _ (not_not_intro hidx),add_zero]
        · rw [pairedBlockExtend_apply_of_not_mem active _ hidx,pairedBlockExtend_apply_of_mem (pairedBlockInactive active)
            _ hidx,pairedBlockRestrict_apply,zero_add]
      right_inv := by
        intro point
        apply WithLp.ofLp_injective
        apply Prod.ext
        · ext idx
          change pairedBlockExtend active (WithLp.ofLp point).1 idx.val +
            pairedBlockExtend (pairedBlockInactive active) (WithLp.ofLp point).2 idx.val = (WithLp.ofLp point).1 idx
          rw [pairedBlockExtend_apply_of_mem active _ idx.property,
            pairedBlockExtend_apply_of_not_mem (pairedBlockInactive active) _ (not_not_intro idx.property),add_zero]
        · ext idx
          change pairedBlockExtend active (WithLp.ofLp point).1 idx.val +
            pairedBlockExtend (pairedBlockInactive active) (WithLp.ofLp point).2 idx.val = (WithLp.ofLp point).2 idx
          rw [pairedBlockExtend_apply_of_not_mem active _ idx.property,
            pairedBlockExtend_apply_of_mem (pairedBlockInactive active) _ idx.property,zero_add]
      map_add' := by
        intro left right
        apply WithLp.ofLp_injective
        simp only [map_add,WithLp.ofLp_add,Prod.mk_add_mk]
      map_smul' := by
        intro scalar point
        apply WithLp.ofLp_injective
        simp only [map_smul,WithLp.ofLp_smul,Prod.smul_mk,RingHom.id_apply] }
  norm_map' := by
    intro point
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖pairedBlockRestrict active point‖^2 + ‖pairedBlockRestrict (pairedBlockInactive active) point‖^2 = ‖point‖^2
    simp only [PiLp.norm_sq_eq_of_L2,pairedBlockRestrict_apply]
    exact pairedBlock_subtype_sum_split active (fun idx => ‖point idx‖^2)

omit [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
@[simp] theorem pairedBlockSplit_apply (active : label → Prop) (point : PiLp 2 spaces) :
    pairedBlockSplit active point =
      WithLp.toLp 2 (pairedBlockRestrict active point,pairedBlockRestrict (pairedBlockInactive active) point) := rfl

end HighDimPolya

end
end

/-! ## Paired Inactive Count -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7200000
set_option synthInstance.maxHeartbeats 220000

variable {label : Type*} [Fintype label] {spaces : label → Type*}
  [∀ idx, NormedAddCommGroup (spaces idx)] [∀ idx, InnerProductSpace ℂ (spaces idx)]
  [∀ idx, CompleteSpace (spaces idx)] [∀ idx, FiniteDimensional ℂ (spaces idx)]

local instance {family : label → Type*} [∀ idx, NormedAddCommGroup (family idx)]
    [∀ idx, InnerProductSpace ℂ (family idx)] [∀ idx, FiniteDimensional ℂ (family idx)] :
    FiniteDimensional ℂ (PiLp 2 family) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).injective

local instance {left right : Type*} [AddCommGroup left] [Module ℂ left] [AddCommGroup right] [Module ℂ right]
    [FiniteDimensional ℂ left] [FiniteDimensional ℂ right] :
    FiniteDimensional ℂ (WithLp 2 (left × right)) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (left × right)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (left × right)).injective

omit [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedBlockRestrict_commutes_compress (active : label → Prop)
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hzero : ∀ row col,active row → ¬active col → pairedFiniteBlockEntry operator row col = 0)
    (point : PiLp 2 spaces) :
    pairedBlockRestrict active (operator point) = pairedBlockCompress active operator (pairedBlockRestrict active point) := by
  ext row
  change operator point row.val = operator (pairedBlockExtend active (pairedBlockRestrict active point)) row.val
  rw [pairedFiniteBlock_apply_eq_sum_entries operator point,
    pairedFiniteBlock_apply_eq_sum_entries operator (pairedBlockExtend active (pairedBlockRestrict active point))]
  apply Finset.sum_congr rfl
  intro col _
  by_cases hc : active col
  · rw [pairedBlockExtend_apply_of_mem active _ hc,pairedBlockRestrict_apply]
  · rw [hzero row.val col row.property hc,zero_apply,zero_apply]

theorem finiteNegativeInertia_split_compress (inclusive : Bool) (active : label → Prop)
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hself : IsSelfAdjoint operator)
    (hcross : ∀ row col,active row → ¬active col → pairedFiniteBlockEntry operator row col=0)
    (hcross' : ∀ row col,¬active row → active col → pairedFiniteBlockEntry operator row col=0) :
    finiteNegativeInertia inclusive operator hself =
      finiteNegativeInertia inclusive (pairedBlockCompress active operator)
        (pairedBlockCompress_isSelfAdjoint active operator hself) +
      finiteNegativeInertia inclusive (pairedBlockCompress (pairedBlockInactive active) operator)
        (pairedBlockCompress_isSelfAdjoint (pairedBlockInactive active) operator hself) := by
  let first := pairedBlockCompress active operator
  let last := pairedBlockCompress (pairedBlockInactive active) operator
  let hfirst := pairedBlockCompress_isSelfAdjoint active operator hself
  let hlast := pairedBlockCompress_isSelfAdjoint (pairedBlockInactive active) operator hself
  let split := pairedBlockSplit (spaces := spaces) active
  let product := pairedHermitianBlock first 0 last
  have hproduct : IsSelfAdjoint product := pairedHermitianBlock_isSelfAdjoint first hfirst 0 last hlast
  have he (point : PiLp 2 spaces) : split (operator point) = product (split point) := by
    simp only [split,pairedBlockSplit_apply,product,pairedHermitianBlock_apply,
      zero_apply,map_zero,add_zero,zero_add]
    congr 1
    exact Prod.ext
      (pairedBlockRestrict_commutes_compress active operator hcross point)
      (pairedBlockRestrict_commutes_compress (pairedBlockInactive active) operator
        (fun row col hr hc => hcross' row col hr (not_not.mp hc)) point)
  have hq (point : PiLp 2 spaces) : finiteQuadraticReal operator point = finiteQuadraticReal product (split point) := by
    unfold finiteQuadraticReal
    rw [← he,split.inner_map_map]
  exact (finiteNegativeInertia_eq_of_quadratic_equiv inclusive operator hself product hproduct split.toLinearEquiv hq).trans
    (finiteNegativeInertia_blockDiagonal inclusive first hfirst last hlast)

omit [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedBlockCompress_sub (active : label → Prop) (left right : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) :
    pairedBlockCompress active (left-right) = pairedBlockCompress active left-pairedBlockCompress active right := by
  ext point idx
  rfl

omit [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedBlockCompress_diagonal (active : label → Prop) (operators : ∀ idx,spaces idx →L[ℂ] spaces idx) :
    pairedBlockCompress active (pairedFiniteBlockDiagonal operators) =
      pairedFiniteBlockDiagonal (fun idx : {idx // active idx} => operators idx.val) := by
  ext point idx
  change operators idx.val (pairedBlockExtend active point idx.val) = operators idx.val (point idx)
  rw [pairedBlockExtend_apply_of_mem active _ idx.property]

omit [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
private theorem pairedFiniteBlockEntry_diagonal_off (operators : ∀ idx,spaces idx →L[ℂ] spaces idx)
    {row col : label} (hne : row≠col) :
    pairedFiniteBlockEntry (pairedFiniteBlockDiagonal operators) row col = 0 := by
  ext point
  rw [pairedFiniteBlockEntry_apply,pairedFiniteBlockDiagonal_apply,PiLp.single_eq_of_ne 2 hne,map_zero,zero_apply]

omit [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
private theorem pairedFiniteBlockEntry_sub_eq (left right : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (row col : label) :
    pairedFiniteBlockEntry (left-right) row col = pairedFiniteBlockEntry left row col - pairedFiniteBlockEntry right row col := by
  ext point
  rfl

theorem pairedFinitePencilCount_supported_add_split
    (inclusive : Bool) (active : label → Prop) (reference weight : ∀ idx,spaces idx →L[ℂ] spaces idx)
    (href : ∀ idx,IsSelfAdjoint (reference idx)) (hw : ∀ idx,IsSelfAdjoint (weight idx))
    (hunit : ∀ idx,IsUnit (weight idx)) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hop : IsSelfAdjoint operator)
    (hsupport : ∀ row col, (¬active row ∨ ¬active col) → pairedFiniteBlockEntry operator row col=0)
    (level : ℝ) :
    let base := pairedFiniteBlockDiagonal reference
    let hbase := pairedFiniteBlockDiagonal_isSelfAdjoint reference href
    let global := pairedFiniteBlockDiagonal weight
    let hglobal := pairedFiniteBlockDiagonal_isSelfAdjoint weight hw
    let family := fun idx : {idx // active idx} => reference idx.val
    let localWeight := fun idx : {idx // active idx} => weight idx.val
    let localOp := pairedBlockCompress active operator
    let hlocalOp := pairedBlockCompress_isSelfAdjoint active operator hop
    pairedFinitePencilCount inclusive (base+operator) (hbase.add hop) level global hglobal =
      pairedFinitePencilCount inclusive (pairedFiniteBlockDiagonal family+localOp)
        ((pairedFiniteBlockDiagonal_isSelfAdjoint family (fun idx => href idx.val)).add hlocalOp)
        level (pairedFiniteBlockDiagonal localWeight) (pairedFiniteBlockDiagonal_isSelfAdjoint localWeight (fun idx => hw idx.val)) +
        ∑ idx : {idx // pairedBlockInactive active idx},pairedFinitePencilCount inclusive (reference idx.val) (href idx.val)
          level (weight idx.val) (hw idx.val) := by
  intro base hbase global hglobal family localWeight localOp hlocalOp
  let pencil := fun idx => pairedPhysicalPencil (reference idx) level (weight idx)
  let hpencil := fun idx => pairedPhysicalPencil_isSelfAdjoint (reference idx) (weight idx) (href idx) (hw idx) level
  let full := pairedFiniteBlockDiagonal pencil-operator
  have hfull : IsSelfAdjoint full := by
    apply isSelfAdjoint_iff'.mpr
    dsimp only [full]
    rw [map_sub,isSelfAdjoint_iff'.mp (pairedFiniteBlockDiagonal_isSelfAdjoint pencil hpencil),
      isSelfAdjoint_iff'.mp hop]
  have hp : pairedPhysicalPencil (base+operator) level global=full := by
    have hb := pairedPhysicalPencil_finiteBlockDiagonal reference weight level hunit
    change pairedPhysicalPencil (base+operator) level global=pairedFiniteBlockDiagonal pencil-operator
    rw [← hb]
    unfold pairedPhysicalPencil
    abel
  have hcross (row col : label) (hr : active row) (hc : ¬active col) : pairedFiniteBlockEntry full row col=0 := by
    have hne : row≠col := fun he => hc (he ▸ hr)
    dsimp only [full]
    rw [pairedFiniteBlockEntry_sub_eq,pairedFiniteBlockEntry_diagonal_off pencil hne,
      hsupport row col (Or.inr hc),sub_self]
  have hcross' (row col : label) (hr : ¬active row) (hc : active col) : pairedFiniteBlockEntry full row col=0 := by
    have hne : row≠col := fun he => hr (he ▸ hc)
    dsimp only [full]
    rw [pairedFiniteBlockEntry_sub_eq,pairedFiniteBlockEntry_diagonal_off pencil hne,
      hsupport row col (Or.inl hr),sub_self]
  have hactive : pairedBlockCompress active full =
      pairedPhysicalPencil (pairedFiniteBlockDiagonal family+localOp) level (pairedFiniteBlockDiagonal localWeight) := by
    dsimp only [full]
    rw [pairedBlockCompress_sub,pairedBlockCompress_diagonal,
      ← pairedPhysicalPencil_finiteBlockDiagonal family localWeight level (fun idx => hunit idx.val)]
    unfold pairedPhysicalPencil
    change _ - localOp = _
    abel
  have hz : pairedBlockCompress (pairedBlockInactive active) operator=0 := by
    ext point row
    change operator (pairedBlockExtend (pairedBlockInactive active) point) row.val = 0
    rw [pairedFiniteBlock_apply_eq_sum_entries]
    exact Finset.sum_eq_zero (fun col _ => by rw [hsupport row.val col (Or.inl row.property),zero_apply])
  have hpassive : pairedBlockCompress (pairedBlockInactive active) full =
      pairedFiniteBlockDiagonal (fun idx : {idx // pairedBlockInactive active idx} => pencil idx.val) := by
    dsimp only [full]
    rw [pairedBlockCompress_sub,pairedBlockCompress_diagonal,hz,sub_zero]
  unfold pairedFinitePencilCount
  rw [inertia_congr_operator inclusive _ hfull hp,
    finiteNegativeInertia_split_compress inclusive active full hfull hcross hcross',
    inertia_congr_operator inclusive _ _ hactive,
    inertia_congr_operator inclusive _ (pairedFiniteBlockDiagonal_isSelfAdjoint _ (fun idx => hpencil idx.val)) hpassive,
    finiteNegativeInertia_finiteBlockDiagonal]

theorem pairedFinitePencilAbsDifference_supported_add_eq_compress
    (inclusive : Bool) (active : label → Prop) (reference weight : ∀ idx,spaces idx →L[ℂ] spaces idx)
    (href : ∀ idx,IsSelfAdjoint (reference idx)) (hw : ∀ idx,IsSelfAdjoint (weight idx))
    (hunit : ∀ idx,IsUnit (weight idx)) (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hop : IsSelfAdjoint operator)
    (hsupport : ∀ row col, (¬active row ∨ ¬active col) → pairedFiniteBlockEntry operator row col=0)
    (level : ℝ) :
    let base := pairedFiniteBlockDiagonal reference
    let hbase := pairedFiniteBlockDiagonal_isSelfAdjoint reference href
    let global := pairedFiniteBlockDiagonal weight
    let hglobal := pairedFiniteBlockDiagonal_isSelfAdjoint weight hw
    let family := fun idx : {idx // active idx} => reference idx.val
    let localWeight := fun idx : {idx // active idx} => weight idx.val
    let localOp := pairedBlockCompress active operator
    let hlocalOp := pairedBlockCompress_isSelfAdjoint active operator hop
    let localBase := pairedFiniteBlockDiagonal family
    let hlocalBase := pairedFiniteBlockDiagonal_isSelfAdjoint family (fun idx => href idx.val)
    pairedFinitePencilAbsDifference inclusive (base+operator) base (hbase.add hop) hbase level global hglobal =
      pairedFinitePencilAbsDifference inclusive (localBase+localOp) localBase (hlocalBase.add hlocalOp) hlocalBase
        level (pairedFiniteBlockDiagonal localWeight) (pairedFiniteBlockDiagonal_isSelfAdjoint localWeight (fun idx => hw idx.val)) := by
  intro base hbase global hglobal family localWeight localOp hlocalOp localBase hlocalBase
  let passiveCount := ∑ idx : {idx // pairedBlockInactive active idx},
    pairedFinitePencilCount inclusive (reference idx.val) (href idx.val) level (weight idx.val) (hw idx.val)
  have hsum : pairedFinitePencilCount inclusive base hbase level global hglobal =
      pairedFinitePencilCount inclusive localBase hlocalBase level (pairedFiniteBlockDiagonal localWeight)
        (pairedFiniteBlockDiagonal_isSelfAdjoint localWeight (fun idx => hw idx.val))+passiveCount := by
    rw [pairedFinitePencilCount_finiteBlockDiagonal inclusive reference weight href hw hunit,
      pairedFinitePencilCount_finiteBlockDiagonal inclusive family localWeight (fun idx => href idx.val)
        (fun idx => hw idx.val) (fun idx => hunit idx.val)]
    exact (pairedBlock_subtype_sum_split active
      (fun idx => pairedFinitePencilCount inclusive (reference idx) (href idx) level (weight idx) (hw idx))).symm
  have hadd := pairedFinitePencilCount_supported_add_split inclusive active reference weight href hw hunit operator hop hsupport level
  dsimp only at hadd
  unfold pairedFinitePencilAbsDifference
  rw [hadd,hsum]
  rw [Nat.cast_add,Nat.cast_add]
  congr 1; abel

end HighDimPolya

end
end

/-! ## Paired Active Graph Budget -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000

variable {label : Type*} [Fintype label]

def pairedGraphActive (adjacent : label → label → Prop) (row : label) : Prop :=
  ∃ col,adjacent row col

abbrev PairedActiveGraphLabel (adjacent : label → label → Prop) := {row // pairedGraphActive adjacent row}

def pairedActiveGraphRelation (adjacent : label → label → Prop)
    (row col : PairedActiveGraphLabel adjacent) : Prop :=
  adjacent row.val col.val

omit [Fintype label] in
theorem pairedActiveGraphRelation_has_neighbor (adjacent : label → label → Prop) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (row : PairedActiveGraphLabel adjacent) : ∃ col,pairedActiveGraphRelation adjacent row col := by
  obtain ⟨col,hc⟩ := row.property
  exact ⟨⟨col,⟨row.val,hsymm hc⟩⟩,hc⟩

private def pairedActiveGraphEdgeEquiv (adjacent : label → label → Prop) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) :
    (Σ row : PairedActiveGraphLabel adjacent,PairedEdgeNeighbor (pairedActiveGraphRelation adjacent) row) ≃
      (Σ row : label,PairedEdgeNeighbor adjacent row) where
  toFun pair := ⟨pair.1.val,⟨pair.2.val.val,pair.2.property⟩⟩
  invFun pair := ⟨⟨pair.1,⟨pair.2.val,pair.2.property⟩⟩,
    ⟨⟨pair.2.val,⟨pair.1,hsymm pair.2.property⟩⟩,pair.2.property⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem pairedActiveGraph_sum_edges (adjacent : label → label → Prop) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (cost : label → label → ℝ) :
    (∑ row : PairedActiveGraphLabel adjacent,∑ col : PairedEdgeNeighbor (pairedActiveGraphRelation adjacent) row,
      cost row.val col.val.val) = ∑ row : label,∑ col : PairedEdgeNeighbor adjacent row,cost row col.val := by
  let term := fun pair : (Σ row : label,PairedEdgeNeighbor adjacent row) => cost pair.1 pair.2.val
  have he := (pairedActiveGraphEdgeEquiv adjacent hsymm).sum_comp term
  rw [Fintype.sum_sigma,Fintype.sum_sigma] at he
  exact he

variable [LinearOrder label] {spaces : label → Type*}
  [∀ idx, NormedAddCommGroup (spaces idx)] [∀ idx, InnerProductSpace ℂ (spaces idx)]
  [∀ idx, CompleteSpace (spaces idx)] [∀ idx, FiniteDimensional ℂ (spaces idx)]

omit [LinearOrder label]
  [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedActualEdgeTraceBudget_active_compress (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (adjacent : label → label → Prop) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) :
    pairedActualEdgeTraceBudget (pairedBlockCompress (pairedGraphActive adjacent) operator)
      (pairedActiveGraphRelation adjacent) = pairedActualEdgeTraceBudget operator adjacent := by
  unfold pairedActualEdgeTraceBudget
  simp only [pairedBlockCompress_entry]
  exact pairedActiveGraph_sum_edges adjacent hsymm
    (fun row col => (extendedTraceNorm (pairedFiniteBlockEntry operator row col)).toReal)

omit [LinearOrder label] in
theorem pairedActualEdgeSquareBudget_active_compress (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (adjacent : label → label → Prop) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) :
    pairedActualEdgeSquareBudget (pairedBlockCompress (pairedGraphActive adjacent) operator)
      (pairedActiveGraphRelation adjacent) = pairedActualEdgeSquareBudget operator adjacent := by
  unfold pairedActualEdgeSquareBudget
  simp only [pairedBlockCompress_entry]
  exact pairedActiveGraph_sum_edges adjacent hsymm
    (fun row col => (hilbertSchmidtEnergy (pairedFiniteBlockEntry operator row col)
      (stdOrthonormalBasis ℂ (spaces col)).toHilbertBasis).toReal)

end HighDimPolya

end
end

/-! ## Paired L2Kernel Energy -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000

section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

omit [SFinite μ] [SFinite ν] in
private theorem pairedL2Test_memLp (v : Lp ℂ 2 μ) (u : Lp ℂ 2 ν) :
    MemLp (fun z : X × Y => v z.1 * conj (u z.2)) 2 (μ.prod ν) := by
  have hmeas : AEStronglyMeasurable (fun z : X × Y => v z.1 * conj (u z.2)) (μ.prod ν) :=
    ((Lp.stronglyMeasurable v).comp_measurable measurable_fst).aestronglyMeasurable.mul
      ((Complex.continuous_conj.comp_stronglyMeasurable
        ((Lp.stronglyMeasurable u).comp_measurable measurable_snd)).aestronglyMeasurable)
  apply (memLp_two_iff_integrable_sq_norm hmeas).2
  have hv := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
  have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
  simpa only [norm_mul,Complex.norm_conj,mul_pow] using hv.mul_prod hu

private def pairedL2Test (v : Lp ℂ 2 μ) (u : Lp ℂ 2 ν) : Lp ℂ 2 (μ.prod ν) :=
  (pairedL2Test_memLp v u).toLp _

omit [SFinite μ] [SFinite ν] in
private theorem pairedL2Test_coeFn (v : Lp ℂ 2 μ) (u : Lp ℂ 2 ν) :
    (pairedL2Test v u : X × Y → ℂ) =ᵐ[μ.prod ν] fun z => v z.1 * conj (u z.2) :=
  (pairedL2Test_memLp v u).coeFn_toLp

private theorem pairedL2Test_inner (v w : Lp ℂ 2 μ) (u h : Lp ℂ 2 ν) :
    ⟪pairedL2Test v u,pairedL2Test w h⟫_ℂ = ⟪v,w⟫_ℂ * ⟪h,u⟫_ℂ := by
  rw [L2.inner_def]
  calc
    _ = ∫ z : X × Y,(conj (v z.1)*w z.1)*(conj (h z.2)*u z.2) ∂μ.prod ν := by
      apply integral_congr_ae
      filter_upwards [pairedL2Test_coeFn v u,pairedL2Test_coeFn w h] with z hz hz'
      rw [RCLike.inner_apply']
      rw [hz,hz',map_mul,starRingEnd_self_apply]
      ring
    _ = _ := by
      rw [integral_prod_mul (fun x => conj (v x)*w x) (fun y => conj (h y)*u y),
        L2.inner_def,L2.inner_def]
      simp only [RCLike.inner_apply']

theorem hilbertSchmidtEnergy_le_pairedL2Kernel {ι κ : Type*}
    (A : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 μ)
    (b : HilbertBasis ι ℂ (Lp ℂ 2 ν)) (c : HilbertBasis κ ℂ (Lp ℂ 2 μ))
    (kernel : X × Y → ℂ) (hk : MemLp kernel 2 (μ.prod ν))
    (hA : ∀ u v, ⟪v,A u⟫_ℂ =
      ∫ z : X × Y,kernel z*(conj (v z.1)*u z.2) ∂μ.prod ν) :
    hilbertSchmidtEnergy A b ≤ ∫⁻ z,ENNReal.ofReal (‖kernel z‖^2) ∂μ.prod ν := by
  let U := fun p : ι × κ => pairedL2Test (c p.2) (b p.1)
  let k := hk.toLp kernel
  have hU : Orthonormal ℂ U := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,j⟩ ⟨i',j'⟩
    have hb := (orthonormal_iff_ite.mp b.orthonormal) i' i
    have hc := (orthonormal_iff_ite.mp c.orthonormal) j j'
    dsimp only [U]
    rw [pairedL2Test_inner,hb,hc]
    by_cases hi : i=i' <;> by_cases hj : j=j' <;> simp [hi,hj,eq_comm]
  have hpair (p : ι × κ) : ⟪c p.2,A (b p.1)⟫_ℂ = ⟪U p,k⟫_ℂ := by
    rw [hA,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [pairedL2Test_coeFn (c p.2) (b p.1),hk.coeFn_toLp] with z hz hkz
    rw [RCLike.inner_apply']
    change kernel z * (conj (c p.2 z.1) * b p.1 z.2) =
      conj (pairedL2Test (c p.2) (b p.1) z) * hk.toLp kernel z
    rw [hz,hkz,map_mul,starRingEnd_self_apply]
    ring
  calc
    hilbertSchmidtEnergy A b = ∑' p : ι × κ,ENNReal.ofReal (‖⟪U p,k⟫_ℂ‖^2) := by
      rw [hilbertSchmidtEnergy_columns A b c,tsum_prod']
      exact tsum_congr fun i => tsum_congr fun j =>
        congrArg (fun z : ℂ => ENNReal.ofReal (‖z‖^2)) (hpair (i,j))
    _ ≤ ENNReal.ofReal (‖k‖^2) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
        (hU.inner_products_summable k)]
      exact ENNReal.ofReal_le_ofReal (hU.tsum_inner_products_le k)
    _ = _ := by
      rw [ofReal_sq_norm_L2 (μ.prod ν) k]
      apply lintegral_congr_ae
      exact hk.coeFn_toLp.mono fun z hz => by
        change ENNReal.ofReal (‖hk.toLp kernel z‖^2) = _
        rw [hz]

end
end HighDimPolya

end
end
