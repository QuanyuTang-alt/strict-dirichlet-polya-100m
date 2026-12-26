/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Refinement.Sectors
import Mathlib.Tactic

/-! # Signed kernels and row depths -/

/-! ## Flat Domain Signed Kernel -/

@[expose] public section
noncomputable section
namespace HighDimPolya.FlatPartitionSystem
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {d K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : FlatPartitionSystem d ι)

def rowDotDefect (i j : ι) (ξ η : Ambient d) : ℝ :=
  (∑ k,S.rotation ξ i k*S.rotation η j k)-(if i=j then 1 else 0)

def rowDistanceSq (j : ι) (ξ η : Ambient d) : ℝ :=
  ∑ k,(S.rotation η j k-S.rotation ξ j k)^2

theorem rowDistanceSq_nonneg (j : ι) (ξ η : Ambient d) : 0≤S.rowDistanceSq j ξ η :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem rowDotDefect_sq_le (i j : ι) (ξ η : Ambient d) :
    (S.rowDotDefect i j ξ η)^2≤S.rowDistanceSq j ξ η := by
  have heq : S.rowDotDefect i j ξ η =
      ∑ k,S.rotation ξ i k*(S.rotation η j k-S.rotation ξ j k) := by
    unfold rowDotDefect
    rw [← S.row_dot ξ i j]
    simp only [mul_sub,Finset.sum_sub_distrib]
  have hunit : (∑ k,(S.rotation ξ i k)^2)=1 := by
    simpa only [pow_two,ite_true] using S.row_dot ξ i i
  rw [heq]
  simpa only [hunit,one_mul,rowDistanceSq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun k => S.rotation ξ i k)
      (fun k => S.rotation η j k-S.rotation ξ j k)

def domainSignedKernel (Ω : Set (Ambient d)) (b : Ambient d → ℝ)
    (R : ℝ) (e : Fin K → Fin d) (i j : ι) (ξ η : Ambient d) : ℂ :=
  ((b ξ*S.output ξ i*(b η*S.output η j):ℝ):ℂ)*(S.rowDotDefect i j ξ η:ℂ)*
    ⟪gradientLiftDirection R e ξ,gradientLiftDirection R e η⟫_ℂ*domainFourierIndicator Ω (ξ-η)

theorem signedBlock_domain_kernel {Ω : Set (Ambient d)} (hΩ : MeasurableSet Ω) (hf : volume Ω<⊤)
    (b : Ambient d → ℝ) (hb : MemLp b 2 (angularFrequencyMeasure d))
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι)
    (u v : Lp ℂ 2 (angularFrequencyMeasure d)) :
    ⟪v,S.signedBlock (domainPositionData hΩ hf) b hb R hR e i j u⟫_ℂ=
      ∫ p : Ambient d × Ambient d,S.domainSignedKernel Ω b R e i j p.1 p.2*(conj (v p.1)*u p.2)
        ∂(angularFrequencyMeasure d).prod (angularFrequencyMeasure d) := by
  have hF : (fun x => ((domainPositionData hΩ hf).value x:ℂ))=
      Ω.indicator (fun _ => (1:ℂ)) := by
    funext x
    by_cases hx : x∈Ω <;> simp [domainPositionData,hx]
  rw [S.signedBlock_double_kernel, hF]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    dsimp only [domainSignedKernel,rowDotDefect]
    rw [← domainFourierIndicator_eq hΩ]
    push_cast
    simp only [apply_ite,Complex.ofReal_zero,Complex.ofReal_one]
    ring

theorem domainSignedKernel_sq_le (Ω : Set (Ambient d)) (b : Ambient d → ℝ)
    (R : ℝ) (hR : R≠0) (e : Fin K → Fin d) (i j : ι) (ξ η : Ambient d) :
    ‖S.domainSignedKernel Ω b R e i j ξ η‖^2 ≤
      ((b ξ)^2*(b η)^2)*S.rowDistanceSq j ξ η*‖domainFourierIndicator Ω (ξ-η)‖^2 := by
  have houtput (x : Ambient d) (l : ι) : (b x*S.output x l)^2≤(b x)^2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _)
      ((pow_le_pow_left₀ (S.output_bounds x l).1 (S.output_bounds x l).2 2).trans_eq (one_pow 2))
  have hnorm (x : Ambient d) : ‖gradientLiftDirection R e x‖=1 := by
    nlinarith only [gradientLiftDirection_norm_sq R hR e x,norm_nonneg (gradientLiftDirection R e x)]
  have hinner : ‖⟪gradientLiftDirection R e ξ,gradientLiftDirection R e η⟫_ℂ‖ ≤ 1 := by
    simpa only [hnorm,one_mul] using norm_inner_le_norm (gradientLiftDirection R e ξ) (gradientLiftDirection R e η)
  unfold domainSignedKernel
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  calc
    _ ≤ ((b ξ)^2*(b η)^2)*S.rowDistanceSq j ξ η*(1:ℝ)^2 := by
      have hleft := mul_le_mul (mul_le_mul (houtput ξ i) (houtput η j) (sq_nonneg _) (sq_nonneg _))
        (S.rowDotDefect_sq_le i j ξ η) (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      have hright := pow_le_pow_left₀ (norm_nonneg _) hinner 2
      have hh := mul_le_mul hleft hright (sq_nonneg _)
        (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (S.rowDistanceSq_nonneg j ξ η))
      simpa only [mul_pow] using hh
    _ = _ := by rw [one_pow,mul_one]

end HighDimPolya.FlatPartitionSystem

end
end

/-! ## Flat Tree Row Distance -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000

def FlatPathCut.angleDistanceSq {d : ℕ} (a : FlatPathCut d) (ξ η : Ambient d) : ℝ :=
  (Real.cos (flatSplitAngle a.level a.width (a.coordinateFn η))-
    Real.cos (flatSplitAngle a.level a.width (a.coordinateFn ξ)))^2+
  (Real.sin (flatSplitAngle a.level a.width (a.coordinateFn η))-
    Real.sin (flatSplitAngle a.level a.width (a.coordinateFn ξ)))^2

namespace FlatPartitionSystem
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] (S : FlatPartitionSystem d ι)

theorem rowDistanceSq_eq_two_sub_dot (i : ι) (ξ η : Ambient d) :
    S.rowDistanceSq i ξ η=2-2*(∑ l,S.rotation ξ i l*S.rotation η i l) := by
  have hu (x : Ambient d) : (∑ l,(S.rotation x i l)^2)=1 := by
    simpa only [pow_two,ite_true] using S.row_dot x i i
  have he (l : ι) : (S.rotation η i l-S.rotation ξ i l)^2=
      (S.rotation η i l)^2+(S.rotation ξ i l)^2-2*(S.rotation ξ i l*S.rotation η i l) := by ring
  simp only [rowDistanceSq,he,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hu]
  ring

theorem split_other_rowDistanceSq (k i : ι) (hi : i≠k) (a : FlatPathCut d) (ξ η : Ambient d) :
    (S.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable).rowDistanceSq (some i) ξ η =
      S.rowDistanceSq i ξ η := by
  simp only [rowDistanceSq,Fintype.sum_option,split_row_unchanged_new _ _ _ _ _ _ _ _ _ hi,
    split_row_unchanged _ _ _ _ _ _ _ _ _ hi,sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_add]

private theorem option_rowDistanceSq_le (T : FlatPartitionSystem d (Option ι)) (k : ι) (l : Option ι)
    (a b : Ambient d → ℝ)
    (hOld : ∀ x j,T.rotation x l (some j)=a x*S.rotation x k j)
    (hNew : ∀ x,T.rotation x l none=b x)
    (hunit : ∀ x,(a x)^2+(b x)^2=1) (ha : ∀ x, |a x|≤1) (ξ η : Ambient d) :
    T.rowDistanceSq l ξ η≤S.rowDistanceSq k ξ η+((a η-a ξ)^2+(b η-b ξ)^2) := by
  have hdot : (∑ j,T.rotation ξ l j*T.rotation η l j)=
      b ξ*b η+(a ξ*a η)*(∑ j,S.rotation ξ k j*S.rotation η k j) := by
    simp only [Fintype.sum_option,hOld,hNew,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hcoef : a ξ*a η≤1 := by
    calc
      _ ≤ |a ξ*a η| := le_abs_self _
      _ = |a ξ| * |a η| := abs_mul _ _
      _ ≤ 1 := by simpa only [mul_one] using
        mul_le_mul (ha ξ) (ha η) (abs_nonneg (a η)) zero_le_one
  have heq : T.rowDistanceSq l ξ η =
      a ξ*a η*S.rowDistanceSq k ξ η+((a η-a ξ)^2+(b η-b ξ)^2) := by
    rw [T.rowDistanceSq_eq_two_sub_dot,S.rowDistanceSq_eq_two_sub_dot,hdot]
    linear_combination -(hunit ξ)-(hunit η)
  rw [heq]
  exact add_le_add (mul_le_of_le_one_left (S.rowDistanceSq_nonneg k ξ η) hcoef) le_rfl

theorem split_high_rowDistanceSq_le (k : ι) (a : FlatPathCut d) (ξ η : Ambient d) :
    (S.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable).rowDistanceSq (some k) ξ η≤
      S.rowDistanceSq k ξ η+a.angleDistanceSq ξ η := by
  exact S.option_rowDistanceSq_le _ k _
    (fun x => Real.cos (flatSplitAngle a.level a.width (a.coordinateFn x)))
    (fun x => Real.sin (flatSplitAngle a.level a.width (a.coordinateFn x)))
    (fun x j => S.split_row_high_old k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable x j)
    (fun x => S.split_row_high_new k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable x)
    (fun x => Real.cos_sq_add_sin_sq _) (fun _ => Real.abs_cos_le_one _) ξ η

theorem split_low_rowDistanceSq_le (k : ι) (a : FlatPathCut d) (ξ η : Ambient d) :
    (S.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable).rowDistanceSq none ξ η≤
      S.rowDistanceSq k ξ η+a.angleDistanceSq ξ η := by
  have h := S.option_rowDistanceSq_le _ k _
    (fun x => -Real.sin (flatSplitAngle a.level a.width (a.coordinateFn x)))
    (fun x => Real.cos (flatSplitAngle a.level a.width (a.coordinateFn x)))
    (fun x j => S.split_row_low_old k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable x j)
    (fun x => S.split_row_low_new k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable x)
    (fun x => by simpa only [neg_sq] using Real.sin_sq_add_cos_sq (flatSplitAngle a.level a.width (a.coordinateFn x)))
    (fun _ => by rw [abs_neg]; exact Real.abs_sin_le_one _) ξ η
  simpa only [FlatPathCut.angleDistanceSq,neg_sub_neg,sub_sq_comm,
    add_comm ((Real.sin (flatSplitAngle a.level a.width (a.coordinateFn ξ))-
      Real.sin (flatSplitAngle a.level a.width (a.coordinateFn η)))^2)] using h

end FlatPartitionSystem

namespace FlatCutTree
variable {d : ℕ}

theorem run_other_rowDistanceSq (T : FlatCutTree d) {N : ℕ} (p : FlatSplitProgram d N)
    (k i : FlatPartitionIndex N) (hi : i≠k) (ξ η : Ambient d) :
    let v := T.run p k
    v.program.evaluate.rowDistanceSq (v.embed i) ξ η=p.evaluate.rowDistanceSq i ξ η := by
  induction T generalizing N with
  | leaf => rfl
  | branch a high low ihh ihl =>
    let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
    let ph := high.run ps (some k)
    have hn : ph.embed (some i)≠ph.embed none :=
      (high.run_embed_injective ps (some k)).ne (by simp)
    exact (ihl ph.program (ph.embed none) (ph.embed (some i)) hn).trans
      ((ihh ps (some k) (some i) (fun he => hi (Option.some.inj he))).trans
        (p.evaluate.split_other_rowDistanceSq k i hi a ξ η))

theorem run_leaf_rowDistanceSq_le (T : FlatCutTree d) {N : ℕ} (p : FlatSplitProgram d N)
    (k : FlatPartitionIndex N) (j : T.Leaf) (ξ η : Ambient d) :
    let v := T.run p k
    v.program.evaluate.rowDistanceSq (v.leaves j) ξ η≤p.evaluate.rowDistanceSq k ξ η+
      ((T.leafCuts j).map fun a => a.angleDistanceSq ξ η).sum := by
  induction T generalizing N with
  | leaf => simp [run,leafCuts]
  | branch a high low ihh ihl =>
    let ps := p.split k a.level a.width a.width_pos a.coordinateFn a.coordinate_measurable
    let ph := high.run ps (some k)
    let pl := low.run ph.program (ph.embed none)
    cases j with
    | inl j =>
      have hn : ph.leaves j≠ph.embed none := high.run_leaf_ne_other ps (some k) none (by simp) j
      have hh := low.run_other_rowDistanceSq ph.program (ph.embed none) (ph.leaves j) hn ξ η
      have hp := (ihh ps (some k) j).trans (add_le_add_left (p.evaluate.split_high_rowDistanceSq_le k a ξ η) _)
      have hp' := hh.le.trans hp
      simpa only [run,leafCuts,List.map_cons,List.sum_cons,FlatPathCut.angleDistanceSq,add_assoc] using hp'
    | inr j =>
      have hh := high.run_other_rowDistanceSq ps (some k) none (by simp) ξ η
      have hb := hh.le.trans (p.evaluate.split_low_rowDistanceSq_le k a ξ η)
      have hp := (ihl ph.program (ph.embed none) j).trans (add_le_add_left hb _)
      simpa only [run,leafCuts,List.map_cons,List.sum_cons,FlatPathCut.angleDistanceSq,add_assoc] using hp

theorem fromOne_leaf_rowDistanceSq_le (T : FlatCutTree d) (j : T.Leaf) (ξ η : Ambient d) :
    T.fromOne.program.evaluate.rowDistanceSq (T.fromOne.leaves j) ξ η ≤
      ((T.leafCuts j).map fun a => a.angleDistanceSq ξ η).sum := by
  simpa only [fromOne,FlatSplitProgram.evaluate,FlatPartitionSystem.initial,
    FlatPartitionSystem.rowDistanceSq,sub_self,zero_pow (by decide : (2:ℕ)≠0),Finset.sum_const_zero,zero_add]
    using T.run_leaf_rowDistanceSq_le .initial () j ξ η

end FlatCutTree
end HighDimPolya

end
end

/-! ## Flat Cut Angle Distance -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped NNReal ContDiff Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

def flatAngleSlope (δ : ℝ) : ℝ :=
  Real.pi / 2 * (flatTransitionDerivativeBound : ℝ) / δ

lemma flatAngleSlope_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ flatAngleSlope δ := by
  unfold flatAngleSlope
  positivity

lemma flatSplitAngle_sub_abs_le (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (x y : ℝ) :
    |flatSplitAngle c δ y - flatSplitAngle c δ x| ≤ flatAngleSlope δ * |y-x| := by
  have hs : LipschitzWith flatTransitionDerivativeBound (Real.smoothTransition : ℝ → ℝ) :=
    lipschitzWith_of_nnNorm_deriv_le
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by norm_num))
      fun z => NNReal.coe_le_coe.mp (flatTransitionDerivativeBound_spec z)
  have hb := hs.dist_le_mul ((y-(c-δ/2))/δ) ((x-(c-δ/2))/δ)
  rw [Real.dist_eq,Real.dist_eq,← sub_div,show y-(c-δ/2)-(x-(c-δ/2))=y-x by ring,
    abs_div,abs_of_pos hδ] at hb
  unfold flatSplitAngle flatAngleSlope
  rw [← mul_sub,show 1-Real.smoothTransition ((y-(c-δ/2))/δ)-
      (1-Real.smoothTransition ((x-(c-δ/2))/δ))=
      -(Real.smoothTransition ((y-(c-δ/2))/δ)-Real.smoothTransition ((x-(c-δ/2))/δ)) by ring,
    abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ Real.pi/2)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring)

theorem FlatPathCut.angleDistanceSq_le {d : ℕ} (a : FlatPathCut d) (ξ η : Ambient d)
    (L : ℝ) (hxy : |a.coordinateFn η-a.coordinateFn ξ| ≤ L) :
    a.angleDistanceSq ξ η ≤ 2*(flatAngleSlope a.width)^2*L^2 := by
  let θ := fun x => flatSplitAngle a.level a.width (a.coordinateFn x)
  have hθ := (flatSplitAngle_sub_abs_le a.level a.width_pos (a.coordinateFn ξ) (a.coordinateFn η)).trans
    (mul_le_mul_of_nonneg_left hxy (flatAngleSlope_nonneg a.width_pos))
  have hcos := pow_le_pow_left₀ (abs_nonneg _) ((Real.abs_cos_sub_cos_le (θ η) (θ ξ)).trans hθ) 2
  have hsin := pow_le_pow_left₀ (abs_nonneg _) ((Real.abs_sin_sub_sin_le (θ η) (θ ξ)).trans hθ) 2
  simp only [sq_abs] at hcos hsin
  calc
    _ ≤ (flatAngleSlope a.width*L)^2+(flatAngleSlope a.width*L)^2 := add_le_add hcos hsin
    _ = _ := by ring

theorem primaryCutOn_angleDistanceSq_le {d : ℕ} {ρ : ℝ} {hρ : 0 < ρ}
    {i : Fin d} {a : FlatPathCut d} (ha : primaryCutOn ρ hρ i a) (ξ η : Ambient d) :
    a.angleDistanceSq ξ η ≤ 2*(flatAngleSlope (ρ/8))^2*((η-ξ) i)^2 := by
  obtain ⟨sgn,index,upper,high,hsgn,rfl⟩ := ha
  rw [← sq_abs ((η-ξ) i)]
  apply FlatPathCut.angleDistanceSq_le
  change |sgn * η i - sgn * ξ i| ≤ |η i-ξ i|
  rw [← mul_sub,abs_mul]
  rcases hsgn with rfl | rfl <;> simp

namespace SourceCellMask
variable {K d : ℕ}

theorem exists_maskLipschitz (s : SourceCellMask K) :
    ∃ C : ℝ≥0, LipschitzWith C s.mask := by
  have hs : ContDiff ℝ 1 s.mask := s.smooth.of_le (by simp)
  have hF : Continuous (fderiv ℝ s.mask) := hs.continuous_fderiv (by norm_num)
  obtain ⟨C,hC⟩ := (s.compact.fderiv ℝ).exists_bound_of_continuous hF
  refine ⟨⟨max C 0,le_max_right _ _⟩,lipschitzWith_of_nnNorm_fderiv_le
    (hs.differentiable (by norm_num)) fun z => NNReal.coe_le_coe.mp ?_⟩
  exact (hC z).trans (le_max_left _ _)

def maskLipschitzConstant (s : SourceCellMask K) : ℝ≥0 :=
  Classical.choose s.exists_maskLipschitz

theorem maskLipschitzConstant_spec (s : SourceCellMask K) :
    LipschitzWith s.maskLipschitzConstant s.mask :=
  Classical.choose_spec s.exists_maskLipschitz

def angleSqConstant (s : SourceCellMask K) : ℝ :=
  2 * (flatAngleSlope (1/8))^2 * (s.maskLipschitzConstant : ℝ)^2

theorem angleSqConstant_nonneg (s : SourceCellMask K) : 0 ≤ s.angleSqConstant := by
  unfold angleSqConstant
  positivity

theorem pathCut_angleDistanceSq_le (s : SourceCellMask K) (e : Fin K → Fin d)
    (high : Bool) (ξ η : Ambient d) :
    (s.split.pathCut e high).angleDistanceSq ξ η ≤ s.angleSqConstant *
      (∑ l : Fin K,((η-ξ) (e l))^2) := by
  let L := (s.maskLipschitzConstant : ℝ) * ‖selectedCoordinates e η-selectedCoordinates e ξ‖
  have hxy : |s.mask (selectedCoordinates e η)-s.mask (selectedCoordinates e ξ)| ≤ L := by
    simpa only [dist_eq_norm,Real.norm_eq_abs] using
      s.maskLipschitzConstant_spec.dist_le_mul (selectedCoordinates e η) (selectedCoordinates e ξ)
  have h := (s.split.pathCut e high).angleDistanceSq_le ξ η L hxy
  have hn : ‖selectedCoordinates e η-selectedCoordinates e ξ‖^2 =
      ∑ l : Fin K,((η-ξ) (e l))^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro l _
    exact sq_abs _
  simpa only [L,angleSqConstant,CompactFlatSplit.pathCut,split,mul_pow,hn,mul_assoc] using h

theorem cutTree_leafCuts_mask (e : Fin K → Fin d) (ss : List (SourceCellMask K))
    (j : (cutTree e ss).Leaf) (a : FlatPathCut d) (ha : a ∈ (cutTree e ss).leafCuts j) :
    ∃ s ∈ ss, ∃ high, a = s.split.pathCut e high := by
  induction ss with
  | nil => simp [cutTree,FlatCutTree.leafCuts] at ha
  | cons s ss ih =>
    cases j with
    | inl j =>
      simp only [cutTree,FlatCutTree.leafCuts,List.mem_cons,List.not_mem_nil,or_false] at ha
      exact ⟨s,List.mem_cons_self,true,ha⟩
    | inr j =>
      simp only [cutTree,FlatCutTree.leafCuts,List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨s,List.mem_cons_self,false,rfl⟩
      · obtain ⟨t,ht,high,rfl⟩ := ih j ha
        exact ⟨t,List.mem_cons_of_mem _ ht,high,rfl⟩

end SourceCellMask
end HighDimPolya

end
end

/-! ## Slices of the supported primary weights -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

theorem coordinateFrequencySplit_symm_norm_sq {N : ℕ}
    (k : Fin (N+1)) (s : Ambient 1) (y : Ambient N) :
    ‖(coordinateFrequencySplit k).symm (s,y)‖^2 = (s 0)^2+‖y‖^2 := by
  have h := coordinateFrequencySplit_norm_sq k ((coordinateFrequencySplit k).symm (s,y))
  have hk := coordinateFrequencySplit_first k ((coordinateFrequencySplit k).symm (s,y))
  have hq : coordinateFrequencySplit k ((coordinateFrequencySplit k).symm (s,y))=(s,y) :=
    (coordinateFrequencySplit k).apply_symm_apply _
  rw [hq] at h hk
  rw [← hk] at h
  exact h

theorem integrable_coordinate_fixedPowerShell {N : ℕ} (M : ℕ) (p : ℝ)
    (k : Fin (N+1)) (s : Ambient 1) :
    Integrable (fun y : Ambient N => fixedPowerShell M (‖(coordinateFrequencySplit k).symm (s,y)‖^2-p))
      (angularFrequencyMeasure N) := by
  apply (integrable_angular_fixedPowerShell (n := N) M p ((s 0)^2)).congr
  exact Filter.Eventually.of_forall fun y => by
    dsimp only
    rw [coordinateFrequencySplit_symm_norm_sq]
    congr 1
    ring

def supportedShiftSliceConstant (C : ℝ) (t : ℝ) (M : ℕ) (S : ℝ) : ℝ :=
  shiftMajorantConstant t M*
    (2*C+2*retainedFixedPowerSliceConstant (4*shiftMajorantLiftExponent t M) M+
      coordinateExponentialSliceConstant (8*((M:ℝ)+4)*S) M)

theorem supportedShiftSliceConstant_nonneg {C : ℝ} (hC : 0≤C) (t : ℝ) (M : ℕ) (S : ℝ) :
    0 ≤ supportedShiftSliceConstant C t M S := by
  unfold supportedShiftSliceConstant
  positivity [shiftMajorantConstant_nonneg t M,
    retainedFixedPowerSliceConstant_nonneg (4*shiftMajorantLiftExponent t M) M,
    coordinateExponentialSliceConstant_nonneg (8*((M:ℝ)+4)*S) M]

theorem angular_sourceShiftMajorant_supported_slice {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (k : Fin ((n+K)+1)) (s : Ambient 1)
    (support : Set (Ambient (n+K))) (hsupport : MeasurableSet support) (C γ : ℝ)
    (hgeom : (∫ y : Ambient (n+K),support.indicator
        (fun z => fixedPowerShell M (‖(coordinateFrequencySplit k).symm (s,z)‖^2-(((n+K)+1:ℕ):ℝ)/2)) y
        ∂angularFrequencyMeasure (n+K)) ≤
      angularSliceDensity ((n+K)+1)*C*Real.exp (-2*γ-(s 0)^2/2)) :
    let Q := coordinateFrequencySplit k
    let p : ℝ := (((n+K)+1:ℕ):ℝ)/2
    let F := support.indicator (fun y => sourceShiftMajorant p t R e M a (Q.symm (s,y)))
    Integrable F (angularFrequencyMeasure (n+K)) ∧
    (∫ y,F y ∂angularFrequencyMeasure (n+K)) ≤
      angularSliceDensity ((n+K)+1)*supportedShiftSliceConstant C t M S*
        Real.exp (-γ-(s 0)^2/2) := by
  dsimp only
  let d := (n+K)+1
  let q := coordinateFrequencySplit k
  let p : ℝ := (d:ℝ)/2
  let μ := angularFrequencyMeasure (n+K)
  let L := shiftMajorantLiftExponent t M
  let U := 8*((M:ℝ)+4)*S
  let w := fun j : Fin d => a j/S
  let V := support.indicator (fun y => fixedPowerShell M (‖q.symm (s,y)‖^2-p))
  let H := fun y : Ambient (n+K) => Real.exp (4*L*gradientLiftWeight R e (q.symm (s,y)))*
    fixedPowerShell M (‖q.symm (s,y)‖^2-p)
  let Z := fun j (y : Ambient (n+K)) =>
    Real.exp (U*|q.symm (s,y) j|)*fixedPowerShell M (‖q.symm (s,y)‖^2-p)
  let F := support.indicator (fun y => sourceShiftMajorant p t R e M a (q.symm (s,y)))
  let G := fun y : Ambient (n+K) =>
    shiftMajorantConstant t M*(2*Real.exp γ*V y+Real.exp (-γ)*(2*H y+∑ j,w j*Z j y))
  have hL : 0≤L := shiftMajorantLiftExponent_nonneg _ _
  have hL₄ : 0≤4*L := by positivity
  have h16 : 16≤d := by dsimp only [d]; nlinarith only [hd,hK]
  have hH := angular_actualLift_fixedPowerSlice hn hK (4*L) R M hL₄ hR
    (by dsimp only [L]; linarith only [hscale]) hd e he k s
  have hZ := fun j : Fin d => angular_coordinateExponentialSlice h16 U M k j s
  have hVi : Integrable V μ := (integrable_coordinate_fixedPowerShell M p k s).indicator hsupport
  have hZi (j : Fin d) : Integrable (fun y => w j*Z j y) μ := (hZ j).1.const_mul (w j)
  have hsumI := integrable_finsetSum Finset.univ (fun j _ => hZi j)
  have hGi : Integrable G μ := ((hVi.const_mul (2*Real.exp γ)).add
    (((hH.1.const_mul (2:ℝ)).add hsumI).const_mul (Real.exp (-γ)))).const_mul _
  have hw (j : Fin d) : 0≤w j := div_nonneg (ha j) hS.le
  have htotal : ∑ j,w j≤1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact (div_le_one hS).mpr hsum
  have hFG (y : Ambient (n+K)) : F y≤G y := by
    dsimp only [F,G,V]
    by_cases hy : y∈support
    · rw [indicator_of_mem hy,indicator_of_mem hy]
      exact sourceShiftMajorant_balanced_bound p t R e M a ha S hS hsum γ (q.symm (s,y))
    · rw [indicator_of_notMem hy,indicator_of_notMem hy,mul_zero,zero_add]
      exact mul_nonneg (shiftMajorantConstant_nonneg _ _) (mul_nonneg (Real.exp_pos _).le
        (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le))
          (Finset.sum_nonneg fun j _ => mul_nonneg (hw j)
            (mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le))))
  have hFi : Integrable F μ := (angular_sourceShiftMajorant_slice hn hK t R M hR
    (by dsimp only [L] at hL; linarith only [hL,hscale]) hd e he a ha S hS hsum k s).1.indicator hsupport
  have hZmass : (∫ y : Ambient (n+K),∑ j,w j*Z j y ∂μ) ≤
      angularSliceDensity d*coordinateExponentialSliceConstant U M*Real.exp (-(s 0)^2/2) := by
    rw [integral_finsetSum Finset.univ (fun j _ => hZi j)]
    simp only [integral_const_mul]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      mul_le_mul_of_nonneg_left (hZ j).2 (hw j)
    rw [← Finset.sum_mul] at hh
    exact hh.trans (by
      have hm := mul_le_mul_of_nonneg_right htotal (mul_nonneg
        (mul_nonneg (angularSliceDensity_nonneg (d := d) (by dsimp only [d]; omega))
          (coordinateExponentialSliceConstant_nonneg U M)) (Real.exp_pos (-(s 0)^2/2)).le)
      simpa only [one_mul] using hm)
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  change (∫ y : Ambient (n+K),shiftMajorantConstant t M*
    (2*Real.exp γ*V y+Real.exp (-γ)*(2*H y+∑ j,w j*Z j y)) ∂μ) ≤ _
  rw [integral_const_mul,integral_add (f := fun y => 2*Real.exp γ*V y)
    (g := fun y => Real.exp (-γ)*(2*H y+∑ j,w j*Z j y))
    (hVi.const_mul (2*Real.exp γ))
    (((hH.1.const_mul (2:ℝ)).add hsumI).const_mul (Real.exp (-γ))),
    integral_const_mul,integral_const_mul,integral_add (f := fun y => 2*H y)
      (g := fun y => ∑ j,w j*Z j y) (hH.1.const_mul (2:ℝ)) hsumI,integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hgeom (show 0≤2*Real.exp γ by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ)≤2)) hZmass)
        (Real.exp_pos (-γ)).le)) (shiftMajorantConstant_nonneg t M)
  apply hh.trans_eq
  dsimp only [d,L,U,supportedShiftSliceConstant]
  have hplus : Real.exp γ*Real.exp (-2*γ-(s 0)^2/2)=Real.exp (-γ-(s 0)^2/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hminus : Real.exp (-γ)*Real.exp (-(s 0)^2/2)=Real.exp (-γ-(s 0)^2/2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  linear_combination
    (shiftMajorantConstant t M*(2*angularSliceDensity ((n+K)+1)*C))*hplus+
    (shiftMajorantConstant t M*angularSliceDensity ((n+K)+1)*
      (2*retainedFixedPowerSliceConstant (4*shiftMajorantLiftExponent t M) M+
        coordinateExponentialSliceConstant (8*((M:ℝ)+4)*S) M))*hminus

end HighDimPolya

end
end

/-! ## Primary Capped Ray Slice -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

def primarySliceShell {N : ℕ} (M : ℕ) (k : Fin (N+1)) (s : Ambient 1) (y : Ambient N) : ℝ :=
  fixedPowerShell M (‖(coordinateFrequencySplit k).symm (s,y)‖^2-((N+1:ℕ):ℝ)/2)

def primaryGatedSliceConstant (M : ℕ) : ℝ :=
  Real.exp (1/2)*fixedPowerShellMass M+retainedFixedPowerSliceConstant (1/4) M

lemma primaryGatedSliceConstant_nonneg (M : ℕ) : 0≤primaryGatedSliceConstant M :=
  add_nonneg (mul_nonneg (Real.exp_pos _).le (fixedPowerShellMass_nonneg _))
    (retainedFixedPowerSliceConstant_nonneg _ _)

theorem primarySliceShell_integrable {N : ℕ} (M : ℕ) (k : Fin (N+1)) (s : Ambient 1) :
    Integrable (primarySliceShell M k s) (angularFrequencyMeasure N) :=
  integrable_coordinate_fixedPowerShell M _ k s

theorem angular_supported_prefix_fixedPowerSlice {N : ℕ} (M : ℕ)
    (pre : List (Fin (N+1))) (hnd : pre.Nodup) (hretain : 4*(pre.length+3)≤N+1)
    (k : Fin (N+1)) (s : Ambient 1)
    (support : Set (Ambient N)) (hsupp : MeasurableSet support)
    (hgate : ∀ y∈support, ∀ j∈pre, |(coordinateFrequencySplit k).symm (s,y) j| ≤ 1/10) :
    (∫ y : Ambient N,support.indicator (primarySliceShell M k s) y ∂angularFrequencyMeasure N)≤
      angularSliceDensity (N+1)*(Real.exp (1/2)*fixedPowerShellMass M)*
        Real.exp (-(pre.length:ℝ)/2-(s 0)^2/2) := by
  let kept := pre.erase k
  have hkept : kept.Nodup := hnd.erase k
  have hk : k ∉ kept := hnd.not_mem_erase
  have hnd' : (kept++[k]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hkept,by simp,?_⟩
    intro a ha b hb he
    simp only [List.mem_singleton] at hb
    exact hk ((he.trans hb) ▸ ha)
  have hlen : kept.length ≤ pre.length := (List.erase_sublist (a := k) (l := pre)).length_le
  have hdrop : pre.length ≤ kept.length+1 := by
    by_cases hmem : k ∈ pre
    · dsimp only [kept]
      rw [List.length_erase_of_mem hmem]
      omega
    · dsimp only [kept]
      rw [List.erase_eq_self_iff.mpr hmem]
      omega
  have hbase := angular_lowPrefix_fixedPowerSlice (J := kept.length) (by omega) M kept rfl k hnd' s
  let G := fun y : Ambient N => if ∀ j∈kept, |(coordinateFrequencySplit k).symm (s,y) j|≤1/10
    then primarySliceShell M k s y else 0
  have hGi : Integrable G (angularFrequencyMeasure N) := hbase.1
  have hle (y : Ambient N) : support.indicator (primarySliceShell M k s) y≤G y := by
    by_cases hy : y∈support
    · rw [indicator_of_mem hy]
      have hpre : ∀ j∈kept, |(coordinateFrequencySplit k).symm (s,y) j|≤1/10 :=
        fun j hj => hgate y hy j ((hnd.mem_erase_iff.mp hj).2)
      simp only [G,ite_eq_left hpre,le_refl]
    · rw [indicator_of_notMem hy]
      dsimp only [G]
      split
      · exact (fixedPowerShell_pos _ _).le
      · exact le_rfl
  have hb := (integral_mono ((primarySliceShell_integrable M k s).indicator hsupp) hGi hle).trans hbase.2
  apply hb.trans
  have hr : (pre.length:ℝ) ≤ (kept.length:ℝ)+1 := by exact_mod_cast hdrop
  have he := Real.exp_le_exp.mpr (show -(kept.length:ℝ)/2-(s 0)^2/2 ≤
      1/2+(-(pre.length:ℝ)/2-(s 0)^2/2) by linarith only [hr])
  rw [Real.exp_add] at he
  exact (mul_le_mul_of_nonneg_left he (mul_nonneg (angularSliceDensity_nonneg (by omega))
    (fixedPowerShellMass_nonneg _))).trans_eq (by ring)

theorem angular_supported_ray_fixedPowerSlice {N : ℕ} (h16 : 16 ≤ N+1) (M : ℕ)
    (k axis : Fin (N+1)) (s : Ambient 1) (b : ℝ) (hb : 0≤b)
    (support : Set (Ambient N)) (hsupp : MeasurableSet support)
    (hgate : ∀ y∈support, b≤|(coordinateFrequencySplit k).symm (s,y) axis|) :
    (∫ y : Ambient N,support.indicator (primarySliceShell M k s) y ∂angularFrequencyMeasure N)≤
      angularSliceDensity (N+1)*retainedFixedPowerSliceConstant (1/4) M*
        Real.exp (-b^2/4-(s 0)^2/2) := by
  cases N with
  | zero => omega
  | succ N =>
    let e := fun _ : Fin 1 => axis
    let R := Real.sqrt (1/2)
    have hR : R^2=(1:ℝ)/2 := Real.sq_sqrt (by norm_num)
    let x := fun y : Ambient (N+1) => (coordinateFrequencySplit k).symm (s,y)
    let G := fun y : Ambient (N+1) => Real.exp ((1/4)*gradientLiftWeight R e (x y))*
      primarySliceShell M k s y
    have hbase := angular_actualLift_fixedPowerSlice (n := N) (K := 1)
      (by omega) (by norm_num) (1/4) R M (by norm_num) (by simpa using hR) (by norm_num)
      (by omega) e (fun _ _ _ => Subsingleton.elim _ _) k s
    have hGi : Integrable G (angularFrequencyMeasure (N+1)) := hbase.1
    have hle (y : Ambient (N+1)) :
        support.indicator (primarySliceShell M k s) y≤Real.exp (-b^2/4)*G y := by
      by_cases hy : y∈support
      · rw [indicator_of_mem hy]
        have hh : b^2 ≤ (x y axis)^2 := by
          simpa only [sq_abs] using pow_le_pow_left₀ hb (hgate y hy) 2
        have hweight : gradientLiftWeight R e (x y)=1/2+(x y axis)^2 := by
          unfold gradientLiftWeight
          rw [hR]
          simp only [Fin.sum_univ_one,e,coordinate,EuclideanSpace.inner_single_right,one_mul,
            starRingEnd_apply,star_trivial,show (2:ℝ)*(1/2)=1 by norm_num,div_one]
        dsimp only [G]
        rw [← mul_assoc,← Real.exp_add,hweight]
        refine le_mul_of_one_le_left (fixedPowerShell_pos _ _).le (Real.one_le_exp_iff.mpr ?_)
        linarith only [hh]
      · rw [indicator_of_notMem hy]
        exact mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le)
    have hm := integral_mono ((primarySliceShell_integrable M k s).indicator hsupp)
      (hGi.const_mul (Real.exp (-b^2/4))) hle
    rw [integral_const_mul] at hm
    apply hm.trans ((mul_le_mul_of_nonneg_left hbase.2 (Real.exp_pos _).le).trans_eq ?_)
    have he : Real.exp (-b^2/4)*Real.exp (-(s 0)^2/2)=Real.exp (-b^2/4-(s 0)^2/2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linear_combination (angularSliceDensity ((N+1)+1)*retainedFixedPowerSliceConstant (1/4) M)*he

theorem angular_supported_prefix_ray_fixedPowerSlice {N : ℕ} (h16 : 16≤N+1) (M : ℕ)
    (pre : List (Fin (N+1))) (hnd : pre.Nodup) (hretain : 4*(pre.length+3)≤N+1)
    (k axis : Fin (N+1)) (s : Ambient 1) (b : ℝ) (hb : 0≤b)
    (support : Set (Ambient N)) (hsupp : MeasurableSet support)
    (hpre : ∀ y∈support, ∀ j∈pre, |(coordinateFrequencySplit k).symm (s,y) j|≤1/10)
    (hray : ∀ y∈support, b≤|(coordinateFrequencySplit k).symm (s,y) axis|) :
    (∫ y : Ambient N,support.indicator (primarySliceShell M k s) y ∂angularFrequencyMeasure N)≤
      angularSliceDensity (N+1)*primaryGatedSliceConstant M*
        Real.exp (-2*((pre.length:ℝ)/8+b^2/16)-(s 0)^2/2) := by
  let P := (pre.length:ℝ)/2
  let B := b^2/4
  let D := angularSliceDensity (N+1)
  let C := primaryGatedSliceConstant M
  have hD : 0≤D := angularSliceDensity_nonneg (by omega)
  have hC : 0≤C := primaryGatedSliceConstant_nonneg M
  have hp := angular_supported_prefix_fixedPowerSlice M pre hnd hretain k s support hsupp hpre
  have hr := angular_supported_ray_fixedPowerSlice h16 M k axis s b hb support hsupp hray
  have hP : Real.exp (1/2)*fixedPowerShellMass M ≤ C :=
    le_add_of_nonneg_right (retainedFixedPowerSliceConstant_nonneg _ _)
  have hB : retainedFixedPowerSliceConstant (1/4) M ≤ C :=
    le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le (fixedPowerShellMass_nonneg _))
  change _ ≤ D*C*Real.exp (-2*((pre.length:ℝ)/8+b^2/16)-(s 0)^2/2)
  rcases le_total B P with he | he
  · apply hp.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hP hD) (Real.exp_le_exp.mpr
      (by dsimp only [P,B] at he; linarith only [he]))
      (Real.exp_pos _).le (mul_nonneg hD hC)
  · apply hr.trans
    exact mul_le_mul (mul_le_mul_of_nonneg_left hB hD) (Real.exp_le_exp.mpr
      (by dsimp only [P,B] at he; linarith only [he]))
      (Real.exp_pos _).le (mul_nonneg hD hC)

end HighDimPolya

end
end

/-! ## Primary Grafted Endpoint Slice -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000

def primaryGraftedSliceDecay (d : ℕ) : Option PrimaryGlobalLabel → ℝ
  | none => (primaryRetainedPrefixCap d:ℝ)/8
  | some b => ((min b.1.1 (primaryRetainedPrefixCap d):ℕ):ℝ)/8+(b.2.1:ℝ)^2/16

theorem primaryGlobalLeaf_capped_prefix_ray {d : ℕ} (hd : 12≤d)
    (coords : List (Fin d)) (hnd : coords.Nodup) (hlen : coords.length=d) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (fallback : Fin d)
    (i : (primaryGlobalFlatTree coords count ρ hρ).Leaf) :
    ∃ (pre : List (Fin d)) (axis : Fin d) (level : ℕ),
      pre.Nodup ∧ 4*(pre.length+3)≤d ∧
      (pre.length:ℝ)/8+(level:ℝ)^2/16 =
        primaryGraftedSliceDecay d (primaryGlobalLeafCode coords count ρ hρ 0 i) ∧
      ∀ ξ : Ambient d, SourceCellMask.outputWeight (primaryGlobalFlatTree coords count ρ hρ) i ξ≠0 →
        (∀ k∈pre, |ξ k|≤1/10) ∧ (level:ℝ)≤|ξ axis| := by
  let T := primaryGlobalFlatTree coords count ρ hρ
  let cap := primaryRetainedPrefixCap d
  have hcap : 4*(cap+3)≤d := primaryRetainedPrefixCap_safe hd
  have hcaple : cap≤d := by omega
  cases hj : primaryGlobalLeafCode coords count ρ hρ 0 i with
  | none =>
    let pre := coords.take cap
    have hpre : pre.length=cap := by simp [pre,hlen,min_eq_left hcaple]
    refine ⟨pre,fallback,0,hnd.sublist (List.take_sublist _ _),by rw [hpre]; exact hcap,?_ ,?_⟩
    · simp [hpre,primaryGraftedSliceDecay,cap]
    · intro ξ hξ
      refine ⟨?_ ,by simp⟩
      intro k hk
      have hp := primaryGlobalCenter_support coords count ρ hρ i hj ξ hξ k (List.mem_of_mem_take hk)
      linarith only [hp,hρ]
  | some p =>
    have getGate :
        ∃ (raw : List (Fin d)) (axis : Fin d) (rest : List (Fin d)),
          coords=raw++axis::rest ∧ p.1.1=raw.length ∧ ∀ ξ : Ambient d, SourceCellMask.outputWeight (T) i ξ≠0 →
            (∀ k∈raw, |ξ k|<3/40-ρ+ρ/8) ∧ (p.2.1:ℝ)≤primaryLabelSign p.1.2*ξ axis := by
      cases hm : p.2.2
      · obtain ⟨raw,axis,rest,hc,hj',hs⟩ := primaryGlobalBuffer_support coords count ρ hρ i p hj hm
        refine ⟨raw,axis,rest,hc,hj',fun ξ hξ => ⟨(hs ξ hξ).1,?_⟩⟩
        linarith only [(hs ξ hξ).2.1,hρ']
      · obtain ⟨raw,axis,rest,hc,hj',_,hs⟩ := primaryGlobalMain_support coords count ρ hρ i p hj hm
        refine ⟨raw,axis,rest,hc,hj',fun ξ hξ => ⟨(hs ξ hξ).1,?_⟩⟩
        linarith only [(hs ξ hξ).2.1,hρ]
    obtain ⟨raw,axis,rest,hcoords,hindex,hgate⟩ := getGate
    let pre := raw.take cap
    have hn : pre.Nodup :=
      ((List.nodup_append.mp (hcoords ▸ hnd)).1).sublist (List.take_sublist _ _)
    have hlen' : pre.length=min p.1.1 cap := by simp [pre,hindex,Nat.min_comm]
    refine ⟨pre,axis,p.2.1,hn,by rw [hlen']; omega,?_ ,?_⟩
    · simp only [hlen',primaryGraftedSliceDecay,cap]
    · intro ξ hξ
      have hh := hgate ξ hξ
      refine ⟨?_ ,hh.2.trans (primaryLabelSign_mul_le_abs _ _)⟩
      intro k hk
      have hp := hh.1 k (List.mem_of_mem_take hk)
      linarith only [hp,hρ]

section
variable {n K : ℕ} (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
  (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ)) (hd : 4*K*(K+3)≤(n+K)+1)
  (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e) (a : Fin ((n+K)+1) → ℝ)
  (ha : ∀ k,0≤a k) (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
  (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hlen : coords.length=(n+K)+1)
  (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) (ss : List (SourceCellMask K))

local notation "d" => ((n+K)+1)
local notation "T" => primaryGlobalFlatTree coords count ρ hρ
local notation "G" => primaryCellGraft coords count J₂ ρ hρ e ss
local notation "U" => primaryCellRefinedTree coords count J₂ ρ hρ e ss
local notation "I" => PrimaryGraftedLeaf coords count J₂ ρ hρ e ss

include hn hK hR hscale hd he ha hS hsum hnd hlen hρ' in
theorem primaryGraftedOutput_coordinate_slice (i : I) (k : Fin d) (s : Ambient 1) :
    let Q := (U).fromOne.program.evaluate
    let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss i
    let x := fun y : Ambient (n+K) => (coordinateFrequencySplit k).symm (s,y)
    let F := fun y => (Q.output (x y) row)^2*sourceShiftMajorant (((d:ℕ):ℝ)/2) t R e M a (x y)
    Integrable F (angularFrequencyMeasure (n+K)) ∧
      (∫ y,F y ∂angularFrequencyMeasure (n+K))≤
        angularSliceDensity d*supportedShiftSliceConstant (primaryGatedSliceConstant M) t M S*
          Real.exp (-(primaryGraftedSliceDecay d (primaryGlobalLeafCode coords count ρ hρ 0 i.1))-(s 0)^2/2) := by
  dsimp only
  let Q := (U).fromOne.program.evaluate
  let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss i
  let x := fun y : Ambient (n+K) => (coordinateFrequencySplit k).symm (s,y)
  let b := fun y => Q.output (x y) row
  let Γ := fun y => sourceShiftMajorant (((d:ℕ):ℝ)/2) t R e M a (x y)
  let support := {y : Ambient (n+K) | b y≠0}
  have hx : Continuous x :=
    (coordinateFrequencySplit k).symm.continuous.comp (continuous_const.prodMk continuous_id)
  have hb : Measurable b := (Q.output_measurable row).comp hx.measurable
  have hsupp : MeasurableSet support := by
    change MeasurableSet (b ⁻¹' ({0}ᶜ : Set ℝ))
    exact (isClosed_singleton.measurableSet.compl).preimage hb
  have hparent (y : Ambient (n+K)) (hy : y ∈ support) :
      SourceCellMask.outputWeight (T) i.1 (x y) ≠ 0 := by
    have hh := (T).graftOutputEquiv_weight G i.1 i.2 (x y)
    change b y=SourceCellMask.outputWeight (T) i.1 (x y)*
      SourceCellMask.outputWeight (G i.1) i.2 (x y) at hh
    change b y≠0 at hy
    rw [hh] at hy
    exact (mul_ne_zero_iff.mp hy).1
  have h16 : 16≤d := by nlinarith only [hd,hK]
  obtain ⟨pre,axis,level,hpre,hretain,hγ,hgate⟩ :=
    primaryGlobalLeaf_capped_prefix_ray (show 12≤d by omega) coords hnd hlen count ρ hρ hρ' k i.1
  have hgeom := angular_supported_prefix_ray_fixedPowerSlice h16 M pre hpre hretain k axis s (level:ℝ)
    (Nat.cast_nonneg _) support hsupp (fun y hy => (hgate (x y) (hparent y hy)).1)
    (fun y hy => (hgate (x y) (hparent y hy)).2)
  rw [hγ] at hgeom
  have hmass := angular_sourceShiftMajorant_supported_slice hn hK t R M hR hscale hd e he a ha S hS hsum k s
    support hsupp (primaryGatedSliceConstant M)
    (primaryGraftedSliceDecay d (primaryGlobalLeafCode coords count ρ hρ 0 i.1)) hgeom
  let F := fun y : Ambient (n+K) => (b y)^2*Γ y
  have hΓ₀ (y : Ambient (n+K)) : 0≤Γ y := sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _
  have hF₀ (y : Ambient (n+K)) : 0≤F y := mul_nonneg (sq_nonneg _) (hΓ₀ y)
  have hc (y : Ambient (n+K)) : F y ≤ support.indicator Γ y := by
    by_cases hy : y∈support
    · rw [indicator_of_mem hy]
      have hh := Q.output_bounds (x y) row
      exact mul_le_of_le_one_left (hΓ₀ y) ((pow_le_pow_left₀ hh.1 hh.2 2).trans_eq (one_pow 2))
    · rw [indicator_of_notMem hy]
      have hzero : b y=0 := not_not.mp hy
      simp only [F,hzero,zero_pow (by norm_num : (2:ℕ)≠0),zero_mul,le_refl]
  have hFi : Integrable F (angularFrequencyMeasure (n+K)) := by
    apply hmass.1.mono' ((hb.pow_const 2).mul
      ((continuous_sourceShiftMajorant (((d:ℕ):ℝ)/2) t R e M a ha).comp hx).measurable).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => by
      change ‖F y‖ ≤ support.indicator Γ y
      rw [Real.norm_of_nonneg (hF₀ y)]
      exact hc y
  exact ⟨hFi,(integral_mono hFi hmass.1 hc).trans hmass.2⟩

end
end HighDimPolya

end
end

/-! ## Primary Grafted Slice Sum -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Filter
open scoped Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

def graftedSlicePolynomialBound (A d : ℕ) : ℝ :=
  (1+(d:ℝ))^A*Real.exp (-(primaryRetainedPrefixCap d:ℝ)/16)+
    4*(primaryPolynomialTotalMass (1/32) A+
      primaryCappedPolynomialDimensionError (1/32) A d*primaryGaussianPolynomialMass (1/32) A)

theorem graftedSlicePolynomialBound_tendsto (A : ℕ) :
    Tendsto (graftedSlicePolynomialBound A) atTop (𝓝 (4*primaryPolynomialTotalMass (1/32) A)) := by
  change Tendsto (fun d : ℕ => (1+(d:ℝ))^A*Real.exp (-(primaryRetainedPrefixCap d:ℝ)/16)+
    4*(primaryPolynomialTotalMass (1/32) A+
      primaryCappedPolynomialDimensionError (1/32) A d*primaryGaussianPolynomialMass (1/32) A))
    atTop (𝓝 (4*primaryPolynomialTotalMass (1/32) A))
  have h := ((primaryCappedPolynomialDimensionError_tendsto (by norm_num : (0:ℝ)<1/32) A).mul_const
    (primaryGaussianPolynomialMass (1/32) A)).const_add (primaryPolynomialTotalMass (1/32) A)
  simpa only [graftedSlicePolynomialBound,zero_mul,add_zero,zero_add] using
    (primaryCenterPolynomialMass_tendsto A).add (h.const_mul 4)

theorem primaryGrafted_sliceEnvelope_weighted_sum {d K : ℕ}
    (coords : List (Fin d)) (hD : coords.length≤d) (count J₂ A : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K)) :
    let label := primaryGlobalLeafCode coords count ρ hρ 0
    (∑ i : PrimaryGraftedLeaf coords count J₂ ρ hρ e ss,
      primaryGlobalLengthCost d A (label i.1)*Real.exp (-primaryGraftedSliceDecay d (label i.1)/2)) ≤
      ((ss.length+1:ℕ):ℝ)*graftedSlicePolynomialBound A d := by
  dsimp only
  let T := primaryGlobalFlatTree coords count ρ hρ
  let G := primaryCellGraft coords count J₂ ρ hρ e ss
  let label := primaryGlobalLeafCode coords count ρ hρ 0
  let L := fun p => primaryGlobalLengthCost d A p*Real.exp (-primaryGraftedSliceDecay d p/2)
  let center := (1+(d:ℝ))^A*Real.exp (-(primaryRetainedPrefixCap d:ℝ)/16)
  let ctr := fun p : Option PrimaryGlobalLabel => if p=none then center else 0
  let tail := primaryCappedPolynomialRowMass (1/32) A (primaryRetainedPrefixCap d)
  have hL (p) : 0≤L p := mul_nonneg (primaryGlobalLengthCost_nonneg _ _ _) (Real.exp_pos _).le
  have hbound (p) : L p≤ctr p+tail p := by
    cases p with
    | none =>
      simp only [L,primaryGlobalLengthCost,primaryGraftedSliceDecay,ctr,ite_eq_left rfl,tail,
        primaryCappedPolynomialRowMass,add_zero,center]
      apply le_of_eq
      congr 1
      ring_nf
    | some p =>
      simp only [L,primaryGlobalLengthCost,primaryGraftedSliceDecay,ctr,Option.some_ne_none,ite_false,
        zero_add,tail,primaryCappedPolynomialRowMass,primaryCappedPolynomialLabelMass]
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
      linarith only [Nat.cast_nonneg (α := ℝ) (min p.1.1 (primaryRetainedPrefixCap d))]
  have hctr : (∑ i,ctr (primaryGlobalOutputLabel coords count ρ hρ i))=center := by
    rw [primaryGlobalOutputLabel_sum coords count ρ hρ ctr]
    simp [ctr,primaryGlobalLabelSum]
  have houtput : (∑ i,L (primaryGlobalOutputLabel coords count ρ hρ i))≤graftedSlicePolynomialBound A d := by
    apply (Finset.sum_le_sum (fun i _ => hbound (primaryGlobalOutputLabel coords count ρ hρ i))).trans
    rw [Finset.sum_add_distrib,hctr]
    exact add_le_add_right
      (primaryGlobalOutputLabel_capped_weighted_bound coords hD count A ρ hρ (by norm_num : (0:ℝ)<1/32)) _
  have hleaf (i : T.Leaf) : primaryGlobalOutputLabel coords count ρ hρ (T.outputEquiv i)=label i := by
    change label (T.outputEquiv.symm (T.outputEquiv i))=_
    rw [Equiv.symm_apply_apply]
  have hsum : (∑ i : T.Leaf,L (label i))≤graftedSlicePolynomialBound A d := by
    have hEq := T.outputEquiv.sum_comp (fun i => L (primaryGlobalOutputLabel coords count ρ hρ i))
    simpa only [hleaf] using hEq.le.trans houtput
  change (∑ i : PrimaryGraftedLeaf coords count J₂ ρ hρ e ss,L (label i.1))≤_
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ i : T.Leaf,((ss.length+1:ℕ):ℝ)*L (label i) := by
      apply Finset.sum_le_sum
      intro i _
      change (∑ _ : (G i).Leaf,L (label i))≤_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hc : (Fintype.card (G i).Leaf:ℝ)≤((ss.length+1:ℕ):ℝ) := by
        exact_mod_cast primaryCellGraft_leaf_card_le coords count J₂ ρ hρ e ss i
      exact mul_le_mul_of_nonneg_right hc (hL _)
    _ ≤ _ := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)

end HighDimPolya

end
end

/-! ## Primary Grafted Row Depth Bound -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

theorem SourceCellMask.cutTree_leafCuts_length_le {d K : ℕ} (e : Fin K → Fin d)
    (ss : List (SourceCellMask K)) (child : (SourceCellMask.cutTree e ss).Leaf) :
    ((SourceCellMask.cutTree e ss).leafCuts child).length ≤ ss.length := by
  induction ss with
  | nil => simp [SourceCellMask.cutTree,FlatCutTree.leafCuts]
  | cons s ss ih =>
    cases child with
    | inl child => simp [SourceCellMask.cutTree,FlatCutTree.leafCuts]
    | inr child =>
      have h := ih child
      simp only [SourceCellMask.cutTree,FlatCutTree.leafCuts,List.length_cons]
      omega

theorem primaryGrafted_rowDepth_succ_le {d K : ℕ} (coords : List (Fin d)) (hD : coords.length≤d)
    (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K))
    (j : PrimaryGraftedLeaf coords count J₂ ρ hρ e ss) :
    let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss j
    let depth := (primaryCellRefinedTree coords count J₂ ρ hρ e ss).fromOne.program.rowDepth row
    (depth:ℝ)+1 ≤ ((5+ss.length:ℕ):ℝ)*primaryGlobalLengthCost d 1 (primaryGlobalLeafCode coords count ρ hρ 0 j.1) := by
  dsimp only
  let T := primaryGlobalFlatTree coords count ρ hρ
  let G := primaryCellGraft coords count J₂ ρ hρ e ss
  let label := primaryGlobalLeafCode coords count ρ hρ 0 j.1
  let L := primaryGlobalLengthCost d 1 label
  have hL : 1≤L := primaryGlobalLengthCost_one_le d label
  have hroot : (T.fromOne.program.rowDepth (T.fromOne.leaves j.1):ℝ) ≤ 4*L := by
    rw [T.fromOne_leaf_depth]
    have h := primaryGlobalLeafCode_depth coords count ρ hρ 0 j.1
    change (match label with
      | none => (T.leafCuts j.1).length=2*coords.length
      | some p => (T.leafCuts j.1).length+2*0≤2*p.1.1+2*p.2.1+4) at h
    cases he : label with
    | none =>
      simp only [he] at h
      simp only [L,he,primaryGlobalLengthCost,pow_one]
      have hD' : (coords.length:ℝ)≤d := by exact_mod_cast hD
      rw [h]
      push_cast
      linarith only [hD',Nat.cast_nonneg (α := ℝ) d]
    | some p =>
      simp only [he,Nat.mul_zero,Nat.add_zero] at h
      simp only [L,he,primaryGlobalLengthCost,pow_one]
      have hh : ((T.leafCuts j.1).length:ℝ) ≤ 2*(p.1.1:ℝ)+2*(p.2.1:ℝ)+4 := by exact_mod_cast h
      linarith only [hh,Nat.cast_nonneg (α := ℝ) p.1.1,Nat.cast_nonneg (α := ℝ) p.2.1]
  have hchild : ((G j.1).leafCuts j.2).length ≤ ss.length := by
    let property := fun tree : FlatCutTree d => ∀ child : tree.Leaf, (tree.leafCuts child).length ≤ ss.length
    have h : property (G j.1) := by
      change property (primaryCellGraft coords count J₂ ρ hρ e ss j.1)
      unfold primaryCellGraft
      split
      · exact fun child => SourceCellMask.cutTree_leafCuts_length_le e ss child
      · intro child
        simp [FlatCutTree.leafCuts]
    exact h j.2
  change ((T.bind G).fromOne.program.rowDepth (T.graftOutputEquiv G ⟨j.1,j.2⟩):ℝ)+1 ≤ _*L
  rw [T.graftOutputEquiv_depth]
  push_cast
  have hchild' : (((G j.1).leafCuts j.2).length:ℝ) ≤ ss.length := by exact_mod_cast hchild
  have hlen : 0 ≤ (ss.length:ℝ) := Nat.cast_nonneg _
  nlinarith only [hroot,hchild',hL,mul_nonneg hlen (sub_nonneg.mpr hL)]

theorem weighted_depth_product_le {x y D B : ℝ} (hx : 1≤x) (hy : 1≤y)
    (hD : 0≤D) (hb : D+1≤B*y) (A : ℕ) :
    (x+y)^A*(D*(D+1)) ≤ ((2:ℝ)^A*B^2)*(x^(A+2)*y^(A+2)) := by
  have hx₀ : 0≤x := by linarith
  have hy₀ : 0≤y := by linarith
  have hxy : x+y≤2*(x*y) := by
    have h₁ := mul_le_mul_of_nonneg_left hy hx₀
    have h₂ := mul_le_mul_of_nonneg_right hx hy₀
    linarith only [h₁,h₂]
  have hpow := pow_le_pow_left₀ (add_nonneg hx₀ hy₀) hxy A
  have hdepth : D*(D+1) ≤ (B*y)^2 := by
    have hD₁ : 0≤D+1 := by linarith
    have hDy : 0≤B*y := hD₁.trans hb
    rw [pow_two]
    exact mul_le_mul (show D≤B*y by linarith) hb hD₁ hDy
  have hxp : 1≤x^2 := one_le_pow₀ hx
  calc
    _ ≤ (2*(x*y))^A*(B*y)^2 := mul_le_mul hpow hdepth (by positivity) (by positivity)
    _ = ((2:ℝ)^A*B^2)*(x^A*y^(A+2)) := by rw [pow_add,mul_pow,mul_pow]; ring
    _ ≤ _ := by
      rw [pow_add x]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact le_mul_of_one_le_right (by positivity) hxp

end HighDimPolya

end
end
