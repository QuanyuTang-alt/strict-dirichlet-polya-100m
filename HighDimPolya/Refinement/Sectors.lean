/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Refinement.Strips
import Mathlib.Tactic

/-! # Good pairs and directional holomorphy -/

/-! ## Primary Voronoi Pair Directions -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

def selectedDirection {d K : ℕ} (e : Fin K → Fin d) (v : Ambient K) : Ambient d :=
  ∑ k, EuclideanSpace.single (e k) (v k)

theorem inner_selectedDirection {d K : ℕ} (e : Fin K → Fin d) (v : Ambient K) (x : Ambient d) :
    ⟪x, selectedDirection e v⟫_ℝ = ⟪selectedCoordinates e x, v⟫_ℝ := by
  rw [selectedDirection,inner_sum]
  simp_rw [EuclideanSpace.inner_single_right]
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [RCLike.inner_apply,conj_trivial,selectedCoordinates,PiLp.toLp_apply]

theorem selectedCoordinates_add {d K : ℕ} (e : Fin K → Fin d) (x y : Ambient d) :
    selectedCoordinates e (x+y) = selectedCoordinates e x+selectedCoordinates e y := by
  apply PiLp.ext
  intro k
  rfl

theorem selectedDirection_apply_notMem {d K : ℕ} (e : Fin K → Fin d) (v : Ambient K)
    {i : Fin d} (hi : i ∉ Set.range e) : selectedDirection e v i = 0 := by
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i) (selectedDirection e v) = 0
  simp only [selectedDirection,map_sum,PiLp.proj_apply,EuclideanSpace.single,PiLp.single_apply]
  apply Finset.sum_eq_zero
  intro k _
  have hk : e k ≠ i := fun h => hi ⟨k,h⟩
  simp [Ne.symm hk]

theorem selectedDirection_apply_selected {d K : ℕ} (e : Fin K → Fin d) (he : Function.Injective e)
    (v : Ambient K) (i : Fin K) : selectedDirection e v (e i) = v i := by
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) (e i)) (selectedDirection e v) = _
  simp only [selectedDirection,map_sum,PiLp.proj_apply,EuclideanSpace.single,PiLp.single_apply,he.eq_iff,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem selectedDirection_ne_zero {d K : ℕ} (e : Fin K → Fin d) (he : Function.Injective e)
    {v : Ambient K} (hv : v ≠ 0) : selectedDirection e v ≠ 0 := by
  intro hz
  apply hv
  apply PiLp.ext
  intro i
  rw [← selectedDirection_apply_selected e he, hz]
  rfl

namespace SourceAngularNet
variable {K : ℕ} {δ : ℝ} (P : SourceAngularNet K δ)

theorem opposite_ne_site (a : ↥P.sites) : P.opposite a ≠ a := by
  intro eq
  have hn : (-(a : Ambient K)) = (a : Ambient K) := congrArg Subtype.val eq
  have hz : (a : Ambient K) = 0 := by
    have htwo : (a : Ambient K) + (a : Ambient K) = 0 := by
      calc
        _ = -(a : Ambient K) + (a : Ambient K) := congrArg (fun z : Ambient K => z+(a:Ambient K)) hn.symm
        _ = _ := neg_add_cancel _
    have hz' := congrArg (fun z : Ambient K => (1/2:ℝ) • z) htwo
    simpa only [← two_smul ℝ,smul_smul,show (1/2:ℝ)*2=1 by norm_num,one_smul,smul_zero] using hz'
  have h := P.unit a.1 a.2
  rw [hz,norm_zero] at h
  norm_num at h

theorem inner_sub_pos_on_cell (a b : ↥P.sites) (hab : b ≠ a)
    {z : Ambient K} (hz : z ∈ P.cell a) :
    0 < ⟪z,(a:Ambient K)-(b:Ambient K)⟫_ℝ := by
  have h := hz b.1 (Finset.mem_erase.mpr ⟨fun eq => hab (Subtype.ext eq),b.2⟩)
  rw [inner_sub_right]
  exact sub_pos.mpr h

theorem voronoi_signed_pair_direction (a b : ↥P.sites) (left right : Bool)
    (hsame : left = right → b ≠ P.opposite a) (hdiff : left ≠ right → b ≠ a) :
    ∃ v : Ambient K, v ≠ 0 ∧
      (∀ z ∈ P.cell a, 0 < primaryLabelSign left*⟪z,v⟫_ℝ) ∧
      (∀ z ∈ P.cell b, 0 < primaryLabelSign right*⟪z,v⟫_ℝ) := by
  let p : Ambient K := a.1
  let q : Ambient K := b.1
  have hsame' (h : left = right) : P.opposite b ≠ a :=
    fun eq => hsame h (by simpa only [P.opposite_opposite] using congrArg P.opposite eq)
  have hsum (h : left = right) :
      p+q ≠ 0 ∧ (∀ z ∈ P.cell a, 0 < ⟪z,p+q⟫_ℝ) ∧ (∀ z ∈ P.cell b, 0 < ⟪z,p+q⟫_ℝ) := by
    have hn : p+q ≠ 0 := by
      intro eq
      apply hsame h
      apply Subtype.ext
      change q = -p
      exact eq_neg_of_add_eq_zero_right eq
    refine ⟨hn,fun z hz => ?_,fun z hz => ?_⟩
    · simpa only [p,q,opposite,sub_neg_eq_add] using P.inner_sub_pos_on_cell a (P.opposite b) (hsame' h) hz
    · simpa only [p,q,opposite,sub_neg_eq_add,add_comm] using
        P.inner_sub_pos_on_cell b (P.opposite a) (Ne.symm (hsame h)) hz
  have hsub (h : left ≠ right) :
      p-q ≠ 0 ∧ (∀ z ∈ P.cell a, 0 < ⟪z,p-q⟫_ℝ) ∧ (∀ z ∈ P.cell b, 0 < -⟪z,p-q⟫_ℝ) := by
    refine ⟨fun eq => hdiff h (Subtype.ext (sub_eq_zero.mp eq).symm), ?_, ?_⟩
    · exact fun z hz => P.inner_sub_pos_on_cell a b (hdiff h) hz
    · intro z hz
      rw [← inner_neg_right,neg_sub]
      exact P.inner_sub_pos_on_cell b a (Ne.symm (hdiff h)) hz
  cases left <;> cases right
  · obtain ⟨hn,hl,hr⟩ := hsum rfl
    refine ⟨-(p+q),neg_ne_zero.mpr hn,?_ ,?_⟩
    · intro z hz
      change 0 < (-1:ℝ)*⟪z,-(p+q)⟫_ℝ
      rw [inner_neg_right]
      linarith only [hl z hz]
    · intro z hz
      change 0 < (-1:ℝ)*⟪z,-(p+q)⟫_ℝ
      rw [inner_neg_right]
      linarith only [hr z hz]
  · obtain ⟨hn,hl,hr⟩ := hsub (by decide)
    refine ⟨-(p-q),neg_ne_zero.mpr hn,?_ ,?_⟩
    · intro z hz
      change 0 < (-1:ℝ)*⟪z,-(p-q)⟫_ℝ
      rw [inner_neg_right]
      linarith only [hl z hz]
    · intro z hz
      change 0 < (1:ℝ)*⟪z,-(p-q)⟫_ℝ
      rw [inner_neg_right]
      linarith only [hr z hz]
  · obtain ⟨hn,hl,hr⟩ := hsub (by decide)
    exact ⟨p-q,hn,
      fun z hz => by simpa [primaryLabelSign] using hl z hz,
      fun z hz => by simpa [primaryLabelSign] using hr z hz⟩
  · obtain ⟨hn,hl,hr⟩ := hsum rfl
    exact ⟨p+q,hn,
      fun z hz => by simpa [primaryLabelSign] using hl z hz,
      fun z hz => by simpa [primaryLabelSign] using hr z hz⟩

end SourceAngularNet

def SignedDirectionMargin {d : ℕ} (support : Set (Ambient d)) (sign : Bool)
    (v : Ambient d) (margin upper : ℝ) : Prop :=
  ∀ z ∈ support, margin ≤ primaryLabelSign sign*⟪z,v⟫_ℝ ∧ |⟪z,v⟫_ℝ| ≤ upper

private theorem exists_compact_direction_margin {d : ℕ} {support : Set (Ambient d)}
    (hc : IsCompact support) (sign : Bool) (v : Ambient d)
    (hp : ∀ z ∈ support, 0 < primaryLabelSign sign*⟪z,v⟫_ℝ) :
    ∃ margin > 0, ∃ upper, SignedDirectionMargin support sign v margin upper := by
  have hinner : Continuous (fun z : Ambient d => ⟪z,v⟫_ℝ) := continuous_id.inner continuous_const
  obtain ⟨margin,hm,hlo⟩ := hc.exists_forall_le'
    (f := fun z => primaryLabelSign sign*⟪z,v⟫_ℝ) (continuous_const.mul hinner).continuousOn hp
  refine ⟨margin,hm,?_⟩
  rcases support.eq_empty_or_nonempty with hEmpty | hNonempty
  · exact ⟨0,by simp [SignedDirectionMargin,hEmpty]⟩
  obtain ⟨z,_,hupper⟩ := hc.exists_isMaxOn hNonempty hinner.abs.continuousOn
  exact ⟨|⟪z,v⟫_ℝ|,fun y hy => ⟨hlo y hy,hupper hy⟩⟩

theorem SourceAngularNet.voronoi_mask_pair_margin {K : ℕ} {δ : ℝ} (P : SourceAngularNet K δ)
    (a b : ↥P.sites) (left right : Bool) (leftMask rightMask : SourceCellMask K)
    (hl : tsupport leftMask.mask ⊆ P.cell a) (hr : tsupport rightMask.mask ⊆ P.cell b)
    (hsame : left = right → b ≠ P.opposite a) (hdiff : left ≠ right → b ≠ a) :
    ∃ v : Ambient K, v ≠ 0 ∧ ∃ margin > 0, ∃ upper,
      SignedDirectionMargin (tsupport leftMask.mask) left v margin upper ∧
      SignedDirectionMargin (tsupport rightMask.mask) right v margin upper := by
  obtain ⟨v,hv,hleft,hright⟩ := P.voronoi_signed_pair_direction a b left right hsame hdiff
  obtain ⟨c₁,hc₁,C₁,hMargin₁⟩ := exists_compact_direction_margin leftMask.compact left v
    (fun z hz => hleft z (hl hz))
  obtain ⟨c₂,hc₂,C₂,hMargin₂⟩ := exists_compact_direction_margin rightMask.compact right v
    (fun z hz => hright z (hr hz))
  exact ⟨v,hv,min c₁ c₂,lt_min hc₁ hc₂,max C₁ C₂,
    fun z hz => ⟨(min_le_left _ _).trans (hMargin₁ z hz).1,
      (hMargin₁ z hz).2.trans (le_max_left _ _)⟩,
    fun z hz => ⟨(min_le_right _ _).trans (hMargin₂ z hz).1,
      (hMargin₂ z hz).2.trans (le_max_right _ _)⟩⟩

theorem SignedDirectionMargin.translate_of_inner_le {d : ℕ} {support : Set (Ambient d)} {sign : Bool}
    {v shift : Ambient d} {margin upper : ℝ} (h : SignedDirectionMargin support sign v margin upper)
    (hd : |⟪shift,v⟫_ℝ| ≤ margin/2) {z : Ambient d} (hz : z ∈ support) :
    margin/2 ≤ primaryLabelSign sign*⟪z+shift,v⟫_ℝ ∧
      |⟪z+shift,v⟫_ℝ| ≤ upper+margin/2 := by
  have hlow : -(margin/2) ≤ primaryLabelSign sign*⟪shift,v⟫_ℝ := by
    rcases primaryLabelSign_cases sign with hpos | hneg
    · simpa [hpos] using (abs_le.mp hd).1
    · have hu := (abs_le.mp hd).2
      rw [hneg,neg_one_mul]
      linarith only [hu]
  rw [inner_add_left]
  exact ⟨by rw [mul_add]; linarith only [(h z hz).1,hlow],
    (abs_add_le _ _).trans (add_le_add (h z hz).2 hd)⟩

theorem SignedDirectionMargin.translate {d : ℕ} {support : Set (Ambient d)} {sign : Bool}
    {v shift : Ambient d} {margin upper : ℝ} (h : SignedDirectionMargin support sign v margin upper)
    (hshift : ‖shift‖*‖v‖ ≤ margin/2) {z : Ambient d} (hz : z ∈ support) :
    margin/2 ≤ primaryLabelSign sign*⟪z+shift,v⟫_ℝ ∧
      |⟪z+shift,v⟫_ℝ| ≤ upper+margin/2 :=
  h.translate_of_inner_le ((abs_real_inner_le_norm shift v).trans hshift) hz

end HighDimPolya

end
end

/-! ## Paired Active Coordinates -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

theorem selectedCoordinates_selectedDirection {d K : ℕ} (e : Fin K → Fin d)
    (he : Function.Injective e) (v : Ambient K) :
    selectedCoordinates e (selectedDirection e v)=v := by
  apply PiLp.ext
  exact selectedDirection_apply_selected e he v

theorem selectedDirection_norm {d K : ℕ} (e : Fin K → Fin d)
    (he : Function.Injective e) (v : Ambient K) : ‖selectedDirection e v‖=‖v‖ := by
  have h := inner_selectedDirection e v (selectedDirection e v)
  rw [selectedCoordinates_selectedDirection e he,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (selectedDirection e v),norm_nonneg v]

def selectedDirectionIsometry {d K : ℕ} (e : Fin K ↪ Fin d) : Ambient K →ₗᵢ[ℝ] Ambient d where
  toFun := selectedDirection e
  map_add' left right := by
    apply PiLp.ext
    intro k
    by_cases hk : k∈range e
    · obtain ⟨j,rfl⟩ := hk
      simp only [PiLp.add_apply,selectedDirection_apply_selected e e.injective]
    · simp only [PiLp.add_apply,selectedDirection_apply_notMem e _ hk,add_zero]
  map_smul' a v := by
    apply PiLp.ext
    intro k
    by_cases hk : k∈range e
    · obtain ⟨j,rfl⟩ := hk
      simp only [PiLp.smul_apply,selectedDirection_apply_selected e e.injective,RingHom.id_apply]
    · simp only [PiLp.smul_apply,selectedDirection_apply_notMem e _ hk,smul_zero]
  norm_map' := selectedDirection_norm e e.injective

@[simp] theorem selectedDirectionIsometry_apply {d K : ℕ} (e : Fin K ↪ Fin d) (v : Ambient K) :
    selectedDirectionIsometry e v=selectedDirection e v := rfl

theorem selectedDirectionIsometry_reconstruct {d K : ℕ} (e : Fin K ↪ Fin d)
    (x : Ambient d) (hx : ∀ k, k∉range e → x k=0) :
    selectedDirectionIsometry e (selectedCoordinates e x)=x := by
  apply PiLp.ext
  intro k
  rw [selectedDirectionIsometry_apply]
  by_cases hk : k∈range e
  · obtain ⟨j,rfl⟩ := hk
    rw [selectedDirection_apply_selected e e.injective]
    rfl
  · rw [selectedDirection_apply_notMem e _ hk,hx k hk]

end HighDimPolya

end
end

/-! ## Primary Corrected Pair Direction -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4900000

theorem inner_primary_axis {d : ℕ} (ξ : Ambient d) (axis : Fin d) :
    ⟪ξ,coordinate axis⟫_ℝ = ξ axis := by
  simp only [coordinate,EuclideanSpace.inner_single_right,one_mul,starRingEnd_apply,star_trivial]

theorem SourceAngularNet.principal_shift_inner_error {K : ℕ} {τ R : ℝ}
    (P : SourceAngularNet K (τ/2)) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R)
    (site : ↥P.sites) {z : Ambient K} (hz : z ∈ P.conical ((1-τ)*R) ((1+τ)*R) (site,.principal))
    (shift : Ambient K) :
    |⟪z+shift,(site:Ambient K)⟫_ℝ/R-1| ≤ 2*τ+‖shift‖/R := by
  let a : Ambient K := site.1
  have ha : ‖a‖ = 1 := P.unit site.1 site.2
  have hdist : ‖z+shift-R • a‖ ≤ 2*τ*R+‖shift‖ := by
    rw [show z+shift-R • a = (z-R • a)+shift by abel]
    exact (norm_add_le _ _).trans (add_le_add_left (P.principal_distance_to_site hτ hτ' hR site hz) _)
  have hl : ⟪R • a,a⟫_ℝ = R := by
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,ha]
    ring
  have hh := (abs_real_inner_le_norm (z+shift-R • a) a)
  rw [inner_sub_left,hl,ha,mul_one] at hh
  change |⟪z+shift,a⟫_ℝ/R-1| ≤ _
  rw [show ⟪z+shift,a⟫_ℝ/R-1 = (⟪z+shift,a⟫_ℝ-R)/R by field_simp [hR.ne'],
    abs_div,abs_of_pos hR]
  apply (div_le_iff₀ hR).mpr
  exact (hh.trans hdist).trans_eq (by field_simp [hR.ne'])

theorem PrimaryMainBandSeparator.corrected_pair_at_center_quantitative {d K : ℕ} {axes : List (Fin d)}
    {ρ width S τ R : ℝ} {left right : Set (Ambient d)}
    (g : PrimaryMainBandSeparator axes ρ width left right) (_hρ : 0<ρ)
    (e : Fin K → Fin d) (haxis : g.axis ∉ Set.range e)
    (P : SourceAngularNet K (τ/2)) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R)
    (site : ↥P.sites) (center : Ambient d)
    (hcenter : |center g.axis| ≤ S)
    (hsmall : (width+S)*(2*τ+‖selectedCoordinates e center‖/R) ≤ ρ/4)
    (hl : ∀ ξ ∈ left, selectedCoordinates e ξ ∈ P.conical ((1-τ)*R) ((1+τ)*R) (site,.principal))
    (hr : ∀ ξ ∈ right, selectedCoordinates e ξ ∈ P.conical ((1-τ)*R) ((1+τ)*R) (site,.principal)) :
    ∃ v : Ambient d, v ≠ 0 ∧
      (∀ k, k ∉ axes → k ∉ Set.range e → v k = 0) ∧
      SignedDirectionMargin ((fun ξ => ξ+center) '' left) true v (ρ/4) (2*width+ρ/4) ∧
      SignedDirectionMargin ((fun ξ => ξ+center) '' right) false v (ρ/4) (2*width+ρ/4) ∧
      1≤‖v‖ ∧ ‖v‖≤1+(width+S)/R*‖selectedDirection e (site:Ambient K)‖ := by
  let a : Ambient K := site.1
  let offset := g.cut+g.sign*center g.axis
  let v := g.sign • coordinate g.axis-(offset/R) • selectedDirection e a
  have hvAxis : v g.axis = g.sign := by
    simp [v,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,coordinate,EuclideanSpace.single,
      selectedDirection_apply_notMem e a haxis]
  have hv : v ≠ 0 := by
    intro he
    rw [he,PiLp.zero_apply] at hvAxis
    have hsign := g.sign_abs
    rw [← hvAxis,abs_zero] at hsign
    norm_num at hsign
  have hvSupp (k : Fin d) (hk : k ∉ axes) (he : k ∉ Set.range e) : v k = 0 := by
    have hne : k ≠ g.axis := fun eq => hk (eq.symm ▸ g.axis_mem)
    simp [v,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,coordinate,EuclideanSpace.single,
      hne,selectedDirection_apply_notMem e a he]
  have hOffset : |offset| ≤ width+S := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,g.sign_abs,one_mul]
    exact add_le_add g.cut_abs hcenter
  let err := fun ξ : Ambient d =>
    offset*(⟪selectedCoordinates e ξ+selectedCoordinates e center,a⟫_ℝ/R-1)
  have hf (ξ : Ambient d) : ⟪ξ+center,v⟫_ℝ = g.sign*ξ g.axis-g.cut-err ξ := by
    dsimp only [v,err,offset]
    rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,inner_primary_axis,
      inner_selectedDirection,selectedCoordinates_add,PiLp.add_apply]
    ring
  have hErr {ξ : Ambient d}
      (hξ : selectedCoordinates e ξ ∈ P.conical ((1-τ)*R) ((1+τ)*R) (site,.principal)) : |err ξ| ≤ ρ/4 := by
    rw [show |err ξ| = |offset| * |⟪selectedCoordinates e ξ+selectedCoordinates e center,a⟫_ℝ/R-1| by
      dsimp only [err]; rw [abs_mul]]
    exact (mul_le_mul hOffset
      (P.principal_shift_inner_error hτ hτ' hR site hξ (selectedCoordinates e center))
      (abs_nonneg _) ((abs_nonneg _).trans hOffset)).trans hsmall
  have hUpper (ξ : Ambient d) (hx : |ξ g.axis| ≤ width) (he : |err ξ| ≤ ρ/4) :
      |⟪ξ+center,v⟫_ℝ| ≤ 2*width+ρ/4 := by
    rw [hf]
    calc
      _ ≤ |g.sign*ξ g.axis-g.cut|+|err ξ| := by
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (g.sign*ξ g.axis-g.cut) (-err ξ)
      _ ≤ (|g.sign*ξ g.axis|+|g.cut|)+ρ/4 := by
        have hh := abs_add_le (g.sign*ξ g.axis) (-g.cut)
        exact add_le_add (by simpa only [sub_eq_add_neg,abs_neg] using hh) he
      _ ≤ _ := by rw [abs_mul,g.sign_abs,one_mul]; linarith only [hx,g.cut_abs]
  have hlo : 1≤‖v‖ := by
    have hh := PiLp.norm_apply_le (p := 2) v g.axis
    rwa [Real.norm_eq_abs,hvAxis,g.sign_abs] at hh
  have hcoord : ‖coordinate g.axis‖=1 := by
    have hh : ‖coordinate g.axis‖^2=1 := by
      rw [← real_inner_self_eq_norm_sq,inner_primary_axis]
      simp [coordinate,EuclideanSpace.single]
    nlinarith [norm_nonneg (coordinate g.axis)]
  have hup : ‖v‖≤1+(width+S)/R*‖selectedDirection e a‖ := calc
    _ ≤ ‖g.sign • coordinate g.axis‖+‖(offset/R) • selectedDirection e a‖ := norm_sub_le _ _
    _ = 1+|offset|/R*‖selectedDirection e a‖ := by
      rw [norm_smul,norm_smul,hcoord,Real.norm_eq_abs,Real.norm_eq_abs,g.sign_abs,
        abs_div,abs_of_pos hR,mul_one]
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hOffset hR.le) (norm_nonneg _))
  refine ⟨v,hv,hvSupp,?_,?_,hlo,hup⟩
  · rintro _ ⟨ξ,hξ,rfl⟩
    dsimp only
    have he := hErr (hl ξ hξ)
    have hh := g.left_bound ξ hξ
    refine ⟨?_,hUpper ξ hh.2 he⟩
    rw [hf,show primaryLabelSign true = 1 by rfl,one_mul]
    linarith only [hh.1,(abs_le.mp he).2]
  · rintro _ ⟨ξ,hξ,rfl⟩
    dsimp only
    have he := hErr (hr ξ hξ)
    have hh := g.right_bound ξ hξ
    refine ⟨?_,hUpper ξ hh.2 he⟩
    rw [hf,show primaryLabelSign false = -1 by rfl,neg_one_mul]
    linarith only [hh.1,(abs_le.mp he).1]

theorem PrimaryMainBandSeparator.corrected_pair_at_center {d K : ℕ} {axes : List (Fin d)}
    {ρ width S τ R : ℝ} {left right : Set (Ambient d)}
    (g : PrimaryMainBandSeparator axes ρ width left right) (hρ : 0<ρ)
    (e : Fin K → Fin d) (haxis : g.axis ∉ Set.range e)
    (P : SourceAngularNet K (τ/2)) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R)
    (site : ↥P.sites) (center : Ambient d) (hcenter : |center g.axis| ≤ S)
    (hsmall : (width+S)*(2*τ+‖selectedCoordinates e center‖/R) ≤ ρ/4)
    (hl : ∀ ξ ∈ left, selectedCoordinates e ξ ∈ P.conical ((1-τ)*R) ((1+τ)*R) (site,.principal))
    (hr : ∀ ξ ∈ right, selectedCoordinates e ξ ∈ P.conical ((1-τ)*R) ((1+τ)*R) (site,.principal)) :
    ∃ v : Ambient d, v ≠ 0 ∧
      (∀ k, k ∉ axes → k ∉ Set.range e → v k = 0) ∧
      SignedDirectionMargin ((fun ξ => ξ+center) '' left) true v (ρ/4) (2*width+ρ/4) ∧
      SignedDirectionMargin ((fun ξ => ξ+center) '' right) false v (ρ/4) (2*width+ρ/4) := by
  obtain ⟨v,hv,hsupp,hleft,hright,_,_⟩ :=
    g.corrected_pair_at_center_quantitative hρ e haxis P hτ hτ' hR site center hcenter hsmall hl hr
  exact ⟨v,hv,hsupp,hleft,hright⟩

structure LocalSignedPairDirection {d : ℕ} (left right : Set (Ambient d)) (sl sr : Bool)
    (center : Ambient d) where
  direction : Ambient d
  direction_ne : direction ≠ 0
  radius : ℝ
  radius_pos : 0<radius
  margin : ℝ
  margin_pos : 0 < margin
  upper : ℝ
  left_margin : ∀ shift : Ambient d, |⟪shift-center,direction⟫_ℝ| ≤ radius →
    SignedDirectionMargin ((fun ξ => ξ+shift) '' left) sl direction margin upper
  right_margin : ∀ shift : Ambient d, |⟪shift-center,direction⟫_ℝ| ≤ radius →
    SignedDirectionMargin ((fun ξ => ξ+shift) '' right) sr direction margin upper

theorem shiftDirectionRadius_mul_le (margin norm : ℝ) (hm : 0 ≤ margin) (hn : 0 ≤ norm) :
    (margin/(2*norm+2))*norm ≤ margin/2 := by
  have hp : 0 < 2*norm+2 := by linarith
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hp).mpr
  nlinarith only [hm]

def localSignedPairDirection_of_center {d : ℕ} {left right : Set (Ambient d)} {sl sr : Bool}
    {center : Ambient d} (v : Ambient d) (hv : v ≠ 0) {margin upper : ℝ} (hm : 0 < margin)
    (hl : SignedDirectionMargin ((fun ξ => ξ+center) '' left) sl v margin upper)
    (hr : SignedDirectionMargin ((fun ξ => ξ+center) '' right) sr v margin upper) :
    LocalSignedPairDirection left right sl sr center := by
  have bound {support : Set (Ambient d)} {sign : Bool}
      (h : SignedDirectionMargin ((fun ξ => ξ+center) '' support) sign v margin upper)
      (shift : Ambient d) (hs : |⟪shift-center,v⟫_ℝ| ≤ margin/2) :
      SignedDirectionMargin ((fun ξ => ξ+shift) '' support) sign v (margin/2) (upper+margin/2) := by
    rintro _ ⟨z,hz,rfl⟩
    dsimp only
    rw [show z+shift = (z+center)+(shift-center) by abel]
    exact h.translate_of_inner_le hs ⟨z,hz,rfl⟩
  exact ⟨v,hv,margin/2,half_pos hm,margin/2,half_pos hm,upper+margin/2,bound hl,bound hr⟩

theorem SignedDirectionMargin.negate {d : ℕ} {support : Set (Ambient d)} {v : Ambient d}
    {sign : Bool} {margin upper : ℝ} (h : SignedDirectionMargin support sign v margin upper) :
    SignedDirectionMargin support (!sign) (-v) margin upper := by
  intro z hz
  have hs : primaryLabelSign (!sign) = -primaryLabelSign sign := by
    cases sign <;> norm_num [primaryLabelSign]
  simpa only [inner_neg_right,hs,neg_mul_neg,abs_neg] using h z hz

end HighDimPolya

end
end

/-! ## Primary Good Pair Directions -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8200000

private theorem finite_positive_lower_bound {ι : Type*} [Fintype ι]
    (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ r > 0, ∀ i, r ≤ f i := by
  classical
  have h : ∀ s : Finset ι, ∃ r > 0, ∀ i ∈ s, r ≤ f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | insert i s hi ih =>
      obtain ⟨r,hr,hle⟩ := ih
      refine ⟨min r (f i), lt_min hr (hf i),?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle j hj)
  obtain ⟨r,hr,hle⟩ := h Finset.univ
  exact ⟨r,hr,fun i => hle i (Finset.mem_univ _)⟩

theorem SourceAngularNet.voronoi_mask_uniform_shift {K : ℕ} {δ low high : ℝ}
    (P : SourceAngularNet K δ) (m : ↥P.sites × SourceRadialBand → SourceCellMask K)
    (hm : ∀ q, tsupport (m q).mask ⊆ P.conical low high q) :
    ∃ radius > 0, ∀ (left right : ↥P.sites × SourceRadialBand) (sl sr : Bool),
      (sl = sr → right.1 ≠ P.opposite left.1) → (sl ≠ sr → right.1 ≠ left.1) →
      ∃ v : Ambient K, v ≠ 0 ∧ ∃ margin > 0, ∃ upper, ∀ shift : Ambient K, ‖shift‖ ≤ radius →
        SignedDirectionMargin ((fun z => z+shift) '' tsupport (m left).mask) sl v margin upper ∧
        SignedDirectionMargin ((fun z => z+shift) '' tsupport (m right).mask) sr v margin upper := by
  let Cell := ↥P.sites × SourceRadialBand
  let Code := Cell × Cell × Bool × Bool
  let valid := fun q : Code => (q.2.2.1 = q.2.2.2 → q.2.1.1 ≠ P.opposite q.1.1) ∧
    (q.2.2.1 ≠ q.2.2.2 → q.2.1.1 ≠ q.1.1)
  have hlocal (q : Code) :
      ∃ radius > 0, valid q →
        ∃ v : Ambient K, v ≠ 0 ∧ ∃ margin > 0, ∃ upper, ∀ shift : Ambient K, ‖shift‖ ≤ radius →
          SignedDirectionMargin ((fun z => z+shift) '' tsupport (m q.1).mask) q.2.2.1 v margin upper ∧
          SignedDirectionMargin ((fun z => z+shift) '' tsupport (m q.2.1).mask) q.2.2.2 v margin upper := by
    by_cases hq : valid q
    · obtain ⟨v,hv,mar,hmar,upper,hl,hr⟩ := P.voronoi_mask_pair_margin q.1.1 q.2.1.1
        q.2.2.1 q.2.2.2 (m q.1) (m q.2.1) (fun _ hz => (hm q.1 hz).1) (fun _ hz => (hm q.2.1 hz).1)
        hq.1 hq.2
      refine ⟨mar/(2*‖v‖+2),div_pos hmar (by positivity),fun _ =>
        ⟨v,hv,mar/2,half_pos hmar,upper+mar/2,?_⟩⟩
      intro shift hshift
      have hs := (mul_le_mul_of_nonneg_right hshift (norm_nonneg _)).trans
        (shiftDirectionRadius_mul_le mar ‖v‖ hmar.le (norm_nonneg _))
      constructor
      · rintro _ ⟨z,hz,rfl⟩
        exact hl.translate hs hz
      · rintro _ ⟨z,hz,rfl⟩
        exact hr.translate hs hz
    · exact ⟨1,one_pos,fun h => False.elim (hq h)⟩
  choose radius hrad hdir using hlocal
  obtain ⟨common,hcommon,hsmall⟩ := finite_positive_lower_bound radius hrad
  refine ⟨common,hcommon,?_⟩
  intro left right sl sr hl hr
  let q : Code := (left,right,sl,sr)
  obtain ⟨v,hv,mar,hmar,upper,h⟩ := hdir q ⟨hl,hr⟩
  exact ⟨v,hv,mar,hmar,upper,fun shift hshift => h shift (hshift.trans (hsmall q))⟩

private theorem SourceAngularNet.voronoi_mask_uniform_direction_bounds {K : ℕ}
    {δ low high : ℝ} (P : SourceAngularNet K δ)
    (m : ↥P.sites × SourceRadialBand → SourceCellMask K)
    (hm : ∀ q, tsupport (m q).mask ⊆ P.conical low high q) :
    ∃ radius > 0, ∃ lo > 0, ∃ hi > 0,
      ∀ (left right : ↥P.sites × SourceRadialBand) (sl sr : Bool),
        (sl = sr → right.1 ≠ P.opposite left.1) → (sl ≠ sr → right.1 ≠ left.1) →
        ∃ v : Ambient K, v≠0 ∧ ∃ margin > 0, ∃ upper,
          lo ≤ ‖v‖ ∧ ‖v‖ ≤ hi ∧ lo ≤ margin/2 ∧ |upper+margin/2| ≤ hi ∧
          ∀ shift : Ambient K, ‖shift‖≤radius →
            SignedDirectionMargin ((fun z => z+shift) '' tsupport (m left).mask) sl v margin upper ∧
            SignedDirectionMargin ((fun z => z+shift) '' tsupport (m right).mask) sr v margin upper := by
  obtain ⟨radius,hradius,hchoose⟩ := P.voronoi_mask_uniform_shift m hm
  let Cell := ↥P.sites × SourceRadialBand
  let Code := {q : Cell × Cell × Bool × Bool //
    (q.2.2.1=q.2.2.2 → q.2.1.1≠P.opposite q.1.1) ∧ (q.2.2.1≠q.2.2.2 → q.2.1.1≠q.1.1)}
  have hdata (q : Code) :
      ∃ v : Ambient K, v≠0 ∧ ∃ margin > 0, ∃ upper, ∀ shift : Ambient K, ‖shift‖≤radius →
        SignedDirectionMargin ((fun z => z+shift) '' tsupport (m q.1.1).mask) q.1.2.2.1 v margin upper ∧
        SignedDirectionMargin ((fun z => z+shift) '' tsupport (m q.1.2.1).mask) q.1.2.2.2 v margin upper :=
    hchoose _ _ _ _ q.property.1 q.property.2
  choose v hv margin hmpos upper hdir using hdata
  let lowBound := fun q : Code => min ‖v q‖ (margin q/2)
  obtain ⟨lo,hlo,hloq⟩ := finite_positive_lower_bound lowBound
    (fun q => lt_min (norm_pos_iff.mpr (hv q)) (half_pos (hmpos q)))
  let highBound := fun q : Code => ‖v q‖+|upper q+margin q/2|
  let hi := 1+∑ q : Code,highBound q
  have hhigh (q : Code) : 0≤highBound q := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hhi : 0<hi := by
    have hsum : 0≤∑ q : Code,highBound q := Finset.sum_nonneg (fun q _ => hhigh q)
    dsimp only [hi]
    linarith
  refine ⟨radius,hradius,lo,hlo,hi,hhi,?_⟩
  intro left right sl sr hsame hdiff
  let q : Code := ⟨(left,right,sl,sr),hsame,hdiff⟩
  have hq : highBound q≤hi :=
    (Finset.single_le_sum (fun j _ => hhigh j) (Finset.mem_univ q)).trans
      (le_add_of_nonneg_left zero_le_one)
  exact ⟨v q,hv q,margin q,hmpos q,upper q,
    (hloq q).trans (min_le_left _ _),
    (le_add_of_nonneg_right (abs_nonneg _)).trans hq,
    (hloq q).trans (min_le_right _ _),
    (le_add_of_nonneg_left (norm_nonneg _)).trans hq,hdir q⟩

structure LocalSignedPairDirection.UniformBounds {d : ℕ} {left right : Set (Ambient d)}
    {sl sr : Bool} {center : Ambient d} (dir : LocalSignedPairDirection left right sl sr center)
    (lo hi : ℝ) : Prop where
  norm_lower : lo ≤ ‖dir.direction‖
  norm_upper : ‖dir.direction‖≤hi
  radius_lower : lo≤dir.radius
  margin_lower : lo≤dir.margin
  upper_abs_le : |dir.upper|≤hi

def primaryGraftedOutputSupport {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K))
    (i : PrimaryGraftedLeaf coords count J₂ ρ hρ e ss) : Set (Ambient d) :=
  {ξ | (primaryCellRefinedTree coords count J₂ ρ hρ e ss).fromOne.program.evaluate.output ξ
    (primaryCellOutputEquiv coords count J₂ ρ hρ e ss i) ≠ 0}

section
variable {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ) (ρ : ℝ) (hρ : 0<ρ)
  (e : Fin K → Fin d) {ι : Type*} [Fintype ι] (m : ι → SourceCellMask K)
  (hs : SourceCellMask.DisjointFamily (SourceCellMask.familyList m))

local notation "ss" => SourceCellMask.familyList m
local notation "X" => primaryGraftedOutputSupport coords count J₂ ρ hρ e (ss)
local notation "embed" => primaryGraftedAngularEmbedding coords count J₂ ρ hρ e m
local notation "I₀" => PrimarySelectedLeaf coords count J₂ ρ hρ

include hs in
theorem primaryGraftedAngular_support_properties (p : I₀) (cell : ι) {ξ : Ambient d}
    (hξ : ξ ∈ X (embed (p,cell))) :
    ξ ∈ primarySelectedParentSupport coords count J₂ ρ hρ p ∧
      selectedCoordinates e ξ ∈ tsupport (m cell).mask := by
  let k := SourceCellMask.familyListIndex m cell
  change (primaryCellRefinedTree coords count J₂ ρ hρ e (ss)).fromOne.program.evaluate.output ξ
    (primaryCellOutputEquiv coords count J₂ ρ hρ e (ss) (embed (p,cell))) ≠ 0 at hξ
  rw [primaryGraftedAngularEmbedding_row] at hξ
  refine ⟨?_,?_⟩
  · rw [primaryCellChildIndex_weight coords count J₂ ρ hρ e (ss) hs p.1 p.2 (some k) ξ] at hξ
    exact (mul_ne_zero_iff.mp hξ).1
  · apply primaryCellChild_mask_support coords count J₂ ρ hρ e (ss) hs p.1 p.2 k _ ξ hξ
    dsimp only [k]
    rw [SourceCellMask.familyList_get_index]

end

theorem primaryGoodPair_local_directions_quantitative {K : ℕ} {ρ τ R S : ℝ}
    (J : ℕ) (hρ : 0<ρ) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R) (hS : 0≤S)
    (hTau : ((J:ℝ)+2+S)*(2*τ) ≤ ρ/8) (P : SourceAngularNet K (τ/2))
    (m : ↥P.sites × SourceRadialBand → SourceCellMask K)
    (hm : ∀ q, tsupport (m q).mask ⊆ P.conical ((1-τ)*R) ((1+τ)*R) q) :
    ∃ az > 0, ∃ lo > 0, ∃ hi > 0,
      ∀ {d : ℕ} (coords : List (Fin d)) (count J₂ : ℕ) (_hcut : J<count)
      (e : Fin K → Fin d) (_he : Function.Injective e) (_hY : ∀ k ∈ coords.take (J+1), ∀ l,e l≠k)
      (i j : PrimaryGraftedLeaf coords count J₂ ρ hρ e (SourceCellMask.familyList m)),
      primaryGraftedGoodPair coords count J₂ ρ hρ e m P.opposite
        (fun p => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ p)) i j →
      ∀ (sl sr : Bool) (center : Ambient d), (∀ k, |center k| ≤ S) →
        ‖selectedCoordinates e center‖ ≤ az →
        ∃ dir : LocalSignedPairDirection
          (primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) i)
          (primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) j) sl sr center,
          (∀ k, k ∉ coords.take (J+1) → k ∉ Set.range e → dir.direction k = 0) ∧
            dir.UniformBounds lo hi := by
  obtain ⟨angular,hAngular,alo,hAlo,ahi,hAhi,hAngles⟩ := P.voronoi_mask_uniform_direction_bounds m hm
  let B := (J:ℝ)+2+S
  have hB : 0 < B := by dsimp only [B]; positivity
  let radial := R*(ρ/(8*B))
  have hRadial : 0 < radial := mul_pos hR (div_pos hρ (by positivity))
  let lo := min alo (min 1 (ρ/8))
  let corrNorm := 1+B/R
  let corrUp := |2*((J:ℝ)+2)+ρ/4+ρ/4/2|
  let hi := max ahi (corrNorm+corrUp)
  refine ⟨min angular radial,lt_min hAngular hRadial,lo,lt_min hAlo (lt_min one_pos (by positivity)),
    hi,hAhi.trans_le (le_max_left _ _),?_⟩
  intro d coords count J₂ hcut e he hY i j hgood sl sr center hcenter hz
  let ss := SourceCellMask.familyList m
  let X := primaryGraftedOutputSupport coords count J₂ ρ hρ e ss
  let embed := primaryGraftedAngularEmbedding coords count J₂ ρ hρ e m
  have hs : SourceCellMask.DisjointFamily ss :=
    SourceCellMask.familyList_disjoint m _ (P.conical_pairwise (by nlinarith only [mul_pos hτ hR])) hm
  obtain ⟨⟨p,a,r⟩,⟨q,b,s⟩,rfl,rfl,hgood⟩ := hgood
  let U := X (embed (p,a,r))
  let V := X (embed (q,b,s))
  have angularDirection
      (hsame : sl = sr → b ≠ P.opposite a) (hdiff : sl ≠ sr → b ≠ a) :
      ∃ dir : LocalSignedPairDirection U V sl sr center,
        (∀ k, k ∉ coords.take (J+1) → k ∉ Set.range e → dir.direction k = 0) ∧
          dir.UniformBounds lo hi := by
    obtain ⟨v,hv,margin,hmargin,upper,hvlo,hvhi,hmlo,hup,hdir⟩ :=
      hAngles (a,r) (b,s) sl sr hsame hdiff
    have hh := hdir (selectedCoordinates e center) (hz.trans (min_le_left _ _))
    have hleft : SignedDirectionMargin ((fun ξ => ξ+center) '' U) sl (selectedDirection e v) margin upper := by
      rintro _ ⟨ξ,hξ,rfl⟩
      have hz' := (primaryGraftedAngular_support_properties coords count J₂ ρ hρ e m hs p (a,r) hξ).2
      dsimp only
      rw [inner_selectedDirection,selectedCoordinates_add]
      exact hh.1 _ ⟨_,hz',rfl⟩
    have hright : SignedDirectionMargin ((fun ξ => ξ+center) '' V) sr (selectedDirection e v) margin upper := by
      rintro _ ⟨ξ,hξ,rfl⟩
      have hz' := (primaryGraftedAngular_support_properties coords count J₂ ρ hρ e m hs q (b,s) hξ).2
      dsimp only
      rw [inner_selectedDirection,selectedCoordinates_add]
      exact hh.2 _ ⟨_,hz',rfl⟩
    let dir := localSignedPairDirection_of_center (selectedDirection e v)
      (selectedDirection_ne_zero e he hv) hmargin hleft hright
    have hnorm : ‖dir.direction‖=‖v‖ := selectedDirection_norm e he v
    refine ⟨dir,fun k _ hk => selectedDirection_apply_notMem e v hk,?_⟩
    exact ⟨(min_le_left _ _).trans (hvlo.trans_eq hnorm.symm),
      hnorm.trans_le (hvhi.trans (le_max_left _ _)),
      (min_le_left _ _).trans hmlo,(min_le_left _ _).trans hmlo,
      hup.trans (le_max_left _ _)⟩
  rcases hgood with hab | ⟨heq,hr,hs',hp,hq,hneq⟩
  · exact angularDirection (fun _ => hab.2) (fun _ => hab.1)
  dsimp only at heq hr hs'
  subst b
  subst r
  subst s
  by_cases hsign : sl=sr
  · exact angularDirection (fun _ => (P.opposite_ne_site a).symm) (fun hn => False.elim (hn hsign))
  have hsmall : B*(2*τ+‖selectedCoordinates e center‖/R) ≤ ρ/4 := by
    have hZ : ‖selectedCoordinates e center‖/R ≤ ρ/(8*B) :=
      (div_le_iff₀ hR).mpr ((hz.trans (min_le_right _ _)).trans_eq (by dsimp [radial]; ring))
    have hZ' := mul_le_mul_of_nonneg_left hZ hB.le
    have heq : B*(ρ/(8*B))=ρ/8 := by field_simp [hB.ne']
    have hTau' : B*(2*τ) ≤ ρ/8 := hTau
    rw [mul_add]
    linarith only [hTau',hZ'.trans_eq heq]
  obtain ⟨gap⟩ := primaryEarlyMain_separator coords count J₂ J ρ hρ hcut p q hp hq hneq
  have hLeftActual {ξ : Ambient d} (hξ : ξ ∈ U) :=
    primaryGraftedAngular_support_properties coords count J₂ ρ hρ e m hs p (a,.principal) hξ
  have hRightActual {ξ : Ambient d} (hξ : ξ ∈ V) :=
    primaryGraftedAngular_support_properties coords count J₂ ρ hρ e m hs q (a,.principal) hξ
  let localGap := gap.restrict (fun _ h => (hLeftActual h).1) (fun _ h => (hRightActual h).1)
  have haxis : localGap.axis ∉ Set.range e := by
    rintro ⟨k,hk⟩
    exact hY _ localGap.axis_mem k hk
  obtain ⟨v,hv,hSupp,hLeft,hRight,hvlo,hvhi⟩ := localGap.corrected_pair_at_center_quantitative
    hρ e haxis P hτ hτ' hR a center (hcenter _) hsmall
    (fun _ h => hm _ (hLeftActual h).2) (fun _ h => hm _ (hRightActual h).2)
  rw [selectedDirection_norm e he,P.unit a.1 a.2,mul_one] at hvhi
  have hboundLo : lo≤1 := (min_le_right _ _).trans (min_le_left _ _)
  have hboundHi : corrNorm≤hi := (le_add_of_nonneg_right (abs_nonneg _)).trans (le_max_right _ _)
  have hmarginLo : lo≤ρ/4/2 := ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (by ring)
  have hupperHi : corrUp≤hi :=
    (le_add_of_nonneg_left (show 0≤corrNorm from by dsimp only [corrNorm]; positivity)).trans
      (le_max_right _ _)
  have hmargin : 0 < ρ/4 := by positivity
  cases sl <;> cases sr
  · exact False.elim (hsign rfl)
  · refine ⟨localSignedPairDirection_of_center (-v) (neg_ne_zero.mpr hv) hmargin
      hLeft.negate hRight.negate,?_,?_⟩
    · intro k hk he'
      change (-v) k = 0
      simp only [PiLp.neg_apply,hSupp k hk he',neg_zero]
    · exact ⟨(hboundLo.trans hvlo).trans_eq (norm_neg _).symm,
        (norm_neg _).trans_le (hvhi.trans hboundHi),hmarginLo,hmarginLo,hupperHi⟩
  · exact ⟨localSignedPairDirection_of_center v hv hmargin hLeft hRight,hSupp,
      ⟨hboundLo.trans hvlo,hvhi.trans hboundHi,hmarginLo,hmarginLo,hupperHi⟩⟩
  · exact False.elim (hsign rfl)

theorem primaryGoodPair_local_directions {K : ℕ} {ρ τ R S : ℝ}
    (J : ℕ) (hρ : 0<ρ) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R) (hS : 0≤S)
    (hTau : ((J:ℝ)+2+S)*(2*τ) ≤ ρ/8) (P : SourceAngularNet K (τ/2))
    (m : ↥P.sites × SourceRadialBand → SourceCellMask K)
    (hm : ∀ q, tsupport (m q).mask ⊆ P.conical ((1-τ)*R) ((1+τ)*R) q) :
    ∃ az > 0, ∀ {d : ℕ} (coords : List (Fin d)) (count J₂ : ℕ) (_hcut : J<count)
      (e : Fin K → Fin d) (_he : Function.Injective e) (_hY : ∀ k ∈ coords.take (J+1), ∀ l,e l≠k)
      (i j : PrimaryGraftedLeaf coords count J₂ ρ hρ e (SourceCellMask.familyList m)),
      primaryGraftedGoodPair coords count J₂ ρ hρ e m P.opposite
        (fun p => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ p)) i j →
      ∀ (sl sr : Bool) (center : Ambient d), (∀ k, |center k| ≤ S) →
        ‖selectedCoordinates e center‖ ≤ az →
        ∃ dir : LocalSignedPairDirection
          (primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) i)
          (primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) j) sl sr center,
          ∀ k, k ∉ coords.take (J+1) → k ∉ Set.range e → dir.direction k = 0 := by
  obtain ⟨az,haz,_,_,_,_,hchoose⟩ :=
    primaryGoodPair_local_directions_quantitative J hρ hτ hτ' hR hS hTau P m hm
  refine ⟨az,haz,?_⟩
  intro d coords count J₂ hcut e he hY i j hgood sl sr center hc hz
  obtain ⟨dir,hsupp,_⟩ := hchoose coords count J₂ hcut e he hY i j hgood sl sr center hc hz
  exact ⟨dir,hsupp⟩

end HighDimPolya

end
end

/-! ## Primary Directional Profile -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

def actualDirectionalOffset {d : ℕ} (E : ℝ) (r ξ v : Ambient d) (z : ℂ) : ℂ :=
  ((‖ξ+r‖^2-E:ℝ):ℂ)+2*(⟪ξ+r,v⟫_ℝ:ℂ)*z+((‖v‖^2:ℝ):ℂ)*z^2

lemma actualDirectionalOffset_ofReal {d : ℕ} (E x : ℝ) (r ξ v : Ambient d) :
    actualDirectionalOffset E r ξ v (x:ℂ)=((‖ξ+(r+x • v)‖^2-E:ℝ):ℂ) := by
  rw [show ξ+(r+x • v)=(ξ+r)+x • v by abel,norm_add_sq_real,inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  unfold actualDirectionalOffset
  push_cast
  ring

lemma actualDirectionalOffset_re {d : ℕ} (E : ℝ) (r ξ v : Ambient d) (z : ℂ) :
    (actualDirectionalOffset E r ξ v z).re=‖ξ+(r+z.re • v)‖^2-E-‖v‖^2*z.im^2 := by
  rw [← Complex.ofReal_re (‖ξ+(r+z.re • v)‖^2-E),← actualDirectionalOffset_ofReal]
  simp [actualDirectionalOffset,pow_two,Complex.add_re,Complex.mul_re,Complex.mul_im]
  ring

lemma actualDirectionalOffset_im {d : ℕ} (E : ℝ) (r ξ v : Ambient d) (z : ℂ) :
    (actualDirectionalOffset E r ξ v z).im = 2 * ⟪ξ+(r+z.re • v),v⟫_ℝ * z.im := by
  rw [show ξ+(r+z.re • v)=(ξ+r)+z.re • v by abel,inner_add_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  simp [actualDirectionalOffset,pow_two,Complex.add_im,Complex.mul_re,Complex.mul_im]
  ring

def directionalStripHeight {d : ℕ} (v : Ambient d) (upper : ℝ) : ℝ :=
  min (1/(‖v‖+1)) (Real.pi/(48*(|upper|+1)))

lemma directionalStripHeight_pos {d : ℕ} (v : Ambient d) (upper : ℝ) :
    0<directionalStripHeight v upper := by
  unfold directionalStripHeight
  positivity

lemma actualDirectionalOffset_strip {d : ℕ} (E : ℝ) (r ξ v : Ambient d)
    (B : {b : ℝ // 0<b}) (hB : (1:ℝ)/2≤B.val) {upper : ℝ} {z : ℂ}
    (hupper : |⟪ξ+(r+z.re • v),v⟫_ℝ|≤upper)
    (hz : |z.im|≤directionalStripHeight v upper) :
    |(actualDirectionalOffset E r ξ v z).im|≤Real.pi/12*min B.val 1 := by
  have h := (le_div_iff₀ (show 0<48*(|upper|+1) by positivity)).mp
    (hz.trans (min_le_right _ _))
  have hhalf : (1:ℝ)/2 ≤ min B.val 1 := le_min hB (by norm_num)
  rw [actualDirectionalOffset_im,abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have hprod := mul_le_mul_of_nonneg_right (hupper.trans (le_abs_self upper)) (abs_nonneg z.im)
  have hmin := mul_le_mul_of_nonneg_left hhalf (show 0≤Real.pi/12 by positivity)
  nlinarith only [h,hprod,hmin,abs_nonneg z.im]

lemma directionalStripHeight_backward_le {d : ℕ} (v : Ambient d) (upper : ℝ)
    {z : ℂ} (hz : |z.im|≤directionalStripHeight v upper) :
    ‖v‖^2*z.im^2≤1 := by
  have hh := (le_div_iff₀ (show 0<‖v‖+1 by positivity)).mp (hz.trans (min_le_left _ _))
  have hp : |z.im| * ‖v‖≤1 := by nlinarith only [hh,abs_nonneg z.im]
  calc
    _ = (|z.im| * ‖v‖)^2 := by rw [mul_pow,sq_abs]; ring
    _ ≤ 1 := by simpa only [one_pow] using
      pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) hp 2

theorem actualDirectionalLiftedProfile_differentiableAt {d : ℕ} (E t : ℝ) (r ξ v : Ambient d)
    (B : {b : ℝ // 0<b}) {z : ℂ} (hz : |(actualDirectionalOffset E r ξ v z).im|<Real.pi/8*min B.val 1) :
    DifferentiableAt ℂ (fun w => complexLiftedProfile t B (actualDirectionalOffset E r ξ v w)) z := by
  have hOffset : DifferentiableAt ℂ (actualDirectionalOffset E r ξ v) z := by
    unfold actualDirectionalOffset
    fun_prop
  have hopen : IsOpen {w : ℂ | |w.im|<Real.pi/8*min B.val 1} :=
    isOpen_lt (Complex.continuous_im.abs) continuous_const
  exact ((complexLiftedProfile_holomorphic t B).differentiableAt (hopen.mem_nhds hz)).comp z hOffset

private lemma complexProfile_conj_of_strip {z : ℂ} (hz : |z.im|<Real.pi/8) :
    complexProfile (conj z)=conj (complexProfile z) := by
  have harg := Complex.slitPlane_arg_ne_pi (profile_exp_argument_mem_slitPlane hz)
  have heq : 1+Complex.exp (4*conj z)=conj (1+Complex.exp (4*z)) := by
    rw [map_add,map_one,← Complex.exp_conj,map_mul,map_ofNat]
  rw [complexProfile,heq,Complex.log_conj _ harg,complexProfile,map_div₀,map_ofNat]

lemma complexLiftedProfile_conj_of_strip (t : ℝ) (B : {b : ℝ // 0<b}) {s : ℂ}
    (hs : |s.im|<Real.pi/8*min B.val 1) :
    complexLiftedProfile t B (conj s)=conj (complexLiftedProfile t B s) := by
  by_cases hb : B.val≤1
  · simp only [complexLiftedProfile,dite_eq_left hb]
    rw [show (t:ℂ)-conj s/(B.val:ℂ)=conj ((t:ℂ)-s/(B.val:ℂ)) by
      simp only [map_sub,map_div₀,Complex.conj_ofReal]]
    exact complexProfile_conj_of_strip (complex_lifted_small_argument_strip t B hs)
  · let C : {b : ℝ // 1≤b} := ⟨B.val,(lt_of_not_ge hb).le⟩
    simp only [complexLiftedProfile,dite_eq_right hb]
    change (profile t:ℂ)*complexProfile ((liftedParameter t C:ℂ)-conj s)/(profile (liftedParameter t C):ℂ)=_
    rw [show (liftedParameter t C:ℂ)-conj s=conj ((liftedParameter t C:ℂ)-s) by
      simp only [map_sub,Complex.conj_ofReal],
      complexProfile_conj_of_strip (complex_lifted_large_argument_strip (liftedParameter t C) B hs)]
    simp only [map_mul,map_div₀,Complex.conj_ofReal]; rfl

theorem complexLiftedProfile_signed_sector (t : ℝ) (B : {b : ℝ // 0<b}) (sign : Bool)
    {s : ℂ} (hs : 0≤primaryLabelSign sign*s.im) (hstrip : |s.im|≤Real.pi/12*min B.val 1) :
    profileSlope t*liftedProfile t B s.re*(primaryLabelSign sign*s.im)/2 ≤
      (-primaryLabelSign sign*(complexLiftedProfile t B s).im)*(1+(1+B.val)*liftedProfile t B s.re) := by
  cases sign with
  | true =>
    simp only [primaryLabelSign,ite_true,one_mul] at hs ⊢
    rw [neg_mul,one_mul]
    exact complexLiftedProfile_weighted_sector t B hs ((le_abs_self _).trans hstrip)
  | false =>
    have hsmall : |s.im|<Real.pi/8*min B.val 1 :=
      hstrip.trans_lt (mul_lt_mul_of_pos_right (by linarith [Real.pi_pos]) (lt_min B.property zero_lt_one))
    have h := complexLiftedProfile_weighted_sector t B (s := conj s)
      (by simpa [primaryLabelSign] using hs)
      (by simpa only [Complex.conj_im] using (neg_le_abs s.im).trans hstrip)
    rw [complexLiftedProfile_conj_of_strip t B hsmall] at h
    simpa [Complex.conj_re,Complex.conj_im,primaryLabelSign] using h

theorem actualDirectionalProfile_signed_sector {d : ℕ} (E t : ℝ) (r ξ v : Ambient d)
    (B : {b : ℝ // 0<b}) (hB : (1:ℝ)/2≤B.val) (sign : Bool) {margin upper : ℝ}
    (hmargin : 0 < margin) {z : ℂ}
    (hlo : margin≤primaryLabelSign sign*⟪ξ+(r+z.re • v),v⟫_ℝ)
    (hhi : |⟪ξ+(r+z.re • v),v⟫_ℝ|≤upper)
    (hu : 0<z.im) (hz : z.im≤directionalStripHeight v upper) :
    let s := actualDirectionalOffset E r ξ v z
    let Q := complexLiftedProfile t B s
    let q := liftedProfile t B s.re
    let qr := liftedProfile t B (‖ξ+(r+z.re • v)‖^2-E)
    q≤Real.exp 8*qr ∧ ‖Q‖≤4*q ∧ q/2≤Q.re ∧
      profileSlope t*margin*z.im*q≤(-primaryLabelSign sign*Q.im)*(1+(1+B.val)*q) ∧
      0< -primaryLabelSign sign*Q.im := by
  dsimp only
  let s := actualDirectionalOffset E r ξ v z
  let Q := complexLiftedProfile t B s
  let q := liftedProfile t B s.re
  let qr := liftedProfile t B (‖ξ+(r+z.re • v)‖^2-E)
  have hz' : |z.im|≤directionalStripHeight v upper := by rwa [abs_of_pos hu]
  have hstrip := actualDirectionalOffset_strip E r ξ v B hB hhi hz'
  have hcompare := complexLiftedProfile_strip_comparison t B hstrip
  have hshift : q≤Real.exp 8*qr := by
    have hstep := liftedProfile_backward_shift_le t B hB (‖ξ+(r+z.re • v)‖^2-E)
      (a := ‖v‖^2*z.im^2) (by positivity)
    dsimp only [q,s]
    rw [actualDirectionalOffset_re]
    exact hstep.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [directionalStripHeight_backward_le v upper hz']))
      (liftedProfile_pos _ _ _).le)
  have hpositive : 2*margin*z.im≤primaryLabelSign sign*s.im := by
    dsimp only [s]
    rw [actualDirectionalOffset_im]
    nlinarith only [mul_le_mul_of_nonneg_right hlo hu.le]
  have hsign : 0≤primaryLabelSign sign*s.im := (by positivity : 0≤2*margin*z.im).trans hpositive
  have hsector := complexLiftedProfile_signed_sector t B sign hsign hstrip
  have hq : 0<q := liftedProfile_pos _ _ _
  have hF : 0<1+(1+B.val)*q := by positivity [B.property]
  have h : profileSlope t*margin*z.im*q≤(-primaryLabelSign sign*Q.im)*(1+(1+B.val)*q) := by
    have hm := mul_le_mul_of_nonneg_left hpositive (mul_nonneg (profileSlope_pos t).le hq.le)
    change profileSlope t*q*(primaryLabelSign sign*s.im)/2≤
      (-primaryLabelSign sign*Q.im)*(1+(1+B.val)*q) at hsector
    nlinarith only [hm,hsector]
  exact ⟨hshift,hcompare.1,hcompare.2,h,
    pos_of_mul_pos_left ((mul_pos (mul_pos (mul_pos (profileSlope_pos t) hmargin) hu) hq).trans_le h) hF.le⟩

end HighDimPolya

end
end

/-! ## Primary Directional Sector -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem correctedProfile_signed_im_lower {l : ℝ} (hl : 0<l) (B : {b : ℝ // 0<b})
    (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2) (sign : Bool) {q : ℂ}
    (hq : 0≤q.re) (him : 0 ≤ -primaryLabelSign sign*q.im) :
    (-primaryLabelSign sign*q.im)/2 ≤ -primaryLabelSign sign*(correctedProfile l B (γ:ℂ) q).im := by
  have hB : 1 ≤ 1+B.val := by linarith [B.property]
  have hB' : 0 < 1+B.val := zero_lt_one.trans_le hB
  have hqAbs : |q.im| = -primaryLabelSign sign*q.im := by
    rcases primaryLabelSign_cases sign with hs | hs
    · rw [hs,neg_mul,one_mul] at him ⊢
      exact abs_of_nonpos (neg_nonneg.mp him)
    · rw [hs,neg_neg,one_mul] at him ⊢
      exact abs_of_nonneg him
  have hγB : |γ| * (1+4/l)/(1+B.val)≤1/2 :=
    (div_le_self (by positivity) hB).trans hγ
  have hs := rationalCorrection_im_bound hl hq
  rw [hqAbs] at hs
  have hcorr : |γ/(1+B.val)*(rationalCorrection l q).im|≤(-primaryLabelSign sign*q.im)/2 := by
    rw [abs_mul,abs_div,abs_of_pos hB']
    calc
      _ ≤ (|γ|/(1+B.val))*((1+4/l)*(-primaryLabelSign sign*q.im)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (|γ| * (1+4/l)/(1+B.val))*(-primaryLabelSign sign*q.im) := by ring
      _ ≤ (1/2)*(-primaryLabelSign sign*q.im) := mul_le_mul_of_nonneg_right hγB him
      _ = _ := by ring
  have he : (correctedProfile l B (γ:ℂ) q).im=
      q.im+γ/(1+B.val)*(rationalCorrection l q).im := by
    simp [correctedProfile,← Complex.ofReal_one,← Complex.ofReal_add,
      ← Complex.ofReal_div,Complex.mul_im]
  have h := (primaryLabelSign_mul_le_abs sign _).trans hcorr
  rw [he]
  nlinarith only [h]

def actualDirectionalNormalizedProfile {d K : ℕ} (E t R l γ : ℝ) (e : Fin K → Fin d)
    (M : ℕ) (a : Fin d → ℝ) (r ξ v : Ambient d) (z : ℂ) : ℂ :=
  let B : {b : ℝ // 0<b} := ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩
  correctedProfile l B (γ:ℂ) (complexLiftedProfile t B (actualDirectionalOffset E r ξ v z)) /
    (sourceShiftMajorant E t R e M a ξ:ℂ)

lemma actualDirectionalNormalizedProfile_ofReal {d K : ℕ} (E t R l γ : ℝ)
    (e : Fin K → Fin d) (M : ℕ) (a : Fin d → ℝ) (r ξ v : Ambient d) (x : ℝ) :
    actualDirectionalNormalizedProfile E t R l γ e M a r ξ v (x:ℂ) =
      ((realCorrectedProfile l ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩ γ
        (liftedTrialSymbol E t R e (r+x • v) ξ) / sourceShiftMajorant E t R e M a ξ:ℝ):ℂ) := by
  simp only [actualDirectionalNormalizedProfile,actualDirectionalOffset_ofReal,
    complexLiftedProfile_ofReal,correctedProfile_ofReal,Complex.ofReal_div,liftedTrialSymbol]

theorem actualDirectionalNormalizedProfile_differentiableAt {d K : ℕ}
    (E t R : ℝ) {l : ℝ} (hl : 0<l) (γ : ℝ) (e : Fin K → Fin d)
    (M : ℕ) (a : Fin d → ℝ) (r ξ v : Ambient d) {z : ℂ}
    (hz : |(actualDirectionalOffset E r ξ v z).im| < Real.pi/8*min (gradientLiftWeight R e ξ) 1) :
    DifferentiableAt ℂ (actualDirectionalNormalizedProfile E t R l γ e M a r ξ v) z := by
  let B : {b : ℝ // 0<b} := ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩
  have hq := actualDirectionalLiftedProfile_differentiableAt E t r ξ v B hz
  have hC := (correctedProfile_hasDerivAt hl B (γ:ℂ)
    (complexLiftedProfile_re_pos t B hz).le).differentiableAt
  exact (hC.comp z hq).div_const _

def directionalSectorRate (t margin : ℝ) : ℝ :=
  profileSlope t*margin/(72*(Real.exp 8)^2)

lemma directionalSectorRate_pos (t : ℝ) {margin : ℝ} (hmargin : 0 < margin) :
    0 < directionalSectorRate t margin := by
  unfold directionalSectorRate
  exact div_pos (mul_pos (profileSlope_pos t) hmargin) (by positivity)

theorem actualDirectionalNormalizedProfile_signed_sector {d K : ℕ}
    (E t R : ℝ) {l : ℝ} (hl : 0<l) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (e : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (r ξ v : Ambient d) (sign : Bool)
    {margin upper : ℝ} (hmargin : 0 < margin) {z : ℂ} (hbox : r+z.re • v∈allowedFrequencyShifts a)
    (hlo : margin≤primaryLabelSign sign*⟪ξ+(r+z.re • v),v⟫_ℝ)
    (hhi : |⟪ξ+(r+z.re • v),v⟫_ℝ|≤upper)
    (hu : 0<z.im) (hz : z.im≤directionalStripHeight v upper) :
    let U := actualDirectionalNormalizedProfile E t R l γ e M a r ξ v z
    ‖U‖≤6*Real.exp 8 ∧ directionalSectorRate t margin*z.im*‖U‖^2≤ -primaryLabelSign sign*U.im ∧
      0 < -primaryLabelSign sign*U.im := by
  dsimp only
  let B : {b : ℝ // 0<b} := ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩
  let s := actualDirectionalOffset E r ξ v z
  let Q := complexLiftedProfile t B s
  let q := liftedProfile t B s.re
  let qr := liftedTrialSymbol E t R e (r+z.re • v) ξ
  let F := 1+(1+B.val)*q
  let C := correctedProfile l B (γ:ℂ) Q
  let Γ := sourceShiftMajorant E t R e M a ξ
  let rate := profileSlope t*margin*z.im
  change ‖C/(Γ:ℂ)‖≤6*Real.exp 8 ∧
    directionalSectorRate t margin*z.im*‖C/(Γ:ℂ)‖^2≤ -primaryLabelSign sign*(C/(Γ:ℂ)).im ∧
    0 < -primaryLabelSign sign*(C/(Γ:ℂ)).im
  obtain ⟨hqshift,hQnorm,hQre,hsector,hQpos⟩ := actualDirectionalProfile_signed_sector E t r ξ v
    B (gradientLiftWeight_half_le R e ξ) sign hmargin hlo hhi hu hz
  change q≤Real.exp 8*qr at hqshift
  change ‖Q‖≤4*q at hQnorm
  change q/2≤Q.re at hQre
  change rate*q≤(-primaryLabelSign sign*Q.im)*F at hsector
  change 0 < -primaryLabelSign sign*Q.im at hQpos
  have hq : 0<q := liftedProfile_pos _ _ _
  have hqr : 0<qr := liftedTrialSymbol_pos _ _ _ _ _ _
  have hB : 1≤1+B.val := by linarith [B.property]
  have hF : 0≤F := by dsimp only [F]; positivity [B.property]
  have hΓbound : (1+B.val)*(qr+qr^2)≤Γ :=
    (sourceShiftMajorant_first_last E t R e (m := 2) (by decide) a ha ξ _ hbox).trans
      (sourceShiftMajorant_mono_degree E t R e hM a ha ξ)
  have hqrΓ : qr≤Γ :=
    (le_add_of_nonneg_right (sq_nonneg qr)).trans
      ((le_mul_of_one_le_left (by positivity : 0≤qr+qr^2) hB).trans hΓbound)
  have hΓ : 0<Γ := hqr.trans_le hqrΓ
  have hEe : 1≤Real.exp 8 := Real.one_le_exp (by norm_num)
  have hFbound : F≤Real.exp 8*(1+B.val)*(1+qr) := by
    dsimp only [F]
    have h₁ := mul_le_mul hEe hB (by positivity : 0≤(1:ℝ)) (Real.exp_pos 8).le
    have h₂ := mul_le_mul_of_nonneg_left hqshift (by linarith : 0≤1+B.val)
    nlinarith only [h₁,h₂]
  have hqF : q*F≤(Real.exp 8)^2*Γ := by
    refine (mul_le_mul hqshift hFbound hF (by positivity)).trans ?_
    calc
      _ = (Real.exp 8)^2*((1+B.val)*(qr+qr^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hΓbound (sq_nonneg _)
  have hγ' : |γ|≤1/2 :=
    (le_mul_of_one_le_right (abs_nonneg γ) (by linarith [div_nonneg (by norm_num : (0:ℝ)≤4) hl.le])).trans hγ
  have hγnorm : ‖(γ:ℂ)‖≤1/2 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  have hQre₀ : 0≤Q.re := (by positivity : 0≤q/2).trans hQre
  have hCnorm : ‖C‖≤6*q := by
    have hh := mul_le_mul (add_le_add le_rfl hγnorm) hQnorm (norm_nonneg Q)
      (show 0≤1+(1:ℝ)/2 by norm_num)
    exact (correctedProfile_norm_le hl B (γ:ℂ) hQre₀).trans (hh.trans_eq (by ring))
  have hCim := correctedProfile_signed_im_lower hl B γ hγ sign hQre₀ hQpos.le
  change (-primaryLabelSign sign*Q.im)/2≤ -primaryLabelSign sign*C.im at hCim
  have hCpos : 0 < -primaryLabelSign sign*C.im := (half_pos hQpos).trans_le hCim
  have hrate : 0 ≤ rate := by dsimp only [rate]; positivity [profileSlope_pos t]
  have hCbound : rate*‖C‖^2≤72*(Real.exp 8)^2*Γ*(-primaryLabelSign sign*C.im) := calc
    _ ≤ rate*(6*q)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hCnorm 2) hrate
    _ = 36*q*(rate*q) := by ring
    _ ≤ 36*q*((-primaryLabelSign sign*Q.im)*F) :=
      mul_le_mul_of_nonneg_left hsector (by positivity)
    _ ≤ 36*q*((2*(-primaryLabelSign sign*C.im))*F) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by linarith only [hCim]) hF) (by positivity)
    _ = 72*(-primaryLabelSign sign*C.im)*(q*F) := by ring
    _ ≤ 72*(-primaryLabelSign sign*C.im)*((Real.exp 8)^2*Γ) :=
      mul_le_mul_of_nonneg_left hqF (by positivity)
    _ = _ := by ring
  have hUim : -primaryLabelSign sign*(C/(Γ:ℂ)).im=(-primaryLabelSign sign*C.im)/Γ := by
    rw [Complex.div_ofReal_im]
    ring
  refine ⟨?_,?_,?_⟩
  · rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΓ]
    apply (div_le_iff₀ hΓ).2
    nlinarith only [hCnorm,mul_le_mul_of_nonneg_left (hqshift.trans
      (mul_le_mul_of_nonneg_left hqrΓ (Real.exp_pos 8).le)) (show (0:ℝ)≤6 by norm_num)]
  · rw [hUim]
    calc
      _ = rate*‖C‖^2/(72*(Real.exp 8)^2*Γ^2) := by
        rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΓ,div_pow]
        unfold directionalSectorRate
        dsimp only [rate]
        ring
      _ ≤ (72*(Real.exp 8)^2*Γ*(-primaryLabelSign sign*C.im))/(72*(Real.exp 8)^2*Γ^2) :=
        div_le_div_of_nonneg_right hCbound (by positivity)
      _ = _ := by field_simp [hΓ.ne',Real.exp_ne_zero]
  · rw [hUim]
    exact div_pos hCpos hΓ

end HighDimPolya

end
end

/-! ## Primary Good Pair Sectors -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

def NormalizedProfileSectorAt (f : ℂ → ℂ) (sign : Bool) (rate : ℝ) (z : ℂ) : Prop :=
  DifferentiableAt ℂ f z ∧ ‖f z‖≤6*Real.exp 8 ∧
    rate*z.im*‖f z‖^2≤ -primaryLabelSign sign*(f z).im ∧
    0 < -primaryLabelSign sign*(f z).im

theorem LocalSignedPairDirection.normalizedSectors {d K : ℕ}
    {left right : Set (Ambient d)} {sl sr : Bool} {center : Ambient d}
    (dir : LocalSignedPairDirection left right sl sr center)
    (E t R : ℝ) {l : ℝ} (hl : 0<l) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (e : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (r : Ambient d) {z : ℂ}
    (hbox : r+z.re • dir.direction∈allowedFrequencyShifts a)
    (hlocal : |⟪r+z.re • dir.direction-center,dir.direction⟫_ℝ|≤dir.radius)
    (hu : 0<z.im) (hz : z.im≤directionalStripHeight dir.direction dir.upper) :
    let f := fun ξ => actualDirectionalNormalizedProfile E t R l γ e M a r ξ dir.direction
    let rate := directionalSectorRate t dir.margin
    (∀ ξ∈left, NormalizedProfileSectorAt (f ξ) sl rate z) ∧
      (∀ ξ∈right, NormalizedProfileSectorAt (f ξ) sr rate z) := by
  let v := dir.direction
  let shift := r+z.re • v
  have sector (support : Set (Ambient d)) (sign : Bool)
      (hdir : SignedDirectionMargin ((fun ξ => ξ+shift) '' support) sign v dir.margin dir.upper)
      (ξ : Ambient d) (hξ : ξ∈support) :
      NormalizedProfileSectorAt (actualDirectionalNormalizedProfile E t R l γ e M a r ξ v)
        sign (directionalSectorRate t dir.margin) z := by
    have h := hdir (ξ+shift) ⟨ξ,hξ,rfl⟩
    have hs := actualDirectionalOffset_strip E r ξ v
      ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩ (gradientLiftWeight_half_le R e ξ)
      h.2 (by rwa [abs_of_pos hu])
    have hs' : |(actualDirectionalOffset E r ξ v z).im| < Real.pi/8*min (gradientLiftWeight R e ξ) 1 :=
      hs.trans_lt (mul_lt_mul_of_pos_right (by linarith [Real.pi_pos])
        (lt_min (gradientLiftWeight_pos R e ξ) zero_lt_one))
    exact ⟨actualDirectionalNormalizedProfile_differentiableAt E t R hl γ e M a r ξ v hs',
      actualDirectionalNormalizedProfile_signed_sector E t R hl γ hγ e hM a ha r ξ v sign
        dir.margin_pos hbox h.1 h.2 hu hz⟩
  exact ⟨sector left sl (dir.left_margin shift hlocal),sector right sr (dir.right_margin shift hlocal)⟩

theorem primaryGoodPair_normalizedSectors {K : ℕ} {ρ τ R S : ℝ}
    (J : ℕ) (hρ : 0<ρ) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R) (hS : 0≤S)
    (hTau : ((J:ℝ)+2+S)*(2*τ)≤ρ/8) (P : SourceAngularNet K (τ/2))
    (m : ↥P.sites × SourceRadialBand → SourceCellMask K)
    (hm : ∀ q, tsupport (m q).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) q) :
    ∃ az > 0, ∀ {d : ℕ} (coords : List (Fin d)) (count J₂ : ℕ) (_hcut : J<count)
      (e : Fin K → Fin d) (_he : Function.Injective e) (_hY : ∀ k ∈ coords.take (J+1), ∀ l,e l≠k)
      (i j : PrimaryGraftedLeaf coords count J₂ ρ hρ e (SourceCellMask.familyList m)),
      primaryGraftedGoodPair coords count J₂ ρ hρ e m P.opposite
        (fun p => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ p)) i j →
      ∀ (sl sr : Bool) (center : Ambient d), (∀ k, |center k| ≤ S) →
        ‖selectedCoordinates e center‖ ≤ az →
        let left := primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) i
        let right := primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) j
        ∃ dir : LocalSignedPairDirection left right sl sr center,
          (∀ k, k ∉ coords.take (J+1) → k ∉ Set.range e → dir.direction k = 0) ∧
          0<directionalStripHeight dir.direction dir.upper ∧
          ∀ (E t : ℝ) {l : ℝ} (_hl : 0<l) (γ : ℝ) (_hγ : |γ| * (1+4/l)≤1/2)
            {M : ℕ} (_hM : 2≤M) (a : Fin d → ℝ) (_ha : ∀ k,0≤a k) (r : Ambient d) {z : ℂ},
            r+z.re • dir.direction∈allowedFrequencyShifts a →
            |⟪r+z.re • dir.direction-center,dir.direction⟫_ℝ|≤dir.radius →
            0<z.im → z.im≤directionalStripHeight dir.direction dir.upper →
            let f := fun ξ => actualDirectionalNormalizedProfile E t R l γ e M a r ξ dir.direction
            let rate := directionalSectorRate t dir.margin
            0 < rate ∧ (∀ ξ∈left,NormalizedProfileSectorAt (f ξ) sl rate z) ∧
              (∀ ξ∈right,NormalizedProfileSectorAt (f ξ) sr rate z) := by
  obtain ⟨az,haz,hchoose⟩ := primaryGoodPair_local_directions J hρ hτ hτ' hR hS hTau P m hm
  refine ⟨az,haz,?_⟩
  intro d coords count J₂ hcut e he hY i j hgood sl sr center hcenter hnorm
  obtain ⟨dir,hdir⟩ := hchoose coords count J₂ hcut e he hY i j hgood sl sr center hcenter hnorm
  refine ⟨dir,hdir,directionalStripHeight_pos _ _,?_⟩
  intro E t l hl γ hγ M hM a ha r z hbox hlocal hu hz
  exact ⟨directionalSectorRate_pos t dir.margin_pos,dir.normalizedSectors E t R hl γ hγ e hM a ha r
    hbox hlocal hu hz⟩

end HighDimPolya

end
end

/-! ## Primary Directional Multipliers -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem actualDirectionalNormalizedProfile_measurable {d K : ℕ}
    (E t R l γ : ℝ) (e : Fin K → Fin d) (M : ℕ)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (r v : Ambient d) (z : ℂ) :
    Measurable (fun ξ => actualDirectionalNormalizedProfile E t R l γ e M a r ξ v z) := by
  let B := fun ξ => (⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩ : {b : ℝ // 0<b})
  let s := fun ξ => actualDirectionalOffset E r ξ v z
  let Q := fun ξ => complexLiftedProfile t (B ξ) (s ξ)
  have hB := (continuous_gradientLiftWeight R e).measurable
  have hBc : Measurable (fun ξ => ((B ξ).val:ℂ)) := Complex.continuous_ofReal.measurable.comp hB
  have hs : Continuous s := by unfold s actualDirectionalOffset; fun_prop
  have hQ : Measurable Q := measurable_complexLiftedProfile t B s hB hs.measurable
  have hΓ := Complex.continuous_ofReal.measurable.comp
    (continuous_sourceShiftMajorant E t R e M a ha).measurable
  have hc : Measurable (fun ξ => correctedProfile l (B ξ) (γ:ℂ) (Q ξ)) := by
    unfold correctedProfile rationalCorrection
    fun_prop
  exact hc.div hΓ

theorem boundedMultiplier_signed_sector {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : Lp ℂ ⊤ μ) (sign : ℝ) (rate : ℝ)
    (hbound : ∀ᵐ x ∂μ, rate*‖Q x‖^2≤ -sign*(Q x).im)
    (hstrict : ∀ᵐ x ∂μ, 0 < -sign*(Q x).im) :
    let U := boundedMultiplier μ Q
    (∀ v, rate*‖U v‖^2≤ -sign*(⟪v,U v⟫_ℂ).im) ∧
      ∀ v ≠ 0, 0 < -sign*(⟪v,U v⟫_ℂ).im := by
  let U := boundedMultiplier μ Q
  have hi (v : Lp ℂ 2 μ) := boundedMultiplier_imaginary_integral μ Q v
  have hGint (v : Lp ℂ 2 μ) : Integrable (fun x => (-sign*(Q x).im)*‖v x‖^2) μ := by
    simpa only [mul_assoc] using (hi v).1.const_mul (-sign)
  have hG (v : Lp ℂ 2 μ) : -sign*(⟪v,U v⟫_ℂ).im =
      ∫ x,(-sign*(Q x).im)*‖v x‖^2 ∂μ := by
    simp only [U,(hi v).2,mul_assoc,integral_const_mul]
  constructor
  · intro v
    have hnint : Integrable (fun x => ‖U v x‖^2) μ := by
      simpa only [inner_self_eq_norm_sq (𝕜 := ℂ)] using (L2.integrable_inner (𝕜 := ℂ) (U v) (U v)).re
    change rate*‖U v‖^2 ≤ -sign*(⟪v,U v⟫_ℂ).im
    rw [sq_norm_L2_eq_integral μ,hG,← integral_const_mul]
    apply integral_mono_ae (hnint.const_mul rate) (hGint v)
    filter_upwards [boundedMultiplier_coeFn μ Q v,hbound] with x hx h
    rw [hx,norm_mul,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (sq_nonneg ‖v x‖)
  · intro v hv
    change 0 < -sign*(⟪v,U v⟫_ℂ).im
    rw [hG]
    have hn : 0 ≤ᵐ[μ] fun x => (-sign*(Q x).im)*‖v x‖^2 := by
      filter_upwards [hstrict] with x hx
      exact mul_nonneg hx.le (sq_nonneg _)
    rcases lt_or_eq_of_le (integral_nonneg_of_ae hn) with hpos | hz
    · exact hpos
    · exfalso
      apply hv
      have hae := (integral_eq_zero_iff_of_nonneg_ae hn (hGint v)).mp hz.symm
      apply Lp.ext
      filter_upwards [hae,hstrict,Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ)] with x hx hp hzero
      have hvnorm : ‖v x‖^2 = 0 := (mul_eq_zero.mp hx).resolve_left hp.ne'
      rw [hzero]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hvnorm)

theorem actualDirectionalNormalizedProfile_supported_multiplier {d K : ℕ}
    (E t R l γ : ℝ) (e : Fin K → Fin d) (M : ℕ)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (r v : Ambient d) (z : ℂ)
    {support : Set (Ambient d)} (hs : MeasurableSet support) (sign : Bool) (rate : ℝ)
    (hsector : ∀ ξ∈support,NormalizedProfileSectorAt
      (actualDirectionalNormalizedProfile E t R l γ e M a r ξ v) sign rate z) :
    let μ := (angularFrequencyMeasure d).restrict support
    ∃ Q : Lp ℂ ⊤ μ,
      (Q : Ambient d → ℂ)=ᵐ[μ] (fun ξ => actualDirectionalNormalizedProfile E t R l γ e M a r ξ v z) ∧
      ‖Q‖≤6*Real.exp 8 ∧
      let U := boundedMultiplier μ Q
      (∀ f,rate*z.im*‖U f‖^2 ≤ -primaryLabelSign sign*(⟪f,U f⟫_ℂ).im) ∧
        ∀ f ≠ 0, 0 < -primaryLabelSign sign*(⟪f,U f⟫_ℂ).im := by
  let μ := (angularFrequencyMeasure d).restrict support
  let f := fun ξ => actualDirectionalNormalizedProfile E t R l γ e M a r ξ v z
  have hf : Measurable f := actualDirectionalNormalizedProfile_measurable E t R l γ e M a ha r v z
  have hb : ∀ᵐ ξ ∂μ,‖f ξ‖≤6*Real.exp 8 := (ae_restrict_mem hs).mono
    (fun ξ hξ => (hsector ξ hξ).2.1)
  let hm : MemLp f ⊤ μ := memLp_top_of_bound hf.aestronglyMeasurable _ hb
  let Q := hm.toLp f
  have hQ : (Q : Ambient d → ℂ)=ᵐ[μ] f := hm.coeFn_toLp
  refine ⟨Q,hQ,?_,?_⟩
  · dsimp only [Q]
    rw [Lp.norm_toLp,eLpNorm_exponent_top hf.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hb)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · apply boundedMultiplier_signed_sector μ Q (primaryLabelSign sign) (rate*z.im)
    · filter_upwards [ae_restrict_mem hs,hQ] with ξ hξ hx
      exact hx.symm ▸ (hsector ξ hξ).2.2.1
    · filter_upwards [ae_restrict_mem hs,hQ] with ξ hξ hx
      exact hx.symm ▸ (hsector ξ hξ).2.2.2

theorem LocalSignedPairDirection.normalizedMultipliers {d K : ℕ}
    {left right : Set (Ambient d)} {sl sr : Bool} {center : Ambient d}
    (dir : LocalSignedPairDirection left right sl sr center)
    (hlmeas : MeasurableSet left) (hrmeas : MeasurableSet right)
    (E t R : ℝ) {l : ℝ} (hl : 0<l) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (e : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (r : Ambient d) {z : ℂ}
    (hbox : r+z.re • dir.direction∈allowedFrequencyShifts a)
    (hlocal : |⟪r+z.re • dir.direction-center,dir.direction⟫_ℝ|≤dir.radius)
    (hu : 0<z.im) (hz : z.im≤directionalStripHeight dir.direction dir.upper) :
    let sector := fun (support : Set (Ambient d)) (sign : Bool) =>
      let μ := (angularFrequencyMeasure d).restrict support
      ∃ Q : Lp ℂ ⊤ μ,
        (Q : Ambient d → ℂ)=ᵐ[μ] (fun ξ => actualDirectionalNormalizedProfile E t R l γ e M a r ξ dir.direction z) ∧
        ‖Q‖≤6*Real.exp 8 ∧
        let U := boundedMultiplier μ Q
        (∀ f,directionalSectorRate t dir.margin*z.im*‖U f‖^2 ≤ -primaryLabelSign sign*(⟪f,U f⟫_ℂ).im) ∧
          ∀ f ≠ 0, 0 < -primaryLabelSign sign*(⟪f,U f⟫_ℂ).im
    sector left sl ∧ sector right sr := by
  have h := dir.normalizedSectors E t R hl γ hγ e hM a ha r hbox hlocal hu hz
  exact ⟨actualDirectionalNormalizedProfile_supported_multiplier E t R l γ e M a ha r dir.direction z
    hlmeas sl (directionalSectorRate t dir.margin) h.1,
    actualDirectionalNormalizedProfile_supported_multiplier E t R l γ e M a ha r dir.direction z
      hrmeas sr (directionalSectorRate t dir.margin) h.2⟩

theorem primaryGraftedOutputSupport_measurable {d K : ℕ} (coords : List (Fin d)) (count J₂ : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (e : Fin K → Fin d) (ss : List (SourceCellMask K))
    (i : PrimaryGraftedLeaf coords count J₂ ρ hρ e ss) :
    MeasurableSet (primaryGraftedOutputSupport coords count J₂ ρ hρ e ss i) := by
  let U := primaryCellRefinedTree coords count J₂ ρ hρ e ss
  let row := primaryCellOutputEquiv coords count J₂ ρ hρ e ss i
  exact ((U.fromOne.program.evaluate.output_measurable row).stronglyMeasurable.measurableSet_eq_fun
    stronglyMeasurable_const).compl

end HighDimPolya

end
end

/-! ## Primary Directional Analytic -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

lemma liftedTrialSymbol_le_sourceShiftMajorant {d K : ℕ} (E t R : ℝ)
    (e : Fin K → Fin d) {M : ℕ} (hM : 2≤M) (a : Fin d → ℝ) (ha : ∀ i,0≤a i)
    (ξ r : Ambient d) (hr : r∈allowedFrequencyShifts a) :
    liftedTrialSymbol E t R e r ξ ≤ sourceShiftMajorant E t R e M a ξ := by
  let q := liftedTrialSymbol E t R e r ξ
  have hq : 0<q := liftedTrialSymbol_pos _ _ _ _ _ _
  have hB : 1≤1+gradientLiftWeight R e ξ := by linarith [gradientLiftWeight_pos R e ξ]
  calc
    _ ≤ q+q^2 := le_add_of_nonneg_right (sq_nonneg _)
    _ ≤ (1+gradientLiftWeight R e ξ)*(q+q^2) :=
      le_mul_of_one_le_left (by positivity) hB
    _ ≤ sourceShiftMajorant E t R e 2 a ξ :=
      sourceShiftMajorant_first_last E t R e (by decide) a ha ξ r hr
    _ ≤ _ := sourceShiftMajorant_mono_degree E t R e hM a ha ξ

lemma directional_real_gamma_le {l γ : ℝ} (hl : 0<l) (hγ : |γ| * (1+4/l)≤1/2) :
    |γ|≤1/2 :=
  (le_mul_of_one_le_right (abs_nonneg γ)
    (le_add_of_nonneg_right (div_nonneg (by norm_num) hl.le))).trans hγ

theorem actualDirectionalNormalizedProfile_norm_le {d K : ℕ}
    (E t R : ℝ) {l : ℝ} (hl : 0<l) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (e : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (r ξ v : Ambient d) {upper : ℝ} {z : ℂ}
    (hbox : r+z.re • v∈allowedFrequencyShifts a)
    (hupper : |⟪ξ+(r+z.re • v),v⟫_ℝ|≤upper)
    (hz : |z.im|≤directionalStripHeight v upper) :
    ‖actualDirectionalNormalizedProfile E t R l γ e M a r ξ v z‖≤6*Real.exp 8 := by
  let B : {b : ℝ // 0<b} := ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩
  let s := actualDirectionalOffset E r ξ v z
  let Q := complexLiftedProfile t B s
  let q := liftedProfile t B s.re
  let qr := liftedTrialSymbol E t R e (r+z.re • v) ξ
  let Γ := sourceShiftMajorant E t R e M a ξ
  let C := correctedProfile l B (γ:ℂ) Q
  have hstrip := actualDirectionalOffset_strip E r ξ v B (gradientLiftWeight_half_le R e ξ) hupper hz
  obtain ⟨hQ,hre⟩ := complexLiftedProfile_strip_comparison t B hstrip
  change ‖Q‖≤4*q at hQ
  change q/2≤Q.re at hre
  have hq : 0<q := liftedProfile_pos _ _ _
  have hqr : 0<qr := liftedTrialSymbol_pos _ _ _ _ _ _
  have hΓbound : qr≤Γ := liftedTrialSymbol_le_sourceShiftMajorant E t R e hM a ha ξ _ hbox
  have hΓ : 0<Γ := hqr.trans_le hΓbound
  have hqshift : q≤Real.exp 8*qr := by
    have hh := liftedProfile_backward_shift_le t B (gradientLiftWeight_half_le R e ξ)
      (‖ξ+(r+z.re • v)‖^2-E) (a := ‖v‖^2*z.im^2) (by positivity)
    dsimp only [q,s]
    rw [actualDirectionalOffset_re]
    exact hh.trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith only [directionalStripHeight_backward_le v upper hz])) hqr.le)
  have hγnorm : ‖(γ:ℂ)‖≤1/2 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using directional_real_gamma_le hl hγ
  have hC : ‖C‖≤6*q := by
    have hh := mul_le_mul (add_le_add le_rfl hγnorm) hQ (norm_nonneg _)
      (by norm_num : 0≤1+(1:ℝ)/2)
    exact (correctedProfile_norm_le hl B (γ:ℂ) ((by positivity : 0≤q/2).trans hre)).trans
      (hh.trans_eq (by ring))
  change ‖C/(Γ:ℂ)‖≤_
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hΓ]
  apply (div_le_iff₀ hΓ).2
  calc
    _ ≤ 6*q := hC
    _ ≤ 6*(Real.exp 8*Γ) := mul_le_mul_of_nonneg_left
      (hqshift.trans (mul_le_mul_of_nonneg_left hΓbound (Real.exp_pos _).le)) (by norm_num)
    _ = _ := by ring

lemma actualDirectionalNormalizedProfile_real_positive {d K : ℕ}
    (E t R : ℝ) {l : ℝ} (hl : 0<l) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (e : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (r ξ v : Ambient d) (x : ℝ)
    (hbox : r+x • v∈allowedFrequencyShifts a) :
    ∃ b : ℝ, 0<b ∧ actualDirectionalNormalizedProfile E t R l γ e M a r ξ v (x:ℂ)=(b:ℂ) := by
  let q := liftedTrialSymbol E t R e (r+x • v) ξ
  let B : {b : ℝ // 0<b} := ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩
  have hq : 0<q := liftedTrialSymbol_pos _ _ _ _ _ _
  have hΓ : 0 < sourceShiftMajorant E t R e M a ξ := hq.trans_le
    (liftedTrialSymbol_le_sourceShiftMajorant E t R e hM a ha ξ _ hbox)
  have hsmall : |γ|/(1+B.val)≤1/2 := (div_le_self (abs_nonneg _) (by linarith [B.property])).trans
    (directional_real_gamma_le hl hγ)
  refine ⟨_,div_pos (realCorrectedProfile_positive_comparable hl hq B γ hsmall).2.2 hΓ,?_⟩
  exact actualDirectionalNormalizedProfile_ofReal E t R l γ e M a r ξ v x

def actualDirectionalNormalizedSlope {d K : ℕ}
    (E t R l γ : ℝ) (e : Fin K → Fin d) (M : ℕ) (a : Fin d → ℝ)
    (r ξ v : Ambient d) (z : ℂ) : ℂ :=
  let B : {b : ℝ // 0<b} := ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩
  let s := actualDirectionalOffset E r ξ v z
  let Q := complexLiftedProfile t B s
  (1+(γ:ℂ)/(1+(B.val:ℂ))*rationalCorrectionSlope l Q) *
    (complexLiftedProfileSlope t B s * (2*(⟪ξ+r,v⟫_ℝ:ℂ)+2*((‖v‖^2:ℝ):ℂ)*z)) /
    (sourceShiftMajorant E t R e M a ξ:ℂ)

theorem hasDerivAt_actualDirectionalNormalizedProfile {d K : ℕ}
    (E t R : ℝ) {l : ℝ} (hl : 0<l) (γ : ℝ) (e : Fin K → Fin d)
    (M : ℕ) (a : Fin d → ℝ) (r ξ v : Ambient d) {z : ℂ}
    (hz : |(actualDirectionalOffset E r ξ v z).im|<Real.pi/8*min (gradientLiftWeight R e ξ) 1) :
    HasDerivAt (actualDirectionalNormalizedProfile E t R l γ e M a r ξ v)
      (actualDirectionalNormalizedSlope E t R l γ e M a r ξ v z) z := by
  let B : {b : ℝ // 0<b} := ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩
  have hOffset : HasDerivAt (actualDirectionalOffset E r ξ v)
      (2*(⟪ξ+r,v⟫_ℝ:ℂ)+2*((‖v‖^2:ℝ):ℂ)*z) z := by
    have hlinear := ((hasDerivAt_id z).const_mul (2*(⟪ξ+r,v⟫_ℝ:ℂ))).const_add
      ((‖ξ+r‖^2-E:ℝ):ℂ)
    have hquad := ((hasDerivAt_id z).pow 2).const_mul ((‖v‖^2:ℝ):ℂ)
    convert hlinear.add hquad using 1
    · rfl
    · simp; ring
  have hLift := (hasDerivAt_complexLiftedProfile t B hz).comp z hOffset
  have hCorrect := correctedProfile_hasDerivAt hl B (γ:ℂ) (complexLiftedProfile_re_pos t B hz).le
  exact (hCorrect.comp z hLift).div_const _

theorem actualDirectionalNormalizedSlope_measurable {d K : ℕ}
    (E t R l γ : ℝ) (e : Fin K → Fin d) (M : ℕ)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (r v : Ambient d) (z : ℂ) :
    Measurable (fun ξ => actualDirectionalNormalizedSlope E t R l γ e M a r ξ v z) := by
  let B := fun ξ => (⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩ : {b : ℝ // 0<b})
  let s := fun ξ => actualDirectionalOffset E r ξ v z
  let Q := fun ξ => complexLiftedProfile t (B ξ) (s ξ)
  have hB := (continuous_gradientLiftWeight R e).measurable
  have hBc : Measurable (fun ξ => ((B ξ).val:ℂ)) := Complex.continuous_ofReal.measurable.comp hB
  have hs : Continuous s := by unfold s actualDirectionalOffset; fun_prop
  have hQ : Measurable Q := measurable_complexLiftedProfile t B s hB hs.measurable
  have hQ' := measurable_complexLiftedProfileSlope t B s hB hs.measurable
  have hΓ := Complex.continuous_ofReal.measurable.comp
    (continuous_sourceShiftMajorant E t R e M a ha).measurable
  change Measurable (fun ξ => (1+(γ:ℂ)/(1+((B ξ).val:ℂ))*rationalCorrectionSlope l (Q ξ)) *
    (complexLiftedProfileSlope t (B ξ) (s ξ)*(2*(⟪ξ+r,v⟫_ℝ:ℂ)+2*((‖v‖^2:ℝ):ℂ)*z)) /
    (sourceShiftMajorant E t R e M a ξ:ℂ))
  unfold rationalCorrectionSlope
  fun_prop

end HighDimPolya

end
end

/-! ## Primary Directional Holomorphy -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal InnerProductSpace ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem complex_lp_top_holomorphic_restrict {X : Type*} [MeasurableSpace X] (μ₀ : Measure X)
    {support : Set X} (hs : MeasurableSet support) {T : Set ℂ} (hT : IsOpen T)
    (base : ℂ) (hbase : base∈T) (f slope : ℂ → X → ℂ)
    (hf : ∀ z, Measurable (f z)) (hm : ∀ z, Measurable (slope z))
    (hd : ∀ z∈T, ∀ ξ∈support, HasDerivAt (fun w => f w ξ) (slope z ξ) z)
    {C : ℝ} (hC : 0≤C) (hb : ∀ z∈T, ∀ ξ∈support, ‖f z ξ‖≤C) :
    let μ := μ₀.restrict support
    ∃ Q : ℂ → Lp ℂ ⊤ μ, DifferentiableOn ℂ Q T ∧
      ∀ z∈T, (Q z : X→ℂ)=ᵐ[μ] f z ∧ ‖Q z‖≤C := by
  classical
  let μ := μ₀.restrict support
  let clamp := fun z : ℂ => if z∈T then z else base
  have hclamp (z : ℂ) : clamp z∈T := by by_cases hz : z∈T <;> simp [clamp,hz,hbase]
  let g := fun z => support.indicator (f (clamp z))
  have hg (z : ℂ) : Measurable (g z) := (hf _).indicator hs
  have hgb (z : ℂ) (ξ : X) : ‖g z ξ‖≤C := by
    by_cases hx : ξ∈support
    · simpa only [g,indicator_of_mem hx] using hb (clamp z) (hclamp z) ξ hx
    · simpa only [g,indicator_of_notMem hx,norm_zero] using hC
  let hLp (z : ℂ) : MemLp (g z) ⊤ μ :=
    memLp_top_of_bound (hg z).aestronglyMeasurable C (Eventually.of_forall (hgb z))
  let Q := fun z => (hLp z).toLp (g z)
  have hco (z : ℂ) : (Q z : X→ℂ)=ᵐ[μ] g z := (hLp z).coeFn_toLp
  have hder (z : ℂ) (hz : z∈T) (ξ : X) :
      HasDerivAt (fun w => g w ξ) (support.indicator (slope z) ξ) z := by
    by_cases hx : ξ∈support
    · rw [indicator_of_mem hx]
      apply (hd z hz ξ hx).congr_of_eventuallyEq
      filter_upwards [hT.mem_nhds hz] with w hw
      simp only [g,indicator_of_mem hx,clamp,ite_eq_left hw]
    · simpa only [g,indicator_of_notMem hx] using (hasDerivAt_const z (0:ℂ))
  refine ⟨Q,?_,?_⟩
  · intro z hz
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hT z hz
    let R := ε/4
    have hR : 0<R := by dsimp only [R]; positivity
    have hball' : ball z (4*R)⊆T := by
      rw [show 4*R=ε by dsimp only [R]; ring]
      exact hball
    have hCnorm : ‖(C:ℂ)‖=C := by simp [Complex.norm_real,abs_of_nonneg hC]
    have hG : MemLp (fun _ : X => (C:ℂ)) ⊤ μ :=
      memLp_top_of_bound aestronglyMeasurable_const C (Eventually.of_forall fun _ => hCnorm.le)
    exact (complex_lp_differentiableAt_of_local_bound μ g (support.indicator (slope z)) (fun _ => (C:ℂ))
      Q z hR hco hG ((hm z).indicator hs).aestronglyMeasurable
      (fun ξ w hw => (hder w (hball' hw) ξ).differentiableAt.differentiableWithinAt)
      (hder z hz) (fun w ξ _ => hCnorm.symm ▸ hgb w ξ)).differentiableWithinAt
  · intro z hz
    refine ⟨(hco z).trans ((ae_restrict_mem hs).mono fun ξ hξ => ?_),?_⟩
    · simp only [g,indicator_of_mem hξ,clamp,ite_eq_left hz]
    · change ‖(hLp z).toLp (g z)‖≤C
      rw [Lp.norm_toLp,eLpNorm_exponent_top (hg z).aestronglyMeasurable]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (eLpNormEssSup_le_of_ae_bound (Eventually.of_forall (hgb z)))).trans_eq
        (ENNReal.toReal_ofReal hC)

def directionalParameterStrip {d : ℕ} (a : Fin d → ℝ) (r center v : Ambient d)
    (radius upper : ℝ) : Set ℂ :=
  {z | (∀ i, |(r+z.re • v) i|<a i) ∧
    |⟪r+z.re • v-center,v⟫_ℝ|<radius ∧ |z.im|<directionalStripHeight v upper}

theorem directionalParameterStrip_isOpen {d : ℕ} (a : Fin d → ℝ) (r center v : Ambient d)
    (radius upper : ℝ) : IsOpen (directionalParameterStrip a r center v radius upper) := by
  have hs : Continuous (fun z : ℂ => r+z.re • v) := by fun_prop
  have he : {z : ℂ | ∀ i, |(r+z.re • v) i|<a i} =
      ⋂ i, {z : ℂ | |(r+z.re • v) i|<a i} := by ext z; simp
  have hbox : IsOpen {z : ℂ | ∀ i, |(r+z.re • v) i|<a i} := by
    rw [he]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (((PiLp.continuous_apply 2 _ i).comp hs).abs) continuous_const
  have hlocal : IsOpen {z : ℂ | |⟪r+z.re • v-center,v⟫_ℝ|<radius} :=
    isOpen_lt (((hs.sub continuous_const).inner continuous_const).abs) continuous_const
  exact hbox.inter (hlocal.inter (isOpen_lt Complex.continuous_im.abs continuous_const))

theorem boundedMultiplier_positive_injective {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (Q : Lp ℂ ⊤ μ) (hq : ∀ᵐ ξ ∂μ, ∃ b : ℝ, 0<b ∧ Q ξ=(b:ℂ)) :
    (boundedMultiplier μ Q).IsPositive ∧ Function.Injective (boundedMultiplier μ Q) := by
  let U := boundedMultiplier μ Q
  have hreal : (star Q : X→ℂ)=ᵐ[μ] Q := by
    filter_upwards [hq] with ξ hx
    obtain ⟨b,_,hb⟩ := hx
    change conj (Q ξ)=Q ξ
    rw [hb,Complex.conj_ofReal]
  refine ⟨ContinuousLinearMap.isPositive_def'.mpr
    ⟨boundedMultiplier_isSelfAdjoint_of_real μ Q hreal,?_⟩,?_⟩
  · intro v
    change 0≤(⟪U v,v⟫_ℂ).re
    rw [L2.inner_def,← RCLike.re_eq_complex_re,← integral_re (𝕜 := ℂ) (L2.integrable_inner (U v) v)]
    apply integral_nonneg_of_ae
    filter_upwards [hq,boundedMultiplier_coeFn μ Q v] with ξ hx he
    obtain ⟨b,hb,hb'⟩ := hx
    change 0≤(⟪U v ξ,v ξ⟫_ℂ).re
    rw [he,hb',← smul_eq_mul,inner_smul_left,inner_self_eq_norm_sq_to_K]
    simpa [Complex.mul_re,Complex.mul_im,pow_two] using mul_nonneg hb.le (sq_nonneg ‖v ξ‖)
  · intro u v h
    have huv : (U u : X→ℂ)=ᵐ[μ] (U v : X→ℂ) := h ▸ EventuallyEq.rfl
    apply Lp.ext
    filter_upwards [huv,hq,boundedMultiplier_coeFn μ Q u,boundedMultiplier_coeFn μ Q v] with ξ he hx hu hv
    obtain ⟨b,hb,hb'⟩ := hx
    change U u ξ=U v ξ at he
    rw [hu,hv,hb'] at he
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hb.ne') he

structure SupportedDirectionalMultiplierPath {d : ℕ}
    (support : Set (Ambient d)) (f : ℂ → Ambient d → ℂ) (T : Set ℂ)
    (sign : Bool) (rate : ℝ) where
  symbol : ℂ → Lp ℂ ⊤ ((angularFrequencyMeasure d).restrict support)
  agrees : ∀ z∈T, (symbol z : Ambient d → ℂ)=ᵐ[(angularFrequencyMeasure d).restrict support] f z
  holomorphic : DifferentiableOn ℂ (fun z => boundedMultiplier _ (symbol z)) T
  norm_le : ∀ z∈T, ‖boundedMultiplier _ (symbol z)‖≤6*Real.exp 8
  real_axis : ∀ z∈T, z.im=0 →
    (boundedMultiplier _ (symbol z)).IsPositive ∧ Function.Injective (boundedMultiplier _ (symbol z))
  upper_axis : ∀ z∈T, 0<z.im →
    let U := boundedMultiplier _ (symbol z)
    (∀ u,rate*z.im*‖U u‖^2≤ -primaryLabelSign sign*(⟪u,U u⟫_ℂ).im) ∧
      ∀ u ≠ 0, 0 < -primaryLabelSign sign*(⟪u,U u⟫_ℂ).im

theorem actualDirectionalNormalizedProfile_holomorphicMultiplier {d K : ℕ}
    (E t R : ℝ) {l : ℝ} (hl : 0<l) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (e : Fin K → Fin d) {M : ℕ} (hM : 2≤M)
    (a : Fin d → ℝ) (ha : ∀ i,0≤a i) (r center v : Ambient d)
    {support : Set (Ambient d)} (hs : MeasurableSet support) (sign : Bool) {radius margin upper : ℝ}
    (hmargin : 0 < margin) (hcenter : ∀ shift, |⟪shift-center,v⟫_ℝ|≤radius →
      SignedDirectionMargin ((fun ξ => ξ+shift) '' support) sign v margin upper)
    (hbase : (0:ℂ)∈directionalParameterStrip a r center v radius upper) :
    Nonempty (SupportedDirectionalMultiplierPath support
      (fun z ξ => actualDirectionalNormalizedProfile E t R l γ e M a r ξ v z)
      (directionalParameterStrip a r center v radius upper) sign (directionalSectorRate t margin)) := by
  let T := directionalParameterStrip a r center v radius upper
  let μ := (angularFrequencyMeasure d).restrict support
  let f := fun z ξ => actualDirectionalNormalizedProfile E t R l γ e M a r ξ v z
  let slope := fun z ξ => actualDirectionalNormalizedSlope E t R l γ e M a r ξ v z
  have hbox (z : ℂ) (hz : z∈T) : r+z.re • v∈allowedFrequencyShifts a :=
    fun i => (hz.1 i).le
  have hξ (z : ℂ) (hz : z∈T) (ξ : Ambient d) (hξ : ξ∈support) :
      margin≤primaryLabelSign sign*⟪ξ+(r+z.re • v),v⟫_ℝ ∧ |⟪ξ+(r+z.re • v),v⟫_ℝ|≤upper :=
    hcenter (r+z.re • v) hz.2.1.le _ ⟨ξ,hξ,rfl⟩
  have hd (z : ℂ) (hz : z∈T) (ξ : Ambient d) (hx : ξ∈support) :
      HasDerivAt (fun w => f w ξ) (slope z ξ) z := by
    apply hasDerivAt_actualDirectionalNormalizedProfile E t R hl γ
    have hh := actualDirectionalOffset_strip E r ξ v
      ⟨gradientLiftWeight R e ξ,gradientLiftWeight_pos R e ξ⟩ (gradientLiftWeight_half_le R e ξ)
      (hξ z hz ξ hx).2 hz.2.2.le
    exact hh.trans_lt (mul_lt_mul_of_pos_right (by linarith [Real.pi_pos])
      (lt_min (gradientLiftWeight_pos R e ξ) zero_lt_one))
  have hb (z : ℂ) (hz : z∈T) (ξ : Ambient d) (hx : ξ∈support) : ‖f z ξ‖≤6*Real.exp 8 :=
    actualDirectionalNormalizedProfile_norm_le E t R hl γ hγ e hM a ha r ξ v
      (hbox z hz) (hξ z hz ξ hx).2 hz.2.2.le
  obtain ⟨Q,hQhol,hQ⟩ := complex_lp_top_holomorphic_restrict (angularFrequencyMeasure d) hs
    (directionalParameterStrip_isOpen a r center v radius upper) 0 hbase f slope
    (actualDirectionalNormalizedProfile_measurable E t R l γ e M a ha r v)
    (actualDirectionalNormalizedSlope_measurable E t R l γ e M a ha r v)
    hd (by positivity : 0≤6*Real.exp 8) hb
  refine ⟨⟨Q,fun z hz => (hQ z hz).1,?_,?_,?_,?_⟩⟩
  · intro z hz
    exact (boundedMultiplierComplexMap μ).differentiableAt.comp_differentiableWithinAt z (hQhol z hz)
  · intro z hz
    apply boundedMultiplier_norm_le μ (Q z) (by positivity)
    filter_upwards [ae_restrict_mem hs,(hQ z hz).1] with ξ hx he
    rw [he]
    exact hb z hz ξ hx
  · intro z hz hzim
    apply boundedMultiplier_positive_injective
    filter_upwards [(hQ z hz).1] with ξ hx
    have hr : (z.re:ℂ)=z := by apply Complex.ext <;> simp [hzim]
    rw [hx,← hr]
    exact actualDirectionalNormalizedProfile_real_positive E t R hl γ hγ e hM a ha r ξ v z.re (hbox z hz)
  · intro z hz hu
    have hh (ξ : Ambient d) (hx : ξ∈support) :=
      actualDirectionalNormalizedProfile_signed_sector E t R hl γ hγ e hM a ha r ξ v sign
        hmargin (hbox z hz) (hξ z hz ξ hx).1 (hξ z hz ξ hx).2 hu
        ((le_abs_self _).trans hz.2.2.le)
    apply boundedMultiplier_signed_sector μ (Q z) (primaryLabelSign sign) (directionalSectorRate t margin*z.im)
    · filter_upwards [ae_restrict_mem hs,(hQ z hz).1] with ξ hx he
      rw [he]
      exact (hh ξ hx).2.1
    · filter_upwards [ae_restrict_mem hs,(hQ z hz).1] with ξ hx he
      rw [he]
      exact (hh ξ hx).2.2

end HighDimPolya

end
end

/-! ## Primary Holomorphic Good Pairs -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

theorem LocalSignedPairDirection.holomorphicMultipliers {d K : ℕ}
    {left right : Set (Ambient d)} {sl sr : Bool} {center : Ambient d}
    (dir : LocalSignedPairDirection left right sl sr center)
    (hlmeas : MeasurableSet left) (hrmeas : MeasurableSet right)
    (E t R : ℝ) {l : ℝ} (hl : 0<l) (γ : ℝ) (hγ : |γ| * (1+4/l)≤1/2)
    (e : Fin K → Fin d) {M : ℕ} (hM : 2≤M) (a : Fin d → ℝ) (ha : ∀ i,0≤a i)
    (hbox : ∀ i, |center i|<a i) :
    let T := directionalParameterStrip a center center dir.direction dir.radius dir.upper
    let f := fun z ξ => actualDirectionalNormalizedProfile E t R l γ e M a center ξ dir.direction z
    let rate := directionalSectorRate t dir.margin
    IsOpen T ∧ (0:ℂ)∈T ∧ 0 < rate ∧
      Nonempty (SupportedDirectionalMultiplierPath left f T sl rate) ∧
      Nonempty (SupportedDirectionalMultiplierPath right f T sr rate) := by
  let T := directionalParameterStrip a center center dir.direction dir.radius dir.upper
  have hbase : (0:ℂ)∈T := by
    show (∀ i, |(center+(0:ℂ).re • dir.direction) i|<a i) ∧
      |⟪center+(0:ℂ).re • dir.direction-center,dir.direction⟫_ℝ|<dir.radius ∧
      |(0:ℂ).im|<directionalStripHeight dir.direction dir.upper
    simpa only [Complex.zero_re,Complex.zero_im,zero_smul,add_zero,sub_self,inner_zero_left,abs_zero]
      using And.intro hbox (And.intro dir.radius_pos (directionalStripHeight_pos dir.direction dir.upper))
  exact ⟨directionalParameterStrip_isOpen _ _ _ _ _ _,hbase,directionalSectorRate_pos t dir.margin_pos,
    actualDirectionalNormalizedProfile_holomorphicMultiplier E t R hl γ hγ e hM a ha
      center center dir.direction hlmeas sl dir.margin_pos dir.left_margin hbase,
    actualDirectionalNormalizedProfile_holomorphicMultiplier E t R hl γ hγ e hM a ha
      center center dir.direction hrmeas sr dir.margin_pos dir.right_margin hbase⟩

theorem primaryGoodPair_holomorphicMultipliers {K : ℕ} {ρ τ R S : ℝ}
    (J : ℕ) (hρ : 0<ρ) (hτ : 0<τ) (hτ' : τ<1) (hR : 0<R) (hS : 0≤S)
    (hTau : ((J:ℝ)+2+S)*(2*τ)≤ρ/8) (P : SourceAngularNet K (τ/2))
    (m : ↥P.sites × SourceRadialBand → SourceCellMask K)
    (hm : ∀ q, tsupport (m q).mask⊆P.conical ((1-τ)*R) ((1+τ)*R) q) :
    ∃ az > 0, ∀ {d : ℕ} (coords : List (Fin d)) (count J₂ : ℕ) (_hcut : J<count)
      (e : Fin K → Fin d) (_he : Function.Injective e) (_hY : ∀ k ∈ coords.take (J+1), ∀ l,e l≠k)
      (i j : PrimaryGraftedLeaf coords count J₂ ρ hρ e (SourceCellMask.familyList m)),
      primaryGraftedGoodPair coords count J₂ ρ hρ e m P.opposite
        (fun p => primaryEarlyMain J (primarySelectedLabel coords count J₂ ρ hρ p)) i j →
      ∀ (sl sr : Bool) (center : Ambient d), (∀ k, |center k|≤S) →
        ‖selectedCoordinates e center‖≤az →
        let left := primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) i
        let right := primaryGraftedOutputSupport coords count J₂ ρ hρ e (SourceCellMask.familyList m) j
        ∃ dir : LocalSignedPairDirection left right sl sr center,
          (∀ k, k ∉ coords.take (J+1) → k ∉ Set.range e → dir.direction k = 0) ∧
          ∀ (E t : ℝ) {l : ℝ} (_hl : 0<l) (γ : ℝ) (_hγ : |γ| * (1+4/l)≤1/2)
            {M : ℕ} (_hM : 2≤M) (a : Fin d → ℝ) (_ha : ∀ k,0≤a k) (_hbox : ∀ k, |center k|<a k),
            let T := directionalParameterStrip a center center dir.direction dir.radius dir.upper
            let f := fun z ξ => actualDirectionalNormalizedProfile E t R l γ e M a center ξ dir.direction z
            let rate := directionalSectorRate t dir.margin
            IsOpen T ∧ (0:ℂ)∈T ∧ 0 < rate ∧
              Nonempty (SupportedDirectionalMultiplierPath left f T sl rate) ∧
              Nonempty (SupportedDirectionalMultiplierPath right f T sr rate) := by
  obtain ⟨az,haz,hchoose⟩ := primaryGoodPair_local_directions J hρ hτ hτ' hR hS hTau P m hm
  refine ⟨az,haz,?_⟩
  intro d coords count J₂ hcut e he hY i j hgood sl sr center hcenter hnorm
  obtain ⟨dir,hdir⟩ := hchoose coords count J₂ hcut e he hY i j hgood sl sr center hcenter hnorm
  refine ⟨dir,hdir,?_⟩
  intro E t l hl γ hγ M hM a ha hbox
  exact dir.holomorphicMultipliers
    (primaryGraftedOutputSupport_measurable coords count J₂ ρ hρ e _ i)
    (primaryGraftedOutputSupport_measurable coords count J₂ ρ hρ e _ j)
    E t R hl γ hγ e hM a ha hbox

end HighDimPolya

end
end
