/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Primary.Blocks
import Mathlib.Tactic

/-! # Summing the global mass estimates -/

/-! ## Retaining only a dimension-safe prefix in each strip

The active coordinate is kept. All omitted preceding coordinates still
belong to the original weight. This extends the small buffer and overlap
masses to every label, even when the full prefix is too long to retain.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

def primaryRetainedPrefixCap (d : ℕ) : ℕ := d/4-3

lemma primaryRetainedPrefixCap_safe {d : ℕ} (hd : 12≤d) :
    4*(primaryRetainedPrefixCap d+3)≤d := by
  unfold primaryRetainedPrefixCap
  omega

theorem primaryCappedPrefix_strip_mass {n K b q : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1) (hretain : 4*(q+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (pre : List (Fin ((n+K)+1))) (i : Fin ((n+K)+1))
    (hnd : (pre++[i]).Nodup) (hq : q≤pre.length)
    {ρ σ : ℝ} (hρ : 0<ρ) (hρ' : ρ<1/200) (hσ : σ=1 ∨ σ=-1)
    (w : Ambient ((n+K)+1) → ℝ) (hw : Measurable w) (hbound : ∀ ξ,‖w ξ‖≤1)
    (hsupport : ∀ ξ,w ξ≠0 →
      (∀ k∈pre,|ξ k|<3/40-ρ+ρ/8) ∧
        3/40+(b:ℝ)-ρ-ρ/8<σ*ξ i ∧ σ*ξ i<3/40+(b:ℝ)+ρ+ρ/8) :
    (∫ ξ,w ξ^2*sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure ((n+K)+1))≤
      3*ρ*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
        Real.exp (-(q:ℝ)/4-(b:ℝ)^2/8) := by
  let pre' := pre.take q
  have hlen : pre'.length=q := by
    simp only [pre',List.length_take,min_eq_left hq]
  have hnd' : (pre'++[i]).Nodup := hnd.sublist
    (List.Sublist.append (List.take_sublist q pre) (List.Sublist.refl [i]))
  let g := primaryPrefixCoordinates pre' i
  have hg : Function.Injective g := by
    simpa only [List.append_nil] using primaryPrefixCoordinates_injective pre' i [] hnd'
  let lo := 3/40+(b:ℝ)-ρ-ρ/8
  let hi := 3/40+(b:ℝ)+ρ+ρ/8
  have hsupport' (ξ : Ambient ((n+K)+1)) (hξ : w ξ≠0) :
      primaryBandCoordinates g ξ∈primaryBandBox pre'.length b σ 0 ∧
        lo≤σ*ξ (g (Fin.last pre'.length)) ∧ σ*ξ (g (Fin.last pre'.length))≤hi := by
    have hh := hsupport ξ hξ
    have hpre' : ∀ k∈pre',|ξ k|<3/40-ρ+ρ/8 :=
      fun k hk => hh.1 k (List.mem_of_mem_take hk)
    refine ⟨primaryPrefix_buffer_mem_band pre' i hρ hρ' hσ hpre' hh.2.1 hh.2.2,?_,?_⟩
    · simpa only [g,primaryPrefixCoordinates_last] using hh.2.1.le
    · simpa only [g,primaryPrefixCoordinates_last] using hh.2.2.le
  have hm := primaryNarrowStrip_weight_mass (b := b) hn hK t R M hR hscale hd
    (by simpa only [hlen] using hretain) e he g hg a ha S hS hsum hσ
    (show lo≤hi by dsimp [lo,hi]; linarith) w hw hbound hsupport'
  apply hm.2.trans
  have hwidth : (hi-lo)/Real.sqrt π≤3*ρ := by
    apply (div_le_iff₀ (by positivity : 0<Real.sqrt π)).mpr
    have hπ : 1≤Real.sqrt π := Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
    dsimp [hi,lo]
    nlinarith
  have hm' := mul_le_mul_of_nonneg_left hwidth
    (show 0≤radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
      Real.exp (-(pre'.length:ℝ)/4-(b:ℝ)^2/8) by
        positivity [radialWeylDensity_pos (d := (n+K)+1) (by omega),
          primaryShiftMajorantSliceConstant_nonneg t M S])
  rw [hlen] at hm'
  rw [hlen]
  convert hm' using 1 <;> ring

theorem primaryGlobalBuffer_capped_mass {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf) (p : PrimaryGlobalLabel)
    (hj : primaryGlobalLeafCode coords count ρ hρ 0 j=some p) (hp : p.2.2=false) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    (∫ ξ,(T.fromOne.program.evaluate.output ξ (T.fromOne.leaves j))^2*
      sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure ((n+K)+1))≤
      3*ρ*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
        Real.exp (-((min p.1.1 (primaryRetainedPrefixCap ((n+K)+1)) : ℕ):ℝ)/4-(p.2.1:ℝ)^2/8) := by
  dsimp only
  let T := primaryGlobalFlatTree coords count ρ hρ
  obtain ⟨pre,i,suffix,hcoords,hindex,hsupport⟩ :=
    primaryGlobalBuffer_support coords count ρ hρ j p hj hp
  have hnd' : (pre++[i]).Nodup := (hcoords ▸ hnd).sublist
    (List.Sublist.append (List.Sublist.refl pre)
      (List.Sublist.cons_cons i (List.nil_sublist suffix)))
  have hcap := primaryRetainedPrefixCap_safe (show 12≤(n+K)+1 by nlinarith only [hd,hK])
  apply primaryCappedPrefix_strip_mass (b := p.2.1) (q := min p.1.1 (primaryRetainedPrefixCap ((n+K)+1)))
    hn hK t R M hR hscale hd (by omega) e he a ha S hS hsum pre i hnd'
    (by omega) hρ hρ' (primaryLabelSign_cases _)
    (fun ξ => T.fromOne.program.evaluate.output ξ (T.fromOne.leaves j))
    (T.fromOne.program.evaluate.output_measurable _)
    (fun ξ => by
      rw [Real.norm_of_nonneg (T.fromOne.program.evaluate.output_bounds ξ _).1]
      exact (T.fromOne.program.evaluate.output_bounds ξ _).2) hsupport

theorem primaryGlobalOverlap_capped_mass {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Node) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    let p := primaryGlobalNodeCode coords count ρ hρ 0 j
    (∫ ξ,(T.fromOne.program.evaluate.input ξ (T.runInput .initial () j))^2*
      sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure ((n+K)+1))≤
      3*ρ*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
        Real.exp (-((min p.1.1 (primaryRetainedPrefixCap ((n+K)+1)) : ℕ):ℝ)/4-(p.2.1:ℝ)^2/8) := by
  dsimp only
  let T := primaryGlobalFlatTree coords count ρ hρ
  let p := primaryGlobalNodeCode coords count ρ hρ 0 j
  obtain ⟨pre,i,suffix,hcoords,hindex,hsupport⟩ :=
    primaryGlobalOverlap_support coords count ρ hρ j
  have hindex' : p.1.1=pre.length := hindex
  have hnd' : (pre++[i]).Nodup := (hcoords ▸ hnd).sublist
    (List.Sublist.append (List.Sublist.refl pre)
      (List.Sublist.cons_cons i (List.nil_sublist suffix)))
  have hcap := primaryRetainedPrefixCap_safe (show 12≤(n+K)+1 by nlinarith only [hd,hK])
  apply primaryCappedPrefix_strip_mass (b := p.2.1) (q := min p.1.1 (primaryRetainedPrefixCap ((n+K)+1)))
    hn hK t R M hR hscale hd (by omega) e he a ha S hS hsum pre i hnd'
    (by omega) hρ hρ' (primaryLabelSign_cases _)
    (fun ξ => T.fromOne.program.evaluate.input ξ (T.runInput .initial () j))
    (T.fromOne.program.evaluate.input_measurable _)
    (fun ξ => by
      rw [Real.norm_of_nonneg (T.fromOne.program.evaluate.input_bounds ξ _).1]
      exact (T.fromOne.program.evaluate.input_bounds ξ _).2) hsupport

end HighDimPolya

end
end

/-! ## Main bands, terminal rays and the center

The bounds below inspect the leaves of the original common program.
The upper cut is required only for a main band, not for its terminal ray.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem primaryRayBands_main_cuts {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (start count : ℕ) (j : (primaryRayBandsTree i σ ρ hρ start count).Leaf)
    (hp : (primaryRayBandsLeafCode i σ ρ hρ start count j).2=true) :
    let b := (primaryRayBandsLeafCode i σ ρ hρ start count j).1
    start ≤ b ∧ b ≤ start+count ∧
      primaryTreeCut i σ ρ hρ b true true∈
        primaryTreeCut i σ ρ hρ start true true::
          (primaryRayBandsTree i σ ρ hρ start count).leafCuts j ∧
      (b<start+count → primaryTreeCut i σ ρ hρ (b+1) false false∈
        (primaryRayBandsTree i σ ρ hρ start count).leafCuts j) := by
  induction count generalizing start with
  | zero =>
    simp [primaryRayBandsLeafCode,primaryRayBandsTree,FlatCutTree.leafCuts]
  | succ count ih =>
    rcases j with (j | u) | u
    · have h := ih (start+1) j hp
      dsimp only at h ⊢
      refine ⟨by simpa only [primaryRayBandsLeafCode] using (by omega : start ≤
        (primaryRayBandsLeafCode i σ ρ hρ (start+1) count j).1),
        by simpa only [primaryRayBandsLeafCode] using (by omega :
          (primaryRayBandsLeafCode i σ ρ hρ (start+1) count j).1 ≤ start+(count+1)),?_,?_⟩
      · change _∈_::_::_::_
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h.2.2.1)
      · intro hb
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h.2.2.2 (by
          change (primaryRayBandsLeafCode i σ ρ hρ (start+1) count j).1<
            start+(count+1) at hb
          omega)))
    · simp [primaryRayBandsLeafCode] at hp
    · simp [primaryRayBandsLeafCode,primaryRayBandsTree,FlatCutTree.leafCuts]

theorem primaryRayEntry_main_cuts {d : ℕ} (i : Fin d) (σ ρ : ℝ) (hρ : 0<ρ)
    (count : ℕ) (next : FlatCutTree d)
    (j : (primaryRayEntryTree i σ ρ hρ count next).Leaf) (p : ℕ × Bool)
    (hj : primaryRayEntryLeafCode i σ ρ hρ count next j=.inl p) (hp : p.2=true) :
    p.1≤count ∧
      primaryTreeCut i σ ρ hρ p.1 true true∈
        (primaryRayEntryTree i σ ρ hρ count next).leafCuts j ∧
      (p.1<count → primaryTreeCut i σ ρ hρ (p.1+1) false false∈
        (primaryRayEntryTree i σ ρ hρ count next).leafCuts j) := by
  rcases j with (j | u) | j
  · have heq : primaryRayBandsLeafCode i σ ρ hρ 0 count j=p := Sum.inl.inj hj
    subst p
    have h := primaryRayBands_main_cuts i σ ρ hρ 0 count j hp
    refine ⟨by simpa using h.2.1,List.mem_cons_of_mem _ h.2.2.1,?_⟩
    intro hb
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (h.2.2.2 (by simpa using hb)))
  · have heq : (0,false)=p := Sum.inl.inj hj
    subst p
    simp at hp
  · cases hj

theorem primaryGlobalMain_cuts {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (offset : ℕ)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf) (p : PrimaryGlobalLabel)
    (hj : primaryGlobalLeafCode coords count ρ hρ offset j=some p) (hp : p.2.2=true) :
    ∃ (pre : List (Fin d)) (i : Fin d) (suffix : List (Fin d)),
      coords=pre++i::suffix ∧ p.1.1=offset+pre.length ∧ p.2.1≤count ∧
      (∀ a∈primaryTreePreviousCuts pre ρ hρ,
        a∈(primaryGlobalFlatTree coords count ρ hρ).leafCuts j) ∧
      primaryTreeCut i (primaryLabelSign p.1.2) ρ hρ p.2.1 true true∈
        (primaryGlobalFlatTree coords count ρ hρ).leafCuts j ∧
      (p.2.1<count →
        primaryTreeCut i (primaryLabelSign p.1.2) ρ hρ (p.2.1+1) false false∈
          (primaryGlobalFlatTree coords count ρ hρ).leafCuts j) := by
  induction coords generalizing offset with
  | nil => simp [primaryGlobalLeafCode] at hj
  | cons i coords ih =>
    rcases j with (j | u) | ((j | u) | j)
    · have heq : ((offset,true),primaryRayBandsLeafCode i 1 ρ hρ 0 count j)=p :=
        Option.some.inj hj
      subst p
      have h := primaryRayEntry_main_cuts i 1 ρ hρ count
        (primaryRayEntryTree i (-1) ρ hρ count (primaryGlobalFlatTree coords count ρ hρ))
        (.inl (.inl j)) _ rfl hp
      exact ⟨[],i,coords,rfl,by simp,h.1,by simp [primaryTreePreviousCuts],
        by simpa [primaryGlobalFlatTree,primaryLabelSign] using h.2.1,
        by simpa [primaryGlobalFlatTree,primaryLabelSign] using h.2.2⟩
    · have heq : ((offset,true),(0,false))=p := Option.some.inj hj
      subst p
      simp at hp
    · have heq : ((offset,false),primaryRayBandsLeafCode i (-1) ρ hρ 0 count j)=p :=
        Option.some.inj hj
      subst p
      have h := primaryRayEntry_main_cuts i (-1) ρ hρ count
        (primaryGlobalFlatTree coords count ρ hρ) (.inl (.inl j)) _ rfl hp
      refine ⟨[],i,coords,rfl,by simp,h.1,by simp [primaryTreePreviousCuts],?_,?_⟩
      · exact List.mem_cons_of_mem _ h.2.1
      · intro hb
        exact List.mem_cons_of_mem _ (h.2.2 hb)
    · have heq : ((offset,false),(0,false))=p := Option.some.inj hj
      subst p
      simp at hp
    · change primaryGlobalLeafCode coords count ρ hρ (offset+1) j=some p at hj
      obtain ⟨pre,k,suffix,hcoords,hindex,hcount,hpre,hl,hu⟩ := ih (offset+1) j hj
      refine ⟨i::pre,k,suffix,by simp [hcoords],by simp only [List.length_cons]; omega,
        hcount,?_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl),?_⟩
      · intro a ha
        rw [primaryTreePreviousCuts_cons] at ha
        change a∈primaryTreeCut i 1 ρ hρ 0 false false::
          primaryTreeCut i (-1) ρ hρ 0 false false::
            (primaryGlobalFlatTree coords count ρ hρ).leafCuts j
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hpre a ha))
      · intro hb
        exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hu hb))

theorem primaryGlobalMain_support {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf) (p : PrimaryGlobalLabel)
    (hj : primaryGlobalLeafCode coords count ρ hρ 0 j=some p) (hp : p.2.2=true) :
    ∃ (pre : List (Fin d)) (i : Fin d) (suffix : List (Fin d)),
      coords=pre++i::suffix ∧ p.1.1=pre.length ∧ p.2.1≤count ∧
      ∀ ξ : Ambient d,
        (primaryGlobalFlatTree coords count ρ hρ).fromOne.program.evaluate.output ξ
          ((primaryGlobalFlatTree coords count ρ hρ).fromOne.leaves j)≠0 →
        (∀ k∈pre,|ξ k|<3/40-ρ+ρ/8) ∧
          3/40+(p.2.1:ℝ)+ρ-ρ/8<primaryLabelSign p.1.2*ξ i ∧
          (p.2.1<count →
            primaryLabelSign p.1.2*ξ i<3/40+(p.2.1:ℝ)+1-ρ+ρ/8) := by
  obtain ⟨pre,i,suffix,hcoords,hindex,hcount,hpre,hl,hu⟩ :=
    primaryGlobalMain_cuts coords count ρ hρ 0 j p hj hp
  refine ⟨pre,i,suffix,hcoords,by simpa using hindex,hcount,?_⟩
  intro ξ hw
  rw [FlatCutTree.fromOne_leaf_weight] at hw
  refine ⟨?_,flatSplitHigh_support (show 0<ρ/8 by positivity)
    (flatTree_path_factor_ne_zero _ ξ hw _ hl),?_⟩
  · intro k hk
    have hc := primaryTreePreviousCuts_mem pre k hk ρ hρ
    have hpos := flatSplitLow_support (show 0<ρ/8 by positivity)
      (flatTree_path_factor_ne_zero _ ξ hw _ (hpre _ hc.1))
    have hneg := flatSplitLow_support (show 0<ρ/8 by positivity)
      (flatTree_path_factor_ne_zero _ ξ hw _ (hpre _ hc.2))
    have hpos' : ξ k<3/40-ρ+ρ/8 := by
      simpa [primaryTreeCut,coordinateFlatPathCut,sub_eq_add_neg] using hpos
    have hneg' : -ξ k<3/40-ρ+ρ/8 := by
      simpa [primaryTreeCut,coordinateFlatPathCut,sub_eq_add_neg] using hneg
    exact abs_lt.mpr ⟨by linarith,hpos'⟩
  · intro hb
    have hh := flatSplitLow_support (show 0<ρ/8 by positivity)
      (flatTree_path_factor_ne_zero _ ξ hw _ (hu hb))
    simpa [primaryTreeCut,coordinateFlatPathCut,Nat.cast_add,Nat.cast_one,
      sub_eq_add_neg,add_assoc] using hh

theorem primaryGlobalCenter_cuts {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (offset : ℕ)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (hj : primaryGlobalLeafCode coords count ρ hρ offset j=none) :
    (primaryGlobalFlatTree coords count ρ hρ).leafCuts j=
      primaryTreePreviousCuts coords ρ hρ := by
  induction coords generalizing offset with
  | nil => cases j; rfl
  | cons i coords ih =>
    rcases j with (j | u) | ((j | u) | j)
    · cases hj
    · cases hj
    · cases hj
    · cases hj
    · change primaryGlobalLeafCode coords count ρ hρ (offset+1) j=none at hj
      change primaryTreeCut i 1 ρ hρ 0 false false::
        primaryTreeCut i (-1) ρ hρ 0 false false::
          (primaryGlobalFlatTree coords count ρ hρ).leafCuts j=_
      rw [ih (offset+1) j hj,primaryTreePreviousCuts_cons]

theorem primaryGlobalCenter_support {d : ℕ} (coords : List (Fin d)) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (hj : primaryGlobalLeafCode coords count ρ hρ 0 j=none)
    (ξ : Ambient d)
    (hw : (primaryGlobalFlatTree coords count ρ hρ).fromOne.program.evaluate.output ξ
      ((primaryGlobalFlatTree coords count ρ hρ).fromOne.leaves j)≠0) :
    ∀ k∈coords,|ξ k|<3/40-ρ+ρ/8 := by
  rw [FlatCutTree.fromOne_leaf_weight,primaryGlobalCenter_cuts coords count ρ hρ 0 j hj] at hw
  intro k hk
  have hc := primaryTreePreviousCuts_mem coords k hk ρ hρ
  have hpos := flatSplitLow_support (show 0<ρ/8 by positivity)
    (flatTree_path_factor_ne_zero _ ξ hw _ hc.1)
  have hneg := flatSplitLow_support (show 0<ρ/8 by positivity)
    (flatTree_path_factor_ne_zero _ ξ hw _ hc.2)
  have hpos' : ξ k<3/40-ρ+ρ/8 := by
    simpa [primaryTreeCut,coordinateFlatPathCut,sub_eq_add_neg] using hpos
  have hneg' : -ξ k<3/40-ρ+ρ/8 := by
    simpa [primaryTreeCut,coordinateFlatPathCut,sub_eq_add_neg] using hneg
  exact abs_lt.mpr ⟨by linarith,hpos'⟩

end HighDimPolya

end
end

/-! ## The all-shift majorant on a low prefix with a free active coordinate

Only preceding coordinates are boxed. The active coordinate remains
the Fourier slice, so its full Gaussian decay is retained.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem exists_primaryPrefixSliceCoordinates {N : ℕ}
    (pre : List (Fin (N+1))) (i : Fin (N+1)) (hnd : (pre++[i]).Nodup) :
    ∃ f : Fin pre.length → Fin N,Function.Injective f ∧
      ∀ k,coordinateComplement i (f k)=pre.get k := by
  have hi : i∉pre := by
    intro hk
    exact (List.nodup_append.mp hnd).2.2 i hk i (by simp) rfl
  have hpre : pre.Nodup := (List.nodup_append.mp hnd).1
  have hne (k : Fin pre.length) : pre.get k≠i := by
    intro h
    exact hi (h ▸ List.get_mem pre k)
  let f : Fin pre.length → Fin N :=
    fun k => (coordinateComplement_exists i (pre.get k) (hne k)).choose
  have hcoord (k : Fin pre.length) : coordinateComplement i (f k)=pre.get k :=
    (coordinateComplement_exists i (pre.get k) (hne k)).choose_spec
  refine ⟨f,?_,hcoord⟩
  intro j k h
  apply hpre.injective_get
  rw [← hcoord j,← hcoord k,h]

theorem angular_lowPrefix_fixedPowerSlice {N J : ℕ}
    (hretain : 4*(J+3)≤N+1) (M : ℕ) (pre : List (Fin (N+1)))
    (hlen : pre.length=J) (i : Fin (N+1)) (hnd : (pre++[i]).Nodup)
    (s : Ambient 1) :
    let Q := coordinateFrequencySplit i
    let F := fun y : Ambient N =>
      if ∀ k∈pre,|Q.symm (s,y) k|≤1/10 then
        fixedPowerShell M (‖Q.symm (s,y)‖^2-((N+1:ℕ):ℝ)/2) else 0
    Integrable F (angularFrequencyMeasure N) ∧
      (∫ y,F y ∂angularFrequencyMeasure N)≤
        angularSliceDensity (N+1)*fixedPowerShellMass M*
          Real.exp (-(J:ℝ)/2-(s 0)^2/2) := by
  dsimp only
  obtain ⟨f₀,hf₀,hcoord₀⟩ := exists_primaryPrefixSliceCoordinates pre i hnd
  let f : Fin J → Fin N := fun k => f₀ (Fin.cast hlen.symm k)
  have hf : Function.Injective f := hf₀.comp (Fin.cast_injective _)
  have hcoord (k : Fin J) :
      coordinateComplement i (f k)=pre.get (Fin.cast hlen.symm k) := hcoord₀ _
  obtain ⟨n,hn,rfl⟩ : ∃ n : ℕ,0<n ∧ N=n+J := by
    exact ⟨N-J,by omega,by omega⟩
  let Q := coordinateFrequencySplit i
  let S := {y : Ambient (n+J) | ∀ k∈pre,|Q.symm (s,y) k|≤1/10}
  have hS : MeasurableSet S := by
    simp only [S,Set.ofPred_forall]
    apply MeasurableSet.biInter (to_countable _)
    intro k hk
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hsel (y : Ambient (n+J)) (k : Fin J) :
      (retainedFrameSplit f hf y).1 k=Q.symm (s,y) (pre.get (Fin.cast hlen.symm k)) := by
    have hh := coordinateFrequencySplit_second i (Q.symm (s,y)) (f k)
    change (Q (Q.symm (s,y))).2 (f k)=Q.symm (s,y) (coordinateComplement i (f k)) at hh
    rw [Q.apply_symm_apply,hcoord k] at hh
    exact (retainedFrameSplit_fst f hf y k).trans hh
  have hbox (y : Ambient (n+J)) (hy : y∈S) :
      (retainedFrameSplit f hf y).1∈
        euclideanBox (fun _ => -(1/10:ℝ)) (fun _ => (1/10:ℝ)) := by
    constructor <;> intro k <;> rw [show (retainedFrameSplit f hf y).1 k=
      Q.symm (s,y) (pre.get (Fin.cast hlen.symm k)) from hsel y k]
    · exact (abs_le.mp (hy _ (List.get_mem pre _))).1
    · exact (abs_le.mp (hy _ (List.get_mem pre _))).2
  have hρ : 1/2≤retainedRadialRate ((((n+J)+1:ℕ):ℝ)/2) (J+1) := by
    have hd : (0:ℝ)<((n+J)+1:ℕ) := by positivity
    have he : retainedRadialRate ((((n+J)+1:ℕ):ℝ)/2) (J+1)=
        1-((J:ℝ)+3)/(((n+J)+1:ℕ):ℝ) := by
      unfold retainedRadialRate
      push_cast
      field_simp
      ring
    have hd' : 4*((J:ℝ)+3)≤((n+J)+1:ℕ) := by exact_mod_cast hretain
    have hh : ((J:ℝ)+3)/(((n+J)+1:ℕ):ℝ)≤1/2 := by
      apply (div_le_iff₀ hd).mpr
      nlinarith only [hd',Nat.cast_nonneg (α := ℝ) J]
    rw [he]
    linarith only [hh]
  have hm := angular_box_fixedPowerSlice hn M i s f hf
    (fun _ => -(1/10:ℝ)) (fun _ => (1/10:ℝ)) ((s 0)^2) hρ S hS hbox
    (fun y _ => le_add_of_nonneg_right (sq_nonneg ‖(retainedFrameSplit f hf y).1‖))
  let G := fun y : Ambient (n+J) =>
    fixedPowerShell M (‖Q.symm (s,y)‖^2-(((n+J)+1:ℕ):ℝ)/2)
  have he : (fun y => @ite ℝ (y∈S) (Classical.propDecidable _) (G y) 0) =
      (fun y => if ∀ k ∈ pre, |Q.symm (s,y) k| ≤ 1/10 then G y else 0) := by
    funext y
    exact ite_cond_congr rfl
  dsimp only at hm
  rw [he] at hm
  have hvol : (volume (euclideanBox (fun _ : Fin J => -(1/10:ℝ))
      (fun _ => (1/10:ℝ)))).toReal/Real.sqrt π^J≤
        Real.exp (-(J:ℝ)/2) := by
    rw [volume_euclideanBox,ENNReal.toReal_prod]
    norm_num only [sub_neg_eq_add,show (1/10:ℝ)+1/10=1/5 by norm_num,
      ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤1/5),
      Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    apply le_trans _ (fifth_pow_le_exp J)
    exact div_le_self (by positivity) (one_le_pow₀
      (Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])))
  refine ⟨hm.1,hm.2.trans ?_⟩
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvol (mul_nonneg
      (angularSliceDensity_nonneg (d := (n+J)+1) (by omega))
      (fixedPowerShellMass_nonneg M))) (Real.exp_pos (-(s 0)^2/4-(s 0)^2/4)).le
  apply hh.trans_eq
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem angular_lowPrefix_sourceShiftMajorant_slice {n K J : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ) (hR : R^2=(K:ℝ)/2)
    (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1) (hretain : 4*(J+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (pre : List (Fin ((n+K)+1))) (hlen : pre.length=J)
    (i : Fin ((n+K)+1)) (hnd : (pre++[i]).Nodup)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S) (s : Ambient 1) :
    let Q := coordinateFrequencySplit i
    let F := fun y : Ambient (n+K) =>
      if ∀ k∈pre,|Q.symm (s,y) k|≤1/10 then
        sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a (Q.symm (s,y)) else 0
    Integrable F (angularFrequencyMeasure (n+K)) ∧
      (∫ y,F y ∂angularFrequencyMeasure (n+K))≤
        angularSliceDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
          Real.exp (-(J:ℝ)/4-(s 0)^2/2) := by
  dsimp only
  let d := (n+K)+1
  let Q := coordinateFrequencySplit i
  let p : ℝ := (d:ℝ)/2
  let μ := angularFrequencyMeasure (n+K)
  let L := shiftMajorantLiftExponent t M
  let U := 8*((M:ℝ)+4)*S
  let w := fun k : Fin d => a k/S
  let q : ℝ := (J:ℝ)/4
  let B := fun y : Ambient (n+K) => ∀ k∈pre,|Q.symm (s,y) k|≤1/10
  let H := fun y : Ambient (n+K) => Real.exp (4*L*gradientLiftWeight R e (Q.symm (s,y)))*
    fixedPowerShell M (‖Q.symm (s,y)‖^2-p)
  let Z := fun k (y : Ambient (n+K)) =>
    Real.exp (U*|Q.symm (s,y) k|)*fixedPowerShell M (‖Q.symm (s,y)‖^2-p)
  let V := fun y : Ambient (n+K) => if B y then fixedPowerShell M (‖Q.symm (s,y)‖^2-p) else 0
  let F := fun y : Ambient (n+K) => if B y then sourceShiftMajorant p t R e M a (Q.symm (s,y)) else 0
  let G := fun y : Ambient (n+K) => shiftMajorantConstant t M*
    (2*Real.exp q*V y+Real.exp (-q)*(2*H y+∑ k,w k*Z k y))
  have hL : 0≤4*L := mul_nonneg (by norm_num) (shiftMajorantLiftExponent_nonneg _ _)
  have h16 : 16≤d := by dsimp [d]; nlinarith only [hd,hK]
  have hH := angular_actualLift_fixedPowerSlice hn hK (4*L) R M hL hR
    (by dsimp [L]; linarith only [hscale]) hd e he i s
  have hZ := fun k : Fin d => angular_coordinateExponentialSlice h16 U M i k s
  have hV := angular_lowPrefix_fixedPowerSlice hretain M pre hlen i hnd s
  have hZi : ∀ k,Integrable (fun y => w k*Z k y) μ := fun k => (hZ k).1.const_mul (w k)
  have hsumI := integrable_finsetSum Finset.univ (fun k _ => hZi k)
  have hGi : Integrable G μ := ((hV.1.const_mul (2*Real.exp q)).add
    (((hH.1.const_mul (2:ℝ)).add hsumI).const_mul (Real.exp (-q)))).const_mul _
  have hw : ∀ k,0≤w k := fun k => div_nonneg (ha k) hS.le
  have htotal : ∑ k,w k≤1 := by
    dsimp only [w]
    rw [← Finset.sum_div]
    exact (div_le_one hS).mpr hsum
  have hrest (y : Ambient (n+K)) : 0≤2*H y+∑ k,w k*Z k y := by
    have hH0 : 0≤H y := mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le
    have hZ0 : ∀ k,0≤Z k y := fun k => mul_nonneg (Real.exp_pos _).le (fixedPowerShell_pos _ _).le
    exact add_nonneg (mul_nonneg (by norm_num) hH0)
      (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (hZ0 k))
  have hFG (y : Ambient (n+K)) : F y≤G y := by
    dsimp only [F,G,V]
    by_cases hy : B y
    · rw [ite_eq_left hy,ite_eq_left hy]
      exact sourceShiftMajorant_balanced_bound p t R e M a ha S hS hsum q (Q.symm (s,y))
    · rw [ite_eq_right hy,ite_eq_right hy,mul_zero,zero_add]
      exact mul_nonneg (shiftMajorantConstant_nonneg _ _)
        (mul_nonneg (Real.exp_pos _).le (hrest y))
  have hB : MeasurableSet {y : Ambient (n+K) | B y} := by
    simp only [B,Set.ofPred_forall]
    apply MeasurableSet.biInter (to_countable _)
    intro k hk
    exact (isClosed_le (by fun_prop) continuous_const).measurableSet
  have hFi : Integrable F μ := hGi.mono'
    ((((continuous_sourceShiftMajorant p t R e M a ha).comp
      (Q.symm.continuous.comp (continuous_const.prodMk continuous_id))).measurable).ite
        hB measurable_const).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (show 0≤F y by
        dsimp only [F]; split
        · exact sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _
        · exact le_rfl)]
      exact hFG y)
  have hZmass : (∫ y : Ambient (n+K),∑ k,w k*Z k y ∂μ)≤
      angularSliceDensity d*coordinateExponentialSliceConstant U M*Real.exp (-(s 0)^2/2) := by
    rw [integral_finsetSum Finset.univ (fun k _ => hZi k)]
    simp only [integral_const_mul]
    have hh := Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      mul_le_mul_of_nonneg_left (hZ k).2 (hw k)
    rw [← Finset.sum_mul] at hh
    exact hh.trans (by
      have hm := mul_le_mul_of_nonneg_right htotal (mul_nonneg (mul_nonneg
        (angularSliceDensity_nonneg (d := d) (by dsimp [d]; omega))
        (coordinateExponentialSliceConstant_nonneg U M)) (Real.exp_pos (-(s 0)^2/2)).le)
      simpa only [one_mul] using hm)
  refine ⟨hFi,(integral_mono hFi hGi hFG).trans ?_⟩
  change (∫ y : Ambient (n+K),shiftMajorantConstant t M*
    (2*Real.exp q*V y+Real.exp (-q)*(2*H y+∑ k,w k*Z k y)) ∂μ)≤_
  rw [integral_const_mul,integral_add (f := fun y => 2*Real.exp q*V y)
    (g := fun y => Real.exp (-q)*(2*H y+∑ k,w k*Z k y))
    (hV.1.const_mul (2*Real.exp q))
    (((hH.1.const_mul (2:ℝ)).add hsumI).const_mul (Real.exp (-q))),
    integral_const_mul,integral_const_mul,integral_add (f := fun y => 2*H y)
      (g := fun y => ∑ k,w k*Z k y) (hH.1.const_mul (2:ℝ)) hsumI,integral_const_mul]
  have hh := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hV.2 (show 0≤2*Real.exp q by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hH.2 (by norm_num : (0:ℝ)≤2)) hZmass)
        (Real.exp_pos (-q)).le)) (shiftMajorantConstant_nonneg t M)
  apply hh.trans
  have he₁ : Real.exp q*Real.exp (-(J:ℝ)/2-(s 0)^2/2)=
      Real.exp (-(J:ℝ)/4-(s 0)^2/2) := by
    rw [← Real.exp_add]; congr 1; dsimp [q]; ring
  have he₂ : Real.exp (-q)*Real.exp (-(s 0)^2/2)=
      Real.exp (-(J:ℝ)/4-(s 0)^2/2) := by
    rw [← Real.exp_add]; congr 1; dsimp [q]; ring
  have heq : 2*Real.exp q*(angularSliceDensity d*fixedPowerShellMass M*
      Real.exp (-(J:ℝ)/2-(s 0)^2/2))+
        Real.exp (-q)*(2*(angularSliceDensity d*retainedFixedPowerSliceConstant (4*L) M*
          Real.exp (-(s 0)^2/2))+
            angularSliceDensity d*coordinateExponentialSliceConstant U M*Real.exp (-(s 0)^2/2))=
      angularSliceDensity d*(2*fixedPowerShellMass M+
        2*retainedFixedPowerSliceConstant (4*L) M+coordinateExponentialSliceConstant U M)*
          Real.exp (-(J:ℝ)/4-(s 0)^2/2) := by
    linear_combination (2*angularSliceDensity d*fixedPowerShellMass M)*he₁+
      (angularSliceDensity d*(2*retainedFixedPowerSliceConstant (4*L) M+
        coordinateExponentialSliceConstant U M))*he₂
  rw [heq]
  unfold primaryShiftMajorantSliceConstant
  dsimp only [L,U,d]
  rw [← mul_assoc,← mul_assoc,mul_comm (shiftMajorantConstant t M)
    (angularSliceDensity ((n+K)+1))]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (angularSliceDensity_nonneg (by omega))
  apply mul_le_mul_of_nonneg_left _ (shiftMajorantConstant_nonneg t M)
  nlinarith only [fixedPowerShellMass_nonneg M]

end HighDimPolya

end
end

/-! ## Whole masses with a low prefix and an active squared-radius bound

The estimate covers an unbounded ray as well as the center. No upper
endpoint is imposed on the active Fourier coordinate.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

lemma primaryOneGaussian_normalization (d : ℕ) :
    angularSliceDensity d*
      (∫ s : Ambient 1,Real.exp (-(s 0)^2/4) ∂angularFrequencyMeasure 1)=
        2*radialWeylDensity d := by
  have he := normalized_retainedGaussian_integral 1 (by norm_num : (0:ℝ)<1/4)
  have hp : (1/4:ℝ)^(-(1:ℝ)/2)=2 := by
    rw [show -(1:ℝ)/2=-(1/2:ℝ) by ring,Real.rpow_neg (by norm_num),
      ← Real.sqrt_eq_rpow]
    norm_num
  simp only [Nat.cast_one,pow_one] at he
  rw [hp] at he
  have hnorm (s : Ambient 1) : ‖s‖^2=(s 0)^2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_one]
  have hv : (∫ s : Ambient 1,Real.exp (-(s 0)^2/4))=2*Real.sqrt π := by
    have hh : (∫ s : Ambient 1,Real.exp (-(s 0)^2/4))/Real.sqrt π=2 := by
      convert he using 2
      congr 1
      funext s
      rw [hnorm]
      congr 1
      ring
    exact (div_eq_iff (by positivity : Real.sqrt π≠0)).mp hh
  rw [angularFrequencyMeasure,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]
  simp only [pow_one,smul_eq_mul]
  rw [hv]
  unfold angularSliceDensity
  field_simp

theorem primaryHalfRay_weight_mass {n K J b : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1) (hretain : 4*(J+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (pre : List (Fin ((n+K)+1))) (hlen : pre.length=J)
    (i : Fin ((n+K)+1)) (hnd : (pre++[i]).Nodup)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (w : Ambient ((n+K)+1) → ℝ) (hw : Measurable w) (hbound : ∀ ξ,‖w ξ‖≤1)
    (hsupport : ∀ ξ,w ξ≠0 → (∀ k∈pre,|ξ k|≤1/10) ∧ (b:ℝ)^2≤(ξ i)^2) :
    Integrable (fun ξ => w ξ^2*sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ)
      (angularFrequencyMeasure ((n+K)+1)) ∧
    (∫ ξ,w ξ^2*sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure ((n+K)+1))≤
      2*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
        Real.exp (-(J:ℝ)/4-(b:ℝ)^2/4) := by
  let d := (n+K)+1
  let Γ := sourceShiftMajorant ((d:ℝ)/2) t R e M a
  let μ := angularFrequencyMeasure d
  let Q := coordinateFrequencySplit i
  let F := fun ξ : Ambient d => w ξ^2*Γ ξ
  let C := angularSliceDensity d*primaryShiftMajorantSliceConstant t M S*
    Real.exp (-(J:ℝ)/4-(b:ℝ)^2/4)
  let G := fun s : Ambient 1 => C*Real.exp (-(s 0)^2/4)
  have hC : 0≤C := by
    dsimp [C,d]
    exact mul_nonneg (mul_nonneg (angularSliceDensity_nonneg (by omega))
      (primaryShiftMajorantSliceConstant_nonneg t M S)) (Real.exp_pos _).le
  have hΓ := (angular_sourceShiftMajorant_mass hK t R M hR hscale
    (by nlinarith only [hd]) e he a ha S hS hsum).1
  have hΓ0 (ξ : Ambient d) : 0≤Γ ξ := sourceShiftMajorant_nonneg _ _ _ _ _ _ ha _
  have hw2 (ξ : Ambient d) : w ξ^2≤1 := by
    have hh := pow_le_pow_left₀ (norm_nonneg _) (hbound ξ) 2
    simpa only [Real.norm_eq_abs,sq_abs,one_pow] using hh
  have hF0 (ξ : Ambient d) : 0≤F ξ := mul_nonneg (sq_nonneg _) (hΓ0 ξ)
  have hFΓ (ξ : Ambient d) : F ξ≤Γ ξ := mul_le_of_le_one_left (hΓ0 ξ) (hw2 ξ)
  have hFi : Integrable F μ := hΓ.mono'
    ((hw.pow_const 2).mul (continuous_sourceShiftMajorant _ _ _ _ _ _ ha).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by
      rw [Real.norm_of_nonneg (hF0 ξ)]
      exact hFΓ ξ)
  have hfixed (s : Ambient 1) (y : Ambient (n+K)) : Q.symm (s,y) i=s 0 := by
    have hh := coordinateFrequencySplit_first i (Q.symm (s,y))
    change (Q (Q.symm (s,y))).1 0=Q.symm (s,y) i at hh
    rw [Q.apply_symm_apply] at hh
    exact hh.symm
  have hslice (s : Ambient 1) :
      Integrable (fun y => F (Q.symm (s,y))) (angularFrequencyMeasure (n+K)) ∧
        (∫ y,F (Q.symm (s,y)) ∂angularFrequencyMeasure (n+K))≤G s := by
    let B := fun y : Ambient (n+K) =>
      if ∀ k∈pre,|Q.symm (s,y) k|≤1/10 then Γ (Q.symm (s,y)) else 0
    have hB := angular_lowPrefix_sourceShiftMajorant_slice hn hK t R M hR hscale hd
      hretain e he pre hlen i hnd a ha S hS hsum s
    have hFB (y : Ambient (n+K)) : F (Q.symm (s,y))≤B y := by
      by_cases hz : w (Q.symm (s,y))=0
      · dsimp only [F,B]
        rw [hz,zero_pow (by decide : 2≠0),zero_mul]
        split
        · exact hΓ0 _
        · exact le_rfl
      · dsimp only [B]
        rw [ite_eq_left (hsupport _ hz).1]
        exact hFΓ _
    have hsi : Integrable (fun y => F (Q.symm (s,y))) (angularFrequencyMeasure (n+K)) :=
      hB.1.mono'
        (((hw.comp (Q.symm.continuous.comp
          (continuous_const.prodMk continuous_id)).measurable).pow_const 2).mul
          ((continuous_sourceShiftMajorant _ _ _ _ _ _ ha).comp
            (Q.symm.continuous.comp (continuous_const.prodMk continuous_id))).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_of_nonneg (hF0 _)]
          exact hFB y)
    refine ⟨hsi,?_⟩
    by_cases hs : (b:ℝ)^2≤(s 0)^2
    · have hh := (integral_mono hsi hB.1 hFB).trans hB.2
      apply hh.trans
      have hex : -(J:ℝ)/4-(s 0)^2/2≤
          (-(J:ℝ)/4-(b:ℝ)^2/4)+(-(s 0)^2/4) := by linarith only [hs]
      have hm := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex)
        (mul_nonneg (angularSliceDensity_nonneg (d := d) (by dsimp [d]; omega))
          (primaryShiftMajorantSliceConstant_nonneg t M S))
      convert hm using 1
      dsimp [G,C,d]
      rw [Real.exp_add]
      ring
    · have hz (y : Ambient (n+K)) : w (Q.symm (s,y))=0 := by
        by_contra h
        have hh := (hsupport _ h).2
        rw [hfixed] at hh
        exact hs hh
      simp only [F,hz,zero_pow (by decide : 2≠0),zero_mul,integral_zero]
      exact mul_nonneg hC (Real.exp_pos _).le
  have hGi : Integrable G (angularFrequencyMeasure 1) := by
    have hi := integrable_angular_gaussian (d := 1) (by norm_num : (0:ℝ)<1/4)
    have hi' : Integrable (fun s : Ambient 1 => Real.exp (-(s 0)^2/4))
        (angularFrequencyMeasure 1) := by
      convert hi using 1
      ext s
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_one]
      congr 1
      ring
    exact hi'.const_mul C
  let Qm := Q.toHomeomorph.toMeasurableEquiv
  have hQi := ((coordinateFrequencySplit_measurePreserving i).symm Qm).integrable_comp_of_integrable hFi
  refine ⟨hFi,?_⟩
  rw [integral_coordinateFrequencySplit i F hFi]
  apply (integral_mono hQi.integral_prod_left hGi (fun s => (hslice s).2)).trans_eq
  change (∫ s : Ambient 1,C*Real.exp (-(s 0)^2/4) ∂angularFrequencyMeasure 1)=_
  rw [integral_const_mul]
  dsimp only [C]
  calc
    _ = (angularSliceDensity d*(∫ s : Ambient 1,Real.exp (-(s 0)^2/4)
          ∂angularFrequencyMeasure 1))*primaryShiftMajorantSliceConstant t M S*
            Real.exp (-(J:ℝ)/4-(b:ℝ)^2/4) := by ring
    _ = _ := by rw [primaryOneGaussian_normalization]

end HighDimPolya

end
end

/-! ## Capped whole masses of every primary output

Main bands and terminal rays retain the same active lower cut. The
center retains a prefix of its actual low cuts. Coordinates omitted
from estimates remain in the original program and original weight.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem primaryCappedHalfRay_weight_mass {n K b q : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1) (hretain : 4*(q+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (pre : List (Fin ((n+K)+1))) (i : Fin ((n+K)+1))
    (hnd : (pre++[i]).Nodup) (hq : q≤pre.length)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (w : Ambient ((n+K)+1) → ℝ) (hw : Measurable w) (hbound : ∀ ξ,‖w ξ‖≤1)
    (hsupport : ∀ ξ,w ξ≠0 → (∀ k∈pre,|ξ k|≤1/10) ∧ (b:ℝ)^2≤(ξ i)^2) :
    (∫ ξ,w ξ^2*sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure ((n+K)+1))≤
      2*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
        Real.exp (-(q:ℝ)/4-(b:ℝ)^2/4) := by
  let pre' := pre.take q
  have hlen : pre'.length=q := by simp only [pre',List.length_take,min_eq_left hq]
  have hnd' : (pre'++[i]).Nodup := hnd.sublist
    (List.Sublist.append (List.take_sublist q pre) (List.Sublist.refl [i]))
  exact (primaryHalfRay_weight_mass (b := b) hn hK t R M hR hscale hd hretain
    e he pre' hlen i hnd' a ha S hS hsum w hw hbound
    (fun ξ hξ => ⟨fun k hk => (hsupport ξ hξ).1 k (List.mem_of_mem_take hk),
      (hsupport ξ hξ).2⟩)).2

theorem primaryGlobalMain_capped_mass {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf) (p : PrimaryGlobalLabel)
    (hj : primaryGlobalLeafCode coords count ρ hρ 0 j=some p) (hp : p.2.2=true) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    (∫ ξ,(T.fromOne.program.evaluate.output ξ (T.fromOne.leaves j))^2*
      sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure ((n+K)+1))≤
      2*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
        Real.exp (-((min p.1.1 (primaryRetainedPrefixCap ((n+K)+1)) : ℕ):ℝ)/4-(p.2.1:ℝ)^2/4) := by
  dsimp only
  let T := primaryGlobalFlatTree coords count ρ hρ
  obtain ⟨pre,i,suffix,hcoords,hindex,hcount,hsupport⟩ :=
    primaryGlobalMain_support coords count ρ hρ j p hj hp
  have hnd' : (pre++[i]).Nodup := (hcoords ▸ hnd).sublist
    (List.Sublist.append (List.Sublist.refl pre)
      (List.Sublist.cons_cons i (List.nil_sublist suffix)))
  have hcap := primaryRetainedPrefixCap_safe (show 12≤(n+K)+1 by nlinarith only [hd,hK])
  apply primaryCappedHalfRay_weight_mass (b := p.2.1)
    (q := min p.1.1 (primaryRetainedPrefixCap ((n+K)+1))) hn hK t R M hR hscale hd
    (by omega) e he pre i hnd' (by omega) a ha S hS hsum
    (fun ξ => T.fromOne.program.evaluate.output ξ (T.fromOne.leaves j))
    (T.fromOne.program.evaluate.output_measurable _)
    (fun ξ => by
      rw [Real.norm_of_nonneg (T.fromOne.program.evaluate.output_bounds ξ _).1]
      exact (T.fromOne.program.evaluate.output_bounds ξ _).2)
  intro ξ hξ
  have hh := hsupport ξ hξ
  refine ⟨fun k hk => by linarith only [hh.1 k hk,hρ],?_⟩
  have hb : (0:ℝ)≤p.2.1 := Nat.cast_nonneg _
  rcases primaryLabelSign_cases p.1.2 with hs | hs
  · rw [hs,one_mul] at hh
    nlinarith only [hh.2.1,hρ,hb]
  · rw [hs,neg_one_mul] at hh
    nlinarith only [hh.2.1,hρ,hb]

theorem primaryGlobalCenter_prefix_mass {n K q : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1) (hretain : 4*(q+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hq : q<coords.length)
    (count : ℕ) (ρ : ℝ) (hρ : 0<ρ)
    (j : (primaryGlobalFlatTree coords count ρ hρ).Leaf)
    (hj : primaryGlobalLeafCode coords count ρ hρ 0 j=none) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    (∫ ξ,(T.fromOne.program.evaluate.output ξ (T.fromOne.leaves j))^2*
      sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure ((n+K)+1))≤
      2*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
        Real.exp (-(q:ℝ)/4) := by
  dsimp only
  let T := primaryGlobalFlatTree coords count ρ hρ
  let pre := coords.take q
  let i := coords[q]
  have hcoords : coords=pre++i::coords.drop (q+1) :=
    (List.take_append_drop q coords).symm.trans (by rw [List.drop_eq_getElem_cons hq])
  have hnd' : (pre++[i]).Nodup := (hcoords ▸ hnd).sublist
    (List.Sublist.append (List.Sublist.refl pre)
      (List.Sublist.cons_cons i (List.nil_sublist _)))
  have hlen : pre.length=q := by simp only [pre,List.length_take,min_eq_left hq.le]
  have hm := primaryHalfRay_weight_mass (b := 0) hn hK t R M hR hscale hd hretain
    e he pre hlen i hnd' a ha S hS hsum
    (fun ξ => T.fromOne.program.evaluate.output ξ (T.fromOne.leaves j))
    (T.fromOne.program.evaluate.output_measurable _)
    (fun ξ => by
      rw [Real.norm_of_nonneg (T.fromOne.program.evaluate.output_bounds ξ _).1]
      exact (T.fromOne.program.evaluate.output_bounds ξ _).2)
    (fun ξ hξ => ⟨fun k hk => by
      have hh := primaryGlobalCenter_support coords count ρ hρ j hj ξ hξ k
        (List.mem_of_mem_take hk)
      linarith only [hh,hρ],by norm_num; exact sq_nonneg _⟩)
  simpa only [Nat.cast_zero,zero_pow (by decide : 2≠0),zero_div,sub_zero] using hm.2

theorem primaryGlobalOutputLabel_capped_mass {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (count : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (i : FlatPartitionIndex (primaryGlobalFlatTree coords count ρ hρ).fromOne.length)
    (p : PrimaryGlobalLabel) (hi : primaryGlobalOutputLabel coords count ρ hρ i=some p) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    (∫ ξ,(T.fromOne.program.evaluate.output ξ i)^2*
      sourceShiftMajorant ((((n+K)+1:ℕ):ℝ)/2) t R e M a ξ
      ∂angularFrequencyMeasure ((n+K)+1))≤
      2*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S*
        Real.exp (-((min p.1.1 (primaryRetainedPrefixCap ((n+K)+1)) : ℕ):ℝ)/4-(p.2.1:ℝ)^2/8) := by
  let T := primaryGlobalFlatTree coords count ρ hρ
  obtain ⟨j,rfl⟩ := T.fromOne_leaves_bijective.2 i
  have heq : (primaryGlobalFlatTree coords count ρ hρ).outputEquiv.symm
      (T.fromOne.leaves j)=j :=
    (primaryGlobalFlatTree coords count ρ hρ).outputEquiv.symm_apply_apply j
  have hj : primaryGlobalLeafCode coords count ρ hρ 0 j=some p := by
    simpa only [primaryGlobalOutputLabel,heq] using hi
  cases hb : p.2.2 with
  | false =>
    apply (primaryGlobalBuffer_capped_mass hn hK t R M hR hscale hd e he a ha S hS hsum
      coords hnd count ρ hρ hρ' j p hj hb).trans
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hρ'] : 3*ρ≤2)
        (radialWeylDensity_pos (d := (n+K)+1) (by omega)).le)
      (primaryShiftMajorantSliceConstant_nonneg t M S)
    exact mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le
  | true =>
    apply (primaryGlobalMain_capped_mass hn hK t R M hR hscale hd e he a ha S hS hsum
      coords hnd count ρ hρ j p hj hb).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      nlinarith only [sq_nonneg (p.2.1:ℝ)]))
    exact mul_nonneg (mul_nonneg (by norm_num)
      (radialWeylDensity_pos (d := (n+K)+1) (by omega)).le)
      (primaryShiftMajorantSliceConstant_nonneg t M S)

end HighDimPolya

end
end

/-! ## Summation with a dimension-safe retained prefix

The omitted-coordinate cost is explicit. It is uniform in the number
of ray cuts and tends to zero, even with fixed polynomial weights.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Filter
open scoped Real Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def primaryGaussianPolynomialMass (c : ℝ) (A : ℕ) : ℝ :=
  ∑' n : ℕ,(1+(n:ℝ))^A*Real.exp (-c*(n:ℝ)^2)

lemma summable_primaryGaussianPolynomial {c : ℝ} (hc : 0<c) (A : ℕ) :
    Summable (fun n : ℕ => (1+(n:ℝ))^A*Real.exp (-c*(n:ℝ)^2)) := by
  apply (summable_primaryPolynomialCoordinate hc A).of_nonneg_of_le (fun _ => by positivity)
  intro n
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hn : (n:ℝ)≤(n:ℝ)^2 := by exact_mod_cast (show n≤n^2 by nlinarith)
  nlinarith

lemma primaryGaussianPolynomialMass_nonneg (c : ℝ) (A : ℕ) :
    0≤primaryGaussianPolynomialMass c A := tsum_nonneg (fun _ => by positivity)

def primaryCappedPolynomialLabelMass (c : ℝ) (A cap j n : ℕ) : ℝ :=
  (1+(j:ℝ)+(n:ℝ))^A*Real.exp (-c*((min j cap:ℕ):ℝ)-c*(n:ℝ)^2)

lemma primaryCappedPolynomialLabelMass_nonneg (c : ℝ) (A cap j n : ℕ) :
    0≤primaryCappedPolynomialLabelMass c A cap j n := by
  unfold primaryCappedPolynomialLabelMass
  positivity

lemma primaryCappedPolynomialLabelMass_le {c : ℝ} (_hc : 0<c) (A cap j n : ℕ) :
    primaryCappedPolynomialLabelMass c A cap j n≤
      primaryPolynomialLabelMass c A j n+
        Real.exp (-c*(cap:ℝ))*(1+(j:ℝ))^A*
          ((1+(n:ℝ))^A*Real.exp (-c*(n:ℝ)^2)) := by
  by_cases hj : j≤cap
  · simp only [primaryCappedPolynomialLabelMass,min_eq_left hj]
    exact le_add_of_nonneg_right (by positivity)
  · have hcap : cap≤j := by omega
    have hp : (1+(j:ℝ)+(n:ℝ))^A≤((1+(j:ℝ))*(1+(n:ℝ)))^A := by
      apply pow_le_pow_left₀ (by positivity)
      nlinarith [mul_nonneg (Nat.cast_nonneg j : (0:ℝ)≤j) (Nat.cast_nonneg n : (0:ℝ)≤n)]
    unfold primaryCappedPolynomialLabelMass
    rw [min_eq_right hcap]
    have hh := mul_le_mul_of_nonneg_right hp (Real.exp_pos (-c*(cap:ℝ)-c*(n:ℝ)^2)).le
    apply hh.trans
    have heq : ((1+(j:ℝ))*(1+(n:ℝ)))^A*Real.exp (-c*(cap:ℝ)-c*(n:ℝ)^2)=
        Real.exp (-c*(cap:ℝ))*(1+(j:ℝ))^A*
          ((1+(n:ℝ))^A*Real.exp (-c*(n:ℝ)^2)) := by
      rw [mul_pow,show -c*(cap:ℝ)-c*(n:ℝ)^2=(-c*(cap:ℝ))+(-c*(n:ℝ)^2) by ring,
        Real.exp_add]
      ring
    rw [heq]
    exact le_add_of_nonneg_left (primaryPolynomialLabelMass_nonneg c A j n)

theorem primaryCappedPolynomial_rectangle_le {c : ℝ} (hc : 0<c) (A cap D count : ℕ) :
    (∑ j ∈ Finset.range D,∑ n ∈ Finset.range (count+1),
      primaryCappedPolynomialLabelMass c A cap j n)≤
      primaryPolynomialTotalMass c A+
        (D:ℝ)*(1+(D:ℝ))^A*Real.exp (-c*(cap:ℝ))*primaryGaussianPolynomialMass c A := by
  have hh := Finset.sum_le_sum (s := Finset.range D) fun j _ =>
    Finset.sum_le_sum (s := Finset.range (count+1)) fun n _ =>
      primaryCappedPolynomialLabelMass_le hc A cap j n
  simp only [Finset.sum_add_distrib] at hh
  apply hh.trans
  apply add_le_add (primaryPolynomialLabelMass_rectangle_le hc A D count)
  have hn := (summable_primaryGaussianPolynomial hc A).sum_le_tsum (Finset.range (count+1))
    (fun n _ => by positivity)
  have hterm (j : ℕ) (hj : j∈Finset.range D) :
      (∑ n ∈ Finset.range (count+1),
        Real.exp (-c*(cap:ℝ))*(1+(j:ℝ))^A*
          ((1+(n:ℝ))^A*Real.exp (-c*(n:ℝ)^2)))≤
        Real.exp (-c*(cap:ℝ))*(1+(D:ℝ))^A*primaryGaussianPolynomialMass c A := by
    rw [← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left hn (by positivity)).trans
    apply mul_le_mul_of_nonneg_right _ (primaryGaussianPolynomialMass_nonneg c A)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply pow_le_pow_left₀ (by positivity)
    have hj' : (j:ℝ)≤D := by exact_mod_cast (Finset.mem_range.mp hj).le
    linarith only [hj']
  have hs := Finset.sum_le_sum hterm
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  exact hs.trans_eq (by ring)

def primaryCappedPolynomialDimensionError (c : ℝ) (A d : ℕ) : ℝ :=
  (d:ℝ)*(1+(d:ℝ))^A*Real.exp (-c*(primaryRetainedPrefixCap d:ℝ))

lemma primaryRetainedPrefixCap_linear {d : ℕ} (hd : 32≤d) :
    (d:ℝ)/8≤primaryRetainedPrefixCap d := by
  have hh : d≤8*primaryRetainedPrefixCap d := by
    unfold primaryRetainedPrefixCap
    omega
  have hh' : (d:ℝ)≤8*(primaryRetainedPrefixCap d:ℝ) := by exact_mod_cast hh
  linarith

theorem primaryCappedPolynomialDimensionError_tendsto {c : ℝ} (hc : 0<c) (A : ℕ) :
    Tendsto (primaryCappedPolynomialDimensionError c A) atTop (𝓝 0) := by
  let G := fun d : ℕ => (1+(d:ℝ))^(A+1)*Real.exp (-(c/8)*(d:ℝ))
  have hs : Summable G := summable_primaryPolynomialCoordinate (by positivity : 0<c/8) (A+1)
  have hG := hs.tendsto_atTop_zero
  apply squeeze_zero' (Eventually.of_forall fun d => by
    dsimp [primaryCappedPolynomialDimensionError]
    positivity) _ hG
  filter_upwards [eventually_ge_atTop 32] with d hd
  have he : Real.exp (-c*(primaryRetainedPrefixCap d:ℝ))≤Real.exp (-(c/8)*(d:ℝ)) := by
    apply Real.exp_le_exp.mpr
    nlinarith only [primaryRetainedPrefixCap_linear hd,hc]
  have hp : (d:ℝ)*(1+(d:ℝ))^A≤(1+(d:ℝ))^(A+1) := by
    rw [pow_succ]
    nlinarith only [pow_nonneg (by positivity : (0:ℝ)≤1+(d:ℝ)) A]
  exact mul_le_mul hp he (Real.exp_pos _).le (by positivity)

def primaryCappedPolynomialRowMass (c : ℝ) (A cap : ℕ) :
    Option PrimaryGlobalLabel → ℝ
  | none => 0
  | some p => primaryCappedPolynomialLabelMass c A cap p.1.1 p.2.1

theorem primaryGlobalOutputLabel_capped_weighted_bound {d : ℕ}
    (coords : List (Fin d)) (hD : coords.length≤d) (count A : ℕ)
    (ρ : ℝ) (hρ : 0<ρ) {c : ℝ} (hc : 0<c) :
    (∑ i,primaryCappedPolynomialRowMass c A (primaryRetainedPrefixCap d)
      (primaryGlobalOutputLabel coords count ρ hρ i))≤
      4*(primaryPolynomialTotalMass c A+
        primaryCappedPolynomialDimensionError c A d*primaryGaussianPolynomialMass c A) := by
  rw [primaryGlobalOutputLabel_sum coords count ρ hρ
    (primaryCappedPolynomialRowMass c A (primaryRetainedPrefixCap d))]
  simp only [primaryCappedPolynomialRowMass,zero_add,primaryGlobalLabelSum,Finset.sum_add_distrib]
  have heq : (∑ j ∈ Finset.range coords.length,
      ∑ n ∈ Finset.range (count+1),
        primaryCappedPolynomialLabelMass c A (primaryRetainedPrefixCap d) j n)+
      (∑ j ∈ Finset.range coords.length,∑ n ∈ Finset.range (count+1),
        primaryCappedPolynomialLabelMass c A (primaryRetainedPrefixCap d) j n)+
      ((∑ j ∈ Finset.range coords.length,∑ n ∈ Finset.range (count+1),
        primaryCappedPolynomialLabelMass c A (primaryRetainedPrefixCap d) j n)+
       (∑ j ∈ Finset.range coords.length,∑ n ∈ Finset.range (count+1),
        primaryCappedPolynomialLabelMass c A (primaryRetainedPrefixCap d) j n))=
      4*(∑ j ∈ Finset.range coords.length,∑ n ∈ Finset.range (count+1),
        primaryCappedPolynomialLabelMass c A (primaryRetainedPrefixCap d) j n) := by ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤4)
  apply (primaryCappedPolynomial_rectangle_le hc A (primaryRetainedPrefixCap d)
    coords.length count).trans
  apply add_le_add (le_refl _)
  unfold primaryCappedPolynomialDimensionError
  apply mul_le_mul_of_nonneg_right _ (primaryGaussianPolynomialMass_nonneg c A)
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  apply mul_le_mul (by exact_mod_cast hD) _ (by positivity) (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  have hh : (coords.length:ℝ)≤d := by exact_mod_cast hD
  linarith only [hh]

end HighDimPolya

end
end

/-! ## Polynomial-weighted sums of output square-root masses

The center is retained in the sum. The coefficient is the one needed
by the rough signed block factorization, not a count of labels.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def FlatPartitionSystem.sourceOutputMass {d K : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (P : FlatPartitionSystem d ι)
    (t R : ℝ) (M : ℕ) (e : Fin K → Fin d) (a : Fin d → ℝ) (i : ι) : ℝ :=
  ∫ ξ,(P.output ξ i)^2*sourceShiftMajorant ((d:ℝ)/2) t R e M a ξ
    ∂angularFrequencyMeasure d

lemma FlatPartitionSystem.sourceOutputMass_nonneg {d K : ℕ} {ι : Type*}
    [Fintype ι] [DecidableEq ι] (P : FlatPartitionSystem d ι)
    (t R : ℝ) (M : ℕ) (e : Fin K → Fin d) (a : Fin d → ℝ)
    (ha : ∀ k,0≤a k) (i : ι) : 0≤P.sourceOutputMass t R M e a i :=
  integral_nonneg (fun ξ => mul_nonneg (sq_nonneg _)
    (sourceShiftMajorant_nonneg _ _ _ _ _ _ ha ξ))

lemma primarySqrtMass_exp_le {x B q : ℝ} (hB : 0≤B)
    (hx : x≤B*Real.exp (-2*q)) :
    Real.sqrt x≤Real.sqrt B*Real.exp (-q) := by
  apply (Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)).mpr
  rw [mul_pow,Real.sq_sqrt hB]
  have he : Real.exp (-q)^2=Real.exp (-2*q) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    ring
  rwa [he]

def primaryGlobalLengthCost (D A : ℕ) : Option PrimaryGlobalLabel → ℝ
  | none => (1+(D:ℝ))^A
  | some p => (1+(p.1.1:ℝ)+(p.2.1:ℝ))^A

lemma primaryGlobalLengthCost_nonneg (D A : ℕ) (p : Option PrimaryGlobalLabel) :
    0≤primaryGlobalLengthCost D A p := by
  cases p <;> dsimp [primaryGlobalLengthCost] <;> positivity

def primaryGlobalMassSumBound (A d : ℕ) : ℝ :=
  (1+(d:ℝ))^A*Real.exp (-(primaryRetainedPrefixCap d:ℝ)/16)+
    4*(primaryPolynomialTotalMass (1/16) A+
      primaryCappedPolynomialDimensionError (1/16) A d*primaryGaussianPolynomialMass (1/16) A)

theorem primaryGlobalActualOutput_sqrt_mass_sum {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hD : coords.length=(n+K)+1)
    (count A : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    (∑ i,primaryGlobalLengthCost ((n+K)+1) A (primaryGlobalOutputLabel coords count ρ hρ i)*
      Real.sqrt (T.fromOne.program.evaluate.sourceOutputMass t R M e a i))≤
      Real.sqrt (2*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
        primaryGlobalMassSumBound A ((n+K)+1) := by
  dsimp only
  let d := (n+K)+1
  let T := primaryGlobalFlatTree coords count ρ hρ
  let B := 2*radialWeylDensity d*primaryShiftMajorantSliceConstant t M S
  let cap := primaryRetainedPrefixCap d
  let F := fun p : Option PrimaryGlobalLabel =>
    match p with
    | none => (1+(d:ℝ))^A*Real.exp (-(cap:ℝ)/16)
    | some p => primaryCappedPolynomialLabelMass (1/16) A cap p.1.1 p.2.1
  have hB : 0≤B := mul_nonneg (mul_nonneg (by norm_num)
    (radialWeylDensity_pos (d := d) (by dsimp [d]; omega)).le)
    (primaryShiftMajorantSliceConstant_nonneg t M S)
  have hcap := primaryRetainedPrefixCap_safe (show 12≤d by dsimp [d]; nlinarith only [hd,hK])
  have hrow (i : FlatPartitionIndex T.fromOne.length) :
      primaryGlobalLengthCost d A (primaryGlobalOutputLabel coords count ρ hρ i)*
        Real.sqrt (T.fromOne.program.evaluate.sourceOutputMass t R M e a i)≤
          Real.sqrt B*F (primaryGlobalOutputLabel coords count ρ hρ i) := by
    cases hi : primaryGlobalOutputLabel coords count ρ hρ i with
    | none =>
      obtain ⟨j,rfl⟩ := T.fromOne_leaves_bijective.2 i
      have heq : (primaryGlobalFlatTree coords count ρ hρ).outputEquiv.symm
          (T.fromOne.leaves j)=j :=
        (primaryGlobalFlatTree coords count ρ hρ).outputEquiv.symm_apply_apply j
      have hj : primaryGlobalLeafCode coords count ρ hρ 0 j=none := by
        simpa only [primaryGlobalOutputLabel,heq] using hi
      have hm := primaryGlobalCenter_prefix_mass (q := cap) hn hK t R M hR hscale hd hcap
        e he a ha S hS hsum coords hnd (by dsimp [cap,d] at *; unfold primaryRetainedPrefixCap; omega)
        count ρ hρ j hj
      have hm' : T.fromOne.program.evaluate.sourceOutputMass t R M e a (T.fromOne.leaves j)≤
          B*Real.exp (-2*((cap:ℝ)/16)) := by
        apply hm.trans
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
        have hc : (0:ℝ)≤cap := Nat.cast_nonneg _
        linarith
      have hsqrt := primarySqrtMass_exp_le hB hm'
      have hh := mul_le_mul_of_nonneg_left hsqrt
        (show 0≤(1+(d:ℝ))^A by positivity)
      simpa only [hi,F,primaryGlobalLengthCost] using hh.trans_eq (by ring_nf)
    | some p =>
      have hm := primaryGlobalOutputLabel_capped_mass hn hK t R M hR hscale hd e he a ha S
        hS hsum coords hnd count ρ hρ hρ' i p hi
      have hm' : T.fromOne.program.evaluate.sourceOutputMass t R M e a i≤
          B*Real.exp (-2*((min p.1.1 cap:ℕ):ℝ)/16-2*(p.2.1:ℝ)^2/16) := by
        apply hm.trans
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
        have hc : (0:ℝ)≤(min p.1.1 cap:ℕ) := Nat.cast_nonneg _
        linarith only [hc]
      have hsqrt := primarySqrtMass_exp_le (q := ((min p.1.1 cap:ℕ):ℝ)/16+(p.2.1:ℝ)^2/16)
        hB (hm'.trans_eq (by congr 2; ring))
      have hh := mul_le_mul_of_nonneg_left hsqrt
        (show 0≤(1+(p.1.1:ℝ)+(p.2.1:ℝ))^A by positivity)
      have hex : -(((min p.1.1 cap:ℕ):ℝ)/16+(p.2.1:ℝ)^2/16)=
          -(1/16:ℝ)*((min p.1.1 cap:ℕ):ℝ)-(1/16:ℝ)*(p.2.1:ℝ)^2 := by ring
      rw [hex] at hh
      simpa only [hi,F,primaryGlobalLengthCost,primaryCappedPolynomialLabelMass] using
        hh.trans_eq (by ring)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  rw [← Finset.mul_sum] at hs
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg B)
  rw [primaryGlobalOutputLabel_sum coords count ρ hρ F]
  have hf : ∀ p,F (some p)=primaryCappedPolynomialRowMass (1/16) A cap (some p) := fun _ => rfl
  simp only [hf]
  have hlabels := primaryGlobalOutputLabel_capped_weighted_bound coords (by omega) count A
    ρ hρ (by norm_num : (0:ℝ)<1/16)
  rw [primaryGlobalOutputLabel_sum coords count ρ hρ
    (primaryCappedPolynomialRowMass (1/16) A cap)] at hlabels
  simp only [primaryCappedPolynomialRowMass,zero_add] at hlabels
  exact add_le_add (le_refl _) hlabels

end HighDimPolya

end
end

/-! ## Buffer square-root masses retain the small width factor -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def primaryBufferLengthCost (D A : ℕ) : Option PrimaryGlobalLabel → ℝ
  | none => 0
  | some p => if p.2.2=false then primaryGlobalLengthCost D A (some p) else 0

lemma primaryBufferLengthCost_nonneg (D A : ℕ) (p : Option PrimaryGlobalLabel) :
    0≤primaryBufferLengthCost D A p := by
  cases p <;> simp only [primaryBufferLengthCost]
  · exact le_rfl
  · split
    · exact primaryGlobalLengthCost_nonneg _ _ _
    · exact le_rfl

def primaryGlobalCappedSumBound (A d : ℕ) : ℝ :=
  4*(primaryPolynomialTotalMass (1/16) A+
    primaryCappedPolynomialDimensionError (1/16) A d*primaryGaussianPolynomialMass (1/16) A)

theorem primaryGlobalActualBuffer_sqrt_mass_sum {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hD : coords.length≤(n+K)+1)
    (count A : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    (∑ i,primaryBufferLengthCost ((n+K)+1) A (primaryGlobalOutputLabel coords count ρ hρ i)*
      Real.sqrt (T.fromOne.program.evaluate.sourceOutputMass t R M e a i))≤
      Real.sqrt (3*ρ*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
        primaryGlobalCappedSumBound A ((n+K)+1) := by
  dsimp only
  let d := (n+K)+1
  let T := primaryGlobalFlatTree coords count ρ hρ
  let B := 3*ρ*radialWeylDensity d*primaryShiftMajorantSliceConstant t M S
  let cap := primaryRetainedPrefixCap d
  let F := primaryCappedPolynomialRowMass (1/16) A cap
  have hB : 0≤B := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hρ.le)
    (radialWeylDensity_pos (d := d) (by dsimp [d]; omega)).le)
    (primaryShiftMajorantSliceConstant_nonneg t M S)
  have hrow (i : FlatPartitionIndex T.fromOne.length) :
      primaryBufferLengthCost d A (primaryGlobalOutputLabel coords count ρ hρ i)*
        Real.sqrt (T.fromOne.program.evaluate.sourceOutputMass t R M e a i)≤
          Real.sqrt B*F (primaryGlobalOutputLabel coords count ρ hρ i) := by
    cases hi : primaryGlobalOutputLabel coords count ρ hρ i with
    | none => simp only [primaryBufferLengthCost,F,primaryCappedPolynomialRowMass,mul_zero,zero_mul]
              exact le_rfl
    | some p =>
      cases hb : p.2.2 with
      | true =>
        simp [primaryBufferLengthCost,hb]
        exact mul_nonneg (Real.sqrt_nonneg _) (primaryCappedPolynomialLabelMass_nonneg _ _ _ _ _)
      | false =>
        obtain ⟨j,rfl⟩ := T.fromOne_leaves_bijective.2 i
        have heq : (primaryGlobalFlatTree coords count ρ hρ).outputEquiv.symm
            (T.fromOne.leaves j)=j :=
          (primaryGlobalFlatTree coords count ρ hρ).outputEquiv.symm_apply_apply j
        have hj : primaryGlobalLeafCode coords count ρ hρ 0 j=some p := by
          simpa only [primaryGlobalOutputLabel,heq] using hi
        have hm := primaryGlobalBuffer_capped_mass hn hK t R M hR hscale hd e he a ha S
          hS hsum coords hnd count ρ hρ hρ' j p hj hb
        have hm' : T.fromOne.program.evaluate.sourceOutputMass t R M e a (T.fromOne.leaves j)≤
            B*Real.exp (-2*(((min p.1.1 cap:ℕ):ℝ)/16+(p.2.1:ℝ)^2/16)) := by
          apply hm.trans
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
          have hc : (0:ℝ)≤(min p.1.1 cap:ℕ) := Nat.cast_nonneg _
          linarith only [hc]
        have hsqrt := primarySqrtMass_exp_le hB hm'
        have hh := mul_le_mul_of_nonneg_left hsqrt
          (show 0≤(1+(p.1.1:ℝ)+(p.2.1:ℝ))^A by positivity)
        have hex : -(((min p.1.1 cap:ℕ):ℝ)/16+(p.2.1:ℝ)^2/16)=
            -(1/16:ℝ)*((min p.1.1 cap:ℕ):ℝ)-(1/16:ℝ)*(p.2.1:ℝ)^2 := by ring
        rw [hex] at hh
        simpa only [hi,hb,F,primaryBufferLengthCost,ite_true,primaryGlobalLengthCost,
          primaryCappedPolynomialRowMass,primaryCappedPolynomialLabelMass] using
          hh.trans_eq (by ring)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  rw [← Finset.mul_sum] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (primaryGlobalOutputLabel_capped_weighted_bound coords hD count A ρ hρ
      (by norm_num : (0:ℝ)<1/16)) (Real.sqrt_nonneg B))

end HighDimPolya

end
end

/-! ## The rough pair sum meeting a primary buffer

Both indices range over the full common program. Every actual block
has finite trace norm; taking its real value below loses no mass.
The final bound retains sqrt rho and the vanishing prefix error.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set
open scoped Real Classical ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

lemma primaryGlobalCappedSumBound_nonneg (A d : ℕ) :
    0≤primaryGlobalCappedSumBound A d := by
  unfold primaryGlobalCappedSumBound primaryPolynomialTotalMass primaryCappedPolynomialDimensionError
  exact mul_nonneg (by norm_num) (add_nonneg
    (tsum_nonneg fun p => primaryPolynomialLabelMass_nonneg _ _ _ _)
    (mul_nonneg (by positivity) (primaryGaussianPolynomialMass_nonneg _ _)))

lemma primaryGlobalMassSumBound_nonneg (A d : ℕ) :
    0≤primaryGlobalMassSumBound A d := by
  change 0≤(1+(d:ℝ))^A*Real.exp (-(primaryRetainedPrefixCap d:ℝ)/16)+
    primaryGlobalCappedSumBound A d
  exact add_nonneg (by positivity) (primaryGlobalCappedSumBound_nonneg A d)

theorem primaryGlobalActualBuffer_rough_sum {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hD : coords.length=(n+K)+1)
    (count A : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (Ω : Set (Ambient ((n+K)+1))) (hs : MeasurableSet Ω) (hpos : 0<volume Ω)
    (hf : volume Ω<⊤) :
    let T := primaryGlobalFlatTree coords count ρ hρ
    let L := fun i => primaryGlobalLengthCost ((n+K)+1) A
      (primaryGlobalOutputLabel coords count ρ hρ i)
    let B := fun i => primaryBufferLengthCost ((n+K)+1) A
      (primaryGlobalOutputLabel coords count ρ hρ i)
    let D := fun i k => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
      T.fromOne.program (actualRoughPositionData hs hf) i k
    (∀ i k,IsTraceClass (D i k)) ∧
    (∑ i,∑ k,B i*L k*(extendedTraceNorm (D i k)).toReal)≤
      (16*realVolume Ω*heatDeficit Ω ((((n+K)+1:ℕ):ℝ)/2))*
        Real.sqrt (3*ρ*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
        Real.sqrt (2*radialWeylDensity ((n+K)+1)*primaryShiftMajorantSliceConstant t M S)*
        primaryGlobalCappedSumBound A ((n+K)+1)*primaryGlobalMassSumBound A ((n+K)+1) := by
  dsimp only
  let d := (n+K)+1
  let T := primaryGlobalFlatTree coords count ρ hρ
  let P := T.fromOne.program.evaluate
  let α := 16*realVolume Ω*heatDeficit Ω ((d:ℝ)/2)
  let L := fun i => primaryGlobalLengthCost d A (primaryGlobalOutputLabel coords count ρ hρ i)
  let B := fun i => primaryBufferLengthCost d A (primaryGlobalOutputLabel coords count ρ hρ i)
  let m := P.sourceOutputMass t R M e a
  let f := fun i => B i*Real.sqrt (m i)
  let g := fun i => L i*Real.sqrt (m i)
  let D := fun i k => sourceActualPartitionBlock hK t R M hR hscale hd e he a ha S hS hsum
    T.fromOne.program (actualRoughPositionData hs hf) i k
  have hα : 0≤α := by
    have hh := (heatDeficit_bounds (show 0<d by dsimp [d]; omega) hs hpos hf
      (show (0:ℝ)<(d:ℝ)/2 by dsimp [d]; positivity)).1.le
    exact mul_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg) hh
  have hrough (i k : FlatPartitionIndex T.fromOne.length) :
      extendedTraceNorm (D i k)≤ENNReal.ofReal (α*Real.sqrt (m i)*Real.sqrt (m k)) := by
    have hh := P.roughBlock_traceNorm_le (by omega) hs hpos hf
      _ (sourceShiftMajorantSqrtReal_memLp hK t R M hR hscale hd e he a ha S hS hsum)
      R (primaryBlock_radius_ne_zero hK R hR) e i k
    change extendedTraceNorm (P.roughBlock hs hf _ _ R (primaryBlock_radius_ne_zero hK R hR)
      e i k)≤_
    simpa only [sourceOutput_sqrt_mass P t R M e a ha,FlatPartitionSystem.sourceOutputMass,
      α,m,d] using hh
  refine ⟨fun i k => (hrough i k).trans_lt ENNReal.ofReal_lt_top,?_⟩
  have hreal (i k : FlatPartitionIndex T.fromOne.length) :
      (extendedTraceNorm (D i k)).toReal≤α*Real.sqrt (m i)*Real.sqrt (m k) := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hrough i k)
    rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hα (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))] at hh
    exact hh
  have hB (i : FlatPartitionIndex T.fromOne.length) : 0≤B i :=
    primaryBufferLengthCost_nonneg _ _ _
  have hL (i : FlatPartitionIndex T.fromOne.length) : 0≤L i :=
    primaryGlobalLengthCost_nonneg _ _ _
  have hfg := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun k _ =>
      mul_le_mul_of_nonneg_left (hreal i k) (mul_nonneg (hB i) (hL k))
  have heq : (∑ i,∑ k,B i*L k*(α*Real.sqrt (m i)*Real.sqrt (m k)))=
      α*(∑ i,f i)*(∑ k,g k) := by
    calc
      _ = ∑ i,∑ k,α*f i*g k := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro k _
        dsimp [f,g]
        ring
      _ = ∑ i,(α*f i)*(∑ k,g k) := by simp_rw [Finset.mul_sum]
      _ = (∑ i,α*f i)*(∑ k,g k) := by rw [Finset.sum_mul]
      _ = _ := by rw [← Finset.mul_sum]
  change (∑ i,∑ k,B i*L k*(extendedTraceNorm (D i k)).toReal)≤_
  apply hfg.trans
  rw [heq]
  have hfbound := primaryGlobalActualBuffer_sqrt_mass_sum hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hD.le count A ρ hρ hρ'
  have hgbound := primaryGlobalActualOutput_sqrt_mass_sum hn hK t R M hR hscale hd e he a ha
    S hS hsum coords hnd hD count A ρ hρ hρ'
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left hfbound hα) hgbound
    (Finset.sum_nonneg fun k _ => mul_nonneg (hL k) (Real.sqrt_nonneg _))
    (mul_nonneg hα (mul_nonneg (Real.sqrt_nonneg _)
      (primaryGlobalCappedSumBound_nonneg A d)))
  exact hh.trans_eq (by ring)

end HighDimPolya

end
end

/-! ## Dimension limits in the rough buffer sum

The cutoff cap is chosen from the dimension, not from the row. The
center and the discarded-prefix costs vanish at every fixed power.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Filter
open scoped Real Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem primaryCenterPolynomialMass_tendsto (A : ℕ) :
    Tendsto (fun d : ℕ => (1+(d:ℝ))^A*Real.exp (-(primaryRetainedPrefixCap d:ℝ)/16))
      atTop (𝓝 0) := by
  have hs := summable_primaryPolynomialCoordinate (by norm_num : (0:ℝ)<1/128) A
  apply squeeze_zero' (Eventually.of_forall fun d => by positivity) _ hs.tendsto_atTop_zero
  filter_upwards [eventually_ge_atTop 32] with d hd
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith only [primaryRetainedPrefixCap_linear hd]

theorem primaryGlobalCappedSumBound_tendsto (A : ℕ) :
    Tendsto (primaryGlobalCappedSumBound A) atTop
      (𝓝 (4*primaryPolynomialTotalMass (1/16) A)) := by
  change Tendsto (fun d : ℕ => 4*(primaryPolynomialTotalMass (1/16) A+
    primaryCappedPolynomialDimensionError (1/16) A d*primaryGaussianPolynomialMass (1/16) A))
    atTop (𝓝 (4*primaryPolynomialTotalMass (1/16) A))
  have hh := ((primaryCappedPolynomialDimensionError_tendsto
    (by norm_num : (0:ℝ)<1/16) A).mul_const (primaryGaussianPolynomialMass (1/16) A)).const_add
      (primaryPolynomialTotalMass (1/16) A)
  simpa only [primaryGlobalCappedSumBound,mul_zero,add_zero,zero_mul] using hh.const_mul 4

theorem primaryGlobalMassSumBound_tendsto (A : ℕ) :
    Tendsto (primaryGlobalMassSumBound A) atTop
      (𝓝 (4*primaryPolynomialTotalMass (1/16) A)) := by
  change Tendsto (fun d : ℕ => (1+(d:ℝ))^A*
    Real.exp (-(primaryRetainedPrefixCap d:ℝ)/16)+primaryGlobalCappedSumBound A d)
    atTop (𝓝 (4*primaryPolynomialTotalMass (1/16) A))
  simpa only [primaryGlobalMassSumBound,primaryGlobalCappedSumBound,zero_add] using
    (primaryCenterPolynomialMass_tendsto A).add
    (primaryGlobalCappedSumBound_tendsto A)

def primaryGlobalAsymptoticSumConstant (A : ℕ) : ℝ :=
  4*primaryPolynomialTotalMass (1/16) A+1

lemma primaryGlobalAsymptoticSumConstant_pos (A : ℕ) :
    0<primaryGlobalAsymptoticSumConstant A := by
  have ht : 0≤primaryPolynomialTotalMass (1/16) A :=
    tsum_nonneg (fun p => primaryPolynomialLabelMass_nonneg _ _ _ _)
  unfold primaryGlobalAsymptoticSumConstant
  linarith only [ht]

theorem primaryGlobalMassSumBounds_eventually (A : ℕ) :
    ∃ d₀ : ℕ,∀ d≥d₀,
      primaryGlobalCappedSumBound A d≤primaryGlobalAsymptoticSumConstant A ∧
      primaryGlobalMassSumBound A d≤primaryGlobalAsymptoticSumConstant A := by
  have hlt : 4*primaryPolynomialTotalMass (1/16) A<primaryGlobalAsymptoticSumConstant A := by
    unfold primaryGlobalAsymptoticSumConstant
    linarith
  obtain ⟨d₁,h₁⟩ := eventually_atTop.mp
    ((tendsto_order.mp (primaryGlobalCappedSumBound_tendsto A)).2 _ hlt)
  obtain ⟨d₂,h₂⟩ := eventually_atTop.mp
    ((tendsto_order.mp (primaryGlobalMassSumBound_tendsto A)).2 _ hlt)
  exact ⟨max d₁ d₂,fun d hd => ⟨(h₁ d ((le_max_left _ _).trans hd)).le,
    (h₂ d ((le_max_right _ _).trans hd)).le⟩⟩

lemma primaryRoughBuffer_sqrt_factor {w C ρ : ℝ} (hw : 0≤w) (hC : 0≤C) (hρ : 0≤ρ) :
    Real.sqrt (3*ρ*w*C)*Real.sqrt (2*w*C)=
      w*(Real.sqrt (3*C)*Real.sqrt (2*C))*Real.sqrt ρ := by
  rw [← Real.sqrt_mul (by positivity : (0:ℝ)≤3*ρ*w*C)]
  have heq : 3*ρ*w*C*(2*w*C)=w^2*((3*C)*(2*C))*ρ := by ring
  rw [heq,mul_assoc,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_mul (by positivity : (0:ℝ)≤(3*C)*(2*C)),
    Real.sqrt_sq hw,Real.sqrt_mul (by positivity : (0:ℝ)≤3*C)]
  ring

theorem primaryRoughBuffer_scalar_small (A : ℕ) (C : ℝ) (_hC : 0≤C)
    {ε : ℝ} (hε : 0<ε) :
    ∃ ρ₀ : ℝ,0<ρ₀ ∧ ∃ d₀ : ℕ,∀ ρ : ℝ,0≤ρ → ρ<ρ₀ → ∀ d≥d₀,
      16*(Real.sqrt (3*C)*Real.sqrt (2*C))*Real.sqrt ρ*
        primaryGlobalCappedSumBound A d*primaryGlobalMassSumBound A d≤ε := by
  let B := primaryGlobalAsymptoticSumConstant A
  let H := 16*(Real.sqrt (3*C)*Real.sqrt (2*C))*B^2+1
  have hB : 0<B := primaryGlobalAsymptoticSumConstant_pos A
  have hH : 0<H := by dsimp [H]; positivity
  obtain ⟨d₀,hd₀⟩ := primaryGlobalMassSumBounds_eventually A
  refine ⟨(ε/H)^2,by positivity,d₀,?_⟩
  intro ρ hρ hρsmall d hd
  have hsqrt : Real.sqrt ρ≤ε/H := by
    apply (Real.sqrt_le_left (by positivity : 0≤ε/H)).mpr
    exact hρsmall.le
  have hcoef : 0≤16*(Real.sqrt (3*C)*Real.sqrt (2*C)) := by positivity
  have hbounds := hd₀ d hd
  have hh := mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt hcoef) hbounds.1
      (primaryGlobalCappedSumBound_nonneg A d) (by positivity))
    hbounds.2 (primaryGlobalMassSumBound_nonneg A d) (by positivity)
  apply hh.trans
  change 16*(Real.sqrt (3*C)*Real.sqrt (2*C))*(ε/H)*B*B≤ε
  have hcoeff : 16*(Real.sqrt (3*C)*Real.sqrt (2*C))*B^2≤H := by
    dsimp [H]
    linarith
  have hm := mul_le_mul_of_nonneg_right hcoeff (show 0≤ε/H by positivity)
  have heq : H*(ε/H)=ε := by field_simp
  have hm' : 16*(Real.sqrt (3*C)*Real.sqrt (2*C))*(ε/H)*B*B≤H*(ε/H) := by
    convert hm using 1; ring
  exact hm'.trans_eq heq

end HighDimPolya

end
end

/-! ## Primary Label Decay -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Filter
open scoped Real Classical Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

def primaryGlobalSelectedMassBound (A d : ℕ) (b : ℝ) : ℝ :=
  (1+(d:ℝ))^A*Real.exp (-(primaryRetainedPrefixCap d:ℝ)/16)+
    Real.exp (-b/32)*(4*(primaryPolynomialTotalMass (1/32) A+
      primaryCappedPolynomialDimensionError (1/32) A d*primaryGaussianPolynomialMass (1/32) A))

theorem primaryGlobalActualOutput_selected_sqrt_mass_sum {n K : ℕ}
    (hn : 0<n) (hK : 1≤K) (t R : ℝ) (M : ℕ)
    (hR : R^2=(K:ℝ)/2) (hscale : 16*shiftMajorantLiftExponent t M≤(K:ℝ))
    (hd : 4*K*(K+3)≤(n+K)+1)
    (e : Fin K → Fin ((n+K)+1)) (he : Function.Injective e)
    (a : Fin ((n+K)+1) → ℝ) (ha : ∀ k,0≤a k)
    (S : ℝ) (hS : 0<S) (hsum : ∑ k,a k≤S)
    (coords : List (Fin ((n+K)+1))) (hnd : coords.Nodup) (hD : coords.length=(n+K)+1)
    (count A : ℕ) (ρ : ℝ) (hρ : 0<ρ) (hρ' : ρ<1/200)
    (pick : Option PrimaryGlobalLabel → Prop) (b : ℝ)
    (hpick : ∀ p,pick (some p) →
      b≤((min p.1.1 (primaryRetainedPrefixCap ((n+K)+1)):ℕ):ℝ)+(p.2.1:ℝ)^2) :
    let d := (n+K)+1
    let T := primaryGlobalFlatTree coords count ρ hρ
    let label := primaryGlobalOutputLabel coords count ρ hρ
    (∑ i,if pick (label i) then primaryGlobalLengthCost d A (label i)*
      Real.sqrt (T.fromOne.program.evaluate.sourceOutputMass t R M e a i) else 0)≤
      Real.sqrt (2*radialWeylDensity d*primaryShiftMajorantSliceConstant t M S)*
        primaryGlobalSelectedMassBound A d b := by
  dsimp only
  let d := (n+K)+1
  let T := primaryGlobalFlatTree coords count ρ hρ
  let label := primaryGlobalOutputLabel coords count ρ hρ
  let cap := primaryRetainedPrefixCap d
  let B := 2*radialWeylDensity d*primaryShiftMajorantSliceConstant t M S
  let ctr := (1+(d:ℝ))^A*Real.exp (-(cap:ℝ)/16)
  let F := primaryCappedPolynomialRowMass (1/32) A cap
  let center := fun p : Option PrimaryGlobalLabel => if p=none then ctr else 0
  let G := fun p => center p+Real.exp (-b/32)*F p
  have hB : 0≤B := mul_nonneg (mul_nonneg (by norm_num)
    (radialWeylDensity_pos (d := d) (by dsimp [d]; omega)).le)
    (primaryShiftMajorantSliceConstant_nonneg t M S)
  have hcap := primaryRetainedPrefixCap_safe (show 12≤d by dsimp [d]; nlinarith only [hd,hK])
  have hG (p : Option PrimaryGlobalLabel) : 0≤G p := by
    cases p with
    | none =>
      simp only [G,center,F,primaryCappedPolynomialRowMass,ite_true,mul_zero,add_zero]
      positivity
    | some p =>
      simpa only [G,center,F,Option.some_ne_none,ite_false,zero_add,primaryCappedPolynomialRowMass]
        using mul_nonneg (Real.exp_pos (-b/32)).le
          (primaryCappedPolynomialLabelMass_nonneg (1/32) A cap p.1.1 p.2.1)
  have hrow (i : FlatPartitionIndex T.fromOne.length) :
      (if pick (label i) then primaryGlobalLengthCost d A (label i)*
        Real.sqrt (T.fromOne.program.evaluate.sourceOutputMass t R M e a i) else 0)≤
          Real.sqrt B*G (label i) := by
    by_cases hsel : pick (label i)
    · rw [ite_eq_left hsel]
      cases hi : label i with
      | none =>
        obtain ⟨j,rfl⟩ := T.fromOne_leaves_bijective.2 i
        have heq : (primaryGlobalFlatTree coords count ρ hρ).outputEquiv.symm
            (T.fromOne.leaves j)=j := T.outputEquiv.symm_apply_apply j
        have hj : primaryGlobalLeafCode coords count ρ hρ 0 j=none := by
          simpa only [label,primaryGlobalOutputLabel,heq] using hi
        have hm := primaryGlobalCenter_prefix_mass (q := cap) hn hK t R M hR hscale hd hcap
          e he a ha S hS hsum coords hnd (by dsimp [cap,d] at *; unfold primaryRetainedPrefixCap; omega)
          count ρ hρ j hj
        have hm' : T.fromOne.program.evaluate.sourceOutputMass t R M e a (T.fromOne.leaves j)≤
            B*Real.exp (-2*((cap:ℝ)/16)) := by
          apply hm.trans
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
          have hc : (0:ℝ)≤cap := Nat.cast_nonneg _
          linarith
        have hsqrt := primarySqrtMass_exp_le hB hm'
        have hh := mul_le_mul_of_nonneg_left hsqrt (show 0≤(1+(d:ℝ))^A by positivity)
        simp only [primaryGlobalLengthCost,G,center,F,primaryCappedPolynomialRowMass,
          ite_true,mul_zero,add_zero,ctr]
        exact hh.trans_eq (by ring_nf)
      | some p =>
        have hm := primaryGlobalOutputLabel_capped_mass hn hK t R M hR hscale hd e he a ha S
          hS hsum coords hnd count ρ hρ hρ' i p hi
        let q := (min p.1.1 cap:ℕ)
        have hp := hpick p (hi ▸ hsel)
        have hq : (0:ℝ)≤q := Nat.cast_nonneg _
        have hm' : T.fromOne.program.evaluate.sourceOutputMass t R M e a i≤
            B*Real.exp (-2*((q:ℝ)/16+(p.2.1:ℝ)^2/16)) := by
          apply hm.trans
          apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB
          change -(q:ℝ)/4-(p.2.1:ℝ)^2/8≤_
          linarith only [hq]
        have hsqrt := primarySqrtMass_exp_le hB hm'
        have hexp : Real.exp (-((q:ℝ)/16+(p.2.1:ℝ)^2/16))≤
            Real.exp (-b/32)*Real.exp (-(1/32:ℝ)*(q:ℝ)-(1/32:ℝ)*(p.2.1:ℝ)^2) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          change b≤(q:ℝ)+(p.2.1:ℝ)^2 at hp
          linarith only [hp]
        let L := primaryGlobalLengthCost d A (some p)
        change L*Real.sqrt (T.fromOne.program.evaluate.sourceOutputMass t R M e a i)≤_
        calc
          _ ≤ L*(Real.sqrt B*Real.exp (-((q:ℝ)/16+(p.2.1:ℝ)^2/16))) :=
            mul_le_mul_of_nonneg_left hsqrt (primaryGlobalLengthCost_nonneg _ _ _)
          _ ≤ L*(Real.sqrt B*(Real.exp (-b/32)*
              Real.exp (-(1/32:ℝ)*(q:ℝ)-(1/32:ℝ)*(p.2.1:ℝ)^2))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (Real.sqrt_nonneg _))
              (primaryGlobalLengthCost_nonneg _ _ _)
          _ = _ := by
            simp only [G,center,F,Option.some_ne_none,ite_false,zero_add,primaryCappedPolynomialRowMass,
              primaryCappedPolynomialLabelMass]
            change _ = Real.sqrt B*(Real.exp (-b/32)*(L*Real.exp
              (-(1/32:ℝ)*(q:ℝ)-(1/32:ℝ)*(p.2.1:ℝ)^2)))
            ring
    · rw [ite_eq_right hsel]
      exact mul_nonneg (Real.sqrt_nonneg _) (hG _)
  have hrows := Finset.sum_le_sum (s := Finset.univ) fun i _ => hrow i
  rw [← Finset.mul_sum] at hrows
  apply hrows.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg B)
  have hcenter : (∑ i,center (label i))=ctr := by
    rw [primaryGlobalOutputLabel_sum coords count ρ hρ center]
    simp [center,primaryGlobalLabelSum]
  have hlabels := primaryGlobalOutputLabel_capped_weighted_bound coords hD.le count A ρ hρ
    (by norm_num : (0:ℝ)<1/32)
  change (∑ i,G (label i))≤primaryGlobalSelectedMassBound A d b
  simp only [G,Finset.sum_add_distrib,← Finset.mul_sum,hcenter,primaryGlobalSelectedMassBound]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hlabels (Real.exp_pos _).le)

def primaryOutputLabelOutside (J : ℕ) : Option PrimaryGlobalLabel → Prop
  | none => False
  | some p => J<p.1.1 ∨ J<p.2.1

def primaryOutputLabelExtreme (d K count : ℕ) : Option PrimaryGlobalLabel → Prop
  | none => True
  | some p => d-K≤p.1.1 ∨ p.2.1=count

theorem primaryOutputLabelOutside_decay {d J : ℕ} (hd : 32≤d)
    (hJ : J≤d/8) (p : PrimaryGlobalLabel) (hp : primaryOutputLabelOutside J (some p)) :
    (J:ℝ)≤((min p.1.1 (primaryRetainedPrefixCap d):ℕ):ℝ)+(p.2.1:ℝ)^2 := by
  have hcap := primaryRetainedPrefixCap_linear hd
  have hJ' : (J:ℝ)≤(d:ℝ)/8 := by
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).2
    exact_mod_cast (show J*8≤d by omega)
  have hcap' : J≤primaryRetainedPrefixCap d := by exact_mod_cast hJ'.trans hcap
  rcases hp with hp | hp
  · have h := Nat.le_min.mpr ⟨hp.le,hcap'⟩
    have h' : (J:ℝ)≤((min p.1.1 (primaryRetainedPrefixCap d):ℕ):ℝ) := by exact_mod_cast h
    linarith only [h',sq_nonneg (p.2.1:ℝ)]
  · have h' : (J:ℝ)≤(p.2.1:ℝ)^2 := by
      exact_mod_cast (show J≤p.2.1^2 by nlinarith only [hp,Nat.zero_le p.2.1])
    linarith only [h', (Nat.cast_nonneg (min p.1.1 (primaryRetainedPrefixCap d)) : (0:ℝ)≤_)]

theorem primaryOutputLabelExtreme_decay {d K count : ℕ} (hd : 32≤d) (hK : K≤d/2)
    (hcount : d≤count^2) (p : PrimaryGlobalLabel) (hp : primaryOutputLabelExtreme d K count (some p)) :
    (d:ℝ)/8≤((min p.1.1 (primaryRetainedPrefixCap d):ℕ):ℝ)+(p.2.1:ℝ)^2 := by
  rcases hp with hp | hp
  · have hcap : primaryRetainedPrefixCap d≤p.1.1 := by
      unfold primaryRetainedPrefixCap
      omega
    rw [min_eq_right hcap]
    exact (primaryRetainedPrefixCap_linear hd).trans (le_add_of_nonneg_right (sq_nonneg _))
  · rw [hp]
    have hc : (d:ℝ)≤(count:ℝ)^2 := by exact_mod_cast hcount
    have hq : (0:ℝ)≤((min p.1.1 (primaryRetainedPrefixCap d):ℕ):ℝ) := Nat.cast_nonneg _
    have hh : (0:ℝ)≤d := Nat.cast_nonneg _
    linarith only [hc,hq,hh]

theorem primaryGlobalSelectedMassBound_extreme_tendsto (A B : ℕ) :
    Tendsto (fun d : ℕ => (1+(d:ℝ))^B*primaryGlobalSelectedMassBound A d ((d:ℝ)/8))
      atTop (𝓝 0) := by
  have hcap := ((primaryCappedPolynomialDimensionError_tendsto
    (by norm_num : (0:ℝ)<1/32) A).mul_const
      (primaryGaussianPolynomialMass (1/32) A)).const_add (primaryPolynomialTotalMass (1/32) A)
  have hexp := (summable_primaryPolynomialCoordinate (by norm_num : (0:ℝ)<1/256) B).tendsto_atTop_zero
  have hl := (primaryCenterPolynomialMass_tendsto (B+A)).add (hexp.mul (hcap.const_mul 4))
  simp only [add_zero,zero_mul] at hl
  apply hl.congr' (Eventually.of_forall fun d => ?_)
  rw [primaryGlobalSelectedMassBound,pow_add,show -(1/256:ℝ)*(d:ℝ)= -((d:ℝ)/8)/32 by ring]
  ring

end HighDimPolya

end
end
