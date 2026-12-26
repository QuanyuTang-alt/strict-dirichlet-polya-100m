/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Pairing.Inertia
import Mathlib.Tactic

/-! # Changes of inertia and edge incidence -/

/-! ## Finite Inertia Local Stability -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

private theorem card_subtype_as_sum {ι : Type*} [Fintype ι] (p : ι → Prop) :
    Fintype.card {i // p i} = ∑ i,if p i then (1:ℕ) else 0 := by
  rw [Fintype.card_subtype]
  simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ) p (Finset.univ : Finset ι)).symm

private theorem negInertia_complement (inclusive : Bool) (value : ℝ) :
    negativeInertiaAccept (!inclusive) (-value) ↔ ¬negativeInertiaAccept inclusive value := by
  cases inclusive <;> simp [negativeInertiaAccept]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

theorem finiteNegativeInertia_strict_le_inclusive (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    finiteNegativeInertia false A hA≤finiteNegativeInertia true A hA := by
  obtain ⟨V,hV,hVr⟩ := (finiteNegativeInertia_characterization false A hA).2
  have hV' : NegativeInertiaTrial true A V := by
    intro v hv hn
    exact (show finiteQuadraticReal A v<0 from hV v hv hn).le
  rw [← hVr]
  exact (finiteNegativeInertia_characterization true A hA).1 V hV'

theorem finiteNegativeInertia_add_neg_complement (inclusive : Bool)
    (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    finiteNegativeInertia inclusive A hA+finiteNegativeInertia (!inclusive) (-A) hA.neg =
      Module.finrank ℂ H := by
  let b := pairedSelfAdjointBasis A hA
  let eigs := pairedFiniteEigenvalues A hA
  have he (i : Fin (Module.finrank ℂ H)) : (-A) (b i)=((-eigs i:ℝ):ℂ) • b i := by
    have h : A (b i)=(eigs i:ℂ) • b i := (isSelfAdjoint_iff_isSymmetric.mp hA).apply_eigenvectorBasis rfl i
    rw [neg_apply,h,Complex.ofReal_neg,neg_smul]
  rw [finiteNegativeInertia_eq_of_diagonal_basis (!inclusive) (-A) hA.neg b (fun i => -eigs i) he]
  change Fintype.card {i // negativeInertiaAccept inclusive (eigs i)}+
    Fintype.card {i // negativeInertiaAccept (!inclusive) (-eigs i)}=_
  rw [card_subtype_as_sum,card_subtype_as_sum,← Finset.sum_add_distrib]
  calc
    _ = ∑ _ : Fin (Module.finrank ℂ H),(1:ℕ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [negInertia_complement]
      by_cases h : negativeInertiaAccept inclusive (eigs i) <;> simp [h]
    _ = _ := by simp

theorem finiteNegativeInertia_inclusive_eq_strict_add_nullity (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    finiteNegativeInertia true A hA =
      finiteNegativeInertia false A hA+Module.finrank ℂ (LinearMap.ker A.toLinearMap) := by
  let eigs := pairedFiniteEigenvalues A hA
  have hcut : pairedSpectralCutoff 0 A hA=0 := by
    unfold pairedSpectralCutoff pairedOrthogonalDiagonal
    apply Finset.sum_eq_zero
    intro i _
    change (((if |eigs i|≤0 then eigs i else (0:ℝ)):ℝ):ℂ) • _=0
    by_cases h : |eigs i|≤0
    · rw [ite_eq_left h,abs_nonpos_iff.mp h,Complex.ofReal_zero,zero_smul]
    · simp only [ite_eq_right h,Complex.ofReal_zero,zero_smul]
  have hrank := finrank_range_sub_pairedSpectralCutoff (T := 0) le_rfl A hA
  rw [hcut,sub_zero] at hrank
  have hcard : (∑ i,if 0 < |eigs i| then (1:ℕ) else 0)=Module.finrank ℂ (LinearMap.range A.toLinearMap) := by
    rw [hrank]
    simpa only [Nat.cast_id] using
      (Finset.sum_boole (R := ℕ) (fun i => 0 < |eigs i|) (Finset.univ : Finset (Fin (Module.finrank ℂ H))))
  have hnull : Module.finrank ℂ (LinearMap.ker A.toLinearMap)=∑ i,if eigs i=0 then (1:ℕ) else 0 := by
    have hs : (∑ i,if 0 < |eigs i| then (1:ℕ) else 0)+(∑ i,if eigs i=0 then (1:ℕ) else 0)=
        Module.finrank ℂ H := by
      rw [← Finset.sum_add_distrib]
      calc
        _ = ∑ _ : Fin (Module.finrank ℂ H),(1:ℕ) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [abs_pos]
          by_cases h : eigs i=0 <;> simp [h]
        _ = _ := by simp
    rw [hcard] at hs
    have hh := A.toLinearMap.finrank_range_add_finrank_ker
    omega
  change Fintype.card {i // negativeInertiaAccept true (eigs i)} =
    Fintype.card {i // negativeInertiaAccept false (eigs i)}+_
  rw [hnull,card_subtype_as_sum,card_subtype_as_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change (if eigs i≤0 then (1:ℕ) else 0)=
    (if eigs i<0 then 1 else 0)+(if eigs i=0 then 1 else 0)
  rcases lt_trichotomy (eigs i) 0 with h | h | h
  · simp [h,h.le,ne_of_lt h]
  · simp [h]
  · simp [not_le_of_gt h,not_lt_of_ge h.le,ne_of_gt h]

theorem finiteNegativeInertia_eq_conventions_of_isUnit (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (hunit : IsUnit A) : finiteNegativeInertia false A hA=finiteNegativeInertia true A hA := by
  have hker : LinearMap.ker A.toLinearMap=⊥ :=
    (LinearMap.isUnit_iff_ker_eq_bot _).mp (isUnit_iff_isUnit_toLinearMap.mp hunit)
  rw [finiteNegativeInertia_inclusive_eq_strict_add_nullity,hker,finrank_bot,add_zero]

private theorem exists_negative_eigenvalue_gap (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    ∃ δ>0, ∀ i, pairedFiniteEigenvalues A hA i<0 → pairedFiniteEigenvalues A hA i+δ≤0 := by
  let eigs := pairedFiniteEigenvalues A hA
  let cand := fun i => if eigs i<0 then -eigs i else 1
  let S := insert (1:ℝ) (Finset.univ.image cand)
  have hs : S.Nonempty := ⟨1,Finset.mem_insert_self _ _⟩
  let δ := S.min' hs
  have hp (x : ℝ) (hx : x∈S) : 0<x := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact zero_lt_one
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      by_cases hi : eigs i<0
      · exact (show 0 < -eigs i from neg_pos.mpr hi).trans_eq (ite_eq_left hi).symm
      · simpa only [cand,ite_eq_right hi] using (zero_lt_one : (0:ℝ)<1)
  refine ⟨δ,hp _ (Finset.min'_mem _ _),?_⟩
  intro i hi
  change eigs i<0 at hi
  change eigs i+δ≤0
  have hδ : δ≤cand i := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  simp only [cand,ite_eq_left hi] at hδ
  linarith only [hδ]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
private theorem finiteQuadraticReal_le_opNorm_mul_sq (D : H →L[ℂ] H) (v : H) :
    finiteQuadraticReal D v≤‖D‖*‖v‖^2 := calc
  _ ≤ ‖⟪v,D v⟫_ℂ‖ := Complex.re_le_norm _
  _ ≤ ‖v‖*‖D v‖ := norm_inner_le_norm _ _
  _ ≤ ‖v‖*(‖D‖*‖v‖) := mul_le_mul_of_nonneg_left (D.le_opNorm v) (norm_nonneg _)
  _ = _ := by ring

private theorem exists_strict_negative_inertia_lower_radius (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    ∃ δ>0, ∀ (B : H →L[ℂ] H) (hB : IsSelfAdjoint B), ‖B-A‖<δ →
      finiteNegativeInertia false A hA≤finiteNegativeInertia false B hB := by
  obtain ⟨δ,hδ,hgap⟩ := exists_negative_eigenvalue_gap A hA
  refine ⟨δ,hδ,?_⟩
  intro B hB hBA
  let b := pairedSelfAdjointBasis A hA
  let eigs := pairedFiniteEigenvalues A hA
  let C := A+(δ:ℂ) • (1 : H →L[ℂ] H)
  have hC (i : Fin (Module.finrank ℂ H)) : C (b i)=((eigs i+δ:ℝ):ℂ) • b i := by
    have he : A (b i)=(eigs i:ℂ) • b i := (isSelfAdjoint_iff_isSymmetric.mp hA).apply_eigenvectorBasis rfl i
    change A (b i)+(δ:ℂ) • b i=_
    rw [he,Complex.ofReal_add,add_smul]
  obtain ⟨V,hV,hVr⟩ := (finiteDiagonalNegativeTrial_characterization true C b (fun i => eigs i+δ) hC).2
  have hcard : Fintype.card {i // negativeInertiaAccept true (eigs i+δ)} =
      finiteNegativeInertia false A hA := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    change eigs i+δ≤0 ↔ eigs i<0
    exact ⟨fun h => by linarith only [h,hδ], hgap i⟩
  have hV' : NegativeInertiaTrial false B V := by
    intro v hv hn
    have hp : finiteQuadraticReal C v≤0 := hV v hv hn
    have hCq : finiteQuadraticReal C v=finiteQuadraticReal A v+δ*‖v‖^2 := by
      change (⟪v,A v+(δ:ℂ) • v⟫_ℂ).re=_
      rw [inner_add_right,inner_smul_right,inner_self_eq_norm_sq_to_K]
      simp [finiteQuadraticReal,← Complex.ofReal_pow,← Complex.ofReal_mul]
    have hBAq : finiteQuadraticReal (B-A) v=finiteQuadraticReal B v-finiteQuadraticReal A v := by
      simp only [finiteQuadraticReal,sub_apply,inner_sub_right,Complex.sub_re]
    have hq := finiteQuadraticReal_le_opNorm_mul_sq (B-A) v
    have hlt := mul_lt_mul_of_pos_right hBA (pow_pos (norm_pos_iff.mpr hn) 2)
    rw [hCq] at hp
    rw [hBAq] at hq
    change finiteQuadraticReal B v<0
    linarith only [hp,hq,hlt]
  have hdim := (finiteNegativeInertia_characterization false B hB).1 V hV'
  rwa [hVr,hcard] at hdim

theorem exists_finiteNegativeInertia_local_bracket (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) :
    ∃ δ>0, ∀ (B : H →L[ℂ] H) (hB : IsSelfAdjoint B), ‖B-A‖<δ →
      ∀ inclusive : Bool, finiteNegativeInertia false A hA≤finiteNegativeInertia inclusive B hB ∧
        finiteNegativeInertia inclusive B hB≤finiteNegativeInertia true A hA := by
  obtain ⟨δa,ha,hlo⟩ := exists_strict_negative_inertia_lower_radius A hA
  obtain ⟨δn,hn,hhi⟩ := exists_strict_negative_inertia_lower_radius (-A) hA.neg
  refine ⟨min δa δn,lt_min ha hn,?_⟩
  intro B hB hnear inclusive
  have ha' := hlo B hB (hnear.trans_le (min_le_left _ _))
  have hn' : ‖-B- -A‖<δn := by
    rw [show -B- -A=-(B-A) by abel,norm_neg]
    exact hnear.trans_le (min_le_right _ _)
  have hh := hhi (-B) hB.neg hn'
  have hAcomp := finiteNegativeInertia_add_neg_complement true A hA
  have hBcomp := finiteNegativeInertia_add_neg_complement true B hB
  simp only [Bool.not_true] at hAcomp hBcomp
  have hBg : finiteNegativeInertia true B hB≤finiteNegativeInertia true A hA := by omega
  cases inclusive
  · exact ⟨ha',(finiteNegativeInertia_strict_le_inclusive B hB).trans hBg⟩
  · exact ⟨ha'.trans (finiteNegativeInertia_strict_le_inclusive B hB),hBg⟩

end HighDimPolya

end
end

/-! ## Paired Inertia Crossing -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Set Metric
open scoped Classical ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5200000

private theorem interval_endpoints_eq_of_defect_zero {f lo gap : ℝ → ℕ}
    (hloc : ∀ s, ∃ δ>0, ∀ t, |t-s|<δ → lo s≤f t ∧ f t≤lo s+gap s)
    {a b : ℝ} (hab : a≤b) (hzero : ∀ r∈Icc a b,gap r=0) :
    f a=f b := by
  have hconst : IsLocallyConstant (fun r : ↥(Icc a b) => f r.val) := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro s
    obtain ⟨δ,hδ,hbr⟩ := hloc s.val
    refine ⟨(fun r : ↥(Icc a b) => r.val) ⁻¹' ball s.val δ,
      continuous_subtypeVal.isOpen_preimage _ isOpen_ball,mem_ball_self hδ,?_⟩
    intro t ht
    have ht' : |t.val-s.val|<δ := by
      have h : t.val∈ball s.val δ := ht
      simpa only [mem_ball,Real.dist_eq] using h
    have htbr := hbr t.val ht'
    have hsbr := hbr s.val (by simpa only [sub_self,abs_zero] using hδ)
    rw [hzero s.val s.property,add_zero] at htbr hsbr
    exact (le_antisymm htbr.2 htbr.1).trans (le_antisymm hsbr.2 hsbr.1).symm
  let : PreconnectedSpace (↥(Icc a b)) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  exact hconst.apply_eq_of_preconnectedSpace ⟨a,le_rfl,hab⟩ ⟨b,hab,le_rfl⟩

theorem interval_variation_le_sum_local_defect {f lo gap : ℝ → ℕ}
    (hloc : ∀ s, ∃ δ>0, ∀ t, |t-s|<δ → lo s≤f t ∧ f t≤lo s+gap s)
    (S : Finset ℝ) {a b : ℝ} (hab : a≤b) (hzero : ∀ r∈Icc a b,r∉S → gap r=0) :
    |(f b:ℤ) - f a|≤((∑ r ∈ S,gap r:ℕ):ℤ) := by
  induction S using Finset.strongInductionOn generalizing a b with
  | _ S ih =>
    let Si := S.filter (fun r => r∈Icc a b)
    by_cases hn : Si.Nonempty
    · let root := Si.min' hn
      obtain ⟨hrS,hr⟩ : root∈S ∧ root∈Icc a b := Finset.mem_filter.mp (Finset.min'_mem Si hn)
      obtain ⟨δ,hδ,hbr⟩ := hloc root
      let before := max a (root-δ/2)
      let after := min b (root+δ/2)
      have hBeforeA : a≤before := le_max_left _ _
      have hBeforeRoot : before≤root := max_le hr.1 (by linarith only [hδ])
      have hAfterB : after≤b := min_le_left _ _
      have hRootAfter : root≤after := le_min hr.2 (by linarith only [hδ])
      have hnBefore : |before-root|<δ := by
        rw [abs_of_nonpos (sub_nonpos.mpr hBeforeRoot)]
        have h := show root-δ/2≤before from le_max_right _ _
        linarith only [h,hδ]
      have hnAfter : |after-root|<δ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hRootAfter)]
        have h := show after≤root+δ/2 from min_le_right _ _
        linarith only [h,hδ]
      have heqBefore : f a=f before := by
        by_cases he : a=root
        · have h : before=a := max_eq_left (by linarith only [he,hδ])
          rw [h]
        · have hlt : before<root := max_lt (lt_of_le_of_ne hr.1 he) (by linarith only [hδ])
          apply interval_endpoints_eq_of_defect_zero hloc hBeforeA
          intro r h
          have hrab : r∈Icc a b := ⟨h.1,h.2.trans (hBeforeRoot.trans hr.2)⟩
          apply hzero r hrab
          intro hr'
          have hmin : root≤r := Finset.min'_le Si r (Finset.mem_filter.mpr ⟨hr',hrab⟩)
          exact (not_le_of_gt (h.2.trans_lt hlt)) hmin
      have hjump : |(f after:ℤ)-f before|≤(gap root:ℤ) := by
        obtain ⟨h₁,h₂⟩ := hbr before hnBefore
        obtain ⟨h₃,h₄⟩ := hbr after hnAfter
        apply abs_le.mpr
        constructor <;> omega
      have hrest : |(f b:ℤ)-f after|≤((∑ r ∈ S.erase root,gap r:ℕ):ℤ) := by
        by_cases he : root=b
        · have h : after=b := min_eq_left (by linarith only [he,hδ])
          simp only [h,sub_self,abs_zero,Int.natCast_nonneg]
        · have hlt : root<after := lt_min (lt_of_le_of_ne hr.2 he) (by linarith only [hδ])
          apply ih (S.erase root) (Finset.erase_ssubset hrS) hAfterB
          intro r h hrNot
          apply hzero r ⟨hr.1.trans (hRootAfter.trans h.1),h.2⟩
          intro hr'
          exact hrNot (Finset.mem_erase.mpr ⟨(hlt.trans_le h.1).ne.symm,hr'⟩)
      have hsum : (f b:ℤ)-f a=((f b:ℤ)-f after)+((f after:ℤ)-f before) := by
        rw [heqBefore]
        ring
      rw [hsum]
      calc
        _ ≤ |(f b:ℤ)-f after|+|(f after:ℤ)-f before| := abs_add_le _ _
        _ ≤ ((∑ r ∈ S.erase root,gap r:ℕ):ℤ)+(gap root:ℤ) := add_le_add hrest hjump
        _ = _ := by exact_mod_cast Finset.sum_erase_add S gap hrS
    · have hz (r : ℝ) (hr : r∈Icc a b) : gap r=0 := by
        apply hzero r hr
        intro hr'
        exact hn ⟨r,Finset.mem_filter.mpr ⟨hr',hr⟩⟩
      rw [interval_endpoints_eq_of_defect_zero hloc hab hz,sub_self,abs_zero]
      exact Int.natCast_nonneg _

section Affine
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

def pairedAffineInertiaPencil (J Z : H →L[ℂ] H) (u : ℝ) : H →L[ℂ] H :=
  J-(u:ℂ) • Z

omit [FiniteDimensional ℂ H] in
theorem pairedAffineInertiaPencil_isSelfAdjoint (J Z : H →L[ℂ] H)
    (hJ : IsSelfAdjoint J) (hZ : IsSelfAdjoint Z) (u : ℝ) :
    IsSelfAdjoint (pairedAffineInertiaPencil J Z u) := by
  have hu : IsSelfAdjoint ((u:ℂ) • Z) := by
    rw [isSelfAdjoint_iff,star_smul,hZ.star_eq]
    change conj (u:ℂ) • Z=(u:ℂ) • Z
    rw [Complex.conj_ofReal]
  exact hJ.sub hu

theorem abs_affineInertia_variation_le_sum_nullities (inclusive : Bool) (J Z : H →L[ℂ] H)
    (hJ : IsSelfAdjoint J) (hZ : IsSelfAdjoint Z) (S : Finset ℝ) {a b : ℝ} (hab : a≤b)
    (haway : ∀ r∈Icc a b,r∉S → IsUnit (pairedAffineInertiaPencil J Z r)) :
    let B := pairedAffineInertiaPencil J Z
    let hB := pairedAffineInertiaPencil_isSelfAdjoint J Z hJ hZ
    |(finiteNegativeInertia inclusive (B b) (hB b):ℤ)-finiteNegativeInertia inclusive (B a) (hB a)| ≤
      ((∑ r ∈ S,Module.finrank ℂ (LinearMap.ker (B r).toLinearMap):ℕ):ℤ) := by
  let B := pairedAffineInertiaPencil J Z
  let hB := pairedAffineInertiaPencil_isSelfAdjoint J Z hJ hZ
  let f := fun r => finiteNegativeInertia inclusive (B r) (hB r)
  let lo := fun r => finiteNegativeInertia false (B r) (hB r)
  let gap := fun r => Module.finrank ℂ (LinearMap.ker (B r).toLinearMap)
  have hloc (s : ℝ) : ∃ δ>0, ∀ t, |t-s|<δ → lo s≤f t ∧ f t≤lo s+gap s := by
    obtain ⟨δ,hδ,hbr⟩ := exists_finiteNegativeInertia_local_bracket (B s) (hB s)
    have hpos : 0<‖Z‖+1 := by positivity
    refine ⟨δ/(‖Z‖+1),div_pos hδ hpos,?_⟩
    intro t h
    have he : B t-B s=((s-t:ℝ):ℂ) • Z := by
      dsimp only [B,pairedAffineInertiaPencil]
      rw [Complex.ofReal_sub,sub_smul]
      abel
    have hn : ‖B t-B s‖<δ := by
      rw [he,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm s t]
      have h' := (lt_div_iff₀ hpos).mp h
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg (t-s))).trans_lt h'
    have hb := hbr (B t) (hB t) hn inclusive
    exact ⟨hb.1,hb.2.trans_eq (finiteNegativeInertia_inclusive_eq_strict_add_nullity (B s) (hB s))⟩
  apply interval_variation_le_sum_local_defect (f := f) (lo := lo) (gap := gap) hloc S hab
  intro r hr hrS
  have hk : LinearMap.ker (B r).toLinearMap=⊥ :=
    (LinearMap.isUnit_iff_ker_eq_bot _).mp (isUnit_iff_isUnit_toLinearMap.mp (haway r hr hrS))
  change Module.finrank ℂ (LinearMap.ker (B r).toLinearMap)=0
  rw [hk,finrank_bot]

end Affine
end HighDimPolya

end
end

/-! ## Paired Crossing Multiplicity -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

section Crossing
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]

omit [CompleteSpace H] [FiniteDimensional ℂ H] in
theorem pairedAffineInertiaPencil_ker_eq_crossing_eigenspace (J Z : H →L[ℂ] H) (hJJ : J*J=1)
    {u : ℝ} (hu : u≠0) :
    LinearMap.ker (pairedAffineInertiaPencil J Z u).toLinearMap =
      Module.End.eigenspace (J*Z).toLinearMap ((u⁻¹:ℝ):ℂ) := by
  ext v
  rw [LinearMap.mem_ker,Module.End.mem_eigenspace_iff]
  change J v-(u:ℂ) • Z v=0 ↔ J (Z v)=((u⁻¹:ℝ):ℂ) • v
  rw [sub_eq_zero]
  have hJ (w : H) : J (J w)=w := by
    change (J*J) w=w
    rw [hJJ]; rfl
  have hInv : ((u⁻¹:ℝ):ℂ)*(u:ℂ)=1 := by
    rw [← Complex.ofReal_mul,inv_mul_cancel₀ hu,Complex.ofReal_one]
  have hInv' : (u:ℂ)*((u⁻¹:ℝ):ℂ)=1 := by rw [mul_comm,hInv]
  constructor
  · intro hv
    have hh : J (J v)=J ((u:ℂ) • Z v) := congrArg J hv
    rw [hJ,map_smul] at hh
    calc
      _ = ((u⁻¹:ℝ):ℂ) • ((u:ℂ) • J (Z v)) := by rw [smul_smul,hInv,one_smul]
      _ = _ := congrArg (fun x : H => ((u⁻¹:ℝ):ℂ) • x) hh.symm
  · intro hv
    have hh : J (J (Z v))=J (((u⁻¹:ℝ):ℂ) • v) := congrArg J hv
    rw [hJ,map_smul] at hh
    calc
      _ = (u:ℂ) • (((u⁻¹:ℝ):ℂ) • J v) := by rw [smul_smul,hInv',one_smul]
      _ = _ := congrArg (fun x : H => (u:ℂ) • x) hh.symm

def pairedPositiveCrossingRoots (J Z : H →L[ℂ] H) : Finset ℂ :=
  (J*Z).toLinearMap.charpoly.roots.toFinset.filter (fun z => z.im=0 ∧ 1≤z.re)

def pairedCrossingMultiplicity (J Z : H →L[ℂ] H) : ℕ :=
  ∑ z ∈ pairedPositiveCrossingRoots J Z,(J*Z).toLinearMap.charpoly.rootMultiplicity z

private theorem finiteNegativeInertia_eq_of_operator_eq (inclusive : Bool)
    {A B : H →L[ℂ] H} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B) (h : A=B) :
    finiteNegativeInertia inclusive A hA=finiteNegativeInertia inclusive B hB := by
  subst B
  rfl

theorem abs_involution_inertia_change_le_crossingMultiplicity (inclusive : Bool) (J Z : H →L[ℂ] H)
    (hJ : IsSelfAdjoint J) (hJJ : J*J=1) (hZ : IsSelfAdjoint Z) :
    |(finiteNegativeInertia inclusive (J-Z) (hJ.sub hZ):ℤ)-finiteNegativeInertia inclusive J hJ|≤
      (pairedCrossingMultiplicity J Z:ℤ) := by
  let K : Module.End ℂ H := (J*Z).toLinearMap
  let roots := pairedPositiveCrossingRoots J Z
  let time := fun z : ℂ => z.re⁻¹
  let S := roots.image time
  let B := pairedAffineInertiaPencil J Z
  let hB := pairedAffineInertiaPencil_isSelfAdjoint J Z hJ hZ
  have hJunit : IsUnit J := ⟨⟨J,J,hJJ,hJJ⟩,rfl⟩
  have h0 : B 0=J := by simp [B,pairedAffineInertiaPencil]
  have h1 : B 1=J-Z := by simp [B,pairedAffineInertiaPencil]
  have haway (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (htS : t∉S) :
      IsUnit (B t) := by
    by_cases ht₀ : t=0
    · rw [ht₀,h0]
      exact hJunit
    have htpos : 0<t := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
    by_contra hunit
    have heig : K.HasEigenvalue ((t⁻¹:ℝ):ℂ) := by
      rw [Module.End.hasEigenvalue_iff,← pairedAffineInertiaPencil_ker_eq_crossing_eigenspace J Z hJJ ht₀]
      exact fun hk => hunit (isUnit_iff_isUnit_toLinearMap.mpr ((LinearMap.isUnit_iff_ker_eq_bot _).mpr hk))
    have hroot : ((t⁻¹:ℝ):ℂ)∈K.charpoly.roots :=
      (Polynomial.mem_roots K.charpoly_monic.ne_zero).mpr
        ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp heig)
    have hin : ((t⁻¹:ℝ):ℂ)∈roots := Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr hroot,by
        simp only [Complex.ofReal_im,Complex.ofReal_re,true_and]
        exact (one_le_inv₀ htpos).mpr ht.2⟩
    exact htS (Finset.mem_image.mpr ⟨_,hin,by simp only [time,Complex.ofReal_re,inv_inv]⟩)
  have hsum : (∑ r ∈ S,Module.finrank ℂ (LinearMap.ker (B r).toLinearMap))≤
      pairedCrossingMultiplicity J Z := by
    have hinj (z : ℂ) (hz : z∈roots) (w : ℂ) (hw : w∈roots) (he : time z=time w) : z=w := by
      have hi := (Finset.mem_filter.mp hz).2.1
      have hi' := (Finset.mem_filter.mp hw).2.1
      apply Complex.ext
      · exact inv_injective he
      · exact hi.trans hi'.symm
    change (∑ r ∈ roots.image time,Module.finrank ℂ (LinearMap.ker (B r).toLinearMap)) ≤
      ∑ z ∈ roots,K.charpoly.rootMultiplicity z
    rw [Finset.sum_image hinj]
    apply Finset.sum_le_sum
    intro z hz
    have h := (Finset.mem_filter.mp hz).2
    have ht : 0<time z := inv_pos.mpr (zero_lt_one.trans_le h.2)
    have hreal : (z.re:ℂ)=z := Complex.ext (by simp) (by simp [h.1])
    have he := pairedAffineInertiaPencil_ker_eq_crossing_eigenspace J Z hJJ ht.ne'
    change LinearMap.ker (B (time z)).toLinearMap=Module.End.eigenspace K (((z.re⁻¹)⁻¹:ℝ):ℂ) at he
    rw [inv_inv,hreal] at he
    rw [he]
    exact LinearMap.finrank_eigenspace_le K z
  have hvar := abs_affineInertia_variation_le_sum_nullities inclusive J Z hJ hZ S
    (by norm_num : (0:ℝ)≤1) haway
  have hc0 := finiteNegativeInertia_eq_of_operator_eq inclusive (hB 0) hJ h0
  have hc1 := finiteNegativeInertia_eq_of_operator_eq inclusive (hB 1) (hJ.sub hZ) h1
  dsimp only at hvar
  rw [hc0,hc1] at hvar
  exact hvar.trans (by exact_mod_cast hsum)

end Crossing

theorem abs_finiteWeightedCount_involution_cutoff_le_crossingMultiplicity {H G : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H]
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
    |(finiteEigenCountAbove inclusive (pairedWeightedOperator U (S+D))
        (pairedWeightedOperator_isSelfAdjoint U (S+D) hU (hS.add hD)) level:ℤ) -
      finiteEigenCountAbove inclusive (pairedWeightedOperator U S)
        (pairedWeightedOperator_isSelfAdjoint U S hU hS) level| ≤
      ((Finset.univ.filter (fun i => T < |pairedFiniteEigenvalues Z hZ i|)).card:ℤ) +
      (pairedCrossingMultiplicity J Z₀:ℤ) := by
  let A := pairedPhysicalPencil S level U
  let hA := pairedPhysicalPencil_isSelfAdjoint S U hS hU.isSelfAdjoint level
  let Z := pairedInertiaReduced A L
  let hZ := pairedInertiaReduced_isSelfAdjoint A hA L
  let Z₀ := pairedSpectralCutoff T Z hZ
  have hmain := abs_finiteWeightedCount_involution_cutoff_bound inclusive U S hU hUi hS level hAU L J hJ hJJ hT
  have hrest := abs_involution_inertia_change_le_crossingMultiplicity inclusive J Z₀ hJ hJJ
    (pairedSpectralCutoff_isSelfAdjoint T Z hZ)
  exact hmain.trans (add_le_add le_rfl hrest)

end HighDimPolya

end
end

/-! ## Paired Involution Square Energy -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped ENNReal InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H]

theorem hilbertSchmidtEnergy_toReal_eq_trace_star_mul (T : H →L[ℂ] H) (basis : HilbertBasis ι ℂ H) :
    (hilbertSchmidtEnergy T basis).toReal = (finiteOperatorTraceCLM (star T*T)).re := by
  let b := stdOrthonormalBasis ℂ H
  rw [hilbertSchmidtEnergy_basis_independent T basis b.toHilbertBasis,hilbertSchmidtEnergy,
    tsum_fintype,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    finiteOperatorTraceCLM_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [OrthonormalBasis.coe_toHilbertBasis,ENNReal.toReal_ofReal (sq_nonneg _),star_eq_adjoint]
  change ‖T (b i)‖^2=(⟪b i,adjoint T (T (b i))⟫_ℂ).re
  rw [adjoint_inner_right]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (T (b i))).symm

omit [CompleteSpace H] in
private theorem finiteOperatorTraceCLM_mul_cyclic (A B : H →L[ℂ] H) :
    finiteOperatorTraceCLM (A*B)=finiteOperatorTraceCLM (B*A) := by
  rw [finiteOperatorTraceCLM_apply,finiteOperatorTraceCLM_apply]
  exact LinearMap.trace_mul_comm ℂ A.toLinearMap B.toLinearMap

theorem hilbertSchmidtEnergy_involution_pow_two_eq_pairedTrace (J Z : H →L[ℂ] H)
    (hJ : IsSelfAdjoint J) (hJJ : J*J=1) (hZ : IsSelfAdjoint Z) (basis : HilbertBasis ι ℂ H) :
    (hilbertSchmidtEnergy ((J*Z)^2) basis).toReal =
      (pairedBlockTrace J (Z*Z) (Z*Z)).re := by
  have hmul : star ((J*Z)^2)*(J*Z)^2 = (Z*J*(Z*Z)*J)*Z := by
    simp only [pow_two,star_mul,hJ.star_eq,hZ.star_eq]
    calc
      _ = Z*J*Z*(J*J)*Z*J*Z := by noncomm_ring
      _ = _ := by rw [hJJ,mul_one]; noncomm_ring
  rw [hilbertSchmidtEnergy_toReal_eq_trace_star_mul,hmul,finiteOperatorTraceCLM_mul_cyclic,pairedBlockTrace,
    isSelfAdjoint_iff'.mp hJ]
  apply congrArg Complex.re
  apply congrArg finiteOperatorTraceCLM
  change Z*(Z*J*(Z*Z)*J)=(Z*Z)*(J*((Z*Z)*J))
  noncomm_ring

theorem hilbertSchmidtEnergy_involution_cutoff_le_filter (T : ℝ) (J Z : H →L[ℂ] H)
    (hJ : IsSelfAdjoint J) (hJJ : J*J=1) (hZ : IsSelfAdjoint Z) (basis : HilbertBasis ι ℂ H) :
    (hilbertSchmidtEnergy ((J*pairedSpectralCutoff T Z hZ)^2) basis).toReal ≤
      (1+T^2)^2*(pairedBlockTrace J (pairedRealFilter 1 Z) (pairedRealFilter 1 Z)).re := by
  rw [hilbertSchmidtEnergy_involution_pow_two_eq_pairedTrace J _ hJ hJJ
    (pairedSpectralCutoff_isSelfAdjoint T Z hZ)]
  exact pairedSpectralCutoff_trace_square_le T J Z hZ Z hZ

end HighDimPolya

end
end

/-! ## Paired Crossing Energy -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

universe v

private theorem hilbertSchmidtEnergy_toReal_finite_sum {space ι : Type*} [NormedAddCommGroup space]
    [InnerProductSpace ℂ space] [CompleteSpace space] [Fintype ι] (operator : space →L[ℂ] space)
    (basis : OrthonormalBasis ι ℂ space) :
    (hilbertSchmidtEnergy operator basis.toHilbertBasis).toReal =
      ∑ idx, ‖operator (basis idx)‖^2 := by
  rw [hilbertSchmidtEnergy,tsum_fintype,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
  simp only [OrthonormalBasis.coe_toHilbertBasis,ENNReal.toReal_ofReal (sq_nonneg _)]

theorem charpoly_largeRoots_card_le_hilbertSchmidtEnergy_sq {space : Type v} {ι : Type*}
    [NormedAddCommGroup space] [InnerProductSpace ℂ space] [CompleteSpace space]
    [FiniteDimensional ℂ space] (operator : space →L[ℂ] space) (basis : HilbertBasis ι ℂ space)
    (accept : ℂ → Prop) [DecidablePred accept] (haccept : ∀ root, accept root → 1≤‖root‖) :
    ((operator.toLinearMap.charpoly.roots.filter accept).card:ℝ) ≤
      (hilbertSchmidtEnergy (operator^2) basis).toReal := by
  suffices h : ∀ (dim : ℕ) (space : Type v) [NormedAddCommGroup space] [InnerProductSpace ℂ space]
      [CompleteSpace space] [FiniteDimensional ℂ space], Module.finrank ℂ space=dim →
      ∀ (operator : space →L[ℂ] space), ((operator.toLinearMap.charpoly.roots.filter accept).card:ℝ) ≤
        (hilbertSchmidtEnergy (operator^2) (stdOrthonormalBasis ℂ space).toHilbertBasis).toReal by
    rw [hilbertSchmidtEnergy_basis_independent (operator^2) basis (stdOrthonormalBasis ℂ space).toHilbertBasis]
    exact h _ space rfl operator
  intro dim
  induction dim using Nat.strong_induction_on with
  | ind dim ih =>
    intro space _ _ _ _ hdim operator
    by_cases hzero : dim=0
    · have hdegree : operator.toLinearMap.charpoly.natDegree=0 := by
        rw [LinearMap.charpoly_natDegree,hdim,hzero]
      have hroots : operator.toLinearMap.charpoly.roots=0 := Multiset.card_eq_zero.mp
        (Nat.eq_zero_of_le_zero (hdegree ▸ Polynomial.card_roots' operator.toLinearMap.charpoly))
      simpa only [hroots,Multiset.filter_zero,Multiset.card_zero,Nat.cast_zero] using
        (ENNReal.toReal_nonneg (a := hilbertSchmidtEnergy (operator^2)
          (stdOrthonormalBasis ℂ space).toHilbertBasis))
    let : Nontrivial space := Module.finrank_pos_iff.mp (hdim ▸ Nat.pos_of_ne_zero hzero :
      0 < Module.finrank ℂ space)
    obtain ⟨root,hroot⟩ := Module.End.exists_eigenvalue operator.toLinearMap
    obtain ⟨vector,hvector⟩ := hroot.exists_hasEigenvector
    obtain ⟨hvectorEq,hvectorNe⟩ := Module.End.hasEigenvector_iff.mp hvector
    have heigen : operator vector=root • vector := Module.End.mem_eigenspace_iff.mp hvectorEq
    let line : Submodule ℂ space := Submodule.span ℂ {vector}
    have hlineDim : Module.finrank ℂ line=1 := finrank_span_singleton hvectorNe
    have hrestDim : Module.finrank ℂ lineᗮ<dim := by
      have hh := line.finrank_add_finrank_orthogonal
      rw [hlineDim,hdim] at hh
      omega
    let : CompleteSpace lineᗮ := FiniteDimensional.completeSpace ℂ _
    let compressed : lineᗮ →L[ℂ] lineᗮ :=
      lineᗮ.orthogonalProjectionOnto.comp (operator.comp lineᗮ.subtypeL)
    let first := (stdOrthonormalBasis ℂ line).reindex (finCongr hlineDim)
    let rest := stdOrthonormalBasis ℂ lineᗮ
    let joined := (first.prod rest).map line.orthogonalDecomposition.symm
    have hleft (source : line) : operator (source:space)=root • (source:space) := by
      obtain ⟨scalar,hscalar⟩ := Submodule.mem_span_singleton.mp source.property
      rw [← hscalar,map_smul,heigen,smul_smul,smul_smul,mul_comm scalar root]
    have hjoinedLeft (idx : Fin 1) : joined (Sum.inl idx)=(first idx:space) := by
      simp [joined,OrthonormalBasis.prod_apply]
    have hjoinedRight (idx : Fin (Module.finrank ℂ lineᗮ)) : joined (Sum.inr idx)=(rest idx:space) := by
      simp [joined,OrthonormalBasis.prod_apply]
    let mat := LinearMap.toMatrix joined.toBasis joined.toBasis operator.toLinearMap
    have hentry (row col : Fin 1 ⊕ Fin (Module.finrank ℂ lineᗮ)) :
        mat row col=⟪joined row,operator (joined col)⟫_ℂ := by
      dsimp only [mat]
      simp only [LinearMap.toMatrix_apply,joined.coe_toBasis,joined.coe_toBasis_repr_apply,
        joined.repr_apply_apply,ContinuousLinearMap.coe_coe]
    have hfirstBlock : mat.toBlocks₁₁=Matrix.diagonal (fun _ : Fin 1 => root) := by
      ext row col
      change mat (Sum.inl row) (Sum.inl col) = _
      have hsame : row=col := Subsingleton.elim _ _
      subst row
      rw [hentry,hjoinedLeft,hleft,inner_smul_right,Matrix.diagonal_apply_eq,
        ← Submodule.coe_inner]
      simp
    have hlower : mat.toBlocks₂₁=0 := by
      ext row col
      change mat (Sum.inr row) (Sum.inl col)=0
      rw [hentry,hjoinedLeft,hjoinedRight,hleft,inner_smul_right,
        ← inner_conj_symm,Submodule.inner_right_of_mem_orthogonal (first col).property (rest row).property]
      simp
    have hrestBlock : mat.toBlocks₂₂=LinearMap.toMatrix rest.toBasis rest.toBasis compressed.toLinearMap := by
      ext row col
      change mat (Sum.inr row) (Sum.inr col)=_
      rw [hentry,hjoinedRight,hjoinedRight,LinearMap.toMatrix_apply,rest.coe_toBasis,
        rest.coe_toBasis_repr_apply,rest.repr_apply_apply]
      exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left (rest row)
        (operator (rest col:space))).symm
    have hpoly : operator.toLinearMap.charpoly =
        (Polynomial.X-Polynomial.C root)*compressed.toLinearMap.charpoly := by
      rw [← LinearMap.charpoly_toMatrix operator.toLinearMap joined.toBasis]
      change mat.charpoly=_
      rw [← Matrix.fromBlocks_toBlocks mat,hfirstBlock,hlower,hrestBlock,Matrix.charpoly_fromBlocks_zero₂₁,
        Matrix.charpoly_diagonal,LinearMap.charpoly_toMatrix]
      simp
    have hroots : operator.toLinearMap.charpoly.roots = {root}+compressed.toLinearMap.charpoly.roots := by
      rw [hpoly,Polynomial.roots_mul (hpoly ▸ operator.toLinearMap.charpoly_monic.ne_zero),
        Polynomial.roots_X_sub_C]
    have hterm : ((({root} : Multiset ℂ).filter accept).card:ℝ) ≤ ‖root^2‖^2 := by
      by_cases hyes : accept root
      · rw [Multiset.filter_singleton,ite_eq_left hyes,Multiset.card_singleton,Nat.cast_one,norm_pow]
        exact one_le_pow₀ (one_le_pow₀ (haccept root hyes))
      · rw [Multiset.filter_singleton,ite_eq_right hyes,Multiset.empty_eq_zero,Multiset.card_zero,Nat.cast_zero]
        exact sq_nonneg _
    have hcorner (source : lineᗮ) :
        (compressed^2) source=lineᗮ.orthogonalProjectionOnto ((operator^2) (source:space)) := by
      have hsplit := line.starProjection_add_starProjection_orthogonal (operator (source:space))
      have hann (inside : line) : lineᗮ.orthogonalProjectionOnto (operator (inside:space))=0 :=
        hleft inside ▸ map_smul lineᗮ.orthogonalProjectionOnto root (inside:space) ▸
          (by simp [Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero inside.property])
      have hsplit' := congrArg (fun point : space => lineᗮ.orthogonalProjectionOnto (operator point)) hsplit
      change lineᗮ.orthogonalProjectionOnto (operator (lineᗮ.orthogonalProjectionOnto
        (operator (source:space)):space)) =
        lineᗮ.orthogonalProjectionOnto (operator (operator (source:space)))
      simpa only [Submodule.starProjection_apply,map_add,hann,zero_add] using hsplit'
    have htail := ih _ hrestDim _ rfl compressed
    rw [hilbertSchmidtEnergy_toReal_finite_sum] at htail
    rw [hroots,Multiset.filter_add,Multiset.card_add,Nat.cast_add,
      hilbertSchmidtEnergy_basis_independent (operator^2) _ joined.toHilbertBasis,
      hilbertSchmidtEnergy_toReal_finite_sum,Fintype.sum_sum_type]
    apply add_le_add
    · rw [Fintype.sum_unique,hjoinedLeft]
      have hnorm : ‖(operator^2) (first default:space)‖^2=‖root^2‖^2 := by
        have hunit : ‖(first default:space)‖=1 := first.orthonormal.norm_eq_one _
        change ‖operator (operator (first default:space))‖^2=‖root^2‖^2
        simp only [pow_two,hleft,map_smul,smul_smul,norm_smul,hunit,mul_one]
      exact hnorm ▸ hterm
    · refine htail.trans (Finset.sum_le_sum fun idx _ => ?_)
      rw [hjoinedRight,hcorner]
      gcongr
      exact lineᗮ.norm_orthogonalProjectionOnto_apply_le _

theorem pairedCrossingMultiplicity_le_hilbertSchmidtEnergy {space ι : Type*}
    [NormedAddCommGroup space] [InnerProductSpace ℂ space] [CompleteSpace space]
    [FiniteDimensional ℂ space] (sign reduced : space →L[ℂ] space) (basis : HilbertBasis ι ℂ space) :
    (pairedCrossingMultiplicity sign reduced:ℝ) ≤
      (hilbertSchmidtEnergy ((sign*reduced)^2) basis).toReal := by
  let poly := (sign*reduced).toLinearMap.charpoly
  let accept := fun root : ℂ => root.im=0 ∧ 1≤root.re
  have hcard : pairedCrossingMultiplicity sign reduced=(poly.roots.filter accept).card := by
    change ∑ root ∈ poly.roots.toFinset.filter accept,poly.rootMultiplicity root=_
    calc
      _ = ∑ root ∈ poly.roots.toFinset.filter accept,(poly.roots.filter accept).count root := by
        apply Finset.sum_congr rfl
        intro root hroot
        rw [Multiset.count_filter_of_pos (Finset.mem_filter.mp hroot).2,Polynomial.count_roots]
      _ = _ := Multiset.sum_count_eq_card (by
        intro root hroot
        have hh := Multiset.mem_filter.mp hroot
        exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hh.1,hh.2⟩)
  rw [hcard]
  exact charpoly_largeRoots_card_le_hilbertSchmidtEnergy_sq (sign*reduced) basis accept
    (fun root hroot => hroot.2.trans (Complex.re_le_norm root))

theorem abs_finiteWeightedCount_involution_cutoff_le_filters {space auxiliary : Type*}
    [NormedAddCommGroup space] [InnerProductSpace ℂ space] [CompleteSpace space]
    [FiniteDimensional ℂ space] [NormedAddCommGroup auxiliary] [InnerProductSpace ℂ auxiliary]
    [CompleteSpace auxiliary] [FiniteDimensional ℂ auxiliary]
    (inclusive : Bool) (weight reference : space →L[ℂ] space) (hweight : weight.IsPositive)
    (hweightUnit : IsUnit weight) (href : IsSelfAdjoint reference) (level : ℝ)
    (hpencil : IsUnit (pairedPhysicalPencil reference level weight))
    (coupling : auxiliary →L[ℂ] space) (sign : auxiliary →L[ℂ] auxiliary)
    (hsign : IsSelfAdjoint sign) (hinvol : sign*sign=1) {cutoff : ℝ} (hcut : 0<cutoff) :
    let perturbation := pairedInertiaCoupling coupling sign
    let hperturbation := pairedInertiaCoupling_isSelfAdjoint coupling sign hsign
    let reduced := pairedInertiaReduced (pairedPhysicalPencil reference level weight) coupling
    |(finiteEigenCountAbove inclusive (pairedWeightedOperator weight (reference+perturbation))
        (pairedWeightedOperator_isSelfAdjoint weight _ hweight (href.add hperturbation)) level:ℝ) -
      finiteEigenCountAbove inclusive (pairedWeightedOperator weight reference)
        (pairedWeightedOperator_isSelfAdjoint weight _ hweight href) level| ≤
      2*(finiteOperatorTraceCLM (pairedRealFilter cutoff⁻¹ reduced)).re +
        (1+cutoff^2)^2*(pairedBlockTrace sign (pairedRealFilter 1 reduced) (pairedRealFilter 1 reduced)).re := by
  let reduced := pairedInertiaReduced (pairedPhysicalPencil reference level weight) coupling
  let hreduced := pairedInertiaReduced_isSelfAdjoint _
    (pairedPhysicalPencil_isSelfAdjoint reference weight href hweight.isSelfAdjoint level) coupling
  let retained := pairedSpectralCutoff cutoff reduced hreduced
  let basis := (stdOrthonormalBasis ℂ auxiliary).toHilbertBasis
  have hcount := abs_finiteWeightedCount_involution_cutoff_le_crossingMultiplicity inclusive
    weight reference hweight hweightUnit href level hpencil coupling sign hsign hinvol hcut.le
  have hreal := (Int.cast_le (R := ℝ)).mpr hcount
  push_cast at hreal
  have hrank := finrank_range_sub_pairedSpectralCutoff_le_filter_trace hcut reduced hreduced
  rw [finrank_range_sub_pairedSpectralCutoff hcut.le reduced hreduced,← finiteOperatorTraceCLM_apply] at hrank
  have henergy := (pairedCrossingMultiplicity_le_hilbertSchmidtEnergy sign retained basis).trans
    (hilbertSchmidtEnergy_involution_cutoff_le_filter cutoff sign reduced hsign hinvol hreduced basis)
  exact hreal.trans (add_le_add hrank henergy)

end HighDimPolya

end
end

/-! ## Paired Finite Block Trace -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {label : Type*} [Fintype label] {blocks : label → Type*}
  [∀ idx, NormedAddCommGroup (blocks idx)] [∀ idx, InnerProductSpace ℂ (blocks idx)]
  [∀ idx, CompleteSpace (blocks idx)] [∀ idx, FiniteDimensional ℂ (blocks idx)]

local instance : FiniteDimensional ℂ (PiLp 2 blocks) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (∀ idx, blocks idx)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ idx, blocks idx)).injective

def pairedFiniteBlockDiagonal :
    (∀ idx, blocks idx →L[ℂ] blocks idx) →+* (PiLp 2 blocks →L[ℂ] PiLp 2 blocks) where
  toFun operators := (PiLp.continuousLinearEquiv 2 ℂ blocks).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun idx => (operators idx).comp (PiLp.proj 2 blocks idx))
  map_zero' := by ext point idx; rfl
  map_one' := by ext point idx; rfl
  map_add' _ _ := by ext point idx; rfl
  map_mul' _ _ := by ext point idx; rfl

omit [∀ (idx : label), CompleteSpace (blocks idx)] [∀ (idx : label), FiniteDimensional ℂ (blocks idx)] in
@[simp] theorem pairedFiniteBlockDiagonal_apply (operators : ∀ idx, blocks idx →L[ℂ] blocks idx)
    (point : PiLp 2 blocks) (idx : label) :
    (pairedFiniteBlockDiagonal operators point) idx=operators idx (point idx) := rfl

def pairedFiniteBlockInclusion (idx : label) : blocks idx →L[ℂ] PiLp 2 blocks :=
  (PiLp.continuousLinearEquiv 2 ℂ blocks).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℂ blocks idx)

omit [Fintype label] [∀ (idx : label), CompleteSpace (blocks idx)] [∀ (idx : label), FiniteDimensional ℂ (blocks idx)] in
@[simp] theorem pairedFiniteBlockInclusion_apply (idx : label) (point : blocks idx) :
    pairedFiniteBlockInclusion idx point=PiLp.single 2 idx point := rfl

def pairedFiniteBlockEntry (operator : PiLp 2 blocks →L[ℂ] PiLp 2 blocks)
    (row col : label) : blocks col →L[ℂ] blocks row :=
  (PiLp.proj 2 blocks row).comp (operator.comp (pairedFiniteBlockInclusion col))

omit [Fintype label] [∀ (idx : label), CompleteSpace (blocks idx)] [∀ (idx : label), FiniteDimensional ℂ (blocks idx)] in
@[simp] theorem pairedFiniteBlockEntry_apply (operator : PiLp 2 blocks →L[ℂ] PiLp 2 blocks)
    (row col : label) (point : blocks col) :
    pairedFiniteBlockEntry operator row col point=(operator (PiLp.single 2 col point)) row := rfl

omit [∀ (idx : label), CompleteSpace (blocks idx)] [∀ (idx : label), FiniteDimensional ℂ (blocks idx)] in
private theorem inner_pairedFiniteBlockInclusion (idx : label) (point : blocks idx)
    (target : PiLp 2 blocks) :
    ⟪pairedFiniteBlockInclusion idx point,target⟫_ℂ=⟪point,target idx⟫_ℂ := by
  rw [pairedFiniteBlockInclusion_apply,PiLp.inner_apply]
  rw [Fintype.sum_eq_single idx]
  · rw [PiLp.single_eq_same]
  · intro other hne
    rw [PiLp.single_eq_of_ne 2 hne,inner_zero_left]

omit [∀ (idx : label), FiniteDimensional ℂ (blocks idx)] in
theorem pairedFiniteBlockEntry_adjoint (operator : PiLp 2 blocks →L[ℂ] PiLp 2 blocks)
    (row col : label) :
    pairedFiniteBlockEntry (adjoint operator) row col =
      adjoint (pairedFiniteBlockEntry operator col row) := by
  apply ContinuousLinearMap.ext
  intro source
  apply ext_inner_left ℂ
  intro target
  calc
    _ = ⟪pairedFiniteBlockInclusion row target,adjoint operator (pairedFiniteBlockInclusion col source)⟫_ℂ :=
      (inner_pairedFiniteBlockInclusion _ _ _).symm
    _ = ⟪operator (pairedFiniteBlockInclusion row target),pairedFiniteBlockInclusion col source⟫_ℂ :=
      adjoint_inner_right _ _ _
    _ = ⟪pairedFiniteBlockEntry operator col row target,source⟫_ℂ := by
      rw [← inner_conj_symm,inner_pairedFiniteBlockInclusion,inner_conj_symm]
      rfl
    _ = _ := (adjoint_inner_right _ _ _).symm

omit [∀ (idx : label), CompleteSpace (blocks idx)] [∀ (idx : label), FiniteDimensional ℂ (blocks idx)] in
theorem pairedFiniteBlock_apply_eq_sum_entries (operator : PiLp 2 blocks →L[ℂ] PiLp 2 blocks)
    (point : PiLp 2 blocks) (row : label) :
    (operator point) row=∑ col,pairedFiniteBlockEntry operator row col (point col) := by
  have hsum : (∑ idx,pairedFiniteBlockInclusion idx (point idx))=point := by
    apply (PiLp.continuousLinearEquiv 2 ℂ blocks).injective
    rw [map_sum]
    exact LinearMap.sum_single_apply blocks (PiLp.continuousLinearEquiv 2 ℂ blocks point)
  have h := congrArg (PiLp.proj 2 blocks row ∘L operator) hsum
  rw [map_sum] at h
  exact h.symm

omit [∀ (idx : label), CompleteSpace (blocks idx)] in
theorem finiteOperatorTraceCLM_eq_sum_finiteBlockEntries (operator : PiLp 2 blocks →L[ℂ] PiLp 2 blocks) :
    finiteOperatorTraceCLM operator=∑ idx,finiteOperatorTraceCLM (pairedFiniteBlockEntry operator idx idx) := by
  let localBases := fun idx : label => stdOrthonormalBasis ℂ (blocks idx)
  let basis := Pi.orthonormalBasis localBases
  rw [finiteOperatorTraceCLM_apply,LinearMap.trace_eq_matrix_trace ℂ basis.toBasis,Matrix.trace,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro idx _
  rw [finiteOperatorTraceCLM_sum]
  apply Finset.sum_congr rfl
  intro coord _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,basis.coe_toBasis_repr_apply,basis.repr_apply_apply,basis.coe_toBasis]
  have hbasis : basis ⟨idx,coord⟩=pairedFiniteBlockInclusion idx (localBases idx coord) :=
    Pi.orthonormalBasis_apply _ _
  rw [hbasis,inner_pairedFiniteBlockInclusion]
  rfl

omit [∀ (idx : label), CompleteSpace (blocks idx)] in
theorem finiteOperatorTraceCLM_finiteBlockDiagonal (operators : ∀ idx, blocks idx →L[ℂ] blocks idx) :
    finiteOperatorTraceCLM (pairedFiniteBlockDiagonal operators)=∑ idx,finiteOperatorTraceCLM (operators idx) := by
  rw [finiteOperatorTraceCLM_eq_sum_finiteBlockEntries]
  apply Finset.sum_congr rfl
  intro idx _
  congr 1
  ext point
  rw [pairedFiniteBlockEntry_apply,pairedFiniteBlockDiagonal_apply,PiLp.single_eq_same]

theorem pairedBlockTrace_finiteBlockDiagonal_eq_sum (coupler : PiLp 2 blocks →L[ℂ] PiLp 2 blocks)
    (left right : ∀ idx, blocks idx →L[ℂ] blocks idx) :
    pairedBlockTrace coupler (pairedFiniteBlockDiagonal left) (pairedFiniteBlockDiagonal right) =
      ∑ row,∑ col,pairedBlockTrace (pairedFiniteBlockEntry coupler row col) (left row) (right col) := by
  rw [pairedBlockTrace,finiteOperatorTraceCLM_eq_sum_finiteBlockEntries]
  apply Finset.sum_congr rfl
  intro row _
  let entries := fun col => pairedFiniteBlockEntry coupler row col
  have hop : pairedFiniteBlockEntry ((pairedFiniteBlockDiagonal left).comp
      (coupler.comp ((pairedFiniteBlockDiagonal right).comp (adjoint coupler)))) row row =
      ∑ col, (left row).comp ((entries col).comp ((right col).comp (adjoint (entries col)))) := by
    apply ContinuousLinearMap.ext
    intro point
    change (left row) ((coupler (pairedFiniteBlockDiagonal right (adjoint coupler
      (pairedFiniteBlockInclusion row point)))) row)=_
    rw [pairedFiniteBlock_apply_eq_sum_entries,map_sum,sum_apply]
    apply Finset.sum_congr rfl
    intro col _
    rw [pairedFiniteBlockDiagonal_apply,← pairedFiniteBlockEntry_adjoint]
    rfl
  rw [hop,map_sum]
  rfl

theorem pairedBlockTrace_finiteBlockDiagonal_eq_offDiagonal (coupler : PiLp 2 blocks →L[ℂ] PiLp 2 blocks)
    (hzero : ∀ idx, pairedFiniteBlockEntry coupler idx idx=0)
    (left right : ∀ idx, blocks idx →L[ℂ] blocks idx) :
    pairedBlockTrace coupler (pairedFiniteBlockDiagonal left) (pairedFiniteBlockDiagonal right) =
      ∑ row,∑ col ∈ Finset.univ.filter (fun col => row≠col),
        pairedBlockTrace (pairedFiniteBlockEntry coupler row col) (left row) (right col) := by
  rw [pairedBlockTrace_finiteBlockDiagonal_eq_sum]
  apply Finset.sum_congr rfl
  intro row _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro col _
  by_cases hne : row≠col
  · rw [ite_eq_left hne]
  · have heq := not_ne_iff.mp hne
    subst col
    simp [hzero,pairedBlockTrace]

theorem pairedRealFilter_finiteBlockDiagonal {scale : ℝ} (hscale : 0 ≤ scale)
    (operators : ∀ idx, blocks idx →L[ℂ] blocks idx)
    (hself : ∀ idx, IsSelfAdjoint (operators idx)) :
    pairedRealFilter scale (pairedFiniteBlockDiagonal operators) =
      pairedFiniteBlockDiagonal (fun idx => pairedRealFilter scale (operators idx)) := by
  let scaled := fun idx : label => (scale:ℂ) • operators idx
  let denom := 1+scaled*scaled
  have hunit : IsUnit denom := Pi.isUnit_iff.mpr fun idx =>
    pairedRealFilter_denominator_isUnit hscale (operators idx) (hself idx)
  have hscale' : (scale:ℂ) • pairedFiniteBlockDiagonal operators=pairedFiniteBlockDiagonal scaled := rfl
  rw [pairedRealFilter,hscale']
  dsimp only
  rw [← map_mul,← map_one pairedFiniteBlockDiagonal,← map_add,
    ← hunit.map_ringInverse pairedFiniteBlockDiagonal,← map_mul]
  congr 1
  funext idx
  change (scaled idx * scaled idx) * ((Ring.inverse denom) idx) = _
  have hinv : (Ring.inverse denom) idx=Ring.inverse (denom idx) :=
    hunit.map_ringInverse (Pi.evalRingHom _ idx)
  rw [hinv]
  rfl

end HighDimPolya

end
end

/-! ## Paired Finite Block Count -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped ComplexOrder InnerProductSpace Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 200000

variable {label : Type*} [Fintype label] {spaces auxiliary : label → Type*}
  [∀ idx, NormedAddCommGroup (spaces idx)] [∀ idx, InnerProductSpace ℂ (spaces idx)]
  [∀ idx, CompleteSpace (spaces idx)] [∀ idx, FiniteDimensional ℂ (spaces idx)]
  [∀ idx, NormedAddCommGroup (auxiliary idx)] [∀ idx, InnerProductSpace ℂ (auxiliary idx)]
  [∀ idx, CompleteSpace (auxiliary idx)] [∀ idx, FiniteDimensional ℂ (auxiliary idx)]

local instance {family : label → Type*} [∀ idx, NormedAddCommGroup (family idx)]
    [∀ idx, InnerProductSpace ℂ (family idx)] [∀ idx, FiniteDimensional ℂ (family idx)] :
    FiniteDimensional ℂ (PiLp 2 family) :=
  FiniteDimensional.of_injective (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).toLinearMap
    (WithLp.linearEquiv 2 ℂ (∀ idx, family idx)).injective

def pairedFiniteBlockMap (maps : ∀ idx, auxiliary idx →L[ℂ] spaces idx) :
    PiLp 2 auxiliary →L[ℂ] PiLp 2 spaces :=
  (PiLp.continuousLinearEquiv 2 ℂ spaces).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun idx => (maps idx).comp (PiLp.proj 2 auxiliary idx))

omit [Fintype label] [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] [∀ (idx : label), CompleteSpace (auxiliary idx)] [∀ (idx : label), FiniteDimensional ℂ (auxiliary idx)] in
@[simp] theorem pairedFiniteBlockMap_apply (maps : ∀ idx, auxiliary idx →L[ℂ] spaces idx)
    (point : PiLp 2 auxiliary) (idx : label) :
    (pairedFiniteBlockMap maps point) idx=maps idx (point idx) := rfl

omit [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (auxiliary idx)] in
theorem adjoint_pairedFiniteBlockMap (maps : ∀ idx, auxiliary idx →L[ℂ] spaces idx) :
    adjoint (pairedFiniteBlockMap maps)=pairedFiniteBlockMap (fun idx => adjoint (maps idx)) := by
  apply ContinuousLinearMap.ext
  intro target
  apply ext_inner_left ℂ
  intro source
  rw [adjoint_inner_right,PiLp.inner_apply,PiLp.inner_apply]
  simp only [pairedFiniteBlockMap_apply,adjoint_inner_right]

omit [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedFiniteBlockDiagonal_isSelfAdjoint (operators : ∀ idx, spaces idx →L[ℂ] spaces idx)
    (hself : ∀ idx,IsSelfAdjoint (operators idx)) :
    IsSelfAdjoint (pairedFiniteBlockDiagonal operators) := by
  apply isSelfAdjoint_iff_isSymmetric.mpr
  intro source target
  change ⟪pairedFiniteBlockDiagonal operators source,target⟫_ℂ =
    ⟪source,pairedFiniteBlockDiagonal operators target⟫_ℂ
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun idx _ => ?_
  exact (isSelfAdjoint_iff_isSymmetric.mp (hself idx)) (source idx) (target idx)

omit [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedFiniteBlockDiagonal_isPositive (operators : ∀ idx, spaces idx →L[ℂ] spaces idx)
    (hpositive : ∀ idx,(operators idx).IsPositive) :
    (pairedFiniteBlockDiagonal operators).IsPositive := by
  refine (isPositive_iff' _).mpr
    ⟨pairedFiniteBlockDiagonal_isSelfAdjoint operators (fun idx => (hpositive idx).isSelfAdjoint),?_⟩
  intro point
  rw [PiLp.inner_apply]
  exact Finset.sum_nonneg fun idx _ => (hpositive idx).inner_nonneg_left (point idx)

omit [∀ (idx : label), CompleteSpace (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
theorem pairedPhysicalPencil_finiteBlockDiagonal
    (reference weight : ∀ idx, spaces idx →L[ℂ] spaces idx) (level : ℝ)
    (hweight : ∀ idx,IsUnit (weight idx)) :
    pairedPhysicalPencil (pairedFiniteBlockDiagonal reference) level (pairedFiniteBlockDiagonal weight) =
      pairedFiniteBlockDiagonal (fun idx => pairedPhysicalPencil (reference idx) level (weight idx)) := by
  have hunit : IsUnit weight := Pi.isUnit_iff.mpr hweight
  rw [pairedPhysicalPencil,← hunit.map_ringInverse pairedFiniteBlockDiagonal]
  have hscale : (level:ℂ) • pairedFiniteBlockDiagonal (Ring.inverse weight) =
      pairedFiniteBlockDiagonal ((level:ℂ) • Ring.inverse weight) := rfl
  rw [hscale,← map_sub]
  congr 1
  funext idx
  change (level:ℂ) • ((Ring.inverse weight) idx)-reference idx=_
  rw [show (Ring.inverse weight) idx=Ring.inverse (weight idx) from
    hunit.map_ringInverse (Pi.evalRingHom _ idx)]
  rfl

omit [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] [∀ (idx : label), FiniteDimensional ℂ (auxiliary idx)] in
theorem pairedInertiaReduced_finiteBlockDiagonal
    (pencil : ∀ idx, spaces idx →L[ℂ] spaces idx) (hpencil : ∀ idx,IsUnit (pencil idx))
    (maps : ∀ idx, auxiliary idx →L[ℂ] spaces idx) :
    pairedInertiaReduced (pairedFiniteBlockDiagonal pencil) (pairedFiniteBlockMap maps) =
      pairedFiniteBlockDiagonal (fun idx => pairedInertiaReduced (pencil idx) (maps idx)) := by
  have hunit : IsUnit pencil := Pi.isUnit_iff.mpr hpencil
  rw [pairedInertiaReduced,← hunit.map_ringInverse pairedFiniteBlockDiagonal,adjoint_pairedFiniteBlockMap]
  apply ContinuousLinearMap.ext
  intro point
  ext idx
  change adjoint (maps idx) (((Ring.inverse pencil) idx) (maps idx (point idx)))=_
  rw [show (Ring.inverse pencil) idx=Ring.inverse (pencil idx) from
    hunit.map_ringInverse (Pi.evalRingHom _ idx)]
  rfl

theorem abs_finiteWeightedCount_blockDiagonal_le_filter_sums (inclusive : Bool)
    (weight reference : ∀ idx, spaces idx →L[ℂ] spaces idx) (level : ℝ)
    (hweight : ∀ idx,(weight idx).IsPositive) (hweightUnit : ∀ idx,IsUnit (weight idx))
    (href : ∀ idx,IsSelfAdjoint (reference idx))
    (hpencil : ∀ idx,IsUnit (pairedPhysicalPencil (reference idx) level (weight idx)))
    (maps : ∀ idx, auxiliary idx →L[ℂ] spaces idx)
    (sign : PiLp 2 auxiliary →L[ℂ] PiLp 2 auxiliary) (hsign : IsSelfAdjoint sign)
    (hinvol : sign*sign=1) (hzero : ∀ idx,pairedFiniteBlockEntry sign idx idx=0)
    {cutoff : ℝ} (hcut : 0<cutoff) :
    let globalWeight := pairedFiniteBlockDiagonal weight
    let globalReference := pairedFiniteBlockDiagonal reference
    let perturbation := pairedInertiaCoupling (pairedFiniteBlockMap maps) sign
    let hperturbation := pairedInertiaCoupling_isSelfAdjoint (pairedFiniteBlockMap maps) sign hsign
    let hweight' := pairedFiniteBlockDiagonal_isPositive weight hweight
    let href' := pairedFiniteBlockDiagonal_isSelfAdjoint reference href
    let reduced := fun idx => pairedPhysicalZ (reference idx) (maps idx) level (weight idx)
    |(finiteEigenCountAbove inclusive (pairedWeightedOperator globalWeight (globalReference+perturbation))
        (pairedWeightedOperator_isSelfAdjoint globalWeight _ hweight' (href'.add hperturbation)) level:ℝ) -
      finiteEigenCountAbove inclusive (pairedWeightedOperator globalWeight globalReference)
        (pairedWeightedOperator_isSelfAdjoint globalWeight _ hweight' href') level| ≤
      2*(∑ idx,(finiteOperatorTraceCLM (pairedRealFilter cutoff⁻¹ (reduced idx))).re) +
        (1+cutoff^2)^2*(∑ row,∑ col ∈ Finset.univ.filter (fun col => row≠col),
          (pairedBlockTrace (pairedFiniteBlockEntry sign row col) (pairedRealFilter 1 (reduced row))
            (pairedRealFilter 1 (reduced col))).re) := by
  let pencil := fun idx => pairedPhysicalPencil (reference idx) level (weight idx)
  let reduced := fun idx => pairedPhysicalZ (reference idx) (maps idx) level (weight idx)
  have hpencil' := pairedPhysicalPencil_finiteBlockDiagonal reference weight level hweightUnit
  have hunit : IsUnit (pairedPhysicalPencil (pairedFiniteBlockDiagonal reference)
      level (pairedFiniteBlockDiagonal weight)) := by
    rw [hpencil']
    exact (Pi.isUnit_iff.mpr hpencil : IsUnit pencil).map pairedFiniteBlockDiagonal
  have hreduce : pairedInertiaReduced (pairedPhysicalPencil (pairedFiniteBlockDiagonal reference)
      level (pairedFiniteBlockDiagonal weight)) (pairedFiniteBlockMap maps) =
      pairedFiniteBlockDiagonal reduced := by
    rw [hpencil']
    exact pairedInertiaReduced_finiteBlockDiagonal pencil hpencil maps
  have hself (idx : label) : IsSelfAdjoint (reduced idx) :=
    pairedPhysicalZ_isSelfAdjoint _ _ (href idx) (hweight idx).isSelfAdjoint (maps idx) level
  have hmain := abs_finiteWeightedCount_involution_cutoff_le_filters inclusive
    (pairedFiniteBlockDiagonal weight) (pairedFiniteBlockDiagonal reference)
    (pairedFiniteBlockDiagonal_isPositive weight hweight) ((Pi.isUnit_iff.mpr hweightUnit).map _)
    (pairedFiniteBlockDiagonal_isSelfAdjoint reference href) level hunit (pairedFiniteBlockMap maps)
    sign hsign hinvol hcut
  simpa only [hreduce,pairedRealFilter_finiteBlockDiagonal (inv_nonneg.mpr hcut.le) reduced hself,
    pairedRealFilter_finiteBlockDiagonal zero_le_one reduced hself,finiteOperatorTraceCLM_finiteBlockDiagonal,
    pairedBlockTrace_finiteBlockDiagonal_eq_offDiagonal sign hzero,Complex.re_sum] using hmain

end HighDimPolya

end
end

/-! ## Paired Edge Incidence -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 200000

section Row
variable {slots work : Type*} [Fintype slots] {fiber : slots → Type*}
  [∀ idx, NormedAddCommGroup (fiber idx)] [∀ idx, InnerProductSpace ℂ (fiber idx)]
  [∀ idx, CompleteSpace (fiber idx)] [∀ idx, FiniteDimensional ℂ (fiber idx)]
  [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]

def pairedEdgeRow (columns : ∀ idx, fiber idx →L[ℂ] work) : PiLp 2 fiber →L[ℂ] work :=
  ∑ idx, (columns idx).comp (PiLp.proj 2 fiber idx)

omit [∀ (idx : slots), CompleteSpace (fiber idx)] [∀ (idx : slots), FiniteDimensional ℂ (fiber idx)] [CompleteSpace work] in
@[simp] theorem pairedEdgeRow_apply (columns : ∀ idx, fiber idx →L[ℂ] work) (point : PiLp 2 fiber) :
    pairedEdgeRow columns point = ∑ idx, columns idx (point idx) := by
  rw [pairedEdgeRow,sum_apply]
  rfl

omit [∀ (idx : slots), FiniteDimensional ℂ (fiber idx)] in
theorem pairedEdgeRow_adjoint_apply (columns : ∀ idx, fiber idx →L[ℂ] work)
    (point : work) (idx : slots) :
    adjoint (pairedEdgeRow columns) point idx = adjoint (columns idx) point := by
  have hvec : adjoint (pairedEdgeRow columns) point =
      WithLp.toLp 2 (fun idx => adjoint (columns idx) point) := by
    apply ext_inner_left ℂ
    intro vector
    rw [adjoint_inner_right,pairedEdgeRow_apply,sum_inner,PiLp.inner_apply]
    simp only [adjoint_inner_right]
  rw [hvec]

omit [∀ (idx : slots), CompleteSpace (fiber idx)] [∀ (idx : slots), FiniteDimensional ℂ (fiber idx)] [CompleteSpace work] in
theorem pairedEdgeRow_apply_single (columns : ∀ idx, fiber idx →L[ℂ] work)
    (idx : slots) (point : fiber idx) :
    pairedEdgeRow columns (PiLp.single 2 idx point) = columns idx point := by
  rw [pairedEdgeRow_apply,Fintype.sum_eq_single idx]
  · rw [PiLp.single_eq_same]
  · intro other hne
    rw [PiLp.single_eq_of_ne 2 hne,map_zero]

omit [∀ (idx : slots), FiniteDimensional ℂ (fiber idx)] in
theorem pairedEdgeRow_norm_sq_le (columns : ∀ idx, fiber idx →L[ℂ] work) :
    ‖pairedEdgeRow columns‖ ^ 2 ≤ ∑ idx, ‖columns idx‖ ^ 2 := by
  let bound := ∑ idx, ‖columns idx‖ ^ 2
  have hbound : 0 ≤ bound := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm : ‖adjoint (pairedEdgeRow columns)‖ ≤ Real.sqrt bound := by
    apply opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro point
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow,Real.sq_sqrt hbound,PiLp.norm_sq_eq_of_L2,show bound = ∑ idx, ‖columns idx‖^2 from rfl,
      Finset.sum_mul]
    apply Finset.sum_le_sum
    intro idx _
    rw [pairedEdgeRow_adjoint_apply,← mul_pow,← LinearIsometryEquiv.norm_map adjoint (columns idx)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((adjoint (columns idx)).le_opNorm point) _
  rw [LinearIsometryEquiv.norm_map] at hnorm
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hbound)

theorem pairedEdgeRow_energy {ι : Type*} (columns : ∀ idx, fiber idx →L[ℂ] work)
    (basis : HilbertBasis ι ℂ (PiLp 2 fiber)) :
    (hilbertSchmidtEnergy (pairedEdgeRow columns) basis).toReal =
      ∑ idx, (hilbertSchmidtEnergy (columns idx) (stdOrthonormalBasis ℂ (fiber idx)).toHilbertBasis).toReal := by
  let localBasis := fun idx : slots => stdOrthonormalBasis ℂ (fiber idx)
  let standard := Pi.orthonormalBasis localBasis
  rw [hilbertSchmidtEnergy_basis_independent _ basis standard.toHilbertBasis]
  simp only [hilbertSchmidtEnergy,tsum_fintype,ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
    ENNReal.toReal_ofReal (sq_nonneg _),OrthonormalBasis.coe_toHilbertBasis]
  rw [Fintype.sum_sigma]
  simp only [standard,Pi.orthonormalBasis_apply,pairedEdgeRow_apply_single,localBasis]

end Row

section Incidence
variable {label : Type*} [Fintype label] {edge : label → label → Type*}
  [∀ row col, NormedAddCommGroup (edge row col)] [∀ row col, InnerProductSpace ℂ (edge row col)]
  [∀ row col, CompleteSpace (edge row col)] [∀ row col, FiniteDimensional ℂ (edge row col)]

abbrev PairedEdgeNeighbor (adjacent : label → label → Prop) (row : label) :=
  {col : label // adjacent row col}

abbrev PairedEdgeRowSpace (adjacent : label → label → Prop) (edge : label → label → Type*) (row : label) :=
  PiLp 2 (fun col : PairedEdgeNeighbor adjacent row => edge row col.val)

variable {adjacent : label → label → Prop}

def pairedEdgeIncidenceSwap (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (flip : ∀ row col, edge col row ≃ₗᵢ[ℂ] edge row col) :
    PiLp 2 (PairedEdgeRowSpace adjacent edge) →L[ℂ] PiLp 2 (PairedEdgeRowSpace adjacent edge) :=
  (PiLp.continuousLinearEquiv 2 ℂ (PairedEdgeRowSpace adjacent edge)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun row =>
      (PiLp.continuousLinearEquiv 2 ℂ (fun col : PairedEdgeNeighbor adjacent row => edge row col.val)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun col =>
          (flip row col.val).toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((PiLp.proj 2 (fun nbr : PairedEdgeNeighbor adjacent col.val => edge col.val nbr.val)
              ⟨row,hsymm col.property⟩).comp (PiLp.proj 2 (PairedEdgeRowSpace adjacent edge) col.val))))

omit [∀ (row col : label), CompleteSpace (edge row col)] [∀ (row col : label), FiniteDimensional ℂ (edge row col)] in
@[simp] theorem pairedEdgeIncidenceSwap_apply (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (flip : ∀ row col, edge col row ≃ₗᵢ[ℂ] edge row col)
    (point : PiLp 2 (PairedEdgeRowSpace adjacent edge)) (row : label) (col : PairedEdgeNeighbor adjacent row) :
    (pairedEdgeIncidenceSwap hsymm flip point) row col =
      flip row col.val (point col.val ⟨row,hsymm col.property⟩) := rfl

omit [∀ (row col : label), CompleteSpace (edge row col)] [∀ (row col : label), FiniteDimensional ℂ (edge row col)] in
theorem pairedEdgeIncidenceSwap_involution (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (flip : ∀ row col, edge col row ≃ₗᵢ[ℂ] edge row col)
    (hflip : ∀ row col (value : edge row col), flip row col (flip col row value) = value) :
    pairedEdgeIncidenceSwap hsymm flip * pairedEdgeIncidenceSwap hsymm flip = 1 := by
  apply ContinuousLinearMap.ext
  intro point
  ext row col
  change (pairedEdgeIncidenceSwap hsymm flip (pairedEdgeIncidenceSwap hsymm flip point)) row col = point row col
  simp only [pairedEdgeIncidenceSwap_apply]
  exact hflip _ _ _

private def pairedNeighborSwap (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) : (Σ row : label, PairedEdgeNeighbor adjacent row) ≃
    (Σ row : label, PairedEdgeNeighbor adjacent row) where
  toFun entry := ⟨entry.2.val,⟨entry.1,hsymm entry.2.property⟩⟩
  invFun entry := ⟨entry.2.val,⟨entry.1,hsymm entry.2.property⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

omit [∀ (row col : label), FiniteDimensional ℂ (edge row col)] in
theorem pairedEdgeIncidenceSwap_isSelfAdjoint (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (flip : ∀ row col, edge col row ≃ₗᵢ[ℂ] edge row col)
    (hflip : ∀ row col (value : edge row col), flip row col (flip col row value) = value) :
    IsSelfAdjoint (pairedEdgeIncidenceSwap hsymm flip) := by
  apply isSelfAdjoint_iff_isSymmetric.mpr
  intro point other
  change ⟪pairedEdgeIncidenceSwap hsymm flip point,other⟫_ℂ = ⟪point,pairedEdgeIncidenceSwap hsymm flip other⟫_ℂ
  simp only [PiLp.inner_apply,pairedEdgeIncidenceSwap_apply]
  rw [← Fintype.sum_sigma',← Fintype.sum_sigma']
  let term := fun entry : Σ row : label, PairedEdgeNeighbor adjacent row =>
    ⟪point entry.1 entry.2,flip entry.1 entry.2.val (other entry.2.val ⟨entry.1,hsymm entry.2.property⟩)⟫_ℂ
  change _ = ∑ entry, term entry
  rw [← (pairedNeighborSwap hsymm).sum_comp term]
  apply Finset.sum_congr rfl
  intro entry _
  dsimp [pairedNeighborSwap,term]
  rw [← (flip entry.1 entry.2.val).inner_map_map,hflip]

omit [∀ (row col : label), CompleteSpace (edge row col)] [∀ (row col : label), FiniteDimensional ℂ (edge row col)] in
theorem pairedEdgeIncidenceSwap_entry_zero (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (flip : ∀ row col, edge col row ≃ₗᵢ[ℂ] edge row col) {row col : label}
    (hno : ¬ adjacent row col) :
    pairedFiniteBlockEntry (pairedEdgeIncidenceSwap hsymm flip) row col = 0 := by
  apply ContinuousLinearMap.ext
  intro point
  ext nbr
  have hne : nbr.val ≠ col := fun he => hno (he ▸ nbr.property)
  change (pairedEdgeIncidenceSwap hsymm flip (PiLp.single 2 col point)) row nbr = 0
  rw [pairedEdgeIncidenceSwap_apply,PiLp.single_eq_of_ne 2 hne]
  simp

omit [∀ (row col : label), CompleteSpace (edge row col)] [∀ (row col : label), FiniteDimensional ℂ (edge row col)] in
theorem pairedEdgeIncidenceSwap_diagonal (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) (hloop : ∀ row, ¬ adjacent row row)
    (flip : ∀ row col, edge col row ≃ₗᵢ[ℂ] edge row col) (row : label) :
    pairedFiniteBlockEntry (pairedEdgeIncidenceSwap hsymm flip) row row = 0 :=
  pairedEdgeIncidenceSwap_entry_zero hsymm flip (hloop row)

omit [∀ (row col : label), FiniteDimensional ℂ (edge row col)] in
theorem pairedEdgeIncidenceSwap_entry_norm_le (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (flip : ∀ row col, edge col row ≃ₗᵢ[ℂ] edge row col)
    (hflip : ∀ row col (value : edge row col), flip row col (flip col row value) = value)
    (row col : label) :
    ‖pairedFiniteBlockEntry (pairedEdgeIncidenceSwap hsymm flip) row col‖ ≤ 1 := by
  let swap := pairedEdgeIncidenceSwap hsymm flip
  have hadj : adjoint swap = swap :=
    isSelfAdjoint_iff'.mp (pairedEdgeIncidenceSwap_isSelfAdjoint hsymm flip hflip)
  have hnorm : ‖swap‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [pow_two,← norm_adjoint_comp_self,hadj]
    change ‖swap * swap‖ ≤ (1:ℝ)^2
    rw [pairedEdgeIncidenceSwap_involution hsymm flip hflip,one_pow]
    exact norm_id_le
  apply opNorm_le_bound _ zero_le_one
  intro point
  rw [one_mul,pairedFiniteBlockEntry_apply]
  calc
    _ ≤ ‖swap (PiLp.single 2 col point)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖swap‖ * ‖PiLp.single 2 col point‖ := swap.le_opNorm _
    _ = ‖swap‖ * ‖point‖ := by rw [PiLp.norm_single]
    _ ≤ 1 * ‖point‖ := mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
    _ = _ := one_mul _

variable {spaces : label → Type*} [∀ idx, NormedAddCommGroup (spaces idx)]
  [∀ idx, InnerProductSpace ℂ (spaces idx)] [∀ idx, CompleteSpace (spaces idx)]
  [∀ idx, FiniteDimensional ℂ (spaces idx)]

omit [∀ (idx : label), FiniteDimensional ℂ (spaces idx)]
  [∀ (row col : label), FiniteDimensional ℂ (edge row col)] in
theorem pairedEdgeIncidenceCoupling_apply
    (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (columns : ∀ row (col : PairedEdgeNeighbor adjacent row), edge row col.val →L[ℂ] spaces row)
    (flip : ∀ row col, edge col row ≃ₗᵢ[ℂ] edge row col)
    (point : PiLp 2 spaces) (row : label) :
    pairedInertiaCoupling (pairedFiniteBlockMap (fun idx => pairedEdgeRow (columns idx)))
        (pairedEdgeIncidenceSwap hsymm flip) point row =
      ∑ col : PairedEdgeNeighbor adjacent row, columns row col
        (flip row col.val (adjoint (columns col.val ⟨row,hsymm col.property⟩) (point col.val))) := by
  rw [pairedInertiaCoupling,comp_apply,comp_apply,adjoint_pairedFiniteBlockMap,pairedFiniteBlockMap_apply,
    pairedEdgeRow_apply]
  simp only [pairedEdgeIncidenceSwap_apply,pairedFiniteBlockMap_apply,pairedEdgeRow_adjoint_apply]

omit [∀ (idx : label), FiniteDimensional ℂ (spaces idx)]
  [∀ (row col : label), FiniteDimensional ℂ (edge row col)] in
theorem pairedEdgeIncidenceCoupling_eq_of_entries
    (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (columns : ∀ row (col : PairedEdgeNeighbor adjacent row), edge row col.val →L[ℂ] spaces row)
    (flip : ∀ row col, edge col row ≃ₗᵢ[ℂ] edge row col)
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hzero : ∀ row col, ¬ adjacent row col → pairedFiniteBlockEntry operator row col = 0)
    (hedge : ∀ row (col : PairedEdgeNeighbor adjacent row),
      (columns row col).comp ((flip row col.val).toContinuousLinearEquiv.toContinuousLinearMap.comp
        (adjoint (columns col.val ⟨row,hsymm col.property⟩))) = pairedFiniteBlockEntry operator row col.val) :
    pairedInertiaCoupling (pairedFiniteBlockMap (fun idx => pairedEdgeRow (columns idx)))
      (pairedEdgeIncidenceSwap hsymm flip) = operator := by
  apply ContinuousLinearMap.ext
  intro point
  ext row
  rw [pairedEdgeIncidenceCoupling_apply,pairedFiniteBlock_apply_eq_sum_entries operator]
  rw [← Fintype.sum_subtype_add_sum_subtype (adjacent row)
    (fun col => pairedFiniteBlockEntry operator row col (point col))]
  have hout : (∑ col : {col // ¬ adjacent row col},
      pairedFiniteBlockEntry operator row col.val (point col.val)) = 0 := Finset.sum_eq_zero fun col _ => by
    rw [hzero _ _ col.property,zero_apply]
  rw [hout,add_zero]
  apply Finset.sum_congr rfl
  intro col _
  exact congrArg (fun map : spaces col.val →L[ℂ] spaces row => map (point col.val)) (hedge row col)

end Incidence

end HighDimPolya

end
end

/-! ## Paired Edge Coupling -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ENNReal ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000
set_option synthInstance.maxHeartbeats 220000

section Projections
variable {slots work : Type*} [Fintype slots] {fiber : slots → Type*}
  [∀ idx, NormedAddCommGroup (fiber idx)] [∀ idx, InnerProductSpace ℂ (fiber idx)]
  [∀ idx, CompleteSpace (fiber idx)]
  [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]

theorem adjoint_piLp_proj_eq_single (idx : slots) (point : fiber idx) :
    adjoint (PiLp.proj (𝕜 := ℂ) 2 fiber idx) point = PiLp.single 2 idx point := by
  apply ext_inner_left ℂ
  intro vector
  rw [adjoint_inner_right,PiLp.inner_apply,Fintype.sum_eq_single idx]
  · rw [PiLp.single_eq_same]
    rfl
  · intro other hne
    rw [PiLp.single_eq_of_ne 2 hne,inner_zero_right]

theorem piLp_proj_comp_adjoint_apply (idx : slots) (point : fiber idx) :
    PiLp.proj (𝕜 := ℂ) 2 fiber idx (adjoint (PiLp.proj (𝕜 := ℂ) 2 fiber idx) point) = point := by
  rw [adjoint_piLp_proj_eq_single]
  exact PiLp.single_eq_same 2 idx point

omit [∀ (idx : slots), CompleteSpace (fiber idx)] [CompleteSpace work] in
theorem norm_comp_piLp_proj_le (idx : slots) (column : fiber idx →L[ℂ] work) :
    ‖column.comp (PiLp.proj 2 fiber idx)‖ ≤ ‖column‖ := by
  apply opNorm_le_bound _ (norm_nonneg _)
  intro point
  change ‖column (point idx)‖ ≤ ‖column‖ * ‖point‖
  exact (column.le_opNorm _).trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ _) (norm_nonneg _))

theorem hilbertSchmidtEnergy_comp_piLp_proj_eq {ι κ : Type*} (idx : slots)
    (column : fiber idx →L[ℂ] work) (basis : HilbertBasis ι ℂ (PiLp 2 fiber))
    (localBasis : HilbertBasis κ ℂ (fiber idx)) :
    hilbertSchmidtEnergy (column.comp (PiLp.proj 2 fiber idx)) basis =
      hilbertSchmidtEnergy column localBasis := by
  obtain ⟨indices, targetBasis, _⟩ := exists_hilbertBasis ℂ work
  rw [← hilbertSchmidtEnergy_adjoint _ basis targetBasis,
    ← hilbertSchmidtEnergy_adjoint column localBasis targetBasis,adjoint_comp]
  simp only [hilbertSchmidtEnergy,comp_apply,adjoint_piLp_proj_eq_single,PiLp.norm_single]

end Projections

section Prepare
variable {label : Type*} [Fintype label] [LinearOrder label] {spaces : label → Type*}
  [∀ idx, NormedAddCommGroup (spaces idx)] [∀ idx, InnerProductSpace ℂ (spaces idx)]
  [∀ idx, CompleteSpace (spaces idx)] [∀ idx, FiniteDimensional ℂ (spaces idx)]
  {adjacent : label → label → Prop}

abbrev PairedActualEdgeSpace (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) :=
  PiLp 2 (fun pair : label × label =>
    PairedEdgeAuxiliary (pairedFiniteBlockEntry operator pair.1 pair.2))

def pairedActualEdgeColumn (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (cutoff : ℝ) (keep : Bool) (row col : label) :
    PairedActualEdgeSpace operator →L[ℂ] spaces row :=
  if row < col then
    (pairedEdgeWindowLeft (pairedFiniteBlockEntry operator row col) cutoff keep).comp (PiLp.proj 2 _ (row,col))
  else
    (pairedEdgeWindowRight (pairedFiniteBlockEntry operator col row) cutoff keep).comp (PiLp.proj 2 _ (col,row))

abbrev PairedActualEdgeRows (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (adjacent : label → label → Prop) :=
  PairedEdgeRowSpace adjacent (fun _ _ => PairedActualEdgeSpace operator)

def pairedActualEdgeSign (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) :
    PiLp 2 (PairedActualEdgeRows operator adjacent) →L[ℂ] PiLp 2 (PairedActualEdgeRows operator adjacent) :=
  pairedEdgeIncidenceSwap hsymm (fun _ _ => LinearIsometryEquiv.refl ℂ _)

def pairedActualEdgeRow (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (adjacent : label → label → Prop) (cutoff : ℝ) (keep : Bool) (row : label) :
    PairedActualEdgeRows operator adjacent row →L[ℂ] spaces row :=
  pairedEdgeRow (fun col : PairedEdgeNeighbor adjacent row =>
    pairedActualEdgeColumn operator cutoff keep row col.val)

def pairedActualEdgeCoupling (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) (cutoff : ℝ) (keep : Bool) :
    PiLp 2 spaces →L[ℂ] PiLp 2 spaces :=
  pairedInertiaCoupling (pairedFiniteBlockMap (pairedActualEdgeRow operator adjacent cutoff keep))
    (pairedActualEdgeSign operator hsymm)

private theorem pairedActualEdgeCoupling_apply
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (cutoff : ℝ) (keep : Bool) (point : PiLp 2 spaces) (row : label) :
    pairedActualEdgeCoupling operator hsymm cutoff keep point row =
      ∑ col : PairedEdgeNeighbor adjacent row, (pairedActualEdgeColumn operator cutoff keep row col.val)
        (adjoint (pairedActualEdgeColumn operator cutoff keep col.val row) (point col.val)) := by
  unfold pairedActualEdgeCoupling pairedActualEdgeSign pairedActualEdgeRow
  exact pairedEdgeIncidenceCoupling_apply (spaces := spaces)
    (edge := fun _ _ => PairedActualEdgeSpace operator) hsymm
    (fun vertex nbr => pairedActualEdgeColumn operator cutoff keep vertex nbr.val)
    (fun _ _ => LinearIsometryEquiv.refl ℂ (PairedActualEdgeSpace operator)) point row

theorem pairedActualEdgeCoupling_entry_forward
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (cutoff : ℝ) (keep : Bool) {row col : label} (hadj : adjacent row col) (hlt : row < col) :
    pairedFiniteBlockEntry (pairedActualEdgeCoupling operator hsymm cutoff keep) row col =
      pairedEdgeWindow (pairedFiniteBlockEntry operator row col) cutoff keep := by
  apply ContinuousLinearMap.ext
  intro point
  rw [pairedFiniteBlockEntry_apply,pairedActualEdgeCoupling_apply]
  let chosen : PairedEdgeNeighbor adjacent row := ⟨col,hadj⟩
  rw [Fintype.sum_eq_single chosen]
  · dsimp only [chosen]
    rw [PiLp.single_eq_same]
    simp only [pairedActualEdgeColumn,hlt,not_lt_of_gt hlt,ite_true,ite_false,adjoint_comp,comp_apply,
      piLp_proj_comp_adjoint_apply,pairedEdgeWindow]
  · intro other hne
    have hne' : other.val ≠ col := fun he => hne (Subtype.ext he)
    let : DecidableEq label := fun left right => Classical.propDecidable (left = right)
    have hsingle : (PiLp.single 2 col point : PiLp 2 spaces) other.val = 0 :=
      PiLp.single_eq_of_ne 2 hne' point
    calc
      _ = pairedActualEdgeColumn operator cutoff keep row other.val
          (adjoint (pairedActualEdgeColumn operator cutoff keep other.val row) 0) :=
        congrArg (fun value : spaces other.val => pairedActualEdgeColumn operator cutoff keep row other.val
          (adjoint (pairedActualEdgeColumn operator cutoff keep other.val row) value)) hsingle
      _ = 0 := by simp

theorem pairedActualEdgeCoupling_entry_zero
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (cutoff : ℝ) (keep : Bool) {row col : label} (hno : ¬ adjacent row col) :
    pairedFiniteBlockEntry (pairedActualEdgeCoupling operator hsymm cutoff keep) row col = 0 := by
  apply ContinuousLinearMap.ext
  intro point
  rw [pairedFiniteBlockEntry_apply,pairedActualEdgeCoupling_apply,zero_apply]
  apply Finset.sum_eq_zero
  intro other _
  have hne : other.val ≠ col := fun he => hno (he ▸ other.property)
  let : DecidableEq label := fun left right => Classical.propDecidable (left = right)
  have hsingle : (PiLp.single 2 col point : PiLp 2 spaces) other.val = 0 :=
    PiLp.single_eq_of_ne 2 hne point
  calc
    _ = pairedActualEdgeColumn operator cutoff keep row other.val
        (adjoint (pairedActualEdgeColumn operator cutoff keep other.val row) 0) :=
      congrArg (fun value : spaces other.val => pairedActualEdgeColumn operator cutoff keep row other.val
        (adjoint (pairedActualEdgeColumn operator cutoff keep other.val row) value)) hsingle
    _ = 0 := by simp

omit [LinearOrder label] in
theorem pairedActualEdgeSign_involution
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) :
    pairedActualEdgeSign operator hsymm * pairedActualEdgeSign operator hsymm = 1 :=
  pairedEdgeIncidenceSwap_involution (edge := fun _ _ => PairedActualEdgeSpace operator)
    hsymm (fun _ _ => LinearIsometryEquiv.refl ℂ (PairedActualEdgeSpace operator)) (fun _ _ _ => rfl)

omit [LinearOrder label] in
theorem pairedActualEdgeSign_isSelfAdjoint
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) :
    IsSelfAdjoint (pairedActualEdgeSign operator hsymm) :=
  pairedEdgeIncidenceSwap_isSelfAdjoint (edge := fun _ _ => PairedActualEdgeSpace operator)
    hsymm (fun _ _ => LinearIsometryEquiv.refl ℂ (PairedActualEdgeSpace operator)) (fun _ _ _ => rfl)

omit [LinearOrder label] in
theorem pairedActualEdgeSign_entry_zero
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    {row col : label} (hno : ¬ adjacent row col) :
    pairedFiniteBlockEntry (pairedActualEdgeSign operator hsymm) row col = 0 :=
  pairedEdgeIncidenceSwap_entry_zero (edge := fun _ _ => PairedActualEdgeSpace operator)
    hsymm (fun _ _ => LinearIsometryEquiv.refl ℂ (PairedActualEdgeSpace operator)) hno

theorem pairedActualEdgeCoupling_isSelfAdjoint
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i))
    (cutoff : ℝ) (keep : Bool) : IsSelfAdjoint (pairedActualEdgeCoupling operator hsymm cutoff keep) := by
  unfold pairedActualEdgeCoupling
  apply pairedInertiaCoupling_isSelfAdjoint
  exact pairedActualEdgeSign_isSelfAdjoint operator hsymm

theorem pairedActualEdgeCoupling_add_complement
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hself : IsSelfAdjoint operator)
    (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) (hloop : ∀ row, ¬ adjacent row row) (cutoff : ℝ)
    (hzero : ∀ row col, ¬ adjacent row col → pairedFiniteBlockEntry operator row col = 0) :
    pairedActualEdgeCoupling operator hsymm cutoff true +
      pairedActualEdgeCoupling operator hsymm cutoff false = operator := by
  let small := pairedActualEdgeCoupling operator hsymm cutoff true
  let large := pairedActualEdgeCoupling operator hsymm cutoff false
  have he (row col : label) (hadj : adjacent row col) (hlt : row < col) :
      pairedFiniteBlockEntry small row col + pairedFiniteBlockEntry large row col =
        pairedFiniteBlockEntry operator row col := by
    rw [pairedActualEdgeCoupling_entry_forward operator hsymm cutoff true hadj hlt,
      pairedActualEdgeCoupling_entry_forward operator hsymm cutoff false hadj hlt]
    exact pairedEdgeWindow_add_complement _ _
  have hreverse (value : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hv : IsSelfAdjoint value) (row col : label) :
      pairedFiniteBlockEntry value row col = adjoint (pairedFiniteBlockEntry value col row) := by
    have hh := pairedFiniteBlockEntry_adjoint value row col
    rwa [isSelfAdjoint_iff'.mp hv] at hh
  have hentries (row col : label) :
      pairedFiniteBlockEntry small row col + pairedFiniteBlockEntry large row col =
        pairedFiniteBlockEntry operator row col := by
    by_cases hadj : adjacent row col
    · rcases lt_trichotomy row col with hlt | heq | hgt
      · exact he row col hadj hlt
      · subst col
        exact (hloop row hadj).elim
      · rw [hreverse small (pairedActualEdgeCoupling_isSelfAdjoint operator hsymm cutoff true),
          hreverse large (pairedActualEdgeCoupling_isSelfAdjoint operator hsymm cutoff false),
          hreverse operator hself,← map_add,he col row (hsymm hadj) hgt]
    · rw [pairedActualEdgeCoupling_entry_zero operator hsymm cutoff true hadj,
        pairedActualEdgeCoupling_entry_zero operator hsymm cutoff false hadj,hzero row col hadj,add_zero]
  apply ContinuousLinearMap.ext
  intro point
  ext row
  change (small point) row + (large point) row = (operator point) row
  rw [pairedFiniteBlock_apply_eq_sum_entries small,pairedFiniteBlock_apply_eq_sum_entries large,
    pairedFiniteBlock_apply_eq_sum_entries operator,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro col _
  exact congrArg (fun map : spaces col →L[ℂ] spaces row => map (point col)) (hentries row col)

theorem pairedActualEdgeRow_small_norm_sq
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (adjacent : label → label → Prop)
    {cutoff : ℝ} (hcut : 0 ≤ cutoff) (row : label) :
    ‖pairedActualEdgeRow operator adjacent cutoff true row‖^2 ≤
      (Fintype.card (PairedEdgeNeighbor adjacent row):ℝ) * cutoff := by
  let fibers := fun pair : label × label => PairedEdgeAuxiliary (pairedFiniteBlockEntry operator pair.1 pair.2)
  let columns : ∀ col : PairedEdgeNeighbor adjacent row, PairedActualEdgeSpace operator →L[ℂ] spaces row :=
    fun col => pairedActualEdgeColumn operator cutoff true row col.val
  have hrow := pairedEdgeRow_norm_sq_le (fiber := fun _ : PairedEdgeNeighbor adjacent row =>
    PairedActualEdgeSpace operator) columns
  change ‖pairedEdgeRow columns‖^2 ≤ _
  refine hrow.trans ?_
  calc
    _ ≤ ∑ _ : PairedEdgeNeighbor adjacent row, cutoff := by
      apply Finset.sum_le_sum
      intro col _
      dsimp only [columns]
      unfold pairedActualEdgeColumn
      split
      · have hb := norm_comp_piLp_proj_le (fiber := fibers) (row,col.val)
          (pairedEdgeWindowLeft (pairedFiniteBlockEntry operator row col.val) cutoff true)
        exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
          (pairedEdgeWindow_small_norm_sq (pairedFiniteBlockEntry operator row col.val) hcut).1
      · have hb := norm_comp_piLp_proj_le (fiber := fibers) (col.val,row)
          (pairedEdgeWindowRight (pairedFiniteBlockEntry operator col.val row) cutoff true)
        exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
          (pairedEdgeWindow_small_norm_sq (pairedFiniteBlockEntry operator col.val row) hcut).2
    _ = _ := by simp [nsmul_eq_mul]

end Prepare

section Bracket
variable {aux work : Type*}
  [NormedAddCommGroup aux] [InnerProductSpace ℂ aux] [CompleteSpace aux]
  [NormedAddCommGroup work] [InnerProductSpace ℂ work] [CompleteSpace work]

theorem pairedInertiaCoupling_bracket (column : aux →L[ℂ] work) (sign : aux →L[ℂ] aux)
    (hself : IsSelfAdjoint sign) (hinv : sign * sign = 1) :
    (-(column.comp (adjoint column))) ≤ pairedInertiaCoupling column sign ∧
      pairedInertiaCoupling column sign ≤ column.comp (adjoint column) := by
  have hnorm : ‖sign‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [pow_two,← norm_adjoint_comp_self,isSelfAdjoint_iff'.mp hself]
    change ‖sign * sign‖ ≤ (1:ℝ)^2
    rw [hinv,one_pow]
    exact norm_id_le
  have hinner (point : aux) : |(⟪sign point,point⟫_ℂ).re| ≤ ‖point‖^2 := by
    calc
      _ ≤ ‖⟪sign point,point⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖sign point‖ * ‖point‖ := norm_inner_le_norm _ _
      _ ≤ ‖point‖ * ‖point‖ := mul_le_mul_of_nonneg_right
          (sign.le_opNorm point |>.trans (by simpa using mul_le_mul_of_nonneg_right hnorm (norm_nonneg point)))
          (norm_nonneg _)
      _ = _ := (pow_two _).symm
  have hplus : ((1:aux →L[ℂ] aux)+sign).IsPositive := by
    refine isPositive_def'.2 ⟨isPositive_one.isSelfAdjoint.add hself,fun point => ?_⟩
    change 0 ≤ (⟪point+sign point,point⟫_ℂ).re
    rw [inner_add_left,Complex.add_re]
    rw [show (⟪point,point⟫_ℂ).re = ‖point‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    linarith only [(abs_le.mp (hinner point)).1]
  have hminus : ((1:aux →L[ℂ] aux)-sign).IsPositive := by
    refine isPositive_def'.2 ⟨isPositive_one.isSelfAdjoint.sub hself,fun point => ?_⟩
    change 0 ≤ (⟪point-sign point,point⟫_ℂ).re
    rw [inner_sub_left,Complex.sub_re]
    rw [show (⟪point,point⟫_ℂ).re = ‖point‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _]
    linarith only [(abs_le.mp (hinner point)).2]
  constructor
  · rw [ContinuousLinearMap.le_def]
    simpa [pairedInertiaCoupling,comp_add,add_comp,ContinuousLinearMap.one_def,sub_eq_add_neg,add_comm]
      using hplus.conj_adjoint column
  · rw [ContinuousLinearMap.le_def]
    simpa [pairedInertiaCoupling,comp_sub,sub_comp,ContinuousLinearMap.one_def] using hminus.conj_adjoint column

end Bracket

section Diagonal
variable {label : Type*} [Fintype label] [LinearOrder label] {spaces : label → Type*}
  [∀ idx, NormedAddCommGroup (spaces idx)] [∀ idx, InnerProductSpace ℂ (spaces idx)]
  [∀ idx, CompleteSpace (spaces idx)] [∀ idx, FiniteDimensional ℂ (spaces idx)]
  {adjacent : label → label → Prop}

def pairedActualEdgeDiagonalCost
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (adjacent : label → label → Prop) (cutoff : ℝ) :
    PiLp 2 spaces →L[ℂ] PiLp 2 spaces :=
  pairedFiniteBlockDiagonal (fun row =>
    (pairedActualEdgeRow operator adjacent cutoff false row).comp
      (adjoint (pairedActualEdgeRow operator adjacent cutoff false row)))

theorem pairedActualEdgeCoupling_large_bracket
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hsymm : (∀ ⦃i j⦄, adjacent i j → adjacent j i)) (cutoff : ℝ) :
    (pairedActualEdgeDiagonalCost operator adjacent cutoff).IsPositive ∧
    (-pairedActualEdgeDiagonalCost operator adjacent cutoff) ≤ pairedActualEdgeCoupling operator hsymm cutoff false ∧
    pairedActualEdgeCoupling operator hsymm cutoff false ≤ pairedActualEdgeDiagonalCost operator adjacent cutoff := by
  let columns := pairedFiniteBlockMap (pairedActualEdgeRow operator adjacent cutoff false)
  have he : columns.comp (adjoint columns) = pairedActualEdgeDiagonalCost operator adjacent cutoff := by
    dsimp only [columns]
    rw [adjoint_pairedFiniteBlockMap]
    rfl
  have hpos := isPositive_self_comp_adjoint columns
  have hbracket := pairedInertiaCoupling_bracket columns (pairedActualEdgeSign operator hsymm)
    (pairedActualEdgeSign_isSelfAdjoint operator hsymm) (pairedActualEdgeSign_involution operator hsymm)
  rw [he] at hpos hbracket
  exact ⟨hpos,hbracket⟩

end Diagonal

end HighDimPolya

end
end

/-! ## Paired Edge Costs -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap InnerProductSpace
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7500000

section Adjoint
variable {source target : Type*}
  [NormedAddCommGroup source] [InnerProductSpace ℂ source] [CompleteSpace source]
  [NormedAddCommGroup target] [InnerProductSpace ℂ target] [CompleteSpace target]

private theorem extendedTraceNorm_adjoint_le (operator : source →L[ℂ] target) :
    extendedTraceNorm (adjoint operator) ≤ extendedTraceNorm operator := by
  apply (extendedTraceNorm_le_iff _ _).2
  intro count left hleft right hright
  have he : (∑ idx, ‖⟪right idx,adjoint operator (left idx)⟫_ℂ‖) =
      ∑ idx, ‖⟪left idx,operator (right idx)⟫_ℂ‖ := by
    apply Finset.sum_congr rfl
    intro idx _
    rw [adjoint_inner_right,norm_inner_symm]
  rw [he]
  exact finite_orthonormal_trace_le operator hright hleft

theorem extendedTraceNorm_adjoint_eq (operator : source →L[ℂ] target) :
    extendedTraceNorm (adjoint operator) = extendedTraceNorm operator :=
  le_antisymm (extendedTraceNorm_adjoint_le operator)
    (by simpa only [adjoint_adjoint] using extendedTraceNorm_adjoint_le (adjoint operator))

end Adjoint

section Costs
variable {label : Type*} [Fintype label] [LinearOrder label] {spaces : label → Type*}
  [∀ idx, NormedAddCommGroup (spaces idx)] [∀ idx, InnerProductSpace ℂ (spaces idx)]
  [∀ idx, CompleteSpace (spaces idx)] [∀ idx, FiniteDimensional ℂ (spaces idx)]

omit [LinearOrder label] [∀ (idx : label), FiniteDimensional ℂ (spaces idx)] in
private theorem actualBlockEntry_swap_eq_adjoint (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces)
    (hself : IsSelfAdjoint operator) (row col : label) :
    pairedFiniteBlockEntry operator col row = adjoint (pairedFiniteBlockEntry operator row col) := by
  simpa only [isSelfAdjoint_iff'.mp hself] using pairedFiniteBlockEntry_adjoint operator col row

theorem pairedActualEdgeColumn_energy {ι : Type*}
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (cutoff : ℝ) (keep : Bool) (row col : label)
    (basis : HilbertBasis ι ℂ (PairedActualEdgeSpace operator)) :
    (hilbertSchmidtEnergy (pairedActualEdgeColumn operator cutoff keep row col) basis).toReal =
      if row < col then
        ∑ idx, pairedEdgeWindowWeight (pairedFiniteBlockEntry operator row col) cutoff keep idx
      else
        ∑ idx, pairedEdgeWindowWeight (pairedFiniteBlockEntry operator col row) cutoff keep idx := by
  let fibers := fun pair : label × label => PairedEdgeAuxiliary (pairedFiniteBlockEntry operator pair.1 pair.2)
  by_cases hlt : row < col
  · let block := pairedFiniteBlockEntry operator row col
    let localBasis := (stdOrthonormalBasis ℂ (PairedEdgeAuxiliary block)).toHilbertBasis
    simp only [pairedActualEdgeColumn,ite_eq_left hlt]
    rw [hilbertSchmidtEnergy_comp_piLp_proj_eq (fiber := fibers) (row,col)
      (pairedEdgeWindowLeft block cutoff keep) basis localBasis]
    exact (pairedEdgeWindow_energy block cutoff keep localBasis localBasis).1
  · let block := pairedFiniteBlockEntry operator col row
    let localBasis := (stdOrthonormalBasis ℂ (PairedEdgeAuxiliary block)).toHilbertBasis
    simp only [pairedActualEdgeColumn,ite_eq_right hlt]
    rw [hilbertSchmidtEnergy_comp_piLp_proj_eq (fiber := fibers) (col,row)
      (pairedEdgeWindowRight block cutoff keep) basis localBasis]
    exact (pairedEdgeWindow_energy block cutoff keep localBasis localBasis).2

theorem pairedActualEdgeRow_energy_le_traceNorm {ι : Type*}
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hself : IsSelfAdjoint operator)
    (adjacent : label → label → Prop) (cutoff : ℝ) (keep : Bool) (row : label)
    (basis : HilbertBasis ι ℂ (PairedActualEdgeRows operator adjacent row)) :
    (hilbertSchmidtEnergy (pairedActualEdgeRow operator adjacent cutoff keep row) basis).toReal ≤
      ∑ col : PairedEdgeNeighbor adjacent row,(extendedTraceNorm (pairedFiniteBlockEntry operator row col.val)).toReal := by
  unfold pairedActualEdgeRow
  rw [pairedEdgeRow_energy]
  apply Finset.sum_le_sum
  intro col _
  rw [pairedActualEdgeColumn_energy]
  by_cases hlt : row < col.val
  · rw [ite_eq_left hlt]
    exact pairedEdgeWindow_sum_weight_le_traceNorm _ cutoff keep
  · rw [ite_eq_right hlt]
    refine (pairedEdgeWindow_sum_weight_le_traceNorm (pairedFiniteBlockEntry operator col.val row) cutoff keep).trans_eq ?_
    rw [actualBlockEntry_swap_eq_adjoint operator hself row col.val,extendedTraceNorm_adjoint_eq]

theorem pairedActualEdgeRow_large_energy_le {ι : Type*}
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hself : IsSelfAdjoint operator)
    (adjacent : label → label → Prop) {cutoff : ℝ} (hcut : 0 < cutoff) (row : label)
    (basis : HilbertBasis ι ℂ (PairedActualEdgeRows operator adjacent row)) :
    (hilbertSchmidtEnergy (pairedActualEdgeRow operator adjacent cutoff false row) basis).toReal ≤
      ∑ col : PairedEdgeNeighbor adjacent row, (hilbertSchmidtEnergy (pairedFiniteBlockEntry operator row col.val)
        (stdOrthonormalBasis ℂ (spaces col.val)).toHilbertBasis).toReal / cutoff := by
  unfold pairedActualEdgeRow
  rw [pairedEdgeRow_energy]
  apply Finset.sum_le_sum
  intro col _
  rw [pairedActualEdgeColumn_energy]
  by_cases hlt : row < col.val
  · rw [ite_eq_left hlt]
    exact pairedEdgeWindow_large_sum_weight_le _ _ hcut
  · rw [ite_eq_right hlt]
    refine (pairedEdgeWindow_large_sum_weight_le (pairedFiniteBlockEntry operator col.val row)
      (stdOrthonormalBasis ℂ (spaces row)).toHilbertBasis hcut).trans_eq ?_
    rw [actualBlockEntry_swap_eq_adjoint operator hself row col.val,
      hilbertSchmidtEnergy_adjoint _ (stdOrthonormalBasis ℂ (spaces col.val)).toHilbertBasis _]

theorem pairedActualEdgeDiagonalCost_trace_le
    (operator : PiLp 2 spaces →L[ℂ] PiLp 2 spaces) (hself : IsSelfAdjoint operator)
    (adjacent : label → label → Prop) {cutoff : ℝ} (hcut : 0 < cutoff) :
    (finiteOperatorTraceCLM (pairedActualEdgeDiagonalCost operator adjacent cutoff)).re ≤
      (∑ row, ∑ col : PairedEdgeNeighbor adjacent row,
        (hilbertSchmidtEnergy (pairedFiniteBlockEntry operator row col.val)
          (stdOrthonormalBasis ℂ (spaces col.val)).toHilbertBasis).toReal) / cutoff := by
  rw [pairedActualEdgeDiagonalCost,finiteOperatorTraceCLM_finiteBlockDiagonal,Complex.re_sum,
    Finset.sum_div]
  apply Finset.sum_le_sum
  intro row _
  let basis := (stdOrthonormalBasis ℂ (PairedActualEdgeRows operator adjacent row)).toHilbertBasis
  rw [finiteOperatorTrace_comp_adjoint_energy _ basis,Finset.sum_div]
  exact pairedActualEdgeRow_large_energy_le operator hself adjacent hcut row basis

end Costs

end HighDimPolya

end
end
