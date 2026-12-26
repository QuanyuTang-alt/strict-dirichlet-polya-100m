/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Forms.Dirichlet
import Mathlib.Tactic

/-! # Discrete spectrum and the full trial subspace -/

/-! ## Eigenspaces of the Dirichlet operator and its shifted resolvent -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory ContinuousLinearMap Module.End
open scoped InnerProductSpace

/-- Every vector in the operator domain satisfies the inverse identity. -/
theorem resolvent_apply_operator_add {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (v : (realDirichletOperator Ω).domain) :
    dirichletResolvent Ω (realDirichletOperator Ω v + (v : DomainL2 Ω)) = (v : DomainL2 Ω) := by
  obtain ⟨f, rfl⟩ := resolventDomainVector_surjective Ω v
  rw [realDirichletOperator_resolvent ho]
  change dirichletResolvent Ω (f - dirichletResolvent Ω f + dirichletResolvent Ω f) = _
  rw [sub_add_cancel]
  rfl

/-- Dirichlet eigenvectors in `L²(Ω)` correspond to the bounded
resolvent eigenspace at the reciprocal shifted energy. This includes zero vectors. -/
theorem realDirichletOperator_eigen_iff_resolvent {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (s : ℝ) (hs : s + 1 ≠ 0) (v : DomainL2 Ω) :
    (∃ u : (realDirichletOperator Ω).domain, (u : DomainL2 Ω) = v ∧
      realDirichletOperator Ω u = s • v) ↔
      v ∈ eigenspace (dirichletResolvent Ω).toLinearMap (s + 1)⁻¹ := by
  rw [mem_eigenspace_iff]
  let R := dirichletResolvent Ω
  change (∃ u : (realDirichletOperator Ω).domain, (u : DomainL2 Ω) = v ∧
    realDirichletOperator Ω u = s • v) ↔ R v = (s + 1)⁻¹ • v
  constructor
  · rintro ⟨u, huv, hu⟩
    -- Recover the inverse scalar without dividing a vector.
    have he : (s + 1) • R v = v := by
      have hsum : (s + 1) • v = s • v + v := by rw [add_smul, one_smul]
      rw [← map_smul, hsum, ← hu, ← huv]
      exact resolvent_apply_operator_add ho u
    calc
      R v = (s + 1)⁻¹ • ((s + 1) • R v) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
      _ = (s + 1)⁻¹ • v := by rw [he]
  · intro h
    let f : DomainL2 Ω := (s + 1) • v
    have hf : R f = v := by
      change R ((s + 1) • v) = v
      rw [map_smul, h, smul_smul, mul_inv_cancel₀ hs, one_smul]
    refine ⟨resolventDomainVector Ω f, hf, ?_⟩
    rw [realDirichletOperator_resolvent ho]
    change f - R f = s • v
    rw [hf]
    change (s + 1) • v - v = _
    rw [add_smul, one_smul, add_sub_cancel_right]

/-- No real vector belongs to the zero eigenspace of the shifted resolvent. -/
theorem dirichletResolvent_eigenspace_zero {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω) :
    eigenspace (dirichletResolvent Ω).toLinearMap (0 : ℝ) = ⊥ := by
  apply (Submodule.eq_bot_iff _).2
  intro f hf
  have he := mem_eigenspace_iff.mp hf
  change dirichletResolvent Ω f = (0 : ℝ) • f at he
  rw [zero_smul, ← (dirichletResolvent Ω).map_zero] at he
  exact dirichletResolvent_injective ho he

/-- Each reciprocal-shifted eigenspace is finite dimensional without requiring Ω bounded. -/
theorem dirichletResolvent_finiteDimensional_eigenspace {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) {s : ℝ} (hs : s ≠ 0) :
    FiniteDimensional ℝ (eigenspace (dirichletResolvent Ω).toLinearMap s) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (dirichletResolvent_isCompactOperator ho hf) s hs

/-- The resolvent eigenspaces have dense algebraic span in `L²(Ω)`. -/
theorem dirichletResolvent_dense_eigenspaces {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) :
    Dense ((⨆ s : ℝ, eigenspace (dirichletResolvent Ω).toLinearMap s :
      Submodule ℝ (DomainL2 Ω)) : Set (DomainL2 Ω)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff]
  exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (dirichletResolvent_isCompactOperator ho hf)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (dirichletResolvent_isSelfAdjoint Ω))

end HighDimPolya

end
end

/-! ## Finiteness above a positive threshold for eigenvectors of a compact map -/

public section
noncomputable section
namespace HighDimPolya
open Set Metric Module.End
open scoped InnerProductSpace

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An orthonormal family contained in a compact set has a finite index type. -/
theorem finite_orthonormal_of_mem_compact {K : Set H} (hK : IsCompact K) {e : ι → H}
    (he : Orthonormal ℝ e) (hmem : ∀ i, e i ∈ K) : Finite ι := by
  classical
  obtain ⟨S, _, hfin, hcov⟩ := hK.finite_cover_balls (by norm_num : (0 : ℝ) < 1 / 2)
  let : Fintype S := hfin.fintype
  have hex (i : ι) : ∃ y : S, dist (e i) (y : H) < 1 / 2 := by
    obtain ⟨y, hy, hz⟩ := Set.mem_iUnion₂.mp (hcov (hmem i))
    exact ⟨⟨y, hy⟩, Metric.mem_ball.mp hz⟩
  choose g hg using hex
  refine Finite.of_injective g (fun i j h => ?_)
  by_contra hij
  have ht := dist_triangle (e i) (g i : H) (e j)
  have hright : dist (g i : H) (e j) < 1 / 2 := by
    rw [h, dist_comm]
    exact hg j
  have hlt : dist (e i) (e j) < 1 := by linarith [hg i]
  have hs : dist (e i) (e j) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, he.norm_eq_one i, he.norm_eq_one j, he.inner_eq_zero hij]
    norm_num
  have hnonneg : 0 ≤ dist (e i) (e j) := dist_nonneg
  nlinarith [mul_nonneg hnonneg (sub_nonneg.mpr hlt.le)]

/-- The index set of orthonormal eigenvectors with eigenvalues at or above a
strictly positive threshold is finite. Equality at the threshold is included. -/
theorem finite_orthonormal_threshold {T : H →L[ℝ] H} (hT : IsCompactOperator T)
    {e : ι → H} (he : Orthonormal ℝ e) {r : ι → ℝ} (heig : ∀ i, T (e i) = r i • e i)
    {s : ℝ} (hs : 0 < s) : {i | s ≤ r i}.Finite := by
  obtain ⟨K, hK, hsub⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := T.toLinearMap) hT (1 / s)
  apply Set.finite_coe_iff.mp
  refine finite_orthonormal_of_mem_compact hK (he.comp Subtype.val Subtype.val_injective) ?_
  intro i
  have hr : 0 < r i := hs.trans_le i.property
  apply hsub
  refine ⟨(r i)⁻¹ • e i, ?_, ?_⟩
  · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), he.norm_eq_one, mul_one, one_div]
    exact inv_le_inv₀ hr hs |>.mpr i.property
  · change T ((r i)⁻¹ • e i) = e i
    rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

end HighDimPolya

end
end

/-! ## Hilbert eigenbasis of the real shifted Dirichlet operator

Each index is an eigenvalue together with a basis index of its actual eigenspace.
No choice of ordering or enumeration is used in constructing this basis.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory ContinuousLinearMap Module.End
open scoped InnerProductSpace

abbrev ResolventEigenvalues {d : ℕ} (Ω : Set (Ambient d)) :=
  Eigenvalues (dirichletResolvent Ω).toLinearMap

abbrev ResolventEigenspace {d : ℕ} {Ω : Set (Ambient d)} (s : ResolventEigenvalues Ω) :=
  eigenspace (dirichletResolvent Ω).toLinearMap s.val

/-- Indices record exactly the geometric multiplicity of every eigenvalue. -/
def DirichletMode {d : ℕ} (Ω : Set (Ambient d)) :=
  Σ s : ResolventEigenvalues Ω, Fin (Module.finrank ℝ (ResolventEigenspace s))

def DirichletMode.shiftedValue {d : ℕ} {Ω : Set (Ambient d)} (i : DirichletMode Ω) : ℝ := i.1.val

lemma resolventEigenvalue_ne_zero {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (s : ResolventEigenvalues Ω) : s.val ≠ 0 := by
  intro hz
  have hs : ResolventEigenspace s ≠ ⊥ := hasEigenvalue_iff.mp s.property
  apply hs
  change eigenspace (dirichletResolvent Ω).toLinearMap s.val = ⊥
  rw [hz, dirichletResolvent_eigenspace_zero ho]

/-- Finite orthonormal basis in a single genuine resolvent eigenspace. -/
def resolventEigenspaceBasis {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (s : ResolventEigenvalues Ω) :
    OrthonormalBasis (Fin (Module.finrank ℝ (ResolventEigenspace s))) ℝ (ResolventEigenspace s) := by
  letI := dirichletResolvent_finiteDimensional_eigenspace ho hf (resolventEigenvalue_ne_zero ho s)
  exact stdOrthonormalBasis ℝ (ResolventEigenspace s)

/-- Embed the basis vectors of each eigenspace in the original real L² space. -/
def dirichletModeVector {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (i : DirichletMode Ω) : DomainL2 Ω :=
  (resolventEigenspaceBasis ho hf i.1 i.2 : DomainL2 Ω)

lemma dirichletModeVector_eigen {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (i : DirichletMode Ω) :
    dirichletResolvent Ω (dirichletModeVector ho hf i) = i.shiftedValue • dirichletModeVector ho hf i :=
  mem_eigenspace_iff.mp (resolventEigenspaceBasis ho hf i.1 i.2).property

set_option maxHeartbeats 1200000 in
lemma dirichletModeVector_orthonormal {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) : Orthonormal ℝ (dirichletModeVector ho hf) := by
  have h := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (dirichletResolvent_isSelfAdjoint Ω)
  exact h.orthogonalFamily_eigenspaces'.orthonormal_sigma_orthonormal
    (fun s => (resolventEigenspaceBasis ho hf s).orthonormal)

lemma dirichletModeVector_span {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) : Submodule.span ℝ (Set.range (dirichletModeVector ho hf)) =
      ⨆ s : ℝ, eigenspace (dirichletResolvent Ω).toLinearMap s := by
  change Submodule.span ℝ (Set.range (fun i : Σ s : ResolventEigenvalues Ω,
    Fin (Module.finrank ℝ (ResolventEigenspace s)) => dirichletModeVector ho hf i)) = _
  rw [Set.range_sigma_eq_iUnion_range, Submodule.span_iUnion,
    ← iSup_ne_bot_subtype (fun s : ℝ => eigenspace (dirichletResolvent Ω).toLinearMap s)]
  apply iSup_congr
  intro s
  let b := resolventEigenspaceBasis ho hf s
  change Submodule.span ℝ (Set.range ((ResolventEigenspace s).subtype ∘ b)) = ResolventEigenspace s
  rw [Set.range_comp, ← Submodule.map_span, ← OrthonormalBasis.coe_toBasis, b.toBasis.span_eq,
    Submodule.map_subtype_top]

/-- The normalized eigenvectors span densely, so they form a Hilbert basis. -/
def realDirichletEigenbasis {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) : HilbertBasis (DirichletMode Ω) ℝ (DomainL2 Ω) :=
  HilbertBasis.mk (dirichletModeVector_orthonormal ho hf) (by
    rw [dirichletModeVector_span]
    exact (Submodule.dense_iff_topologicalClosure_eq_top.mp
      (dirichletResolvent_dense_eigenspaces ho hf)).ge)

lemma realDirichletEigenbasis_apply {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (i : DirichletMode Ω) :
    realDirichletEigenbasis ho hf i = dirichletModeVector ho hf i :=
  congrFun (HilbertBasis.coe_mk _ _) i

theorem dirichletMode_shifted_threshold_finite {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) {s : ℝ} (hs : 0 < s) :
    {i : DirichletMode Ω | s ≤ i.shiftedValue}.Finite :=
  finite_orthonormal_threshold (dirichletResolvent_isCompactOperator ho hf)
    (dirichletModeVector_orthonormal ho hf) (dirichletModeVector_eigen ho hf) hs

end HighDimPolya

end
end

/-! ## Triviality of the zero-energy space in positive dimension -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open Set MeasureTheory Metric ContinuousLinearMap Module.End
open scoped InnerProductSpace Real

set_option maxHeartbeats 1000000 in
/-- A form vector of zero energy vanishes. Every positive-frequency annulus
has zero Fourier mass, and the only excluded frequency is a null singleton. -/
theorem form_eq_zero_of_energy_eq_zero {d : ℕ} (hd : 0 < d) (Ω : Set (Ambient d))
    (u : dirichletGraph Ω) (hu : graphEnergy Ω u u = 0) : u = 0 := by
  have hdim : 0 < Module.finrank ℝ (Ambient d) := by simpa [Ambient] using hd
  let : Nontrivial (Ambient d) := Module.nontrivial_of_finrank_pos hdim
  let μ := angularFrequencyMeasure d
  let F := formFourier Ω u
  have he : ∑ i : Fin d, ‖graphDeriv Ω i u‖ ^ 2 = 0 := by
    simpa only [graphEnergy, real_inner_self_eq_norm_sq] using hu
  have hout (r : ℝ) (hr : 0 < r) : ∀ᵐ ξ ∂μ, ξ ∉ closedBall (0 : Ambient d) r → F ξ = 0 := by
    let s := (closedBall (0 : Ambient d) r)ᶜ
    let G := LpToLpRestrictCLM (Ambient d) ℂ ℂ μ 2 s F
    have ht := formFourier_error_sq_le Ω hr u
    rw [formFourier_sub_low, LinearIsometry.norm_map, he, mul_zero] at ht
    change ‖G‖ ^ 2 ≤ 0 at ht
    have hz : G = 0 := by
      by_contra hn
      exact (not_lt_of_ge ht) (sq_pos_of_pos (norm_pos_iff.mpr hn))
    have hG : (G : Ambient d → ℂ) =ᵐ[μ.restrict s] (F : Ambient d → ℂ) :=
      LpToLpRestrictCLM_coeFn ℂ s F
    have hz' : (G : Ambient d → ℂ) =ᵐ[μ.restrict s] (0 : Ambient d → ℂ) := by
      rw [hz]
      exact Lp.coeFn_zero ℂ 2 (μ.restrict s)
    exact (ae_restrict_iff' measurableSet_closedBall.compl).mp (hG.symm.trans hz')
  have hnull : ∀ᵐ ξ ∂μ, ξ ≠ (0 : Ambient d) := by
    apply ae_iff.mpr
    change μ { ξ | ¬ ξ ≠ (0 : Ambient d) } = 0
    simp only [not_ne_iff, ofPred_eq_eq_singleton, μ, angularFrequencyMeasure, smul_apply,
      measure_singleton, smul_zero]
  have hall : ∀ᵐ ξ ∂μ, ∀ n : ℕ, ξ ∉ closedBall (0 : Ambient d) (1 / (n + 1 : ℝ)) → F ξ = 0 :=
    ae_all_iff.mpr (fun n => hout _ (by positivity))
  have hF : F = 0 := by
    apply Lp.ext
    filter_upwards [hnull, hall, (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := μ))] with ξ hξ h hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hξ)
    rw [hz]
    exact h n (fun hm => hn.not_ge (mem_closedBall_zero_iff.mp hm))
  have hz : complexifyL2 volume (graphValue Ω u) = 0 := by
    apply (angularFourierL2 d).injective
    rw [map_zero]
    exact hF
  have hv := realPart_complexifyL2 volume (graphValue Ω u)
  rw [hz, map_zero] at hv
  apply graphValue_injective Ω
  rw [map_zero]
  exact hv.symm

/-- The Dirichlet operator has no zero mode in positive dimension. -/
theorem realDirichletOperator_eq_zero_iff {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (v : (realDirichletOperator Ω).domain) :
    realDirichletOperator Ω v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    obtain ⟨u, hu⟩ := realDirichletOperator_representative Ω v
    have h := (realDirichletOperator_graph_iff ho u 0).mp ⟨v, hu.symm, hv⟩ u
    rw [inner_zero_left] at h
    have huz := form_eq_zero_of_energy_eq_zero hd Ω u h
    rw [huz, map_zero] at hu
    exact Subtype.ext hu.symm
  · rintro rfl
    exact (realDirichletOperator Ω).toFun.map_zero

/-- Any genuine Dirichlet eigenvalue with a nonzero vector is positive. -/
theorem realDirichletOperator_eigenvalue_pos {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (s : ℝ) (v : (realDirichletOperator Ω).domain) (hv : v ≠ 0)
    (he : realDirichletOperator Ω v = s • (v : DomainL2 Ω)) : 0 < s := by
  have hval : (v : DomainL2 Ω) ≠ 0 := fun hz => hv (Subtype.ext hz)
  have h := realDirichletOperator_inner_nonneg ho v
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_left h (sq_pos_of_pos (norm_pos_iff.mpr hval))
  refine lt_of_le_of_ne hs (fun hs' => hv ((realDirichletOperator_eq_zero_iff hd ho v).mp ?_))
  rw [← hs', zero_smul] at he
  exact he

end HighDimPolya

end
end

/-! ## Inclusive counting for the real Dirichlet operator -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap Module.End
open scoped InnerProductSpace

/-- Undo the resolvent shift at a genuine mode. -/
def DirichletMode.energy {d : ℕ} {Ω : Set (Ambient d)} (i : DirichletMode Ω) : ℝ :=
  i.shiftedValue⁻¹ - 1

set_option maxHeartbeats 1000000 in
lemma dirichletMode_shiftedValue_pos {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (i : DirichletMode Ω) : 0 < i.shiftedValue := by
  let v := dirichletModeVector ho hf i
  have hn : ‖v‖ = 1 := (dirichletModeVector_orthonormal ho hf).norm_eq_one i
  have he : dirichletResolvent Ω v = i.shiftedValue • v := dirichletModeVector_eigen ho hf i
  have h := dirichletResolvent_inner_self Ω v
  rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, hn, one_pow, mul_one] at h
  have hne : i.shiftedValue ≠ 0 := resolventEigenvalue_ne_zero ho i.1
  exact lt_of_le_of_ne (h.symm ▸ sq_nonneg _) hne.symm

lemma dirichletModeVector_operator {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (i : DirichletMode Ω) :
    ∃ v : (realDirichletOperator Ω).domain, (v : DomainL2 Ω) = dirichletModeVector ho hf i ∧
      realDirichletOperator Ω v = i.energy • dirichletModeVector ho hf i := by
  have hr : i.shiftedValue ≠ 0 := (dirichletMode_shiftedValue_pos ho hf i).ne'
  have hsum : i.energy + 1 = i.shiftedValue⁻¹ := sub_add_cancel _ _
  apply (realDirichletOperator_eigen_iff_resolvent ho i.energy (hsum ▸ inv_ne_zero hr) _).mpr
  rw [mem_eigenspace_iff, hsum, inv_inv]
  exact dirichletModeVector_eigen ho hf i

lemma dirichletMode_energy_pos {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (i : DirichletMode Ω) : 0 < i.energy := by
  obtain ⟨v, hv, he⟩ := dirichletModeVector_operator ho hf i
  have hz : v ≠ 0 := by
    intro hz
    rw [hz] at hv
    have hn := (dirichletModeVector_orthonormal ho hf).norm_eq_one i
    rw [← hv] at hn
    change ‖(0 : DomainL2 Ω)‖ = 1 at hn
    exact zero_ne_one ((norm_zero (E := DomainL2 Ω)).symm.trans hn)
  exact realDirichletOperator_eigenvalue_pos hd ho i.energy v hz (by rw [hv]; exact he)

/-- A bounded inclusive energy window contains finitely many modes counting multiplicity. -/
theorem finite_dirichletMode_le {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (E : ℝ) : {i : DirichletMode Ω | i.energy ≤ E}.Finite := by
  let b := max E 0
  have hb : 0 < b + 1 := by
    have := le_max_right E 0
    linarith
  refine (dirichletMode_shifted_threshold_finite ho hf (inv_pos.mpr hb)).subset ?_
  intro i hi
  have hr := dirichletMode_shiftedValue_pos ho hf i
  have hle : i.shiftedValue⁻¹ ≤ b + 1 := by
    change i.shiftedValue⁻¹ - 1 ≤ E at hi
    have he : E ≤ b := le_max_left _ _
    linarith
  change (b + 1)⁻¹ ≤ i.shiftedValue
  simpa only [inv_inv] using (inv_le_inv₀ hb (inv_pos.mpr hr)).mpr hle

/-- The inclusive counting function on a finite-volume open set, with
one index per dimension of the corresponding eigenspace. -/
def realDirichletCount {d : ℕ} {Ω : Set (Ambient d)} (_ho : IsOpen Ω)
    (_hf : volume Ω < ⊤) (E : ℝ) : ℕ :=
  {i : DirichletMode Ω | i.energy ≤ E}.ncard

/-- The fibre of the indexed energies at a positive eigenvalue has exactly the
geometric multiplicity, because its reciprocal-shifted value is unique. -/
theorem dirichletMode_energy_fibre {d : ℕ} {Ω : Set (Ambient d)} (s : ResolventEigenvalues Ω) :
    Nat.card {i : DirichletMode Ω // i.energy = s.val⁻¹ - 1} =
      Module.finrank ℝ (ResolventEigenspace s) := by
  have hkey (i : DirichletMode Ω) (hi : i.energy = s.val⁻¹ - 1) : i.1 = s := by
    apply Subtype.ext
    change i.shiftedValue⁻¹ - 1 = s.val⁻¹ - 1 at hi
    exact inv_injective (sub_left_injective hi)
  let e : {i : DirichletMode Ω // i.energy = s.val⁻¹ - 1} ≃
      Fin (Module.finrank ℝ (ResolventEigenspace s)) :=
    { toFun := fun i => hkey i.val i.property ▸ i.val.2
      invFun := fun j => ⟨⟨s, j⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨t, j⟩, hj⟩
        have ht : t = s := hkey ⟨t, j⟩ hj
        subst t
        rfl
      right_inv := by intro j; rfl }
  rw [Nat.card_congr e, Nat.card_fin]

/-- The eigenspace of the partial Dirichlet operator, viewed as a
subspace of the original `L²(Ω)` rather than of its operator domain. -/
def realDirichletEigenspace {d : ℕ} (Ω : Set (Ambient d)) (s : ℝ) :
    Submodule ℝ (DomainL2 Ω) :=
  let A := realDirichletOperator Ω
  (A.toFun - s • A.domain.subtype).ker.map A.domain.subtype

@[simp] theorem mem_realDirichletEigenspace {d : ℕ} {Ω : Set (Ambient d)}
    (s : ℝ) (v : DomainL2 Ω) : v ∈ realDirichletEigenspace Ω s ↔
    ∃ u : (realDirichletOperator Ω).domain, (u : DomainL2 Ω) = v ∧
      realDirichletOperator Ω u = s • v := by
  unfold realDirichletEigenspace
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero] at hu
    exact ⟨u, rfl, hu⟩
  · rintro ⟨u, rfl, hu⟩
    refine ⟨u, ?_, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero]
    exact hu

/-- At the reciprocal-shifted energy, the eigenspaces agree as submodules of L². -/
theorem realDirichletEigenspace_eq_resolvent {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (s : ℝ) (hs : s + 1 ≠ 0) : realDirichletEigenspace Ω s =
      eigenspace (dirichletResolvent Ω).toLinearMap (s + 1)⁻¹ := by
  ext v
  rw [mem_realDirichletEigenspace]
  exact realDirichletOperator_eigen_iff_resolvent ho s hs v

/-- The mode fibre over the unshifted energy counts the operator's eigenspace dimension. -/
theorem dirichletMode_energy_fibre_eq_dirichlet_finrank {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (s : ResolventEigenvalues Ω) :
    Nat.card {i : DirichletMode Ω // i.energy = s.val⁻¹ - 1} =
      Module.finrank ℝ (realDirichletEigenspace Ω (s.val⁻¹ - 1)) := by
  have hs : (s.val⁻¹ - 1) + 1 ≠ 0 := by
    rw [sub_add_cancel]
    exact inv_ne_zero (resolventEigenvalue_ne_zero ho s)
  rw [dirichletMode_energy_fibre, realDirichletEigenspace_eq_resolvent ho _ hs,
    sub_add_cancel, inv_inv]

/-- Every eigenvalue of the Dirichlet operator occurs in the mode list. -/
theorem exists_dirichletMode_of_eigenvector {d : ℕ} (hd : 0 < d) {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (s : ℝ) (v : (realDirichletOperator Ω).domain)
    (hv : v ≠ 0) (he : realDirichletOperator Ω v = s • (v : DomainL2 Ω)) :
    ∃ i : DirichletMode Ω, i.energy = s := by
  have hs : 0 < s + 1 := add_pos (realDirichletOperator_eigenvalue_pos hd ho s v hv he) zero_lt_one
  have hm := (realDirichletOperator_eigen_iff_resolvent ho s hs.ne' (v : DomainL2 Ω)).mp
    ⟨v, rfl, he⟩
  have hn : (v : DomainL2 Ω) ≠ 0 := fun hz => hv (Subtype.ext hz)
  let r : ResolventEigenvalues Ω := ⟨(s + 1)⁻¹, hasEigenvalue_of_hasEigenvector ⟨hm, hn⟩⟩
  let := dirichletResolvent_finiteDimensional_eigenspace ho hf (resolventEigenvalue_ne_zero ho r)
  have hp : 0 < Module.finrank ℝ (ResolventEigenspace r) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨v, hm⟩, fun hz => hn (congrArg Subtype.val hz)⟩
  refine ⟨⟨r, ⟨0, hp⟩⟩, ?_⟩
  change ((s + 1)⁻¹)⁻¹ - 1 = s
  rw [inv_inv, add_sub_cancel_right]

end HighDimPolya

end
end

/-! ## The inclusive Dirichlet spectral trial space

These are canonical representatives in the completed real Dirichlet form
domain of the resolvent modes. Every multiplicity index is retained.
The last theorem supplies the whole low-energy trial space for the source's
first-derivative lift, without a boundedness assumption on the open set.
-/

@[expose] public section
noncomputable section
namespace HighDimPolya
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace

/-- The canonical form representative of an actual Dirichlet mode. -/
def dirichletModeFormVector {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (i : DirichletMode Ω) : dirichletGraph Ω :=
  adjoint (domainEmbedding Ω) (i.shiftedValue⁻¹ • dirichletModeVector ho hf i)

lemma domainEmbedding_dirichletModeFormVector {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (i : DirichletMode Ω) :
    domainEmbedding Ω (dirichletModeFormVector ho hf i) = dirichletModeVector ho hf i := by
  change dirichletResolvent Ω (i.shiftedValue⁻¹ • dirichletModeVector ho hf i) = _
  rw [map_smul, dirichletModeVector_eigen, smul_smul,
    inv_mul_cancel₀ (dirichletMode_shiftedValue_pos ho hf i).ne', one_smul]

lemma graphEnergy_dirichletModeFormVector {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (i : DirichletMode Ω) (u : dirichletGraph Ω) :
    graphEnergy Ω (dirichletModeFormVector ho hf i) u =
      i.energy * ⟪dirichletModeVector ho hf i, domainEmbedding Ω u⟫_ℝ := by
  rw [dirichletModeFormVector, dirichletResolvent_formEq ho.measurableSet,
    map_smul, dirichletModeVector_eigen, smul_smul,
    inv_mul_cancel₀ (dirichletMode_shiftedValue_pos ho hf i).ne', one_smul,
    inner_sub_left, real_inner_smul_left]
  unfold DirichletMode.energy
  ring

lemma dirichletModeFormVector_linearIndependent {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) :
    LinearIndependent ℝ (dirichletModeFormVector ho hf) := by
  have hi := (dirichletModeVector_orthonormal ho hf).linearIndependent
  have he : (domainEmbedding Ω).toLinearMap ∘ dirichletModeFormVector ho hf =
      dirichletModeVector ho hf := by
    funext i
    exact domainEmbedding_dirichletModeFormVector ho hf i
  rw [← he] at hi
  exact LinearIndependent.of_comp (domainEmbedding Ω).toLinearMap hi

lemma graphEnergy_sum_left {d : ℕ} {Ω : Set (Ambient d)} {ι : Type*}
    (S : Finset ι) (u : ι → dirichletGraph Ω) (v : dirichletGraph Ω) :
    graphEnergy Ω (∑ i ∈ S, u i) v = ∑ i ∈ S, graphEnergy Ω (u i) v := by
  simp only [graphEnergy, map_sum, sum_inner]
  exact Finset.sum_comm

lemma graphEnergy_smul_left {d : ℕ} {Ω : Set (Ambient d)}
    (a : ℝ) (u v : dirichletGraph Ω) :
    graphEnergy Ω (a • u) v = a * graphEnergy Ω u v := by
  simp only [graphEnergy, map_smul, real_inner_smul_left, Finset.mul_sum]

/-- The entire inclusive spectral subspace, represented in the closed form. -/
def realDirichletLowSpace {d : ℕ} {Ω : Set (Ambient d)} (ho : IsOpen Ω)
    (hf : volume Ω < ⊤) (E : ℝ) : Submodule ℝ (dirichletGraph Ω) :=
  Submodule.span ℝ (range (fun i : {i : DirichletMode Ω // i.energy ≤ E} =>
    dirichletModeFormVector ho hf i.val))

lemma realDirichletLowSpace_finiteDimensional {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) :
    FiniteDimensional ℝ (realDirichletLowSpace ho hf E) := by
  let := (finite_dirichletMode_le ho hf E).fintype
  exact FiniteDimensional.span_of_finite ℝ (finite_range _)

lemma realDirichletLowSpace_finrank {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) :
    Module.finrank ℝ (realDirichletLowSpace ho hf E) = realDirichletCount ho hf E := by
  let := (finite_dirichletMode_le ho hf E).fintype
  have hlin : LinearIndependent ℝ
      (fun i : {i : DirichletMode Ω // i.energy ≤ E} => dirichletModeFormVector ho hf i.val) :=
    (dirichletModeFormVector_linearIndependent ho hf).comp
      (fun i : {i : DirichletMode Ω // i.energy ≤ E} => i.val) Subtype.val_injective
  calc
    _ = Fintype.card {i : DirichletMode Ω // i.energy ≤ E} := finrank_span_eq_card hlin
    _ = _ := Set.fintypeCard_eq_ncard _

lemma realDirichletLowSpace_energy_le {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) (u : dirichletGraph Ω)
    (hu : u ∈ realDirichletLowSpace ho hf E) :
    graphEnergy Ω u u ≤ E * ‖domainEmbedding Ω u‖ ^ 2 := by
  classical
  let I := {i : DirichletMode Ω // i.energy ≤ E}
  let : Fintype I := (finite_dirichletMode_le ho hf E).fintype
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have horth : Orthonormal ℝ (fun i : I => dirichletModeVector ho hf i.val) :=
    (dirichletModeVector_orthonormal ho hf).comp Subtype.val Subtype.val_injective
  have hmass : ‖domainEmbedding Ω (∑ i : I, c i • dirichletModeFormVector ho hf i.val)‖ ^ 2 =
      ∑ i : I, c i ^ 2 := by
    simp only [map_sum, map_smul, domainEmbedding_dirichletModeFormVector]
    rw [← real_inner_self_eq_norm_sq, horth.inner_sum c c Finset.univ]
    simp only [RCLike.conj_to_real, ← pow_two]
  have henergy :
      graphEnergy Ω (∑ i : I, c i • dirichletModeFormVector ho hf i.val)
        (∑ i : I, c i • dirichletModeFormVector ho hf i.val) =
        ∑ i : I, i.val.energy * c i ^ 2 := by
    rw [graphEnergy_sum_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [graphEnergy_smul_left, graphEnergy_dirichletModeFormVector]
    simp only [map_sum, map_smul, domainEmbedding_dirichletModeFormVector]
    rw [horth.inner_right_fintype]
    ring
  rw [hmass, henergy, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right i.property (sq_nonneg _))

/-- The count is the dimension of an actual closed-form trial space,
and the energy inequality holds on every vector in that space. -/
theorem exists_realDirichlet_inclusive_trial_space {d : ℕ} {Ω : Set (Ambient d)}
    (ho : IsOpen Ω) (hf : volume Ω < ⊤) (E : ℝ) :
    ∃ V : Submodule ℝ (dirichletGraph Ω), FiniteDimensional ℝ V ∧
      Module.finrank ℝ V = realDirichletCount ho hf E ∧
      ∀ u ∈ V, graphEnergy Ω u u ≤ E * ‖domainEmbedding Ω u‖ ^ 2 := by
  exact ⟨realDirichletLowSpace ho hf E, realDirichletLowSpace_finiteDimensional ho hf E,
    realDirichletLowSpace_finrank ho hf E, realDirichletLowSpace_energy_le ho hf E⟩

end HighDimPolya

end
end
