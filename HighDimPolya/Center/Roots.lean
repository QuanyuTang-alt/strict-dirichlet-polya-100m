/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Matrix.Relative
import Mathlib.Tactic

/-! # Compact operator pencils and spectral columns -/

/-! ## Compact Pencil Inertia -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Module
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A B : H →L[ℂ] H} {a b : ℝ}

theorem compactInclusiveCount_map (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B) (ha : 0<a) (hb : 0<b)
    (W : H →L[ℂ] H) (hi : Function.Injective W)
    (h : ∀ u,a*‖u‖^2≤(⟪A u,u⟫_ℂ).re → b*‖W u‖^2≤(⟪B (W u),W u⟫_ℂ).re) :
    compactInclusiveCount A a≤compactInclusiveCount B b := by
  obtain ⟨V,hV,he,hq⟩ := exists_pairedCompactCountAbove_trial true A hcA hA ha
  let Y := V.map W.toLinearMap
  have hu : finrank ℂ V=finrank ℂ Y :=
    (Submodule.equivMapOfInjective W.toLinearMap hi V).finrank_eq
  have : FiniteDimensional ℂ Y := Module.Finite.map _ _
  change pairedCompactCountAbove true A a≤pairedCompactCountAbove true B b
  rw [← he,hu]
  apply finrank_le_pairedCompactCountAbove true B hcB hB hb Y
  rintro _ ⟨v,hv,rfl⟩ hn
  exact h v (hq v hv (by intro he; subst v; simp at hn))

theorem compactInclusiveCount_congruence (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    (hcB : IsCompactOperator B) (hB : IsSelfAdjoint B) (ha : 0<a) (hb : 0<b)
    (W Z : H →L[ℂ] H) (hW : ∀ v,W (Z v)=v) (hZ : ∀ v,Z (W v)=v)
    (h : ∀ u,a*‖u‖^2≤(⟪A u,u⟫_ℂ).re ↔ b*‖W u‖^2≤(⟪B (W u),W u⟫_ℂ).re) :
    compactInclusiveCount A a=compactInclusiveCount B b := by
  apply le_antisymm
  · exact compactInclusiveCount_map hcA hA hcB hB ha hb W
      (Function.LeftInverse.injective (g := Z) hZ) (fun u => (h u).mp)
  apply compactInclusiveCount_map hcB hB hcA hA hb ha Z (Function.LeftInverse.injective (g := W) hW)
  intro v hv
  apply (h (Z v)).mpr
  rwa [hW]

end HighDimPolya

end
end

/-! ## Pencil Root -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Module
open scoped Classical InnerProductSpace ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive change of coordinates for an affine Hermitian pencil. -/
structure PencilRoot (T : H →L[ℂ] H) (a : ℝ) where
  W : H →L[ℂ] H
  Z : H →L[ℂ] H
  self : IsSelfAdjoint W
  WZ : ∀ v,W (Z v)=v
  ZW : ∀ v,Z (W v)=v
  square : ∀ v,W (W v)=a • v + T v

namespace PencilRoot

theorem exists_root {T : H →L[ℂ] H} (hT : T.IsPositive) {a : ℝ} (ha : 0<a) :
    Nonempty (PencilRoot T a) := by
  let D : H →L[ℂ] H := a • (1 : H →L[ℂ] H)
  have hp : 0≤D := by
    change 0≤a • (1 : H →L[ℂ] H)
    exact smul_nonneg ha.le zero_le_one
  have hU : IsUnit D := by
    change IsUnit (a • (1 : H →L[ℂ] H))
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (isUnit_iff_ne_zero.mpr ha.ne').map _
  have hq := nonneg_iff_isPositive.mpr hT
  have hunit : IsUnit (D+T) := CStarAlgebra.isUnit_of_le D (le_add_of_nonneg_right hq) ⟨hp,hU⟩
  have hn := add_nonneg hp hq
  let W := CFC.sqrt (D+T)
  have hu : IsUnit W := (CFC.isUnit_sqrt_iff (D+T) hn).mpr hunit
  let Z : H →L[ℂ] H := ↑(hu.unit⁻¹)
  have he : W.comp Z=1 := hu.unit.val_inv
  have he' : Z.comp W=1 := hu.unit.inv_val
  have hs : W.comp W=D+T := CFC.sqrt_mul_sqrt_self _ hn
  refine ⟨W,Z,(nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)).isSelfAdjoint,?_,?_,?_⟩
  · exact fun v => DFunLike.congr_fun he v
  · exact fun v => DFunLike.congr_fun he' v
  exact fun v => DFunLike.congr_fun hs v

variable {T : H →L[ℂ] H} {a : ℝ} (R : PencilRoot T a)

theorem innerW (v u : H) : ⟪R.W v,u⟫_ℂ=⟪v,R.W u⟫_ℂ :=
  (isSelfAdjoint_iff_isSymmetric.mp R.self).apply_clm _ _

theorem innerZ (v u : H) : ⟪R.Z v,u⟫_ℂ=⟪v,R.Z u⟫_ℂ := by
  simpa only [R.WZ] using (R.innerW (R.Z v) (R.Z u)).symm

theorem Z_self : IsSelfAdjoint R.Z :=
  isSelfAdjoint_iff_isSymmetric.mpr R.innerZ

theorem solve (v : H) : a • R.Z v+T (R.Z v)=R.W v := by rw [← R.square,R.WZ]

theorem normW (v : H) : ‖R.W v‖^2=a*‖v‖^2+(⟪T v,v⟫_ℂ).re := by
  calc
    _ = (⟪R.W v,R.W v⟫_ℂ).re := by rw [← RCLike.re_eq_complex_re,inner_self_eq_norm_sq]
    _ = _ := by
      rw [← R.innerW,R.square,inner_add_left,Complex.add_re,← Complex.coe_smul,inner_smul_left]
      simp [inner_self_eq_norm_sq_to_K]
      left
      rw [← Complex.ofReal_pow,Complex.ofReal_re]

theorem normZ_sq (hT : T.IsPositive) (ha : 0<a) (v : H) :
    ‖R.Z v‖^2≤a⁻¹*‖v‖^2 := by
  rw [le_inv_mul_iff₀ ha]
  have h := R.normW (R.Z v)
  rw [R.WZ] at h
  exact h.symm ▸ le_add_of_nonneg_right (hT.re_inner_nonneg_left _)

theorem op_normZ_sq (hT : T.IsPositive) (ha : 0<a) : ‖R.Z‖^2≤a⁻¹ := by
  rw [← Real.le_sqrt (norm_nonneg _) (by positivity)]
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact R.normZ_sq hT ha v

end PencilRoot
end HighDimPolya

end
end

/-! ## Pencil Spectrum -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap Module
open scoped Classical InnerProductSpace ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Fixed positive operator obtained from a linear pencil with coercive constant part. -/
structure PencilSpectrum (T B : H →L[ℂ] H) (a : ℝ) extends PencilRoot T a where
  ha : 0<a
  hT : T.IsPositive
  hB : B.IsPositive
  hc : IsCompactOperator B
  contract : ∀ v,(⟪B v,v⟫_ℂ).re≤‖v‖^2

namespace PencilSpectrum
variable {T B : H →L[ℂ] H} {a : ℝ}
  (D : PencilSpectrum T B a)

theorem exists_spectrum (hT : T.IsPositive) (hB : B.IsPositive) (hc : IsCompactOperator B)
    (ha : 0<a) (h : ∀ v,(⟪B v,v⟫_ℂ).re≤‖v‖^2) : Nonempty (PencilSpectrum T B a) := by
  obtain ⟨root⟩ := PencilRoot.exists_root hT ha
  exact ⟨root,ha,hT,hB,hc,h⟩

def op := D.Z.comp (B.comp D.Z)

theorem positive : D.op.IsPositive := by
  have h := D.hB.conj_adjoint D.Z
  rw [isSelfAdjoint_iff'.mp D.Z_self] at h
  exact h

theorem compact : IsCompactOperator D.op :=
  (D.hc.comp_clm D.Z).clm_comp D.Z

theorem quadratic (u : H) : (⟪D.op u,u⟫_ℂ).re=(⟪B (D.Z u),D.Z u⟫_ℂ).re :=
  congrArg Complex.re (D.innerZ (B (D.Z u)) u)

theorem count {A : H →L[ℂ] H} (hcA : IsCompactOperator A) (hA : IsSelfAdjoint A)
    {s : ℝ} (hs : 0< s)
    (he : ∀ u,(⟪A u,u⟫_ℂ).re=s*(⟪B u,u⟫_ℂ).re-(⟪T u,u⟫_ℂ).re) :
    compactInclusiveCount A a=compactInclusiveCount D.op s⁻¹ := by
  apply compactInclusiveCount_congruence hcA hA D.compact D.positive.isSelfAdjoint
    D.ha (inv_pos.mpr hs) D.W D.Z D.WZ D.ZW
  intro u
  rw [he,D.quadratic,D.ZW,D.normW,inv_mul_le_iff₀ hs]
  exact le_sub_iff_add_le

abbrev Index := CompactEigenIndex D.op
def basis := compactEigenbasis D.op D.compact D.positive.isSelfAdjoint
def value (i : D.Index) : ℝ := i.1.re
def vector (i : D.Index) := D.Z (D.basis i)
def dual (i : D.Index) := D.W (D.basis i)

theorem eigen (i : D.Index) : D.op (D.basis i)=D.value i • D.basis i := by
  have hi : (i.1.re:ℂ)=i.1 := Complex.conj_eq_iff_re.mp
    (compactEigenbasis_conj D.op D.compact D.positive.isSelfAdjoint i)
  rw [value,← Complex.coe_smul,hi]
  exact compactEigenbasis_eigen _ _ _ _

theorem norm_basis (i : D.Index) : ‖D.basis i‖=1 := D.basis.orthonormal.norm_eq_one i

theorem eq_value (i : D.Index) : (⟪B (D.vector i),D.vector i⟫_ℂ).re=D.value i := by
  rw [vector,← D.quadratic,D.eigen,← Complex.coe_smul,inner_smul_left,
    inner_self_eq_norm_sq_to_K,D.norm_basis]
  simp

theorem value_range (i : D.Index) : 0≤D.value i ∧ D.value i≤a⁻¹ := by
  rw [← D.eq_value]
  refine ⟨D.hB.re_inner_nonneg_left _,(D.contract _).trans ?_⟩
  simpa only [vector,D.norm_basis,one_pow,mul_one] using D.normZ_sq D.hT D.ha (D.basis i)

theorem eigen_vector (i : D.Index) : B (D.vector i)=D.value i • D.dual i := by
  have h := congrArg D.W (D.eigen i)
  change D.W (D.Z (B (D.vector i)))=D.W (D.value i • D.basis i) at h
  rw [D.WZ,map_smul_of_tower] at h
  exact h

theorem dual_apply (i : D.Index) : a • D.vector i + T (D.vector i)=D.dual i :=
  D.solve _

theorem dual_inner (i : D.Index) : ⟪D.vector i,D.dual i⟫_ℂ=1 := by
  rw [vector,dual,D.innerZ,D.ZW,inner_self_eq_norm_sq_to_K,D.norm_basis]
  simp

end PencilSpectrum
end HighDimPolya

end
end

/-! ## Pencil Columns -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

/-- Quadratic Taylor control on the ambient space, prior to compression. -/
structure PencilTaylor (T B F : G →L[ℂ] G) (a L : ℝ) (f v : ℝ → ℝ) : Prop where
  nonneg : 0≤L
  lip : ∀ (u : G) (s : ℝ), 0≤ s → s≤a⁻¹ →
    ‖F u-f s • u‖^2 ≤ L * ‖B u-s • (a • u+T u)‖^2
  second : ∀ (u : G) (s : ℝ), 0≤ s → s≤a⁻¹ →
    |(⟪F u,a • u+T u⟫_ℂ).re - f s * (⟪u,a • u+T u⟫_ℂ).re -
      v s * (⟪u,B u-s • (a • u+T u)⟫_ℂ).re| ≤ L * ‖B u-s • (a • u+T u)‖^2

def pencilColumnBound (a L : ℝ) : ℝ := (2*L+1)*(2+2*a⁻¹^2)

lemma pencil_column_arithmetic {s a L r x y m : ℝ}
    (_hs : 0≤ s) (hsa : s≤a⁻¹) (hL : 0≤L) (hr : 0≤r) (_hx : 0≤x) (hy : 0≤y)
    (he : r≤x+s*y) (hm : m^2≤L*r^2) :
    L*r^2+m*y ≤ pencilColumnBound a L*(x^2+y^2) := by
  have h : r^2 ≤ (2+2*a⁻¹^2)*(x^2+y^2) := calc
    _ ≤ (x+a⁻¹*y)^2 := pow_le_pow_left₀ hr (he.trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hsa hy) _)) _
    _ ≤ _ := by nlinarith only [sq_nonneg (x-a⁻¹*y),sq_nonneg (a⁻¹*x),sq_nonneg y]
  unfold pencilColumnBound
  nlinarith only [mul_le_mul_of_nonneg_left h hL,hm,sq_nonneg (m-y),sq_nonneg y,sq_nonneg x,
    sq_nonneg (a⁻¹*y),sq_nonneg (a⁻¹*x),sq_nonneg m]

lemma pencil_offDiagonal_inner (U : H →ₗᵢ[ℂ] G) (M : G →L[ℂ] G) (u w : H) :
    ⟪U u,compressionOffDiagonal U M w⟫_ℂ=0 := by
  change ⟪U.toContinuousLinearMap u,_⟫_ℂ=_
  rw [← adjoint_inner_right,← comp_apply,compressionOffDiagonal_orthogonal,zero_apply,inner_zero_right]

namespace PencilSpectrum
variable {U : H →ₗᵢ[ℂ] G} {T B F : G →L[ℂ] G} {a L : ℝ} {f v : ℝ → ℝ}
  (D : PencilSpectrum (isometricCompression U T) (isometricCompression U B) a)

theorem split_T (i : D.Index) :
    a • U (D.vector i)+T (U (D.vector i)) =
      U (D.dual i)+compressionOffDiagonal U T (D.vector i) := by
  rw [← D.dual_apply,map_add,← Complex.coe_smul (y := D.vector i),map_smul,Complex.coe_smul]
  change _ = _ + (T (U (D.vector i))-U (isometricCompression U T (D.vector i)))
  abel

theorem split_B (i : D.Index) :
    B (U (D.vector i))-D.value i • (a • U (D.vector i)+T (U (D.vector i))) =
    compressionOffDiagonal U B (D.vector i)-D.value i • compressionOffDiagonal U T (D.vector i) := by
  rw [D.split_T,smul_add]
  change _ = B (U (D.vector i))-U (isometricCompression U B (D.vector i)) - _
  rw [D.eigen_vector,← Complex.coe_smul (y := D.dual i),map_smul,Complex.coe_smul]
  abel

/-- One generalized eigenvector contributes only a quadratic compression error. -/
theorem column (h : PencilTaylor T B F a L f v) (i : D.Index) :
    |(⟪F (U (D.vector i)),U (D.dual i)⟫_ℂ).re-f (D.value i)| ≤
    pencilColumnBound a L * (‖compressionOffDiagonal U B (D.vector i)‖^2 +
      ‖compressionOffDiagonal U T (D.vector i)‖^2) := by
  obtain ⟨h0,h1⟩ := D.value_range i
  have hl := h.lip (U (D.vector i)) _ h0 h1
  have ht := h.second (U (D.vector i)) _ h0 h1
  rw [D.split_B] at hl
  rw [D.split_B,D.split_T,inner_sub_right,inner_add_right,inner_add_right,U.inner_map_map,
    D.dual_inner,pencil_offDiagonal_inner,pencil_offDiagonal_inner,← Complex.coe_smul,
    inner_smul_right,pencil_offDiagonal_inner] at ht
  simp only [mul_zero,sub_zero,add_zero,Complex.zero_re,Complex.one_re,mul_one,Complex.add_re] at ht
  let x := compressionOffDiagonal U B (D.vector i)
  let y := compressionOffDiagonal U T (D.vector i)
  let z := F (U (D.vector i))-f (D.value i) • U (D.vector i)
  have hz : ⟪z,y⟫_ℂ=⟪F (U (D.vector i)),y⟫_ℂ := by
    dsimp [z,y]
    rw [inner_sub_left,← Complex.coe_smul,inner_smul_left,pencil_offDiagonal_inner,mul_zero,sub_zero]
  have hb := (Complex.abs_re_le_norm ⟪z,y⟫_ℂ).trans (norm_inner_le_norm _ _)
  rw [hz] at hb
  have he := norm_sub_le x (D.value i • y)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg h0] at he
  refine le_trans ?_ (pencil_column_arithmetic h0 h1 h.nonneg (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) he (m:=‖z‖) hl)
  apply abs_le.mpr
  dsimp [x,y,z] at *
  constructor <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2,(abs_le.mp ht).1,(abs_le.mp ht).2]

end PencilSpectrum
end HighDimPolya

end
end

/-! ## Pencil Trace -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped Classical InnerProductSpace ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {H G Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

namespace PencilSpectrum

variable {T B : H →L[ℂ] H} {a : ℝ} (D : PencilSpectrum T B a)

theorem column_sum (A : H →L[ℂ] G) {X : ℝ} (hx : 0≤X)
    (h : hilbertSchmidtEnergy A D.basis ≤ ENNReal.ofReal X) :
    ∃ r : ℝ, HasSum (fun i => ‖A (D.vector i)‖^2) r ∧ r ≤ X*a⁻¹ := by
  have he : hilbertSchmidtEnergy (A.comp D.Z) D.basis ≤ ENNReal.ofReal (X*a⁻¹) := by
    rw [ENNReal.ofReal_mul hx]
    exact (hilbertSchmidtEnergy_comp_right _ _ D.basis D.basis).trans
      (mul_le_mul' h (ENNReal.ofReal_le_ofReal (D.op_normZ_sq D.hT D.ha)))
  have ht := he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨_,(hs_summable_columns _ _ ht).hasSum,?_⟩
  rw [hilbertSchmidtEnergy_ofReal_sum _ _ ht] at he
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hx (inv_nonneg.mpr D.ha.le))).mp he

/-- The two inverse square-root changes of basis cancel in a trace-class product. -/
theorem dual_trace (A : H →L[ℂ] Y) {R : ℝ} (hr : 0≤R)
    (hA : hilbertSchmidtEnergy A D.basis=ENNReal.ofReal R) :
    HasSum (fun i => (⟪A (D.vector i),A (D.dual i)⟫_ℂ).re) R := by
  obtain ⟨κ,c,_⟩ := exists_hilbertBasis ℂ Y
  have ht := hA.trans_lt ENNReal.ofReal_lt_top
  have h (S : H →L[ℂ] H) : hilbertSchmidtEnergy (A.comp S) D.basis < ⊤ :=
    (hilbertSchmidtEnergy_comp_right _ _ D.basis D.basis).trans_lt
      (ENNReal.mul_lt_top ht ENNReal.ofReal_lt_top)
  have he : hsProductTrace (A.comp D.Z) (A.comp D.W) D.basis=hsProductTrace A A D.basis := by
    rw [hsProductTrace_adjoint _ _ _ c (h _) (h _),hsProductTrace_adjoint A A _ c ht ht,
      adjoint_comp,adjoint_comp,isSelfAdjoint_iff'.mp D.self,isSelfAdjoint_iff'.mp D.Z_self]
    apply tsum_congr
    intro i
    rw [comp_apply,comp_apply,D.innerW,D.WZ]
  have he' : (hsProductTrace (A.comp D.Z) (A.comp D.W) D.basis).re=R := by
    rw [he,hsProductTrace_self_re A _ ht]
    rw [hilbertSchmidtEnergy_ofReal_sum _ _ ht] at hA
    exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ => sq_nonneg _) hr).mp hA
  rw [← he']
  exact (hs_summable_diagonal _ _ _ (h D.Z) (h D.W)).hasSum.map Complex.reCLM
    Complex.reCLM.continuous

end PencilSpectrum

/-- A real-variable averaged spectral shift estimate for compressions of a positive pencil. -/
theorem pencil_trace_bound {U : H →ₗᵢ[ℂ] G} {T B F : G →L[ℂ] G} {a L : ℝ} {f v : ℝ → ℝ}
    (D : PencilSpectrum (isometricCompression U T) (isometricCompression U B) a)
    (h : PencilTaylor T B F a L f v)
    (A : H →L[ℂ] Y) {R : ℝ} (hr : 0≤R)
    (hA : hilbertSchmidtEnergy A D.basis=ENNReal.ofReal R)
    (he : ∀ u w, ⟪F (U u),U w⟫_ℂ=⟪A u,A w⟫_ℂ)
    {X : ℝ} (hx : 0≤X)
    (hB : hilbertSchmidtEnergy (compressionOffDiagonal U B) D.basis ≤ ENNReal.ofReal X)
    (hT : hilbertSchmidtEnergy (compressionOffDiagonal U T) D.basis ≤ ENNReal.ofReal X)
    {Q : ℝ} (hQ : HasSum (fun i => f (D.value i)) Q) :
    |Q-R| ≤ pencilColumnBound a L * (2*(X*a⁻¹)) := by
  obtain ⟨r,hs,hs'⟩ := D.column_sum _ hx hB
  obtain ⟨t,ht,ht'⟩ := D.column_sum _ hx hT
  have hd := (D.dual_trace _ hr hA).sub hQ
  have hb := (hs.add ht).mul_left (pencilColumnBound a L)
  rw [abs_sub_comm,← Real.norm_eq_abs,← hd.tsum_eq]
  refine (norm_tsum_le_tsum_norm hd.summable.norm).trans
    ((hd.summable.norm.tsum_le_tsum ?_ hb.summable).trans ?_)
  · intro i
    have hi := D.column h i
    rw [he] at hi
    exact (Real.norm_eq_abs _).trans_le hi
  rw [hb.tsum_eq]
  have hl := h.nonneg
  apply mul_le_mul_of_nonneg_left _ (by unfold pencilColumnBound; positivity)
  linarith only [hs',ht']

end HighDimPolya

end
end

/-! ## Pencil Fibers -/

@[expose] public section
noncomputable section
namespace HighDimPolya
open ContinuousLinearMap
open scoped Classical InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

/-- Scalar remainder bounds on a half-line, in the variables of the pencil. -/
structure PencilRule (a L : ℝ) (f v : ℝ → ℝ) : Prop where
  zero : f 0=0
  nonneg : 0≤L
  lip : ∀ g h s : ℝ, 0≤g → 0≤h → 0≤ s → s≤a⁻¹ →
    (f (g/(a+h))-f s)^2 ≤ L * (g-s*(a+h))^2
  second : ∀ g h s : ℝ, 0≤g → 0≤h → 0≤ s → s≤a⁻¹ →
    |f (g/(a+h))*(a+h)-f s*(a+h)-v s*(g-s*(a+h))| ≤ L * (g-s*(a+h))^2

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

lemma pencil_pair_inner {x y : G} (h : ⟪x,y⟫_ℂ=0) (a b c d : ℝ) :
    (⟪a • x + b • y,c • x + d • y⟫_ℂ).re=a*c*‖x‖^2+b*d*‖y‖^2 := by
  have hh : ⟪y,x⟫_ℂ=0 := by rw [← inner_conj_symm,h,map_zero]
  simp only [← Complex.coe_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
    h,hh,inner_self_eq_norm_sq_to_K]
  simp
  rw [← Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_re]
  ring

lemma pencil_pair_norm {x y : G} (h : ⟪x,y⟫_ℂ=0) (a b : ℝ) :
    ‖a • x+b • y‖^2=a^2*‖x‖^2+b^2*‖y‖^2 := by
  simpa only [← RCLike.re_eq_complex_re,inner_self_eq_norm_sq,pow_two] using
    pencil_pair_inner h a b a b

namespace PencilRule
variable {a L : ℝ} {f v : ℝ → ℝ} (D : PencilRule a L f v)

include D in
theorem fiber {g h s : ℝ} (hg : 0≤g) (hh : 0≤h) (hs : 0≤ s) (hsa : s≤a⁻¹)
    (u p : G) (hp : ⟪u-p,p⟫_ℂ=0) :
    let w := a • u + h • p
    let r := g • p-s • w
    let z := f (g/(a+h)) • p
    ‖z-f s • u‖^2 ≤ L * ‖r‖^2 ∧
      |(⟪z,w⟫_ℂ).re-f s*(⟪u,w⟫_ℂ).re-v s*(⟪u,r⟫_ℂ).re| ≤ L * ‖r‖^2 := by
  intro w r z
  let x := u-p
  have hxp : ⟪x,p⟫_ℂ=0 := hp
  have hw : w=a • x+(a+h) • p := by dsimp [w,x]; module
  have hr : r=(-s*a) • x+(g-s*(a+h)) • p := by dsimp [r,w,x]; module
  have hz : z-f s • u=(-f s) • x+(f (g/(a+h))-f s) • p := by dsimp [z,x]; module
  have hu : u=(1:ℝ) • x+(1:ℝ) • p := by dsimp [x]; module
  have hz' : z=(0:ℝ) • x+f (g/(a+h)) • p := by simp [z]
  have h0 := D.lip 0 0 s le_rfl le_rfl hs hsa
  have h1 := D.second 0 0 s le_rfl le_rfl hs hsa
  simp only [add_zero,zero_div,D.zero,zero_sub,zero_mul] at h0 h1
  rw [hz,hr,hw,pencil_pair_norm hxp,pencil_pair_norm hxp]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right h0 (sq_nonneg ‖x‖),
      mul_le_mul_of_nonneg_right (D.lip g h s hg hh hs hsa) (sq_nonneg ‖p‖)]
  rw [hu,hz',pencil_pair_inner hxp,pencil_pair_inner hxp,pencil_pair_inner hxp]
  obtain ⟨hl,hr'⟩ := abs_le.mp h1
  obtain ⟨hl',hr''⟩ := abs_le.mp (D.second g h s hg hh hs hsa)
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x‖),
      mul_le_mul_of_nonneg_right hl' (sq_nonneg ‖p‖)]
  · nlinarith only [mul_le_mul_of_nonneg_right hr' (sq_nonneg ‖x‖),
      mul_le_mul_of_nonneg_right hr'' (sq_nonneg ‖p‖)]

end PencilRule
end HighDimPolya

end
end
