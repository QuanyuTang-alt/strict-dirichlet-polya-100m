/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import HighDimPolya.Resolvent.Compression
public import StrictPolya.Average.Regularized
public import StrictPolya.Rows.Energy
import Mathlib.Tactic

/-! # Hilbert–Schmidt norms and the commutator bound -/

/-! ## Hilbert–Schmidt identities for rectangular operators -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Rows Real Average
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


def energy (X : H →L[ℂ] G) := (hilbertSchmidtEnergy X (referenceBasis H)).toReal

def hs (X : H →L[ℂ] G) := √(energy X)

variable {X Y : H →L[ℂ] G}

omit [CompleteSpace G] in
theorem en_pos (X : H →L[ℂ] G) : 0 ≤ energy X := ENNReal.toReal_nonneg

omit [CompleteSpace G] in
theorem hs_pos (X : H →L[ℂ] G) : 0 ≤ hs X := sqrt_nonneg _

omit [CompleteSpace G] in
theorem hs_sq (X : H →L[ℂ] G) : hs X ^ 2 = energy X := sq_sqrt (en_pos _)

theorem en_adj (X : H →L[ℂ] G) : energy (adjoint X) = energy X := by
  unfold energy
  rw [hilbertSchmidtEnergy_adjoint X (referenceBasis H)]

theorem hs_adj (X : H →L[ℂ] G) : hs (adjoint X) = hs X := by
  rw [hs,hs,en_adj]

omit [CompleteSpace G] in
theorem en_smul (c : ℂ) (X : H →L[ℂ] G) :
    energy (c • X) = ‖c‖^2 * energy X := by
  rw [energy,energy,hilbertSchmidtEnergy_smul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg _)]

omit [CompleteSpace G] in
theorem hs_smul (c : ℂ) (X : H →L[ℂ] G) :
    hs (c • X) = ‖c‖ * hs X := by
  rw [hs,hs,en_smul,sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _)]

omit [CompleteSpace G] [CompleteSpace K] in
theorem en_left (hx : FiniteEnergy X) (A : G →L[ℂ] K) :
    energy (A.comp X) ≤ ‖A‖^2 * energy X := by
  have h := hilbertSchmidtEnergy_comp_left A X (referenceBasis H)
  simpa only [energy,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hx)) h

theorem en_right (hx : FiniteEnergy X) (A : K →L[ℂ] H) :
    energy (X.comp A) ≤ energy X * ‖A‖^2 := by
  have h := hilbertSchmidtEnergy_comp_right X A (referenceBasis K) (referenceBasis H)
  simpa only [energy,ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ne_of_lt hx) ENNReal.ofReal_ne_top) h

omit [CompleteSpace G] [CompleteSpace K] in
theorem hs_left (hx : FiniteEnergy X) (A : G →L[ℂ] K) :
    hs (A.comp X) ≤ ‖A‖ * hs X := by
  simpa only [hs,sqrt_mul (sq_nonneg _),sqrt_sq (norm_nonneg _)] using sqrt_le_sqrt (en_left hx A)

theorem hs_right (hx : FiniteEnergy X) (A : K →L[ℂ] H) :
    hs (X.comp A) ≤ hs X * ‖A‖ := by
  simpa only [hs,sqrt_mul (en_pos X),sqrt_sq (norm_nonneg _)] using sqrt_le_sqrt (en_right hx A)

omit [CompleteSpace G] in
theorem en_add (hx : FiniteEnergy X) (hy : FiniteEnergy Y) :
    energy (X+Y) ≤ 2 * (energy X + energy Y) := by
  have h := hilbertSchmidtEnergy_add_le X Y (referenceBasis H)
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num)
    (ENNReal.add_ne_top.mpr ⟨ne_of_lt hx,ne_of_lt hy⟩)) h
  simpa only [energy,ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_add
    (ne_of_lt hx) (ne_of_lt hy)] using hn

theorem cross_nuclear (hx : FiniteEnergy X) (hy : FiniteEnergy Y) :
    Nuclear (X.comp (adjoint Y)) := by
  refine Expansion.nuclear (u := Y ∘ referenceBasis H) (v := X ∘ referenceBasis H)
    ⟨(hs_column_norm_product_bound Y X (referenceBasis H) hy hx).1,?_⟩
  intro x y
  rw [comp_apply,← adjoint_inner_left]
  have he := (referenceBasis H).hasSum_inner_mul_inner (adjoint X y) (adjoint Y x)
  simp only [adjoint_inner_left,adjoint_inner_right] at he
  simpa only [Function.comp_apply,mul_comm,adjoint_inner_right] using he

theorem cross (hx : FiniteEnergy X) {B : G →L[ℂ] H} (hb : FiniteEnergy B) :
    Nuclear (X.comp B) := by simpa only [adjoint_adjoint] using! cross_nuclear hx hb.adj

theorem cross_bound {B : G →L[ℂ] H} (hx : FiniteEnergy X) (hb : FiniteEnergy B)
    (C : G →L[ℂ] G) :
    ‖tr (C.comp (X.comp B))‖ ≤ ‖C‖ * hs X * hs B := by
  have h := (hs_triple_trace_norm_le C X (adjoint B) (referenceBasis G)
    (referenceBasis H) hx hb.adj).2
  rw [adjoint_adjoint,hilbertSchmidtEnergy_adjoint B (referenceBasis G)] at h
  exact h

theorem en_gram (hx : FiniteEnergy X) : tr ((adjoint X).comp X) = (energy X : ℂ) := by
  rw [← en_adj]
  simpa only [adjoint_adjoint] using! hx.adj.gram_trace

end Defect
end StrictPolya
end
end

/-! ## A bilinear trace for a fixed Hilbert–Schmidt inclusion -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Rows Real Average
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


variable {J : H →L[ℂ] G} (h : FiniteEnergy J)

def sand (J : H →L[ℂ] G) (B : G →L[ℂ] G) := (adjoint J).comp (B.comp J)

def product (J : H →L[ℂ] G) (A : H →L[ℂ] H) (B : G →L[ℂ] G) := tr (A * sand J B)

include h in
lemma sand_nuclear (B : G →L[ℂ] G) : Nuclear (sand J B) :=
  cross h.adj (h.comp_left B)

include h in
lemma product_bound (A : H →L[ℂ] H) (B : G →L[ℂ] G) :
    ‖product J A B‖ ≤ energy J * ‖A‖ * ‖B‖ := by
  refine (cross_bound h.adj (h.comp_left B) A).trans ?_
  rw [hs_adj]
  apply le_trans (mul_le_mul_of_nonneg_left (hs_left h B)
    (mul_nonneg (norm_nonneg _) (hs_pos _)))
  rw [← hs_sq J]; exact le_of_eq (by ring)


def pairing (h : FiniteEnergy J) :
    (H →L[ℂ] H) →L[ℂ] (G →L[ℂ] G) →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ (LinearMap.mk₂ ℂ (product J)
    (by
      intro A B C
      rw [product,add_mul,tr_add ((sand_nuclear h C).mul_left _)
        ((sand_nuclear h C).mul_left _)]
      rfl)
    (by
      intro c A B
      rw [product,smul_mul_assoc,tr_smul]
      rfl)
    (by
      intro A B C
      have he : sand J (B+C) = sand J B + sand J C := by rw [sand,add_comp,comp_add]; rfl
      rw [product,he,mul_add,tr_add ((sand_nuclear h B).mul_left _)
        ((sand_nuclear h C).mul_left _)]
      rfl)
    (by
      intro c A B
      have he : sand J (c • B) = c • sand J B := by rw [sand,smul_comp,comp_smul]; rfl
      rw [product,he,mul_smul_comm,tr_smul]
      rfl)) (energy J) (product_bound h)

theorem pairing_apply (A : H →L[ℂ] H) (B : G →L[ℂ] G) :
    pairing h A B = tr (A * sand J B) := rfl

def sandwich (J : H →L[ℂ] G) : (G →L[ℂ] G) →L[ℂ] (H →L[ℂ] H) :=
  (ContinuousLinearMap.compL ℂ H G H (adjoint J)).comp
    ((ContinuousLinearMap.compL ℂ H G G).flip J)

theorem sandwich_apply (J : H →L[ℂ] G) (B : G →L[ℂ] G) :
    sandwich J B = sand J B := rfl

theorem sand_adj (J : H →L[ℂ] G) (B : G →L[ℂ] G) :
    adjoint (sand J B) = sand J (adjoint B) := by
  simp only [sand,adjoint_comp,adjoint_adjoint,comp_assoc]

theorem sand_self (J : H →L[ℂ] G) {B : G →L[ℂ] G} (hb : IsSelfAdjoint B) :
    IsSelfAdjoint (sand J B) := by
  rw [isSelfAdjoint_iff',sand_adj,isSelfAdjoint_iff'.mp hb]

theorem isometric_self (U : H →ₗᵢ[ℂ] G) {B : G →L[ℂ] G} (hb : IsSelfAdjoint B) :
    IsSelfAdjoint (isometricCompression U B) := sand_self _ hb

end Defect
end StrictPolya
end
end

/-! ## Orthogonal splitting of Hilbert–Schmidt energy -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Rows Real Average
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


variable (U : H →ₗᵢ[ℂ] G)
local notation "V" => U.toContinuousLinearMap
local notation "P" => ContinuousLinearMap.comp U.toContinuousLinearMap (adjoint U.toContinuousLinearMap)
variable {B : G →L[ℂ] G}


theorem left_inv : (adjoint V).comp V = 1 :=
  (isometry_iff_adjoint_comp_self V).mp U.isometry

theorem en_of_orthogonal {X Y : H →L[ℂ] G} (hx : FiniteEnergy X) (hy : FiniteEnergy Y)
    (h : (adjoint X).comp Y = 0) :
    energy (X + Y) = energy X + energy Y := by
  have h' : (adjoint Y).comp X = 0 := by
    simpa only [adjoint_comp,adjoint_adjoint,map_zero] using congrArg adjoint h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,← en_gram (hx.add hy),← en_gram hx,← en_gram hy,
    map_add,comp_add,add_comp,add_comp,h,h',add_zero,zero_add,
    tr_add (cross hx.adj hx) (cross hy.adj hy)]

theorem en_of_orthogonal_sub {X Y : H →L[ℂ] G} (hx : FiniteEnergy X) (hy : FiniteEnergy Y)
    (h : (adjoint X).comp Y = 0) :
    energy (X - Y) = energy X + energy Y := by
  have hn : energy (-Y) = energy Y := by
    rw [← neg_one_smul ℂ Y,en_smul]; simp
  rw [sub_eq_add_neg,en_of_orthogonal hx hy.neg (by rw [comp_neg,h,neg_zero]),hn]

theorem en_embed {X : K →L[ℂ] H} (hx : FiniteEnergy X) : energy ((V).comp X) = energy X := by
  apply Complex.ofReal_injective
  rw [← en_gram (hx.comp_left V),← en_gram hx,adjoint_comp,comp_assoc,← comp_assoc (adjoint V),
    left_inv U,one_def,id_comp]

theorem en_restrict {X : H →L[ℂ] K} (hx : FiniteEnergy X) :
    energy (X.comp (adjoint V)) = energy X := by
  rw [← en_adj (X.comp _),adjoint_comp,adjoint_adjoint,en_embed U hx.adj,en_adj]

def comm (B : G →L[ℂ] G) := P * B - B * P

theorem comm_adj (B : G →L[ℂ] G) : comm U (adjoint B) = -adjoint (comm U B) := by
  simp only [comm,mul_def,map_sub,adjoint_comp,adjoint_adjoint,neg_sub]

theorem comm_blocks (B : G →L[ℂ] G) :
    comm U B = (V).comp (adjoint (compressionOffDiagonal U (adjoint B))) -
      (compressionOffDiagonal U B).comp (adjoint V) := by
  rw [compressionOffDiagonal_adjoint,compressionOffDiagonal]
  simp only [comm,mul_def,comp_sub,sub_comp,comp_assoc]
  abel

theorem comm_split (hx : FiniteEnergy (compressionOffDiagonal U B))
    (hy : FiniteEnergy (compressionOffDiagonal U (adjoint B))) :
    FiniteEnergy (comm U B) ∧ energy (comm U B) = energy (compressionOffDiagonal U (adjoint B)) +
      energy (compressionOffDiagonal U B) := by
  have h0 : (adjoint ((V).comp (adjoint (compressionOffDiagonal U (adjoint B))))).comp
      ((compressionOffDiagonal U B).comp (adjoint V)) = 0 := by
    rw [adjoint_comp,comp_assoc,← comp_assoc (adjoint V),compressionOffDiagonal_orthogonal,
      zero_comp,comp_zero]
  rw [comm_blocks]
  refine ⟨(hy.adj.comp_left V).sub (hx.comp_right _),?_⟩
  rw [en_of_orthogonal_sub (hy.adj.comp_left V) (hx.comp_right _) h0,en_embed U hy.adj,en_adj,
    en_restrict U hx]

theorem off_finite (h : FiniteEnergy (B.comp V)) :
    FiniteEnergy (compressionOffDiagonal U B) :=
  h.sub ((h.comp_left _).comp_left _)

theorem diagonal_split (h : FiniteEnergy (B.comp V)) :
    energy (B.comp V) = energy (isometricCompression U B) +
      energy (compressionOffDiagonal U B) := by
  have ha : FiniteEnergy (isometricCompression U B) := h.comp_left _
  have h0 : (adjoint ((V).comp (isometricCompression U B))).comp (compressionOffDiagonal U B) = 0 := by
    rw [adjoint_comp,comp_assoc,compressionOffDiagonal_orthogonal,comp_zero]
  have he : B.comp V = (V).comp (isometricCompression U B) + compressionOffDiagonal U B := by
    rw [compressionOffDiagonal,isometricCompression,add_sub_cancel]
  rw [he,en_of_orthogonal (ha.comp_left _) (off_finite U h) h0,en_embed U ha]

theorem normal_split (hb : adjoint B * B = B * adjoint B)
    (h : FiniteEnergy (B.comp V)) (h' : FiniteEnergy ((adjoint B).comp V)) :
    energy (compressionOffDiagonal U B) = energy (compressionOffDiagonal U (adjoint B)) := by
  have he : energy (B.comp V) = energy ((adjoint B).comp V) := by
    apply Complex.ofReal_injective
    rw [← en_gram h,← en_gram h',adjoint_comp,adjoint_comp,adjoint_adjoint,comp_assoc,comp_assoc,
      ← comp_assoc (adjoint B),← comp_assoc B,← mul_def,← mul_def,hb]
  have he' : isometricCompression U (adjoint B) = adjoint (isometricCompression U B) :=
    (sand_adj V B).symm
  rw [diagonal_split U h,diagonal_split U h',he',en_adj] at he
  exact add_left_cancel he

theorem normal_comm (hb : adjoint B * B = B * adjoint B)
    (h : FiniteEnergy (B.comp V)) (h' : FiniteEnergy ((adjoint B).comp V)) :
    FiniteEnergy (comm U B) ∧
    hs (compressionOffDiagonal U B) = hs (comm U B) / √2 ∧
    hs (compressionOffDiagonal U (adjoint B)) = hs (comm U B) / √2 := by
  obtain ⟨hc,he⟩ := comm_split U (off_finite U h) (off_finite U h')
  rw [← normal_split U hb h h',← two_mul] at he
  simp only [hc,hs,he,← normal_split U hb h h',sqrt_mul (by norm_num : (0:ℝ)≤2),
    mul_div_cancel_left₀ _ (by positivity : √(2:ℝ) ≠ 0),and_self]

end Defect
end StrictPolya
end
end

/-! ## Squaring the resolvent and subtracting a scalar -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Rows Real Average
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


variable (U : H →ₗᵢ[ℂ] G)
local notation "V" => U.toContinuousLinearMap
local notation "P" => ContinuousLinearMap.comp U.toContinuousLinearMap (adjoint U.toContinuousLinearMap)
variable {B : G →L[ℂ] G}


theorem comp_norm (B : G →L[ℂ] G) : ‖isometricCompression U B‖ ≤ ‖B‖ := by
  unfold isometricCompression
  calc
    _ ≤ ‖adjoint V‖ * ‖B.comp V‖ := opNorm_comp_le _ _
    _ ≤ ‖B.comp V‖ := mul_le_of_le_one_left (norm_nonneg _) (isometricAdjoint_norm_le U)
    _ ≤ ‖B‖ * ‖V‖ := opNorm_comp_le _ _
    _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (isometricInclusion_norm_le U)

theorem off_as (B : G →L[ℂ] G) :
    compressionOffDiagonal U B = (1-P).comp (B.comp V) := by
  rw [compressionOffDiagonal,sub_comp,one_def,id_comp,comp_assoc]

theorem off_shift (B : G →L[ℂ] G) (c : ℂ) :
    compressionOffDiagonal U (B - c • (1 : G →L[ℂ] G)) = compressionOffDiagonal U B := by
  have h : (1-P).comp V = 0 := by
    rw [sub_comp,comp_assoc,left_inv U]
    simp [one_def]
  rw [off_as,sub_comp B,smul_comp,show (1 : G →L[ℂ] G).comp V = V by rfl,comp_sub,comp_smul,h,smul_zero,sub_zero,
    ← off_as]

theorem off_scale (B : G →L[ℂ] G) (c : ℂ) :
    compressionOffDiagonal U (c • B) = c • compressionOffDiagonal U B := by
  rw [off_as,off_as,smul_comp,comp_smul]

theorem off_square (B : G →L[ℂ] G) :
    compressionOffDiagonal U (B^2) =
      ((1-P).comp B).comp (compressionOffDiagonal U B) +
        (compressionOffDiagonal U B).comp (isometricCompression U B) := by
  have h : compressionOffDiagonal U B + (V).comp (isometricCompression U B) = B.comp V := by
    rw [compressionOffDiagonal,isometricCompression,sub_add_cancel]
  calc
    _ = ((1-P).comp B).comp (B.comp V) := by
      rw [off_as,pow_two,mul_def,comp_assoc,comp_assoc]
    _ = _ := by
      rw [← h,comp_add,← comp_assoc ((1-P).comp B),comp_assoc (1-P) B V,← off_as]

theorem off_square_bound (h : FiniteEnergy (compressionOffDiagonal U B)) :
    FiniteEnergy (compressionOffDiagonal U (B^2)) ∧
    hs (compressionOffDiagonal U (B^2)) ≤ 2 * ‖B‖ * hs (compressionOffDiagonal U B) := by
  let X := compressionOffDiagonal U B
  let Y := (1-P).comp B
  let A := isometricCompression U B
  have hy : ‖Y‖ ≤ ‖B‖ := (opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (isometricComplement_norm_le U))
  have ha := comp_norm U B
  rw [off_square]
  refine ⟨(h.comp_left _).add (h.comp_right _),?_⟩
  refine (sqrt_le_left (mul_nonneg (by positivity) (hs_pos _))).mpr ?_
  refine (en_add (h.comp_left Y) (h.comp_right A)).trans ?_
  have h1 := (en_left h Y).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) hy 2) (en_pos _))
  have h2 := (en_right h A).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) ha 2) (en_pos _))
  apply (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  rw [mul_pow,hs_sq]
  ring

def scaled (z : ℂ) (Δ : ℝ) (R : G →L[ℂ] G) := (↑(Δ^2) : ℂ) • (R - z⁻¹ • 1)

theorem scaled_off {Δ : ℝ} (hd : 0 < Δ) (z : ℂ) (R : G →L[ℂ] G)
    (h : FiniteEnergy (compressionOffDiagonal U (scaled z Δ R))) :
    FiniteEnergy (compressionOffDiagonal U R) ∧
    hs (compressionOffDiagonal U R) =
      hs (compressionOffDiagonal U (scaled z Δ R)) / Δ^2 := by
  rw [scaled,off_scale,off_shift] at h ⊢
  have he : ‖(↑(Δ^2) : ℂ)‖ = Δ^2 := by rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  rw [hs_smul,he,mul_div_cancel_left₀ _ (by positivity)]
  refine ⟨?_,rfl⟩
  unfold FiniteEnergy at h ⊢
  rw [hilbertSchmidtEnergy_smul,he] at h
  exact (ENNReal.lt_top_of_mul_ne_top_right h.ne (ENNReal.ofReal_ne_zero_iff.mpr (by positivity)))

end Defect
end StrictPolya
end
end

/-! ## Second level derivative of the relative resolvent -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Rows Real Average
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


variable (U : H →ₗᵢ[ℂ] G)
local notation "V" => U.toContinuousLinearMap
local notation "P" => ContinuousLinearMap.comp U.toContinuousLinearMap (adjoint U.toContinuousLinearMap)
variable {B : G →L[ℂ] G}


def crossTerm (B D : G →L[ℂ] G) :=
  (adjoint (compressionOffDiagonal U (adjoint B))).comp (compressionOffDiagonal U D)

theorem crossTerm_eq (B D : G →L[ℂ] G) :
    crossTerm U B D = isometricCompression U (B*D) -
      isometricCompression U B * isometricCompression U D := by
  unfold crossTerm
  rw [compressionOffDiagonal_adjoint,sub_comp,comp_assoc _ (adjoint V),
    compressionOffDiagonal_orthogonal,comp_zero,sub_zero]
  simp only [compressionOffDiagonal,comp_sub,isometricCompression,mul_def,comp_assoc]

theorem recurrence (B D : G →L[ℂ] G) {z : ℂ}
    (hc : z ∈ resolventSet ℂ (isometricCompression U B)) :
    isometricCompression U D =
      resolvent (isometricCompression U B) z *
        (isometricCompression U ((z • 1 - B)*D) + crossTerm U B D) := by
  have he : isometricCompression U ((z • 1 - B)*D) =
      z • isometricCompression U D - isometricCompression U (B*D) := by
    simp only [sub_mul,smul_mul_assoc,one_mul,isometricCompression,sub_comp,comp_sub,
      smul_comp,comp_smul]
  rw [he,crossTerm_eq,sub_add_sub_cancel,← one_mul (isometricCompression U D)]
  rw [one_mul,← smul_one_mul,← sub_mul,← mul_assoc,operator_resolvent_left_inverse _ hc,one_mul]

def second (B : G →L[ℂ] G) (z : ℂ) :=
  isometricCompression U ((resolvent B z)^2) - (resolvent (isometricCompression U B) z)^2

theorem second_eq (B : G →L[ℂ] G) {z : ℂ}
    (hb : z ∈ resolventSet ℂ B) (hc : z ∈ resolventSet ℂ (isometricCompression U B)) :
    second U B z =
      (resolvent (isometricCompression U B) z)^2 * crossTerm U B (resolvent B z) +
        resolvent (isometricCompression U B) z * crossTerm U B ((resolvent B z)^2) := by
  have he : isometricCompression U 1 = 1 := by
    simp only [isometricCompression,one_def,id_comp]; exact left_inv U
  have h := recurrence U B (resolvent B z) hc
  rw [operator_resolvent_right_inverse _ hb,he] at h
  have hg : (z • (1 : G →L[ℂ] G) - B) * (resolvent B z)^2 = resolvent B z := by
    rw [pow_two,← mul_assoc,operator_resolvent_right_inverse _ hb,one_mul]
  rw [second,recurrence U B ((resolvent B z)^2) hc,hg,h]
  simp only [mul_add,mul_one,pow_two,← mul_assoc]
  abel

variable {U}
theorem crossTerm_nuclear {D : G →L[ℂ] G}
    (hx : FiniteEnergy (compressionOffDiagonal U (adjoint B)))
    (hy : FiniteEnergy (compressionOffDiagonal U D)) : Nuclear (crossTerm U B D) :=
  cross hx.adj hy

theorem second_trace_bound {z : ℂ} (hb : z ∈ resolventSet ℂ B)
    (hc : z ∈ resolventSet ℂ (isometricCompression U B))
    (hx : FiniteEnergy (compressionOffDiagonal U (adjoint B)))
    (hy : FiniteEnergy (compressionOffDiagonal U (resolvent B z)))
    {Δ : ℝ} (hd : 0 < Δ)
    (hr : ‖resolvent B z‖ ≤ Δ⁻¹) (hk : ‖resolvent (isometricCompression U B) z‖ ≤ Δ⁻¹) :
    ‖tr (second U B z)‖ ≤ 3 * (Δ⁻¹)^2 * hs (compressionOffDiagonal U (adjoint B)) *
      hs (compressionOffDiagonal U (resolvent B z)) := by
  let C := resolvent (isometricCompression U B) z
  obtain ⟨hy',hsq⟩ := off_square_bound U hy
  rw [second_eq U B hb hc,tr_add ((crossTerm_nuclear hx hy).mul_left _)
    ((crossTerm_nuclear hx hy').mul_left _)]
  have h₁ := cross_bound hx.adj hy (C^2)
  have h₂ := cross_bound hx.adj hy' C
  rw [hs_adj] at h₁ h₂
  have hc2 : ‖C^2‖ ≤ Δ⁻¹ ^ 2 := by
    rw [sq,sq]
    exact (norm_mul_le C C).trans (mul_le_mul hk hk (norm_nonneg _) (by positivity))
  have h₃ := hsq.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)) (hs_pos _))
  apply (norm_add_le _ _).trans
  apply (add_le_add h₁ h₂).trans
  let x := hs (compressionOffDiagonal U (adjoint B))
  let y := hs (compressionOffDiagonal U (resolvent B z))
  have h4 : 0 ≤ x := hs_pos _
  have h5 : 0 ≤ y := hs_pos _
  refine (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 h4) h5)
    (mul_le_mul (mul_le_mul_of_nonneg_right hk h4) h₃ (hs_pos _) (by positivity))).trans_eq ?_
  unfold x y; ring

end Defect
end StrictPolya
end
end

/-! ## The two commutator bound -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 185000
set_option synthInstance.maxHeartbeats 180000

namespace Defect
open Rows Real Average
variable {H G K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]


variable (U : H →ₗᵢ[ℂ] G)
local notation "V" => U.toContinuousLinearMap
local notation "P" => ContinuousLinearMap.comp U.toContinuousLinearMap (adjoint U.toContinuousLinearMap)
variable {B : G →L[ℂ] G}


structure Localized (B : G →L[ℂ] G) : Prop where
  normal : adjoint B * B = B * adjoint B
  cols : FiniteEnergy (B.comp V)
  rows : FiniteEnergy ((adjoint B).comp V)

variable {U}

theorem Localized.comm_finite (h : Localized U B) : FiniteEnergy (comm U B) :=
  (normal_comm U h.normal h.cols h.rows).1

theorem commutator_bound {z : ℂ} {Δ : ℝ} (hd : 0 < Δ)
    (hb : z ∈ resolventSet ℂ B) (hc : z ∈ resolventSet ℂ (isometricCompression U B))
    (h : Localized U B) (h' : Localized U (scaled z Δ (resolvent B z)))
    (hr : ‖resolvent B z‖ ≤ Δ⁻¹) (hk : ‖resolvent (isometricCompression U B) z‖ ≤ Δ⁻¹) :
    ‖tr (second U B z)‖ ≤ 3 / (2*Δ^4) * hs (comm U B) *
      hs (comm U (scaled z Δ (resolvent B z))) := by
  have hx := off_finite U h.rows
  obtain ⟨hy,he⟩ := scaled_off U hd z (resolvent B z) (off_finite U h'.cols)
  apply (second_trace_bound hb hc hx hy hd hr hk).trans_eq
  rw [he,(normal_comm U h.normal h.cols h.rows).2.2,(normal_comm U h'.normal h'.cols h'.rows).2.1]
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end Defect
end StrictPolya
end
end
