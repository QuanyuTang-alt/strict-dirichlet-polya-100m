/-
Copyright (c) 2026 Quanyu Tang and Zuoqin Wang.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StrictPolya.Frames.Invariant

/-! # Second moment under the distinguished direction -/

/-! ## Second and fourth moments of a displacement in a random frame -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Frames
open TopologicalSpace
variable {d : ℕ}


variable (v : Ambient d)

theorem int_cont {E : Type*} [NormedAddCommGroup E] {f : Frame d → E}
    (hf : Continuous f) : Integrable f (law d) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem frame_second (i : Fin d) :
    (∫ U, dir v U i ^ 2 ∂law d) = ‖v‖^2 / (d:ℝ) := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast i.pos
  rw [eq_div_iff hp.ne',mul_comm,← nsmul_eq_mul]
  calc
    _ = ∑ j : Fin d, ∫ U, dir v U j ^ 2 ∂law d := by
      have h (j : Fin d) := mean_coord v j i (fun x => x^2)
      simp_rw [h]
      simp
    _ = _ := by
      erw [← integral_finsetSum _ (fun j _ => int_cont ((coord_cont v j).pow 2))]
      simp [squares]

theorem moment_form (i : Fin d) (u : Ambient d) :
    (∫ U, ⟪u,dir v U⟫_ℝ^4 ∂law d) = ‖u‖^4 * ∫ U, dir v U i^4 ∂law d := by
  have he : ‖u‖ = ‖‖u‖ • coordinate i‖ := by
    rw [norm_smul,coord_norm,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  have hh := mean_inner v he (fun x => x^4)
  simp only [mean,real_inner_smul_left,coord_inner,mul_pow,integral_const_mul] at hh
  exact hh

theorem mix_lemma {i j : Fin d} (hij : i ≠ j) :
    3 * (∫ U, dir v U i ^ 2 * dir v U j ^ 2 ∂law d) =
      ∫ U, dir v U i ^ 4 ∂law d := by
  have he : ⟪coordinate i,coordinate j⟫_ℝ = 0 := by
    rw [coord_inner]
    exact PiLp.single_eq_of_ne 2 hij 1
  have hp := moment_form v i (coordinate i + coordinate j)
  have hn := moment_form v i (coordinate i - coordinate j)
  have h1 : ‖coordinate i + coordinate j‖^4 = 4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,norm_add_sq (𝕜 := ℝ),he,
      coord_norm,coord_norm]; norm_num
  have h2 : ‖coordinate i - coordinate j‖^4 = 4 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,norm_sub_sq (𝕜 := ℝ),he,
      coord_norm,coord_norm]; norm_num
  rw [h1] at hp
  rw [h2] at hn
  simp only [inner_add_left,inner_sub_left,coord_inner] at hp hn
  have ha := coord_cont v i
  have hb := coord_cont v j
  have h (a b : ℝ) : (a+b)^4 + (a-b)^4 = 2*a^4 + 12*(a^2*b^2) + 2*b^4 := by ring
  have hs := congrArg₂ (· + ·) hp hn
  erw [← integral_add (int_cont ((ha.add hb).pow 4)) (int_cont ((ha.sub hb).pow 4))] at hs
  simp only [Pi.pow_apply,Pi.add_apply,Pi.sub_apply,h] at hs
  have hi := int_cont (ha.pow 4)
  have hj := int_cont (hb.pow 4)
  have ht := int_cont ((ha.pow 2).mul (hb.pow 2))
  erw [integral_add ((hi.const_mul _).add (ht.const_mul _)) (hj.const_mul _),
    integral_add (hi.const_mul _) (ht.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at hs
  have hm := mean_coord v i j (fun t => t^4)
  simp only [Pi.pow_apply,Pi.mul_apply] at hs
  linarith only [hm,hs]

theorem frame_fourth (i : Fin d) :
    (∫ U, dir v U i ^ 4 ∂law d) = 3 * ‖v‖^4 / ((d:ℝ)*(d+2)) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast i.pos
  have hm (j : Fin d) :
      3 * (∫ U, dir v U i ^ 2 * dir v U j ^ 2 ∂law d) =
      (∫ U, dir v U i ^ 4 ∂law d) +
        if j = i then 2 * (∫ U, dir v U i ^ 4 ∂law d) else 0 := by
    split
    next h => subst j; simp only [show ∀ a : ℝ, a^2*a^2=a^4 by intro a; ring]; ring
    next h => rw [add_zero]; exact mix_lemma v (Ne.symm h)
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hm j)
  erw [← Finset.mul_sum,← integral_finsetSum _ (fun j _ =>
    int_cont (((coord_cont v i).pow 2).mul ((coord_cont v j).pow 2)))] at h
  simp only [Pi.mul_apply,Pi.pow_apply,← Finset.mul_sum,squares] at h
  rw [integral_mul_const,frame_second,Finset.sum_add_distrib] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte] at h
  rw [eq_div_iff (by positivity)]
  field_simp at h
  linarith only [h]

theorem frame_mixed (i j : Fin d) :
    (∫ U, dir v U i ^ 2 * dir v U j ^ 2 ∂law d) =
      (1 + if i = j then (2:ℝ) else 0) * ‖v‖^4 / ((d:ℝ)*(d+2)) := by
  split
  next h =>
    subst j
    simp only [show ∀ a : ℝ, a^2*a^2=a^4 by intro a; ring,frame_fourth]
    norm_num
  next h =>
    have he := mix_lemma v h
    rw [frame_fourth] at he
    rw [add_zero,one_mul]
    rw [mul_div_assoc] at he
    exact mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0) he

end Frames
end StrictPolya
end
end

/-! ## A weighted fourth moment by polarizing the sixth moment -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Frames
open TopologicalSpace
variable {d : ℕ}

variable (v : Ambient d) (i j : Fin d) (x : Ambient d)

theorem sixth_form :
    (∫ U, ⟪x,dir v U⟫_ℝ^6 ∂law d) = ‖x‖^6 * ∫ U, dir v U i^6 ∂law d := by
  have he : ‖x‖ = ‖‖x‖ • coordinate i‖ := by
    rw [norm_smul,coord_norm,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  have hh := mean_inner v he (fun a => a^6)
  simp only [mean,real_inner_smul_left,coord_inner,mul_pow,integral_const_mul] at hh
  exact hh

theorem sixth_pair (t : ℝ) :
    (∫ U, ⟪x,dir v U⟫_ℝ^6 ∂law d) +
    15*t^2*(∫ U, ⟪x,dir v U⟫_ℝ^4 * dir v U j^2 ∂law d) +
    15*t^4*(∫ U, ⟪x,dir v U⟫_ℝ^2 * dir v U j^4 ∂law d) +
    t^6*(∫ U, dir v U j^6 ∂law d) =
    ((‖x‖^2+t^2)^3+12*(‖x‖^2+t^2)*t^2*(x j)^2) * ∫ U, dir v U i^6 ∂law d := by
  have hp := sixth_form v i (x+t • coordinate j)
  have hn := sixth_form v i (x-t • coordinate j)
  have h1 : ‖x + t • coordinate j‖^6 = (‖x‖^2+2*t*(x j)+t^2)^3 := by
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,norm_add_sq (𝕜 := ℝ),
      real_inner_smul_right,real_inner_comm,coord_inner,norm_smul,coord_norm,
      mul_one,Real.norm_eq_abs,sq_abs]
    simp;ring
  have h2 : ‖x - t • coordinate j‖^6 = (‖x‖^2-2*t*(x j)+t^2)^3 := by
    rw [show (6:ℕ) = 2*3 by decide,pow_mul,norm_sub_sq (𝕜 := ℝ),
      real_inner_smul_right,real_inner_comm,coord_inner,norm_smul,coord_norm,
      mul_one,Real.norm_eq_abs,sq_abs]
    simp;ring
  rw [h1] at hp
  rw [h2] at hn
  simp only [inner_add_left,inner_sub_left,real_inner_smul_left,coord_inner] at hp hn
  have ha : Continuous (fun U => ⟪x,dir v U⟫_ℝ) := continuous_const.inner (dir_cont v)
  have hb := coord_cont v j
  have h (a b : ℝ) : (a+t*b)^6 + (a-t*b)^6 =
      2*a^6 + 30*t^2*(a^4*b^2) + 30*t^4*(a^2*b^4) + 2*t^6*b^6 := by ring
  have hs := congrArg₂ (· + ·) hp hn
  erw [← integral_add (int_cont ((ha.add (continuous_const.mul hb)).pow 6))
    (int_cont ((ha.sub (continuous_const.mul hb)).pow 6))] at hs
  simp only [Pi.pow_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,h] at hs
  have hi := int_cont (ha.pow 6)
  have hj := int_cont (hb.pow 6)
  have ht := int_cont ((ha.pow 4).mul (hb.pow 2))
  have hu := int_cont ((ha.pow 2).mul (hb.pow 4))
  erw [integral_add (((hi.const_mul _).add (ht.const_mul _)).add (hu.const_mul _))
      (hj.const_mul _),
    integral_add ((hi.const_mul _).add (ht.const_mul _)) (hu.const_mul _),
    integral_add (hi.const_mul _) (ht.const_mul _)] at hs
  simp only [Pi.pow_apply,Pi.mul_apply,integral_const_mul] at hs
  linear_combination hs / 2

theorem polarization :
    5*(∫ U, ⟪x,dir v U⟫_ℝ^4 * dir v U j^2 ∂law d) =
    (‖x‖^4+4*(x j)^2*‖x‖^2) * (∫ U, dir v U i^6 ∂law d) := by
  have h1 := sixth_pair v i j x 1
  have h2 := sixth_pair v i j x 2
  have hm := mean_coord v j i (fun a => a^6)
  linear_combination (16*h1-h2-15*sixth_form v i x+48*hm)/36

theorem frame_sixth :
    (∫ U, dir v U i ^ 6 ∂law d) = 15 * ‖v‖^6 / ((d:ℝ)*(d+2)*(d+4)) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast i.pos
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun j _ => polarization v i j (coordinate i))
  simp only [coord_inner,coord_norm,one_pow,mul_one] at h
  erw [← Finset.mul_sum,← integral_finsetSum _ (fun j _ =>
    int_cont (((coord_cont v i).pow 4).mul ((coord_cont v j).pow 2)))] at h
  simp only [Pi.mul_apply,Pi.pow_apply,← Finset.mul_sum,squares,← Finset.sum_mul] at h
  have he : ∑ j, (coordinate i j)^2 = (1:ℝ) := by
    simpa only [Real.norm_eq_abs,sq_abs,coord_norm,one_pow] using
      (EuclideanSpace.norm_sq_eq (coordinate i)).symm
  rw [integral_mul_const,frame_fourth,Finset.sum_add_distrib,← Finset.mul_sum,he] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [eq_div_iff (by positivity)]
  field_simp at h
  linarith only [h]

theorem weighted_fourth :
    (∫ U, (d:ℝ) * dir v U j^2 * ⟪x,dir v U⟫_ℝ^4 ∂law d) =
    (3*‖x‖^4+12*(x j)^2*‖x‖^2)*‖v‖^6 / (((d:ℝ)+2)*(d+4)) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast j.pos
  have h := polarization v j j x
  rw [frame_sixth] at h
  simp_rw [mul_assoc, mul_comm ((dir v _ j)^2),integral_const_mul]
  field_simp at h ⊢
  linarith only [h]

end Frames
end StrictPolya
end
end

/-! ## Directional fourth moments under the tilted frame law -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Frames
open TopologicalSpace
variable {d : ℕ}

variable {v : Ambient d} (hv : ‖v‖ = 1) (i j : Fin d) (x : Ambient d)
include hv

theorem tilted_mass : (∫ U, (d:ℝ) * dir v U j^2 ∂law d) = 1 := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast j.pos
  rw [integral_const_mul,frame_second,hv,one_pow,mul_div_cancel₀ _ hd.ne']

theorem tilted_positive :
    (∫ U, (d:ℝ) * dir v U j^2 * max ⟪x,dir v U⟫_ℝ 0 ^4 ∂law d) =
    (3*‖x‖^4+12*(x j)^2*‖x‖^2)/(2*((d:ℝ)+2)*(d+4)) := by
  have hm := mean_isometry v (LinearIsometryEquiv.neg ℝ)
    (fun u => (d:ℝ) * u j^2 * max ⟪x,u⟫_ℝ 0 ^4)
  simp only [mean,show ∀ u : Ambient d, (LinearIsometryEquiv.neg ℝ) u = -u by intro u; rfl,inner_neg_right,PiLp.neg_apply,even_two.neg_pow] at hm
  have ha := (continuous_const (y := (d:ℝ))).mul ((coord_cont v j).pow 2)
  have hb : Continuous (fun U => ⟪x,dir v U⟫_ℝ) := continuous_const.inner (dir_cont v)
  have hp := int_cont (ha.mul ((hb.max (continuous_const (y := 0))).pow 4))
  have hn := int_cont (ha.mul ((hb.neg.max (continuous_const (y := 0))).pow 4))
  have h := integral_add hp hn
  have hpw (a : ℝ) : max a 0 ^4 + max (-a) 0 ^4 = a^4 := by
    rcases le_total 0 a with h | h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,← mul_add,hpw,
    weighted_fourth,hv,one_pow,mul_one,hm] at h
  rw [show (2*((d:ℝ)+2)*(d+4)) = ((d:ℝ)+2)*(d+4)*2 by ring,← div_div]
  linarith only [h]

theorem tilted_bound (hd : 100000000 ≤ d) (hx : ‖x‖^2 ≤ 0.505*d)
    (hj : |x j| ≤ 10) :
    (∫ U, (d:ℝ) * dir v U j^2 * max ⟪x,dir v U⟫_ℝ 0 ^4 ∂law d) ≤ 0.79^4 := by
  rw [tilted_positive hv,div_le_iff₀ (by positivity)]
  have hm : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have h4 := pow_le_pow_left₀ (sq_nonneg _) hx 2
  have h2 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hj 2) hx (sq_nonneg _) (by norm_num)
  rw [sq_abs] at h2
  linarith only [h4,h2,mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) d),hm]

theorem tilted_coord (hd : 100000000 ≤ d) :
    (∫ U, (d:ℝ) * dir v U j^2 * |dir v U i|^4 ∂law d) ≤ 0.00025^4 := by
  have h := weighted_fourth v j (coordinate i)
  simp only [coord_inner,coord_norm,hv,one_pow,mul_one] at h
  simp_rw [show ∀ t : ℝ, |t|^4=t^4 by intro t; exact (show Even 4 by decide).pow_abs t]
  rw [h,div_le_iff₀ (by positivity)]
  have hm : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hk : |coordinate i j| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact ((coordinate i).norm_apply_le _).trans_eq (coord_norm i)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs] at h2
  linarith only [h2,hm,pow_le_pow_left₀ (by norm_num) hm 2]

end Frames
end StrictPolya
end
end

/-! ## Tilt -/

@[expose] public section
noncomputable section
namespace StrictPolya
open HighDimPolya ContinuousLinearMap MeasureTheory Set Filter
open scoped Classical ENNReal InnerProductSpace ComplexConjugate Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 180000

namespace Frames
open TopologicalSpace
variable {d : ℕ}

variable {v : Ambient d} (hv : ‖v‖ = 1) (j : Fin d) (x : Ambient d)
include hv

theorem second_pair :
    (∫ U, (d:ℝ) * dir v U j^2 * ⟪x,dir v U⟫_ℝ^2 ∂law d) =
    (‖x‖^2+2*(x j)^2)/((d:ℝ)+2) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast j.pos
  have hp := moment_form v j (x+coordinate j)
  have hn := moment_form v j (x-coordinate j)
  have h1 : ‖x + coordinate j‖^4 = (‖x‖^2+2*(x j)+1)^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,norm_add_sq (𝕜 := ℝ),
      real_inner_comm,coord_inner,coord_norm]
    simp
  have h2 : ‖x - coordinate j‖^4 = (‖x‖^2-2*(x j)+1)^2 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,norm_sub_sq (𝕜 := ℝ),
      real_inner_comm,coord_inner,coord_norm]
    simp
  rw [h1] at hp
  rw [h2] at hn
  simp only [inner_add_left,inner_sub_left,coord_inner] at hp hn
  have ha : Continuous (fun U => ⟪x,dir v U⟫_ℝ) := continuous_const.inner (dir_cont v)
  have hb := coord_cont v j
  have h (a b : ℝ) : (a+b)^4 + (a-b)^4 = 2*a^4 + 12*(a^2*b^2) + 2*b^4 := by ring
  have hs := congrArg₂ (· + ·) hp hn
  erw [← integral_add (int_cont ((ha.add hb).pow 4)) (int_cont ((ha.sub hb).pow 4))] at hs
  simp only [Pi.pow_apply,Pi.add_apply,Pi.sub_apply,h] at hs
  have hi := int_cont (ha.pow 4)
  have hj := int_cont (hb.pow 4)
  have ht := int_cont ((ha.pow 2).mul (hb.pow 2))
  erw [integral_add ((hi.const_mul _).add (ht.const_mul _)) (hj.const_mul _),
    integral_add (hi.const_mul _) (ht.const_mul _),
    integral_const_mul,integral_const_mul,integral_const_mul] at hs
  simp only [Pi.pow_apply,Pi.mul_apply,moment_form v j x,frame_fourth,hv,one_pow] at hs
  simp_rw [mul_assoc,mul_comm ((dir v _ j)^2),integral_const_mul]
  field_simp at hs ⊢
  linarith only [hs]

theorem tilted_second :
    (∫ U, (d:ℝ) * dir v U j^2 * max ⟪x,dir v U⟫_ℝ 0 ^2 ∂law d) =
    (‖x‖^2+2*(x j)^2)/(2*((d:ℝ)+2)) := by
  have hm := mean_isometry v (LinearIsometryEquiv.neg ℝ)
    (fun u => (d:ℝ) * u j^2 * max ⟪x,u⟫_ℝ 0 ^2)
  simp only [mean,show ∀ u : Ambient d, (LinearIsometryEquiv.neg ℝ) u = -u by intro u; rfl,inner_neg_right,PiLp.neg_apply,even_two.neg_pow] at hm
  have ha := (continuous_const (y := (d:ℝ))).mul ((coord_cont v j).pow 2)
  have hb : Continuous (fun U => ⟪x,dir v U⟫_ℝ) := continuous_const.inner (dir_cont v)
  have hp := int_cont (ha.mul ((hb.max (continuous_const (y := 0))).pow 2))
  have hn := int_cont (ha.mul ((hb.neg.max (continuous_const (y := 0))).pow 2))
  have h := integral_add hp hn
  have hpw (a : ℝ) : max a 0 ^2 + max (-a) 0 ^2 = a^2 := by
    rcases le_total 0 a with h | h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring
  simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,← mul_add,hpw,
    second_pair hv,hm] at h
  rw [show (2*((d:ℝ)+2)) = ((d:ℝ)+2)*2 by ring,← div_div]
  linarith only [h]

theorem tilted_second_bound (hd : 100000000 ≤ d) (hx : ‖x‖^2 ≤ 0.505*d)
    (hj : |x j| ≤ 10) :
    (∫ U, (d:ℝ) * dir v U j^2 * max ⟪x,dir v U⟫_ℝ 0 ^2 ∂law d) ≤ 0.253 := by
  rw [tilted_second hv,div_le_iff₀ (by positivity)]
  have hm : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hj 2
  rw [sq_abs] at h2
  linarith only [hm,hx,h2]

theorem tilted_coord_second (hd : 100000000 ≤ d) (i : Fin d) :
    (∫ U, (d:ℝ) * dir v U j^2 * |dir v U i|^2 ∂law d) ≤ 0.000001 := by
  have h := second_pair hv j (coordinate i)
  simp only [coord_inner,coord_norm,one_pow] at h
  simp_rw [sq_abs]
  rw [h,div_le_iff₀ (by positivity)]
  have hm : (100000000:ℝ) ≤ d := by exact_mod_cast hd
  have hk : |coordinate i j| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact ((coordinate i).norm_apply_le _).trans_eq (coord_norm i)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) hk 2
  rw [sq_abs] at h2
  linarith only [h2,hm]

end Frames
end StrictPolya
end
end
