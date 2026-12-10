import Target

/-!
Explicit three-qubit counterexample to the Shannon comparison.

The witness is `psiW = (1, 0, 2, -1, 1, 0, 0, 1) / √8`. Both overlap distributions
are computed exactly by enumerating the eight binary vectors through a fixed
bijection `Fin 8 → Bits 3`. The integer sign sums are checked by the kernel.
The entropy gap then reduces to `3 ^ 9 < 2 ^ 16`.
-/

/-- Enumeration of `Bits 3` in the order used by `idx3`. -/
def sh_e (k : Fin 8) : Bits 3 := fun j => ((k.val / 2 ^ (2 - j.val) : ℕ) : ZMod 2)

theorem sh_e_bij : Function.Bijective sh_e := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨by decide +kernel, ?_⟩
  simp

theorem sh_idx : ∀ k : Fin 8, idx3 (sh_e k) = k.val := by decide +kernel

theorem sh_sum8 {M : Type*} [AddCommMonoid M] (f : Bits 3 → M) :
    ∑ x, f x = ∑ l : Fin 8, f (sh_e l) :=
  (Fintype.sum_bijective sh_e sh_e_bij (fun l => f (sh_e l)) f (fun _ => rfl)).symm

/-- Integer sign `(-1)^z`. -/
def sh_s (z : ZMod 2) : ℤ := if z = 0 then 1 else -1

/-- Integer amplitudes of the witness before normalization. -/
def sh_a (n : ℕ) : ℤ := ([1, 0, 2, -1, 1, 0, 0, 1] : List ℤ).getD n 0

theorem sh_getD (n : ℕ) :
    ([1, 0, 2, -1, 1, 0, 0, 1] : List ℝ).getD n 0 = ((sh_a n : ℤ) : ℝ) := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n <;>
    simp [sh_a, List.getD_cons_succ, List.getD_cons_zero]

theorem sh_sgnF (z : ZMod 2) : sgnF z = ((sh_s z : ℤ) : ℂ) := by
  unfold sgnF sh_s
  split_ifs <;> simp

theorem sh_basis0 (d x : Bits 3) :
    basisVec (0 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 d x
      = ((((Real.sqrt 8)⁻¹ * ((sh_s (dotF d x) : ℤ) : ℝ)) : ℝ) : ℂ) := by
  have hq : quadF (0 : Matrix (Fin 3) (Fin 3) (ZMod 2)) x = 0 := by simp [quadF]
  have hi : intSum (0 : Bits 3) x = 0 := by simp [intSum]
  unfold basisVec
  rw [hq, hi, add_zero, pow_zero, mul_one, sh_sgnF]
  norm_num

theorem sh_psi (x : Bits 3) :
    psiW x = (((((sh_a (idx3 x) : ℤ) : ℝ) / Real.sqrt 8) : ℝ) : ℂ) := by
  simp only [psiW, sh_getD]

theorem sh_core (w : Bits 3 → ℝ) (d : Bits 3) :
    Complex.normSq (∑ x, ((((Real.sqrt 8)⁻¹ * ((sh_s (dotF d x) : ℤ) : ℝ))
        * (w x / Real.sqrt 8) : ℝ) : ℂ))
      = ((∑ x, ((sh_s (dotF d x) : ℤ) : ℝ) * w x) / 8) ^ 2 := by
  have h8 : Real.sqrt 8 * Real.sqrt 8 = 8 := Real.mul_self_sqrt (by norm_num)
  have hinv : (Real.sqrt 8)⁻¹ * (Real.sqrt 8)⁻¹ = 1 / 8 := by
    rw [← mul_inv, h8]; norm_num
  have hterm : ∀ x, (Real.sqrt 8)⁻¹ * ((sh_s (dotF d x) : ℤ) : ℝ) * (w x / Real.sqrt 8)
      = ((sh_s (dotF d x) : ℤ) : ℝ) * w x * ((Real.sqrt 8)⁻¹ * (Real.sqrt 8)⁻¹) := by
    intro x; rw [div_eq_mul_inv]; ring
  rw [← Complex.ofReal_sum, Complex.normSq_ofReal]
  simp only [hterm, hinv]
  rw [← Finset.sum_mul]
  ring

theorem sh_p (d : Bits 3) :
    pFull 0 0 psiW d
      = ((∑ x, ((sh_s (dotF d x) : ℤ) : ℝ) * ((sh_a (idx3 x) : ℤ) : ℝ)) / 8) ^ 2 := by
  have h : ∀ x, (starRingEnd ℂ) (basisVec (0 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 d x) * psiW x
      = ((((Real.sqrt 8)⁻¹ * ((sh_s (dotF d x) : ℤ) : ℝ))
          * (((sh_a (idx3 x) : ℤ) : ℝ) / Real.sqrt 8) : ℝ) : ℂ) := by
    intro x
    rw [sh_basis0, sh_psi, Complex.conj_ofReal, ← Complex.ofReal_mul]
  unfold pFull
  simp only [h]
  exact sh_core (fun x => ((sh_a (idx3 x) : ℤ) : ℝ)) d

theorem sh_q (d : Bits 3) :
    qFull psiW d
      = ((∑ x, ((sh_s (dotF d x) : ℤ) : ℝ) * ((|sh_a (idx3 x)| : ℤ) : ℝ)) / 8) ^ 2 := by
  have h : ∀ x, basisVec (0 : Matrix (Fin 3) (Fin 3) (ZMod 2)) 0 d x * ((‖psiW x‖ : ℝ) : ℂ)
      = ((((Real.sqrt 8)⁻¹ * ((sh_s (dotF d x) : ℤ) : ℝ))
          * (((|sh_a (idx3 x)| : ℤ) : ℝ) / Real.sqrt 8) : ℝ) : ℂ) := by
    intro x
    rw [sh_basis0, sh_psi, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg 8), Int.cast_abs, ← Complex.ofReal_mul]
  unfold qFull
  simp only [h]
  exact sh_core (fun x => ((|sh_a (idx3 x)| : ℤ) : ℝ)) d

theorem sh_sumZ (w : Bits 3 → ℤ) (d : Bits 3) :
    ∑ x, ((sh_s (dotF d x) : ℤ) : ℝ) * ((w x : ℤ) : ℝ)
      = ((∑ l : Fin 8, sh_s (dotF d (sh_e l)) * w (sh_e l) : ℤ) : ℝ) := by
  rw [sh_sum8]
  simp only [Int.cast_sum, Int.cast_mul]

theorem sh_tabq : ∀ k : Fin 8,
    (∑ l : Fin 8, sh_s (dotF (sh_e k) (sh_e l)) * |sh_a (idx3 (sh_e l))|)
      = ([6, 2, -2, 2, 2, 2, -2, -2] : List ℤ).getD k.val 0 := by
  decide +kernel

theorem sh_tabp : ∀ k : Fin 8,
    (∑ l : Fin 8, sh_s (dotF (sh_e k) (sh_e l)) * sh_a (idx3 (sh_e l)))
      = ([4, 4, 0, 0, 0, 4, 0, -4] : List ℤ).getD k.val 0 := by
  decide +kernel

theorem sh_part1 : ∀ d : Bits 3,
    qFull psiW d = ([9, 1, 1, 1, 1, 1, 1, 1] : List ℝ).getD (idx3 d) 0 / 16 := by
  intro d
  obtain ⟨k, rfl⟩ := sh_e_bij.2 d
  rw [sh_q, sh_sumZ, sh_tabq k, sh_idx k]
  fin_cases k <;> norm_num [List.getD_cons_succ, List.getD_cons_zero]

theorem sh_part2 : ∀ d : Bits 3,
    pFull 0 0 psiW d = ([1, 1, 0, 0, 0, 1, 0, 1] : List ℝ).getD (idx3 d) 0 / 4 := by
  intro d
  obtain ⟨k, rfl⟩ := sh_e_bij.2 d
  rw [sh_p, sh_sumZ, sh_tabp k, sh_idx k]
  fin_cases k <;> norm_num [List.getD_cons_succ, List.getD_cons_zero]

theorem sh_norm : Normalized psiW := by
  unfold Normalized
  have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  have hZ : ∑ l : Fin 8, (sh_a (idx3 (sh_e l))) ^ 2 = 8 := by decide +kernel
  have hR : ∑ l : Fin 8, ((sh_a (idx3 (sh_e l)) : ℤ) : ℝ) ^ 2 = 8 := by exact_mod_cast hZ
  have hterm : ∀ l : Fin 8,
      ‖psiW (sh_e l)‖ ^ 2 = ((sh_a (idx3 (sh_e l)) : ℤ) : ℝ) ^ 2 / 8 := by
    intro l
    rw [sh_psi, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, h8]
  rw [sh_sum8]
  simp only [hterm]
  rw [← Finset.sum_div, hR]
  norm_num

theorem sh_gap : ¬ (∀ ψ : Bits 3 → ℂ, Normalized ψ →
      ∀ (Q : Matrix (Fin 3) (Fin 3) (ZMod 2)) (c : Bits 3), StrictUpper Q →
        shannon (qFull ψ) ≤ shannon (pFull Q c ψ)) := by
  intro h
  have hle := h psiW sh_norm 0 0 (fun _ _ _ => rfl)
  have hq : ∀ k : Fin 8,
      qFull psiW (sh_e k) = ([9, 1, 1, 1, 1, 1, 1, 1] : List ℝ).getD k.val 0 / 16 := by
    intro k; rw [sh_part1, sh_idx]
  have hp : ∀ k : Fin 8,
      pFull 0 0 psiW (sh_e k) = ([1, 1, 0, 0, 0, 1, 0, 1] : List ℝ).getD k.val 0 / 4 := by
    intro k; rw [sh_part2, sh_idx]
  have hQ : shannon (qFull psiW) = Real.negMulLog (9 / 16) + 7 * Real.negMulLog (1 / 16) := by
    unfold shannon
    rw [sh_sum8]
    simp only [hq]
    rw [Fin.sum_univ_eight]
    change Real.negMulLog ((9 : ℝ) / 16) + Real.negMulLog ((1 : ℝ) / 16)
      + Real.negMulLog ((1 : ℝ) / 16) + Real.negMulLog ((1 : ℝ) / 16)
      + Real.negMulLog ((1 : ℝ) / 16) + Real.negMulLog ((1 : ℝ) / 16)
      + Real.negMulLog ((1 : ℝ) / 16) + Real.negMulLog ((1 : ℝ) / 16) = _
    ring
  have hP : shannon (pFull 0 0 psiW) = 4 * Real.negMulLog (1 / 4) := by
    unfold shannon
    rw [sh_sum8]
    simp only [hp]
    rw [Fin.sum_univ_eight]
    change Real.negMulLog ((1 : ℝ) / 4) + Real.negMulLog ((1 : ℝ) / 4)
      + Real.negMulLog ((0 : ℝ) / 4) + Real.negMulLog ((0 : ℝ) / 4)
      + Real.negMulLog ((0 : ℝ) / 4) + Real.negMulLog ((1 : ℝ) / 4)
      + Real.negMulLog ((0 : ℝ) / 4) + Real.negMulLog ((1 : ℝ) / 4) = _
    rw [zero_div, Real.negMulLog_zero]
    ring
  have l916 : Real.log ((9 : ℝ) / 16) = 2 * Real.log 3 - 4 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow, Real.log_pow]
    push_cast <;> ring
  have l116 : Real.log ((1 : ℝ) / 16) = -(4 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    push_cast <;> ring
  have l14 : Real.log ((1 : ℝ) / 4) = -(2 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast <;> ring
  have h3 : Real.log ((3 : ℝ) ^ 9) < Real.log ((2 : ℝ) ^ 16) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h3
  push_cast at h3
  rw [hQ, hP] at hle
  simp only [Real.negMulLog] at hle
  rw [l916, l116, l14] at hle
  linarith

theorem wishpool_solution : wishpool_target_prop :=
  ⟨sh_part1, sh_part2, sh_norm, sh_gap⟩
