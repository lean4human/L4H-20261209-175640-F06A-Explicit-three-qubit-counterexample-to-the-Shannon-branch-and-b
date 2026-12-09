import Mathlib

open scoped BigOperators

-- Binary vectors in 𝔽₂^n.
abbrev Bits (n : ℕ) := Fin n → ZMod 2

-- The sign (-1)^z for z ∈ 𝔽₂.
def sgnF (z : ZMod 2) : ℂ := if z = 0 then 1 else -1

-- Binary dot product d·x ∈ 𝔽₂.
def dotF {n : ℕ} (u v : Bits n) : ZMod 2 := ∑ j, u j * v j

-- Binary quadratic exponent x^T Q' x ∈ 𝔽₂.
def quadF {n : ℕ} (Q : Matrix (Fin n) (Fin n) (ZMod 2)) (x : Bits n) : ZMod 2 :=
  ∑ i, ∑ j, x i * Q i j * x j

-- Q' strictly upper triangular.
def StrictUpper {n : ℕ} (Q : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ i j : Fin n, j ≤ i → Q i j = 0

-- Integer-sum exponent ∑_j c_j x_j (ordinary integer sum).
def intSum {n : ℕ} (c x : Bits n) : ℕ := ∑ j, (c j).val * (x j).val

-- Stabilizer basis, note.tex Eq. (basis):
-- b_{Q',c,d}(x) = 2^{-N/2} (-1)^{d·x + x^T Q' x} i^{∑_j c_j x_j}.
noncomputable def basisVec {N : ℕ} (Q : Matrix (Fin N) (Fin N) (ZMod 2)) (c d x : Bits N) : ℂ :=
  ((Real.sqrt (2 ^ N))⁻¹ : ℝ) * sgnF (dotF d x + quadF Q x) * Complex.I ^ (intSum c x)

-- Overlap distribution p_{Q',c}(d) = |∑_x conj(b_{Q',c,d}(x)) ψ(x)|².
noncomputable def pFull {N : ℕ} (Q : Matrix (Fin N) (Fin N) (ZMod 2)) (c : Bits N)
    (ψ : Bits N → ℂ) (d : Bits N) : ℝ :=
  Complex.normSq (∑ x, (starRingEnd ℂ) (basisVec Q c d x) * ψ x)

-- Comparison distribution q(d) = |∑_x b_{0,0,d}(x) |ψ(x)||².
noncomputable def qFull {N : ℕ} (ψ : Bits N → ℂ) (d : Bits N) : ℝ :=
  Complex.normSq (∑ x, basisVec 0 0 d x * ((‖ψ x‖ : ℝ) : ℂ))

-- Normalized state.
def Normalized {N : ℕ} (ψ : Bits N → ℂ) : Prop := ∑ v, ‖ψ v‖ ^ 2 = 1

-- Shannon entropy (natural log, 0 log 0 = 0).
noncomputable def shannon {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ := ∑ i, Real.negMulLog (f i)

-- Position of x = x₀x₁x₂ in the computational order 000, 001, …, 111.
def idx3 (x : Bits 3) : ℕ := 4 * (x 0).val + 2 * (x 1).val + (x 2).val

-- The witness ψ = (1,0,2,-1,1,0,0,1)/√8 of Theorem thm:main.
noncomputable def psiW : Bits 3 → ℂ :=
  fun x => ((([1, 0, 2, -1, 1, 0, 0, 1] : List ℝ).getD (idx3 x) 0 / Real.sqrt 8 : ℝ) : ℂ)

-- Theorem thm:main (R = I₃, Q' = c = 0).
def wishpool_target_prop : Prop :=
  (∀ d : Bits 3, qFull psiW d = ([9, 1, 1, 1, 1, 1, 1, 1] : List ℝ).getD (idx3 d) 0 / 16) ∧
  (∀ d : Bits 3, pFull 0 0 psiW d = ([1, 1, 0, 0, 0, 1, 0, 1] : List ℝ).getD (idx3 d) 0 / 4) ∧
  Normalized psiW ∧
  ¬ (∀ ψ : Bits 3 → ℂ, Normalized ψ →
      ∀ (Q : Matrix (Fin 3) (Fin 3) (ZMod 2)) (c : Bits 3), StrictUpper Q →
        shannon (qFull ψ) ≤ shannon (pFull Q c ψ))
