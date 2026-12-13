import BoundedPrimes.Counting

/-! A union bound in terms of row counts. The rows need no common
external enumeration of their witnesses. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a : ℕ} {X m n d v : V} {P : V → Prop} {G : V → V → Prop}

theorem count_cover [𝚺ᴬ₀.DefinableRel G]
    (h : CountRoom X a) (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (row : ∀ i < m, ∃ u ≤ d, CountOf n (G i) u)
    (target : CountOf n P v) (cover : ∀ j < n, P j → ∃ i < m, G i j) :
    v ≤ m*d := by
  have := (flag_defined G).1
  have := (flag_defined G).2
  have small (i : V) (_ : i < m) (j : V) (_ : j < n) :
      flag G i j < X ^ (0 + 1 : ℕ) := h.bit (G i j)
  obtain ⟨u, su, _⟩ := double_exists h.pos (c := 0) h.cutoff_le hm hn small
  have bound : u ≤ m*d := by
    obtain ⟨r, hr, s⟩ := su
    apply s.bound
    intro i hi
    obtain ⟨y, hy, eq⟩ := row i hi
    exact le_trans ((hr i hi).unique eq).le hy
  obtain ⟨r, cols, total⟩ := su.swap h.pos (c := 0) h.cutoff_le hm hn small
  apply le_trans _ bound
  apply Sums.mono target total
  intro j hj
  by_cases hit : P j
  · obtain ⟨i, hi, e⟩ := cover j hj hit
    exact le_trans (by simp [truthBit, hit, (flag_spec G i j).2.1.mpr e] :
      (truthBit (P j) : V) ≤ flag G i j) ((cols j hj).entry_le hi)
  · simp [truthBit, hit]

theorem avoid_cover [𝚺ᴬ₀.DefinableRel G]
    (h : CountRoom X a) (hm : m ≤ (log X)^a) (hn : n ≤ (log X)^a)
    (row : ∀ i < m, ∃ u ≤ d, CountOf n (G i) u) (low : m*d < n) :
    ∃ j < n, ∀ i < m, ¬ G i j := by
  have all : CountOf n (fun _ => True) n :=
    (show Sums n (fun _ => 1) n by simpa using sum_constant n 1).congr
      (fun _ _ => by simp [truthBit])
  by_contra! hbad
  exact low.not_ge (count_cover h hm hn row all (fun j hj _ => hbad j hj))

end FFL.FirstOrder.Arithmetic.BoundedPrimes
