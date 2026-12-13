import BoundedPrimes.CountFormula

/-! A single bounded graph for all the short counts of a definable family.
Only the counted interval has to be short. Its index is arbitrary. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {n X : V} {d : ℕ}

lemma count_bit_bound {P : V → Prop} {u : V} (h : CountOf n P u) : u ≤ n := by
  have b (i : V) (_ : i < n) : (truthBit (P i) : V) ≤ 1 := by
    by_cases e : P i <;> simp [truthBit, e]
  simpa only [mul_one] using Sums.bound h b

lemma fix_middle (A : V → V → V → Prop) [𝚺ᴬ₀.DefinableRel₃ A] (n : V) :
    𝚺ᴬ₀.DefinableRel (fun t u => A t n u) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  definability

theorem count_family (room : CountRoom X d) (short : n ≤ (log X)^d)
    (P : V → V → Prop) [𝚺ᴬ₀.DefinableRel P] :
    𝚺ᴬ₀.DefinableRel (fun t u => CountOf n (P t) u) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := (flag_defined P).1
  have := (flag_defined P).2
  let G := fun t i v => v = flag P t i
  have dg : 𝚺ᴬ₀.DefinableRel₃ G := by unfold G; definability
  let A := fun t i y => PolySum (G t) d 0 X i y
  have uniform : 𝚺ᴬ₀.DefinableRel₃ A := family_formula (F := G) d 0 X
  have graph := fix_middle A n
  have eq (t : V) : 𝚺ᴬ₀.DefinableRel (G t) := by
    change 𝚺ᴬ₀.DefinableRel (fun i v => G t i v)
    definability
  have same (t u : V) : PolySum (G t) d 0 X n u ↔ CountOf n (P t) u := by
    have dt : 𝚺ᴬ₀.DefinablePred (fun i => P t i) := by definability
    obtain ⟨env, φ, hφ, e⟩ : ∃ (e : ℕ → V) (φ : ArithmeticSemiformula ℕ 2),
        ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ ∧ G t = fun i v => φ.Eval ![i,v] e := by
      rcases eq t with ⟨θ, hθ⟩
      have : Inhabited V := Classical.inhabited_of_nonempty'
      exact ⟨θ.val.enumerateFVar, (Rew.rewriteMap θ.val.idxOfFVar) ▹ θ.val, by simp,
        by funext i v; simp [Semiformula.eval_rewriteMap, hθ.df.iff]⟩
    rw [e]
    apply counted_iff (P := fun i => P t i) hφ env _ room short
    intro i v
    change (fun i v => φ.Eval ![i,v] env) i v ↔ _
    rw [← e]
    rfl
  exact graph.of_iff (fun _ => (same _ _).symm)

end FFL.FirstOrder.Arithmetic.BoundedPrimes
