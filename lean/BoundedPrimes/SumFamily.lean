import BoundedPrimes.SumRules

/-!
Run the sum graph uniformly in an extra parameter. In particular we may
use the result in another bounded induction or sum.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {a c : ℕ} {X m n : V}

private def slice (φ : ArithmeticSemiformula ℕ 3) : ArithmeticSemiformula ℕ 2 :=
  “i v. !(Rew.shift ▹ φ) &0 i v”

/-- One formula for the sums of all rows, with the row number as an input. -/
theorem family_formula {F : V → V → V → Prop} [hF : 𝚺ᴬ₀.DefinableRel₃ F]
    (a c : ℕ) (X : V) :
    𝚺ᴬ₀.DefinableRel₃ (fun t i y => PolySum (F t) a c X i y) := by
  obtain ⟨e, φ, hφ, rfl⟩ : ∃ (e : ℕ → V) (φ : ArithmeticSemiformula ℕ 3),
      ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ ∧ F = fun t i v => φ.Eval ![t,i,v] e := by
    rcases hF with ⟨θ, hp⟩
    have : Inhabited V := Classical.inhabited_of_nonempty'
    exact ⟨θ.val.enumerateFVar, (Rew.rewriteMap θ.val.idxOfFVar) ▹ θ.val, by simp,
      by funext t i v; simp [Semiformula.eval_rewriteMap, hp.df.iff]⟩
  have hs : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 (slice φ) := by simp [slice, hφ]
  let ψ : ArithmeticSemiformula ℕ 3 :=
    “t i y. !(Rew.shift ▹ expose (polyFormula (slice φ) a c)) t &0 i y”
  have hd : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 ψ := by simp [ψ, poly_bounded hs]
  apply (Bounding.definable_of_hierarchy hd (X :>ₙ e)).of_iff
  intro v
  simp [ψ, eval_expose, eval_polyFormula, slice]

theorem model_sum {F : V → V → Prop} [hF : 𝚺ᴬ₀.DefinableRel F]
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X) ^ a)
    (rows : Entries F n (X ^ (c + 1))) :
    CorrectSum F (PolySum F a c X) n (X ^ (c + 1)) := by
  obtain ⟨e, φ, hφ, rfl⟩ : ∃ (e : ℕ → V) (φ : ArithmeticSemiformula ℕ 2),
      ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 φ ∧ F = fun t v => φ.Eval ![t,v] e := by
    rcases hF with ⟨θ, hp⟩
    have : Inhabited V := Classical.inhabited_of_nonempty'
    exact ⟨θ.val.enumerateFVar, (Rew.rewriteMap θ.val.idxOfFVar) ▹ θ.val, by simp,
      by funext t v; simp [Semiformula.eval_rewriteMap, hp.df.iff]⟩
  exact poly_correct hφ e pos big hn rows

private theorem realize {f : V → V → V} {L : V} {A : V → V → V → Prop}
    [𝚺ᴬ₀.DefinableRel₃ A] (small : ∀ t < m, ∀ i < n, f t i < L)
    (correct : ∀ t < m, CorrectSum (fun i y => f t i = y) (A t) n L) :
    ∃ U : V → V → V, Bounded₂ U ∧ 𝚺ᴬ₀.DefinableFunction₂ U ∧
      ∀ t < m, Running n (f t) (U t) ∧ ∀ i ≤ n, U t i ≤ i * L := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let D := fun y t i => (t < m ∧ A t i y) ∨ (¬ t < m ∧ y = 0)
  have dD : 𝚺ᴬ₀.DefinableRel₃ D := by unfold D; definability
  let B := m + n * L + 1
  have room : m < B := le_iff_lt_succ.mp le_self_add
  have dec : DecoderGraph D B n := by
    intro t _ i hi
    by_cases ht : t < m
    · obtain ⟨y, hy, un⟩ := (correct t ht).1.total i hi
      have hyb : y ≤ n * L := ((correct t ht).2 i hi y hy).trans (Arithmetic.mul_le_mul_right hi)
      refine ⟨y, le_iff_lt_succ.mp (hyb.trans le_add_self), .inl ⟨ht, hy⟩, ?_⟩
      rintro z _ (⟨_, hz⟩ | ⟨h, _⟩)
      · exact un z hz
      · exact (h ht).elim
    · refine ⟨0, (Arithmetic.zero_le _).trans_lt room, .inr ⟨ht, rfl⟩, ?_⟩
      rintro z _ (⟨h, _⟩ | ⟨_, hz⟩)
      · exact (ht h).elim
      · exact hz
  refine ⟨decoder dec, inferInstance, inferInstance, ?_⟩
  intro t ht
  have good (i : V) (hi : i ≤ n) : A t i (decoder dec t i) := by
    rcases (decoder_spec dec (ht.trans room) hi).2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · exact (h ht).elim
  have d : DefinableBoundedFunction₁ (fun i => decoder dec t i) := by definability
  have p := (correct t ht).1
  refine ⟨⟨d.1, d.2, (p.total 0 (Arithmetic.zero_le _)).unique (good 0 (Arithmetic.zero_le _)) p.zero, ?_⟩,
    fun i hi => (correct t ht).2 _ hi _ (good i hi)⟩
  intro i hi
  have s := succ_le_iff_lt.mpr hi
  exact (p.total _ s).unique (good _ s) (p.next i hi _ (small _ ht _ hi) rfl _ (good i hi.le))

/-- Totalize a whole table of sums. A model element indexes the rows.
Only the number of columns is required to be short. -/
theorem uniform_sums {f : V → V → V} [Bounded₂ f] [𝚺ᴬ₀.DefinableFunction₂ f]
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X) ^ a)
    (small : ∀ t < m, ∀ i < n, f t i < X ^ (c + 1)) :
    ∃ U : V → V → V, Bounded₂ U ∧ 𝚺ᴬ₀.DefinableFunction₂ U ∧
      ∀ t < m, Running n (f t) (U t) ∧ ∀ i ≤ n, U t i ≤ i * X ^ (c + 1) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  let F := fun t i y => f t i = y
  let L := X ^ (c + 1)
  let A := fun t i y => PolySum (F t) a c X i y
  have hF : 𝚺ᴬ₀.DefinableRel₃ F := by unfold F; definability
  have hA : 𝚺ᴬ₀.DefinableRel₃ A := family_formula (F := F) a c X
  have correct (t : V) (ht : t < m) : CorrectSum (F t) (A t) n L := by
    have : 𝚺ᴬ₀.DefinableRel (fun i y => f t i = y) := by definability
    apply model_sum pos big hn
    intro i hi
    exact ⟨f t i, ⟨small t ht i hi, rfl⟩, fun _ h => h.2.symm⟩
  exact realize (A := A) small correct

theorem sum_exists {f : V → V} [Bounded₁ f] [𝚺ᴬ₀.DefinableFunction₁ f]
    (pos : 0 < X) (big : (cutoff a c : V) ≤ log X) (hn : n ≤ (log X) ^ a)
    (small : ∀ i < n, f i < X ^ (c + 1)) :
    ∃! y, Sums n f y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have d : DefinableBoundedFunction₂ (fun (_ : V) i => f i) := by definability
  have := d.1
  have := d.2
  obtain ⟨U, _, _, h⟩ := uniform_sums (f := fun (_ : V) i => f i) (m := 1)
    pos big hn (fun _ _ => small)
  have r := (h 0 zero_lt_one).1.sums
  exact ⟨_, r, fun _ e => e.unique r⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
