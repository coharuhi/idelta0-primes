import BoundedPrimes.SumParameter

/-! A bounded formula for the canonical sum of a short row, uniform in every row parameter. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {m n X Y B u v a b c r k : V} {d : ℕ} {f g : V → V}


lemma specialize_sum (G : V → V → V → V → Prop) [𝚺ᴬ₀.DefinableRel₄ G]
    (B : V → V) [Bounded₁ B] [𝚺ᴬ₀.DefinableFunction₁ B] (n t : V) :
    𝚺ᴬ₀.DefinableRel (fun y i => G i (B i) n y) ∧
    𝚺ᴬ₀.DefinableRel (fun i y => G t (B t) i y) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  constructor <;> definability

lemma total_correct {F : V → V → Prop} [𝚺ᴬ₀.DefinableRel F]
    (room : CountRoom X d) (short : n ≤ (log X)^d) (df : DefinableBoundedFunction₁ f)
    (small : ∀ i < n, f i < X) (eq : ∀ i y, F i y ↔ y = f i)
    (formula : 𝚺ᴬ₀.DefinableRel (PolySum F d 0 X)) :
    PolySum F d 0 X n (total n f) ∧ ∀ y, PolySum F d 0 X n y → y = total n f := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have input : Entries F n (X^(0+1 : ℕ)) := fun i hi =>
    ⟨_,⟨by simpa using small i hi,(eq i _).mpr rfl⟩,fun _ e => (eq i _).mp e.2⟩
  have core := (model_sum room.pos (cutoff_step (c := 0) room.cutoff_le) short input).1
  obtain ⟨R,hr,er⟩ := (show Brief n from ⟨X,d,room,short⟩).tot df
  have := hr.bounded
  have := hr.formula
  have dr : 𝚺ᴬ₀.DefinableRel (fun i v => v = R i) := by definability
  have alt : PrefixSum F n (X^(0+1 : ℕ)) (fun i v => v = R i) := by
    refine ⟨fun i _ => ⟨R i,rfl,fun _ e => e⟩,hr.zero.symm,?_⟩
    rintro i hi x _ hit _ rfl
    rw [hr.next i hi,(eq i x).mp hit]
  have same (y : V) (hy : PolySum F d 0 X n y) : y = total n f :=
    (core.agree alt input le_rfl hy rfl).trans er
  obtain ⟨y,hy⟩ := (core.total n le_rfl).exists
  exact ⟨(same _ hy) ▸ hy,same⟩

theorem Brief.family (l : Brief n) {q : V → V → V} (dq : DefinableBoundedFunction₂ q) :
    DefinableBoundedFunction₁ (fun t => total n (q t)) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := dq.1
  have := dq.2
  obtain ⟨X,d,room,short⟩ := l
  obtain ⟨B,db,hB⟩ := parameter_majorant dq.1 X n
  have := db.1
  have := db.2
  have lim : DefinableBoundedFunction₁ (fun t => n * B t) := by definability
  obtain ⟨T,hT⟩ := lim.1
  let F := fun t i y => y = q t i
  have df : 𝚺ᴬ₀.DefinableRel₃ F := by unfold F; definability
  let A := fun t Z i y => PolySum (F t) d 0 Z i y
  have da : 𝚺ᴬ₀.DefinableRel₄ A := parameter_formula (F := F) d
  have proto (t : V) := specialize_sum A B n t
  have row (t : V) : DefinableBoundedFunction₁ (fun i => q t i) := by definability
  have proof (t : V) : A t (B t) n (total n (q t)) ∧ ∀ y, A t (B t) n y → y = total n (q t) := by
    have dt : 𝚺ᴬ₀.DefinableRel (F t) := by unfold F; definability
    have le := (hB t).1
    exact total_correct (F := F t) (room.enlarge le)
      (short.trans (pow_le_pow_left₀ (Arithmetic.zero_le _) (log_monotone le) d))
      (row t) (hB t).2 (fun _ _ => Iff.rfl) (proto t).2
  refine ⟨⟨T,fun v => le_trans ?_ (hT v)⟩,(proto 0).1.of_iff ?_⟩
  · exact ((show Brief n from ⟨X,d,room,short⟩).tot (row (v 0))).bound
      (fun i hi => ((hB _).2 i hi).le)
  · intro v
    exact ⟨fun e => e.symm ▸ (proof (v 1)).1,(proof (v 1)).2 _⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
