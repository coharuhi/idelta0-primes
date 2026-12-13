import BoundedPrimes.ReadMove

/-! Uniform evaluation of prescribed walks on the spectral cube in any model of bounded induction. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

variable {a' b' x' y' z' : V}

variable {D : V → V → V → Prop} {k M B o : V}

variable {f g : V → V} {P Q : V → V → V} {l : V}

variable {T' U : V → V → V} {A : V → V → V → V → Prop} {V₀ : V}

structure WordPaths (hn : Exponential (2*l) N) (L : V) (T : V → V → V) (W : V → V → V → V) : Prop where
  graph : DefinableBoundedFunction₃ W
  range : ∀ z i y, W z i y < N
  zero : ∀ z, ∀ y < N, W z 0 y = y
  step : ∀ z, ∀ i < L, ∀ y < N, W z (i+1) y = letter hn T (slot 4 16 z i) (W z i y)

theorem trace_function (R : LaneRuns K l L N B A) :
    ∃ W : V → V → V → V, DefinableBoundedFunction₃ W ∧ (∀ z i y, W z i y < N) ∧
      ∀ z, ∀ i ≤ L, ∀ y < N, ∀ v < N, PathTrace K l L N B A z y i v ↔ W z i y = v := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := path_trace_defined K l L N B R.graph
  let G := fun z i y v => v < N ∧
    ((i ≤ L ∧ y < N ∧ PathTrace K l L N B A z y i v) ∨ (¬(i ≤ L ∧ y < N) ∧ v = 0))
  have dg : 𝚺ᴬ₀.DefinableRel₄ (fun v z i y => G z i y v) := by
    unfold G
    definability
  have ex (z i y : V) : ∃! v, G z i y v := by
    by_cases h : i ≤ L ∧ y < N
    · obtain ⟨v,⟨hv,g⟩,uv⟩ := R.total z h.2 h.1
      refine ⟨v,⟨hv,.inl ⟨h.1,h.2,g⟩⟩,?_⟩
      rintro u ⟨hu,⟨_,_,e⟩|⟨no,_⟩⟩
      · exact uv u ⟨hu,e⟩
      · exact (no h).elim
    · refine ⟨0,⟨R.hn.range_pos,.inr ⟨h,rfl⟩⟩,?_⟩
      rintro u ⟨_,⟨hi,hy,_⟩|⟨_,e⟩⟩
      · exact (h ⟨hi,hy⟩).elim
      · exact e
  let W := fun z i y => Classical.choose! (ex z i y)
  have eq (v z i y : V) : v = W z i y ↔ G z i y v := Classical.choose!_eq_iff_right _
  have small (z i y : V) := ((eq _ z i y).mp rfl).1
  refine ⟨W,⟨⟨&N,fun v => (small (v 0) (v 1) (v 2)).le⟩,
    dg.of_iff (fun v => eq (v 0) (v 1) (v 2) (v 3))⟩,small,?_⟩
  intro z i hi y hy v hv
  rw [eq_comm,eq]
  simp [G,hv,hi,hy]

theorem prescribed_walks (hn : Exponential (2*l) N) (sh : ShiftFamily l N T')
    (hb : Exponential (4*L) b) : ∃ W, WordPaths hn L T' W := by
  obtain ⟨B,⟨_,hB⟩,_⟩ := power_initial_segment hn (double_le l)
  have small : 2*L ≤ 4*L := Arithmetic.mul_le_mul_right
    (show (2 : V) ≤ 4 from le_self_add.trans_eq (show (2 : V)+2 = 4 by grind only))
  obtain ⟨C,⟨_,hc⟩,_⟩ := power_initial_segment hb small
  obtain ⟨p,w,K,h,S,r,m,R,⟨F⟩⟩ := column_setup (hB.add_mul hc)
  have runs := R.lanes F hn hB le_rfl
  obtain ⟨W,d,range,e⟩ := trace_function runs
  refine ⟨W,d,range,fun z y hy => (e z 0 (Arithmetic.zero_le _) y hy y hy).mp (runs.zero z hy),?_⟩
  intro z i hi y hy
  have g := (e z i hi.le y hy _ (range z i y)).mpr rfl
  have nxt := R.trace_step hn sh hB le_rfl runs hi g
  exact (e z _ (succ_le_iff_lt.mpr hi) y hy _ (letter_value hn sh (range z i y) _).1).mp nxt

end FFL.FirstOrder.Arithmetic.BoundedPrimes
