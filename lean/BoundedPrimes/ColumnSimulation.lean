import BoundedPrimes.ColumnPair

/-! The family of bounded iterations determines at most one long pair. Simulate any update compatible with all evaluations. -/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]

variable {p w K N n i j a b t x y z u v c : V}
variable {S h m q r d : V} {F : WordField p}
variable {T : V → V → V → V → Prop} {L : V} {I : V → V → Prop}

namespace ColumnRoom

variable (R : ColumnRoom n p w K h S r m) (dt : 𝚺ᴬ₀.DefinableRel₄ T)
  (tr : ∀ t < p, Transition (T t) (S*S))

include R dt tr

theorem run_unique (hi : i ≤ n) (hy : y < K*K) (hz : z < K*K)
    (u : ColumnRun F T w K h S r m x i y) (v : ColumnRun F T w K h S r m x i z) :
    y = z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  apply R.pair_ext (F := F) hy hz
  intro t ht
  obtain ⟨a,ha,b,hb,ax,g,by'⟩ := u t ht
  obtain ⟨c,hc,d,hd,cx,f,dz⟩ := v t ht
  have e : a = c := (R.pair F ht x).unique ⟨ha,ax⟩ ⟨hc,cx⟩
  subst c
  have it := R.iterate (by definability) (tr t ht)
  have e : b = d := (it.total 0 i (hi.trans R.steps) a ha).unique ⟨hb,g⟩ ⟨hd,f⟩
  subst d
  exact ⟨b,by',dz⟩

theorem run_zero (F : WordField p) (x : V) : ColumnRun F T w K h S r m x 0 x := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  intro t ht
  obtain ⟨a,⟨ha,g⟩,_⟩ := R.pair F ht x
  exact ⟨a,ha,a,ha,g,(R.iterate (by definability) (tr t ht)).zero 0 a ha,g⟩

theorem run_succ (hi : i < n) (u : ColumnRun F T w K h S r m x i y)
    (advance : ∀ t < p, ∀ a < S*S, ∀ b < S*S,
      ColumnPair F w K h S t y a → ColumnPair F w K h S t z b → T t i a b) :
    ColumnRun F T w K h S r m x (i+1) z := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  intro t ht
  obtain ⟨a,ha,b,hb,ax,g,by'⟩ := u t ht
  obtain ⟨d,⟨hd,dz⟩,_⟩ := R.pair F ht z
  have it := R.iterate (by definability) (tr t ht)
  refine ⟨a,ha,d,hd,ax,it.step 0 i (hi.trans_le R.steps) a ha b hb d hd g ?_,dz⟩
  rw [zero_add]
  exact advance t ht b hb d hd by' dz

theorem simulate (hL : L ≤ n) (dI : 𝚺ᴬ₀.DefinableRel I)
    (hx : x < K*K) (ini : I 0 x)
    (advance : ∀ i < L, ∀ y < K*K, I i y → ∃ z < K*K, I (i+1) z ∧
      ∀ t < p, ∀ a < S*S, ∀ b < S*S,
      ColumnPair F w K h S t y a → ColumnPair F w K h S t z b → T t i a b) :
    ∀ i ≤ L, ∃! y, y < K*K ∧ I i y ∧ ColumnRun F T w K h S r m x i y := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  have := column_run_defined F dt w K h S r m
  have existsRun : ∀ i ≤ L, ∃ y < K*K, I i y ∧ ColumnRun F T w K h S r m x i y := by
    intro i
    induction i using ISigma0.succ_induction
    · definability
    case zero => exact fun _ => ⟨x,hx,ini,R.run_zero dt tr F x⟩
    case succ i ih =>
      intro hi
      have lt := succ_le_iff_lt.mp hi
      obtain ⟨y,hy,iy,g⟩ := ih lt.le
      obtain ⟨z,hz,iz,f⟩ := advance i lt y hy iy
      exact ⟨z,hz,iz,R.run_succ dt tr (lt.trans_le hL) g f⟩
  intro i hi
  obtain ⟨y,hy,iy,g⟩ := existsRun i hi
  exact ⟨y,⟨hy,iy,g⟩,fun z hz => R.run_unique dt tr (hi.trans hL) hz.1 hy hz.2.2 g⟩

end ColumnRoom

end FFL.FirstOrder.Arithmetic.BoundedPrimes
