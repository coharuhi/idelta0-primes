import BoundedPrimes.PathOperand
import BoundedPrimes.ReadLanes

/-! One bounded formula with inputs walk word, initial vertex, time and output vertex. Its witnesses contain two long pairs. -/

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

def InitialLanes (l N K B y x : V) : Prop :=
  x < K*K ∧ x%K < B ∧ x/K < B ∧ ReadLanes l N K x y

instance initial_lanes_defined (l N K B : V) : 𝚺ᴬ₀.DefinableRel (InitialLanes l N K B) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold InitialLanes
  definability

theorem initial_lanes (hb : Exponential l B) (fit : B ≤ K) (hy : y < N) :
    ∃! x, InitialLanes l N K B y x := by
  obtain ⟨x,hx,⟨C,_,hc,u,v⟩,g⟩ := load_lanes hb fit y
  rw [mul_zero,add_zero] at hc
  rw [hc.uniq hb] at u v
  refine ⟨x,⟨hx,u,v,hy,g⟩,?_⟩
  rintro z ⟨_,a,b,_,f⟩
  have lo := word_ext hb a u (fun i hi => by rw [← (f i hi).1,← (g i hi).1])
  have up := word_ext hb b v (fun i hi => by rw [← (f i hi).2,← (g i hi).2])
  exact (div_add_mod z K).symm.trans (by rw [lo,up,div_add_mod])

def WordMove (K l L z : V) := MoveStep K l L (pathSide 0 z) (pathSide 1 z)

theorem word_move_defined (K l L : V) : 𝚺ᴬ₀.DefinableRel₄ (WordMove K l L) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold WordMove MoveStep movePair pathSide
  definability

def PathTrace (K l L N B : V) (A : V → V → V → V → Prop) (z y i v : V) : Prop :=
  ∃ x < K*K, ∃ u < K*K, InitialLanes l N K B y x ∧
    DegreeRoom K l i u ∧ A z x i u ∧ ReadLanes l N K u v ∧ i ≤ L

theorem path_trace_defined (K l L N B : V) (d : 𝚺ᴬ₀.DefinableRel₄ A) :
    𝚺ᴬ₀.DefinableRel₄ (PathTrace K l L N B A) := by
  have : V↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := inferInstance
  unfold PathTrace
  definability

structure LaneRuns (K l L N B : V) (A : V → V → V → V → Prop) : Prop where
  hn : Exponential (2*l) N
  hb : Exponential l B
  fit : B ≤ K
  graph : 𝚺ᴬ₀.DefinableRel₄ A
  run : ∀ z, LongIteration K L (DegreeRoom K l) (WordMove K l L z) (A z)

theorem LaneRuns.total (R : LaneRuns K l L N B A) (z : V) (hy : y < N) (hi : i ≤ L) :
    ∃! v, v < N ∧ PathTrace K l L N B A z y i v := by
  obtain ⟨x,ix,ux⟩ := initial_lanes R.hb R.fit hy
  have dx : DegreeRoom K l 0 x := ⟨B,R.fit,by rw [mul_zero,add_zero]; exact R.hb,ix.2.1,ix.2.2.1⟩
  obtain ⟨u,⟨hu,du,gu⟩,_⟩ := (R.run z).total x ix.1 dx i hi
  obtain ⟨v,rv,uv⟩ := read_lanes R.hn K u
  refine ⟨v,⟨rv.1,x,ix.1,u,hu,ix,du,gu,rv,hi⟩,?_⟩
  rintro v' ⟨_,a,_,b,hb,ia,_,ga,rb,_⟩
  rw [ux a ia] at ga
  rw [(R.run z).unique x i hi b hb u hu ga gu] at rb
  exact uv v' rb

theorem LaneRuns.zero (R : LaneRuns K l L N B A) (z : V) (hy : y < N) :
    PathTrace K l L N B A z y 0 y := by
  obtain ⟨x,ix,_⟩ := initial_lanes R.hb R.fit hy
  have dx : DegreeRoom K l 0 x := ⟨B,R.fit,by rw [mul_zero,add_zero]; exact R.hb,ix.2.1,ix.2.2.1⟩
  exact ⟨x,ix.1,x,ix.1,ix,dx,(R.run z).zero x,ix.2.2.2,Arithmetic.zero_le _⟩

theorem ColumnRoom.lanes (R : ColumnRoom n p w K h S r m) (F : WordField p)
    (hn : Exponential (2*l) N) (hb : Exponential l B) (fit : l+2*L ≤ n) :
    LaneRuns K l L N B (IndexedRun F w K h S r m (WordMove K l L)) :=
  ⟨hn,hb,hb.monotone_le R.hk (le_self_add.trans (fit.trans R.length.le)),
    indexed_run_defined F w K h S r m (word_move_defined K l L),
    fun z => (path_plan z).iterate R F fit⟩

end FFL.FirstOrder.Arithmetic.BoundedPrimes
