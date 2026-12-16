import BoundedPrimes.LK.Growth

/-!
Semantic counterparts of the seed, composition, clip and seal templates.
Only d is external. All induction on time is bounded induction in the model.
-/

namespace FFL.FirstOrder.Arithmetic.BoundedPrimes.LKSum

open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Relativized

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₀]
variable {h B U b L K A N : V}
variable {P : V → V → V → Prop} {W : V → V → Prop}

def Seed (W : V → V → Prop) (s t v : V) : Prop :=
  (s < t → W s v) ∧ (s < t ∨ v = 0)

def Finish (P : V → V → V → Prop) (N t v : V) : Prop :=
  ∃ a ≤ t, a = t ∧ (a < N+1 → P 0 a v) ∧ (a < N+1 ∨ v = 0)

def Result (W R : V → V → Prop) (B N K : V) : Prop :=
  Facts B (N*K) R ∧ (∀ p < B, R 0 p → p = 0) ∧
  ∀ t < N, ∀ p < B, R (t+1) p → ∀ q < B, R t q → ∀ u < B, W t u → p = q+u

theorem seed (pos : 0 < B) (w : Facts B K W) : Segment W (Seed W) B 1 K := by
  constructor
  · intro s
    unfold Facts Seed
    refine ⟨?_,?_,?_⟩
    · intro t
      by_cases a : s < t
      · simpa [a] using w.1 s
      · exact ⟨0,pos,by simp [a]⟩
    · intro t v hv p
      by_cases a : s < t
      · exact w.2.1 s v hv (p.1 a)
      · rw [p.2.resolve_left a]
        exact Arithmetic.zero_le _
    · intro t x hx y hy p q
      by_cases a : s < t
      · exact w.2.2 s x hx y hy (p.1 a) (q.1 a)
      · rw [p.2.resolve_left a,q.2.resolve_left a]
  · intro s x _ p
    exact p.2.resolve_left (not_lt_of_ge (Arithmetic.zero_le s))
  · intro s t x hx y hy u hu p q r
    rcases lt_trichotomy t s with a|a|a
    · rw [p.2.resolve_left (not_lt_of_ge a.le),
        q.2.resolve_left (not_lt_of_ge (lt_iff_succ_le.mp a))]
      simp [Change,a]
    · subst t
      rw [p.2.resolve_left (lt_irrefl _),w.2.2 s y hy u hu (q.1 (lt_add_one _)) r]
      simp [Change]
    · rw [w.2.2 s y hy x hx (q.1 (a.trans (lt_add_one _))) (p.1 a)]
      simp [Change,lt_iff_succ_le.mp a]

def factor (h : V) : ℕ → V
  | 0 => h
  | d+1 => factor h d * factor h d

def pass (h B U b : V) : ℕ → (V → V → V → Prop) → V → V → V → V → Prop
  | 0, P, L => Grow P h B U b L
  | d+1, P, L => pass h B U b d (pass h B U b d P L) (factor h d * L)

def Graph (W : V → V → Prop) (d : ℕ) (h B U b N : V) :=
  Finish (pass h B U b d (Seed W) 1) N

theorem factor_pos (pos : 0 < h) (d : ℕ) : 0 < factor h d := by
  induction d with
  | zero => exact pos
  | succ d ih => exact mul_pos ih ih

variable [Oracle V] [V↓[lang] ⊧* scheme]

theorem compose (H : Room h B U b) (d : ℕ) [level.DefinableRel₃ P]
    (seg : Segment W P B L A) (fit : factor h d*A < B) :
    level.DefinableRel₃ (pass h B U b d P L) ∧
    Segment W (pass h B U b d P L) B (factor h d*L) (factor h d*A) := by
  induction d generalizing P L A with
  | zero => exact ⟨grow_def P h B U b L,grow H seg fit⟩
  | succ d ih =>
    rw [factor,mul_assoc] at fit
    obtain ⟨def₁,seg₁⟩ := ih seg ((le_mul_self_of_pos_left (factor_pos H.pos d)).trans_lt fit)
    rw [pass,factor,mul_assoc,mul_assoc]
    exact ih seg₁ fit

theorem clip [level.DefinableRel₃ P] (pos : 0 < B) (w : Facts B K W)
    (seg : Segment W P B L A) (len : N ≤ L) : Result W (Finish P N) B N K := by
  have inside {t v : V} (a : t ≤ N) : Finish P N t v ↔ P 0 t v := by
    simp [Finish,lt_succ_iff_le,a]
  have outside {t v : V} (a : ¬ t ≤ N) : Finish P N t v ↔ v = 0 := by
    simp [Finish,lt_succ_iff_le,a]
  have step (t : V) (ht : t < N) (p : V) (hp : p < B) (rp : P 0 (t+1) p)
      (q : V) (hq : q < B) (rq : P 0 t q) (u : V) (hu : u < B) (r : W t u) : p = q+u := by
    have e := (seg.next 0 t q hq p hp u hu rq rp r).1
    rw [zero_add] at e
    exact (e.resolve_left (not_lt_of_ge (Arithmetic.zero_le _))).resolve_left (ht.trans_le len).not_ge
  have bound : ∀ t ≤ N, ∀ p < B, P 0 t p → p ≤ t*K := by
    intro t
    induction t using Relativized.succ_induction
    · definability
    case zero =>
      intro _ p hp rp
      rw [seg.initial _ _ hp rp,zero_mul]
    case succ t ih =>
      intro a p hp rp
      have ht := succ_le_iff_lt.mp a
      obtain ⟨q,hq,rq⟩ := (seg.fact 0).1 t
      obtain ⟨u,hu,r⟩ := w.1 t
      rw [step t ht p hp rp q hq rq u hu r,add_mul,one_mul]
      exact add_le_add (ih ht.le _ hq rq) (w.2.1 t _ hu r)
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro t
    by_cases a : t ≤ N
    · simpa only [inside a] using (seg.fact 0).1 t
    · exact ⟨0,pos,(outside a).mpr rfl⟩
  · intro t v hv p
    by_cases a : t ≤ N
    · exact (bound t a _ hv ((inside a).mp p)).trans (Arithmetic.mul_le_mul_right a)
    · rw [(outside a).mp p]
      exact Arithmetic.zero_le _
  · intro t x hx y hy p q
    by_cases a : t ≤ N
    · exact (seg.fact 0).2.2 _ _ hx _ hy ((inside a).mp p) ((inside a).mp q)
    · rw [(outside a).mp p,(outside a).mp q]
  · intro p hp r
    exact seg.initial 0 _ hp ((inside (Arithmetic.zero_le _)).mp r)
  · intro t ht p hp rp q hq rq
    exact step t ht _ hp ((inside (lt_iff_succ_le.mp ht)).mp rp) _ hq ((inside ht.le).mp rq)

theorem summation [level.DefinableRel W] (d : ℕ) (H : Room h B U b) (w : Facts B K W)
    (fit : factor h d*K < B) (len : N ≤ factor h d) :
    Result W (Graph W d h B U b N) B N K := by
  have ds : level.DefinableRel₃ (Seed W) := by
    unfold Seed
    definability
  obtain ⟨dp,seg⟩ := compose H d (seed H.dy.1 w) fit
  exact clip H.dy.1 w seg (by simpa)

end FFL.FirstOrder.Arithmetic.BoundedPrimes.LKSum
