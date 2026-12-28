import Audit.VisitWalk
import Audit.Cutoff
open Finset SemiprimeEgypt
namespace Audit.Cpp
open Exec

/-- Propagate a failed guard, even when earlier branches produced answers. -/
def collect {α : Type} (g : α → Option Paths) : List α → Option Paths
  | [] => some []
  | x::xs => do
    let a ← g x
    let b ← collect g xs
    return a ++ b

theorem collect_ok {α : Type} {g : α → Option Paths} {l : List α} {r : Paths}
    (f : α → Paths) (h : collect g l = some r)
    (hg : ∀ x ∈ l, ∀ u, g x = some u → u = f x) : r = l.flatMap f := by
  induction l generalizing r with
  | nil => simpa [collect] using h.symm
  | cons x xs ih =>
    cases he : g x with
    | none => simp [collect,he] at h
    | some a =>
      cases hh : collect g xs with
      | none => simp [collect,he,hh] at h
      | some b =>
        have heq : a ++ b = r := by simpa [collect,he,hh] using h
        rw [← heq,List.flatMap_cons,hg x List.mem_cons_self _ he,
          ih hh (fun y hy => hg y (List.mem_cons_of_mem _ hy))]

def finiteKeys (a : Active) (c : Array Bool) (t : ℕ) :=
  ((sieve 1000000).filter fun q => decide (t ≤ q ∧ q ≤ a.bound)).flatMap fun q =>
    (candidates a c q).map fun b => (q,b)

def approves (a : Active) (q : ℕ) (b : List ℕ) : Bool :=
  decide (-48 ≤ (evolve a q b).debt ∧ (evolve a q b).count ≠ a.count ∧
    flag (update a.r q b q) ≤ a.room - chargeList q a.r b)

def checkedStep (recurStep : ℕ → Active → Option Paths) (a : Active) (x : Key) : Option Paths :=
  if approves a x.1 x.2 then
    (recurStep (x.1+1) (evolve a x.1 x.2)).map fun out => out.map (blockOf x.2 x.1 ∪ ·)
  else some []

/-- A direct-search model with selected explicit aborts. It uses the Lean
star and candidate functions. A guard failure is never an empty result. -/
def checked (c : Array Bool) : ℕ → ℕ → Active → Option Paths
  | 0,_,_ => none
  | k+1,t,a =>
    if 48 < a.count + a.ps.length ∨ a.debt < -48 then some [] else
    if a.ps.isEmpty then some (if a.debt ≤ 0 then [∅] else []) else
    if a.count + a.ps.length = 48 then
      if a.ps.length < 30 ∧ a.ps.prod ≤ max128/64 then some (stars c t a.r a.ps) else none
    else if 0 < a.debt ∧ a.bound < 999983 then
      collect (checkedStep (checked c k) a) (finiteKeys a c t)
    else none

variable {S : SetN} {a : Active} {t k : ℕ} {c : Array Bool} {x : Key} {r : Paths}

theorem approved (h : Tracks S t a) (hs : Inside S t) (hc : CacheOK c)
    (hr : a.count + a.ps.length ≤ 48) (hx : x ∈ keys a c t) :
    approves a x.1 x.2 = true ↔
      ¬(48 < (evolve a x.1 x.2).count + (evolve a x.1 x.2).ps.length ∨
        (evolve a x.1 x.2).debt < -48) := by
  obtain ⟨hq,hb⟩ := key_iff.mp hx
  obtain ⟨hp,ht,_⟩ := hc.interval.mp hq
  have hn : x.2 ≠ [] := by simpa using (List.mem_filter.mp hb).2
  have hm : (evolve a x.1 x.2).count ≠ a.count := by simp [evolve,hn]
  rw [approves,decide_eq_true_eq,visit_spare h hs hc ht hp hr hb]
  omega

theorem checked_eq (hc : CacheOK c) (h : Tracks S t a) (hs : Inside S t)
    (he : checked c k t a = some r) : r = direct c k t a := by
  induction k generalizing S t a r with
  | zero => simp [checked] at he
  | succ k ih =>
    rw [checked] at he
    rw [direct]
    split
    · next hx => simpa [hx] using he.symm
    next hr =>
      rw [ite_eq_right hr] at he
      split
      · next hx => simpa [hx] using he.symm
      next hn =>
        rw [ite_eq_right hn] at he
        split
        · next hx =>
          rw [ite_eq_left hx] at he
          split at he
          · exact (Option.some.inj he).symm
          · contradiction
        next hu =>
          rw [ite_eq_right hu] at he
          split at he
          case isFalse => contradiction
          next hg =>
            rw [finiteKeys,selected_eq (show a.bound ≤ 1000000 by omega) hc] at he
            change collect (checkedStep (checked c k) a) (keys a c t) = some r at he
            have aux : r = (keys a c t).flatMap fun x => visitChild a c k x.1 x.2 := by
              refine collect_ok _ he ?_
              intro x hx u hh
              have ha := approved h hs hc (by omega) hx
              rw [checkedStep] at hh
              split at hh
              · obtain ⟨hy,hd,_⟩ := h.key hc hx
                have hnext := h.evolve hs hy.2.1 hy.1 hy.2.2 hd
                cases hv : checked c k (x.1+1) (evolve a x.1 x.2) with
                | none => simp [hv] at hh
                | some out =>
                  have hf := ih hnext (hy.inside hs) hv
                  simpa [hv,hf,visitChild,route] using hh.symm
              · next hf =>
                have hu := not_not.mp (mt ha.mpr hf)
                rw [visitChild,impossible_child _ _ _ _ hu,List.map_nil]
                exact (Option.some.inj hh).symm
            simpa only [keys,List.flatMap_assoc,List.flatMap_map,visitChild] using aux

theorem checked_exact (hc : CacheOK c) (hs : Inside S t) (hl : Legal S)
    (ht : 79 ≤ t) (h : Tracks S t a) (hk : 48 < S.card + k)
    (he : checked c k t a = some r) : Exact S t r := by
  rw [checked_eq hc h hs he]
  exact direct_ok hc hs hl ht h hk

end Audit.Cpp
