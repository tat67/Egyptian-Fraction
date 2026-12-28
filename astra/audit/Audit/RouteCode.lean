import Audit.Frugal
open Finset SemiprimeEgypt
namespace Audit

/-- Dispatch may carry an executable representation of each row. -/
theorem Routes.indexed {α : Type} {S : SetN} {t : ℕ} {L : List α} {f : α → Route}
    (h : Routes S t (L.map f)) (hs : Inside S t) (g : α → Paths)
    (hg : ∀ x ∈ L, Exact (takeRow S (f x)) ((f x).1+1) (g x)) :
    Exact S t (L.flatMap fun x => (g x).map (Star.block (f x).2 (f x).1 ∪ ·)) := by
  constructor
  · apply apart_flat (List.Nodup.of_map _ h.nodup)
    · intro x hx
      apply List.Nodup.map_on _ (hg x hx).raw
      intro U hu V hv he
      have hh := List.mem_map_of_mem (f := f) hx
      exact (h.decode hh hh (((hg x hx).spec U).mp hu).2 (((hg x hx).spec V).mp hv).2 he).2
    · intro x hx y hy Z hx' hy'
      obtain ⟨U,hu,he⟩ := List.mem_map.mp hx'
      obtain ⟨V,hv,hv'⟩ := List.mem_map.mp hy'
      exact List.inj_on_of_nodup_map h.nodup hx hy
        (h.decode (List.mem_map_of_mem hx) (List.mem_map_of_mem hy)
          (((hg x hx).spec U).mp hu).2 (((hg y hy).spec V).mp hv).2 (he.trans hv'.symm)).1
  · intro Z
    constructor
    · intro hm
      obtain ⟨x,hx,hh⟩ := List.mem_flatMap.mp hm
      obtain ⟨V,hv,rfl⟩ := List.mem_map.mp hh
      obtain ⟨h1,h2⟩ := ((hg x hx).spec V).mp hv
      exact (h.shape _ (List.mem_map_of_mem hx)).returns hs h1 h2
    · rintro ⟨he,hw⟩
      obtain ⟨q,hq,hm⟩ := h.covers Z he hw
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp hm
      have hh := hg x hx
      rw [eq] at hh
      apply List.mem_flatMap.mpr
      refine ⟨_,hx,List.mem_map.mpr ⟨Z \ Star.block (row Z q) q,?_,?_⟩⟩
      · exact (hh.spec _).mpr ⟨he.shift (row_block _ _),hq.strip he.right⟩
      · rw [eq]; exact union_sdiff_of_subset (row_block _ _)

namespace Exec

abbrev Key := ℕ × List ℕ
def route (x : Key) : Route := (x.1,x.2.toFinset)
def keys (a : Active) (c : Array Bool) (t : ℕ) : List Key :=
  (between c t a.bound).flatMap fun q => (candidates a c q).map fun b => (q,b)

variable {a : Active} {c : Array Bool} {t k q : ℕ} {S B : SetN} {x : Key}

theorem key_iff : x ∈ keys a c t ↔ x.1 ∈ between c t a.bound ∧ x.2 ∈ candidates a c x.1 := by
  constructor
  · intro hx
    obtain ⟨q,hq,hb⟩ := List.mem_flatMap.mp hx
    obtain ⟨b,hm,rfl⟩ := List.mem_map.mp hb
    exact ⟨hq,hm⟩
  · exact fun h => List.mem_flatMap.mpr ⟨x.1,h.1,List.mem_map.mpr ⟨x.2,h.2,rfl⟩⟩

theorem Tracks.routes_nodup (h : Tracks S t a) (c : Array Bool) :
    ((keys a c t).map route).Nodup := by
  rw [keys,List.map_flatMap]
  apply apart_flat (interval_nodup _ _ _)
  · intro q _
    rw [List.map_map]
    apply List.Nodup.map_on _ (h.cand_nodup c q)
    intro b hb d hd eq
    exact h.cand_inj hb hd (congrArg Prod.snd eq)
  · intro q _ p _ z hz hz'
    rw [List.map_map] at hz hz'
    obtain ⟨b,hb,he⟩ := List.mem_map.mp hz
    obtain ⟨d,hd,he'⟩ := List.mem_map.mp hz'
    exact congrArg Prod.fst (he.trans he'.symm)

theorem Tracks.key (h : Tracks S t a) (hc : CacheOK c) (hx : x ∈ keys a c t) :
    Entry t (route x) ∧ x.2.Nodup ∧ (route x).2.Nonempty := by
  obtain ⟨hq,hb⟩ := key_iff.mp hx
  obtain ⟨hp,ht,_⟩ := hc.interval.mp hq
  obtain ⟨hd,hn,hu⟩ := h.cand hc ht hb
  exact ⟨⟨hp,ht,hu⟩,hd,hn⟩

theorem Tracks.routes (h : Tracks S t a) (hs : Inside S t) (hc : CacheOK c)
    (ha : act S t ≠ ∅) : Routes S t ((keys a c t).map route) := by
  refine ⟨h.routes_nodup c,?_,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (h.key hc hy).1
  · intro x hx _ _ _
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (h.key hc hy).2.2
  · intro W he hw
    obtain ⟨q,hq,hv⟩ := (Direct.routes hs ha).covers W he hw
    have hh := Direct.visits.mp hv
    obtain ⟨b,hb,eq⟩ := h.cand_covers hs hc he hq hh
    refine ⟨q,hq,List.mem_map.mpr ⟨(q,b),key_iff.mpr ⟨hc.interval.mpr
      ⟨hh.1.1,hh.1.2.1,?_⟩,hb⟩,Prod.ext rfl eq⟩⟩
    rw [h.bound]
    exact hh.2.1

theorem direct_ok (hc : CacheOK c) (hs : Inside S t) (hl : Legal S)
    (ht : 79 ≤ t) (h : Tracks S t a) (hk : 48 < S.card+k) : Exact S t (direct c k t a) := by
  induction k generalizing S t a with
  | zero =>
    rw [direct]
    apply Exact.fail
    intro he
    have := he.1
    omega
  | succ k ih =>
    rw [direct]
    split
    · next hh =>
      rw [h.count,h.length,h.debt] at hh
      apply Exact.fail
      unfold Safe
      omega
    next hx =>
      have hsafe : Safe S t := by
        rw [h.count,h.length,h.debt] at hx
        unfold Safe
        omega
      split
      · next he =>
        rw [h.debt]
        exact Exact.report hs hl ht hsafe (h.empty.mp he)
      next ha =>
        split
        · next hz =>
          rw [h.count,h.length] at hz
          exact h.stars hc hs hl ht hz
        have hu := h.routes hs hc (mt h.empty.mpr ha)
        let g : Key → Paths := fun x => direct c k (x.1+1) (evolve a x.1 x.2)
        have hh : ∀ x ∈ keys a c t, Exact (takeRow S (route x)) ((route x).1+1) (g x) := by
          intro x hkey
          obtain ⟨he,hd,hn⟩ := h.key hc hkey
          have hi := he.increase hs hn
          have hq : t ≤ (route x).1 := he.2.1
          exact ih (he.inside hs) (he.legal hl) (by omega)
            (h.evolve hs hq he.1 he.2.2 hd) (by omega)
        have hf := hu.indexed hs g hh
        simp only [keys,List.flatMap_assoc,List.flatMap_map] at hf
        exact hf

theorem driver_ok (cap : ℕ) (hc : CacheOK c) : GoodDirect cap (driver c) := by
  intro t ht hcap S s hr hs hl
  exact direct_ok hc hs hl ht (track_enter hc hs hr hcap) (by omega)

theorem solve_ok (ht : 79 ≤ t) (hu : t ≤ 503) :
    (solve t).Nodup ∧ ∀ T, T ∈ solve t ↔ Target T :=
  engine_ok ht hu (driver_ok 503 (cache_ok 1000001))

end Exec
end Audit
