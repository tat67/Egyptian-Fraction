import Audit.Result
import Audit.Prepared
open Finset
namespace Audit.Exec

def slice (jobs : Queue) (f : Worker → Paths) (off width : ℕ) : Paths :=
  ((jobs.drop off).take width).flatMap f

def stitch (jobs : Queue) (f : Worker → Paths) : ℕ → List ℕ → Paths
  | _,[] => []
  | off,w::ws => slice jobs f off w ++ stitch jobs f (off+w) ws

theorem stitch_eq (jobs : Queue) (f : Worker → Paths) (off : ℕ) (ws : List ℕ)
    (h : off + ws.sum = jobs.length) :
    stitch jobs f off ws = (jobs.drop off).flatMap f := by
  induction ws generalizing off with
  | nil =>
    rw [List.sum_nil,Nat.add_zero] at h
    simp [stitch,h]
  | cons w ws ih =>
    rw [List.sum_cons,← Nat.add_assoc] at h
    rw [stitch,ih (off+w) h,slice,← List.drop_drop,← List.flatMap_append,List.take_append_drop]

def segmented (t : ℕ) (ws : List ℕ) :=
  let data := pending t 1
  stitch data.1 (work (afterCore t) data.2) 0 ws

theorem segmented_eq {t : ℕ} {ws : List ℕ} (h : ws.sum = (pending t 1).1.length) :
    segmented t ws = parallel t 1 := by
  dsimp only [segmented,parallel]
  rw [stitch_eq _ _ _ _ (by simpa using h),List.drop_zero,fork_eq]

theorem segmented_exact {t : ℕ} (ht : 79 ≤ t) (hu : t ≤ 503) {ws : List ℕ}
    (h : ws.sum = (pending t 1).1.length) : Complete (segmented t ws) := by
  rw [segmented_eq h]
  exact exhaustive ht hu 1

def segmentCounts (jobs : Queue) (f : Worker → Paths) : ℕ → List ℕ → List ℕ
  | _,[] => []
  | off,w::ws => (slice jobs f off w).length :: segmentCounts jobs f (off+w) ws

theorem counts_eq (jobs : Queue) (f : Worker → Paths) (off : ℕ) (ws : List ℕ) :
    (segmentCounts jobs f off ws).sum = (stitch jobs f off ws).length := by
  induction ws generalizing off with
  | nil => rfl
  | cons w ws ih =>
    rw [segmentCounts,List.sum_cons,stitch,List.length_append,ih]

theorem segmented_obligation {t : ℕ} {ws : List ℕ}
    (ht : 79 ≤ t) (hu : t ≤ 503) (h : ws.sum = (pending t 1).1.length) :
    (∀ T, Target T ↔ T ∈ Data.listed) ↔
    (segmentCounts (pending t 1).1 (work (afterCore t) (pending t 1).2) 0 ws).sum = 643 := by
  rw [counts_eq]
  exact final_iff (segmented_exact ht hu h)

def cachedSegments (t : ℕ) (ws : List ℕ) :=
  let data := pending t 1
  stitch data.1 (work (reuse t (table t)) data.2) 0 ws

theorem cached_eq {t : ℕ} {ws : List ℕ} (h : ws.sum = (pending t 1).1.length) :
    cachedSegments t ws = parallel t 1 := by
  unfold cachedSegments
  rw [reuse_eq]
  exact segmented_eq h

theorem cached_exact {t : ℕ} (ht : 79 ≤ t) (hu : t ≤ 503) {ws : List ℕ}
    (h : ws.sum = (pending t 1).1.length) : Complete (cachedSegments t ws) := by
  rw [cached_eq h]; exact exhaustive ht hu 1

theorem cached_obligation {t : ℕ} (ht : 79 ≤ t) (hu : t ≤ 503) {ws : List ℕ}
    (h : ws.sum = (pending t 1).1.length) :
    (∀ T, Target T ↔ T ∈ Data.listed) ↔ (cachedSegments t ws).length = 643 :=
  final_iff (cached_exact ht hu h)

end Audit.Exec
