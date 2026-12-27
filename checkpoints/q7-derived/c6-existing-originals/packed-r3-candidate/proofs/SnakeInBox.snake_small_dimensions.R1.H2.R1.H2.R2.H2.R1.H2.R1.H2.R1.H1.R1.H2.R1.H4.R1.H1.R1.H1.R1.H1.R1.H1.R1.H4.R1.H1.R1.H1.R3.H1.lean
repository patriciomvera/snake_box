import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3
import Mathlib
namespace LeafLink
def Sat (f : Nat → Bool) (m : Nat):= ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat):= (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k):= by
  obtain ⟨i,h,e⟩:= a
  obtain ⟨j,g,d⟩:= b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
theorem refute {f : Nat → Bool} (h : Sat f 0) : False:= by
  obtain ⟨i,a,_⟩:= h
  simp at a
def Reject (f : Nat → Prop) (x : Nat) : Prop:= if x%2 == 0 then ¬f (x/2) else f (x/2)
def Holds (f : Nat → Prop) (m : Nat) : Prop:= Sat (fun n => @decide (f n) (Classical.propDecidable _)) m
theorem grow {f : Nat → Prop} (x : Nat) {m : Nat} (h : Reject f x → Holds f m) : Holds f (2^x ||| m):= by
  by_cases a : Reject f x
  · obtain ⟨i,t,b⟩:= h a
    exact ⟨i,by simp [Nat.testBit_or,t],b⟩
  refine ⟨x,by simp [Nat.testBit_or],?_⟩
  unfold Reject at a
  split at a
  · rename_i e
    rw [e]
    exact @decide_eq_true (f (x/2)) (Classical.propDecidable _) (Classical.byContradiction a)
  · rename_i e
    have eq:= Bool.eq_false_iff.mpr e
    rw [eq]
    exact @decide_eq_false (f (x/2)) (Classical.propDecidable _) a
theorem R {f : Nat → Prop} {x y : Nat} (a : Holds f x) (b : Holds f y) (k : Nat) : Holds f (merge x y k):= correct a b k
theorem finish {f : Nat → Prop} (h : Holds f 0) : False:= refute h
theorem L2 (f : Nat → Prop) (a0 a1 : Nat) (h : Reject f a0 → Reject f a1 → False) : Holds f (2^a0 ||| (2^a1 ||| (0))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => False.elim (h u0 u1)))
theorem L3 (f : Nat → Prop) (a0 a1 a2 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (0)))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => False.elim (h u0 u1 u2))))
theorem L4 (f : Nat → Prop) (a0 a1 a2 a3 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (0))))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => False.elim (h u0 u1 u2 u3)))))
theorem L5 (f : Nat → Prop) (a0 a1 a2 a3 a4 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (0)))))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => False.elim (h u0 u1 u2 u3 u4))))))
theorem L6 (f : Nat → Prop) (a0 a1 a2 a3 a4 a5 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → Reject f a5 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (2^a5 ||| (0))))))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => grow a5 (fun u5 => False.elim (h u0 u1 u2 u3 u4 u5)))))))
theorem L7 (f : Nat → Prop) (a0 a1 a2 a3 a4 a5 a6 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → Reject f a5 → Reject f a6 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (2^a5 ||| (2^a6 ||| (0)))))))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => grow a5 (fun u5 => grow a6 (fun u6 => False.elim (h u0 u1 u2 u3 u4 u5 u6))))))))
theorem L8 (f : Nat → Prop) (a0 a1 a2 a3 a4 a5 a6 a7 : Nat) (h : Reject f a0 → Reject f a1 → Reject f a2 → Reject f a3 → Reject f a4 → Reject f a5 → Reject f a6 → Reject f a7 → False) : Holds f (2^a0 ||| (2^a1 ||| (2^a2 ||| (2^a3 ||| (2^a4 ||| (2^a5 ||| (2^a6 ||| (2^a7 ||| (0))))))))) :=
  grow a0 (fun u0 => grow a1 (fun u1 => grow a2 (fun u2 => grow a3 (fun u3 => grow a4 (fun u4 => grow a5 (fun u5 => grow a6 (fun u6 => grow a7 (fun u7 => False.elim (h u0 u1 u2 u3 u4 u5 u6 u7)))))))))
end LeafLink

namespace Replay
def Sat (f : Nat → Bool) (m : Nat) := ∃ i, m.testBit i = true ∧ f (i/2) = (i%2 == 0)
def merge (x y k : Nat) := (x ^^^ 2^(2*k)) ||| (y ^^^ 2^(2*k+1))
theorem correct {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) : Sat f (merge x y k) := by
  obtain ⟨i,h,e⟩ := a
  obtain ⟨j,g,d⟩ := b
  by_cases u : 2*k=i
  · by_cases v : 2*k+1=j
    · subst i j
      rw [show 2*k/2=k by omega,show 2*k%2=0 by omega] at e
      rw [show (2*k+1)/2=k by omega,show (2*k+1)%2=1 by omega] at d
      simp_all
    · exact ⟨j,by simp [merge,Nat.testBit_or,Nat.testBit_xor,v,g],d⟩
  · exact ⟨i,by simp [merge,Nat.testBit_or,Nat.testBit_xor,u,h],e⟩
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
def Claims (f : Nat → Bool) : Store → Prop
 | .tip n => Sat f n
 | .fork a b => Claims f a ∧ Claims f b
theorem init {s : Store} {f : Nat → Bool} (h : Claims f s) : Good f s := by
  induction s with
  | tip m => exact fun _ => h
  | fork a b left right =>
    rw [Claims] at h
    intro i
    rw [get]
    split
    · exact left h.1 _
    · exact right h.2 _
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


namespace ReplayFast

private theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
    ∃ j, m.testBit j = true ∧ m ^^^ (m &&& (m - 1)) = 2 ^ j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hodd : m % 2 = 1
    · refine ⟨0, by simp [Nat.testBit_zero, hodd], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 0 := by omega
        simp [Nat.testBit_zero, hodd, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 := by omega
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
        cases (m / 2).testBit k <;> simp
    · have heven : m % 2 = 0 := by omega
      have hk_pos : m / 2 ≠ 0 := by omega
      have hk_lt : m / 2 < m := by omega
      obtain ⟨j, hj_bit, hj_eq⟩ := ih (m / 2) hk_lt hk_pos
      refine ⟨j + 1, by simp [Nat.testBit_succ, hj_bit], ?_⟩
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow]
      cases k with
      | zero =>
        have h0 : (m - 1) % 2 = 1 := by omega
        simp [Nat.testBit_zero, heven, h0]
      | succ k =>
        have hdiv : (m - 1) / 2 = m / 2 - 1 := by omega
        have hk_eq := congrArg (fun v => v.testBit k) hj_eq
        rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow] at hk_eq
        rw [Nat.testBit_succ, Nat.testBit_succ, hdiv, hk_eq]
        simp

def evenMaskSmall (n : Nat) : Nat := (4 ^ n - 1) / 3

private theorem evenMaskSmall_succ (n : Nat) : evenMaskSmall (n + 1) = 1 + 4 * evenMaskSmall n := by
  have hdiv : ∀ t, 3 ∣ (4 ^ t - 1) := by
    intro t
    induction t with
    | zero => exact ⟨0, rfl⟩
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hgk : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
      refine ⟨4 * q + 1, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm]
      omega
  unfold evenMaskSmall
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

private theorem evenMaskSmall_even (n : Nat) : ∀ k, (evenMaskSmall n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMaskSmall] at hk
  | succ n ih =>
    intro k hk
    rw [evenMaskSmall_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMaskSmall n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMaskSmall n) / 2 = 2 * evenMaskSmall n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMaskSmall n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMaskSmall n) / 2 / 2 = evenMaskSmall n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

def evenMask : Nat → Nat
  | 0 => 0
  | n + 1 => evenMaskSmall 64 ||| (evenMask n <<< 128)

private theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at hk
    rcases hk with h1 | h2
    · exact evenMaskSmall_even 64 k h1
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      have := ih (k - 128) h2.2
      omega

private theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Replay.Sat f x) : Replay.Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

def res (mask x y : Nat) : Nat :=
  let m := (x &&& (y >>> 1)) &&& mask
  if m != 0 then
    let p := m ^^^ (m &&& (m - 1))
    (x ^^^ p) ||| (y ^^^ (p * 2))
  else
    let m2 := ((x >>> 1) &&& y) &&& mask
    if m2 != 0 then
      let p := m2 ^^^ (m2 &&& (m2 - 1))
      (y ^^^ p) ||| (x ^^^ (p * 2))
    else
      x ||| y

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Replay.Sat f x) (b : Replay.Sat f y) :
    Replay.Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact Replay.correct a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact Replay.correct b a (j / 2)
    · exact or_sound a

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def get4 : Store4 → Nat → Nat
  | .tip v, _ => v
  | .node a b c d, i =>
    let r := i % 4; let q := i / 4
    if r < 2 then if r == 0 then get4 a q else get4 b q
    else if r == 2 then get4 c q else get4 d q

def put4 : Nat → Store4 → Nat → Nat → Store4
  | 0, _, _, x => .tip x
  | n + 1, .tip v, i, x =>
    let t := Store4.tip v; let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n t q x) t t t else .node t (put4 n t q x) t t
    else
      if r == 2 then .node t t (put4 n t q x) t else .node t t t (put4 n t q x)
  | n + 1, .node a b c d, i, x =>
    let r := i % 4; let q := i / 4
    if r < 2 then
      if r == 0 then .node (put4 n a q x) b c d else .node a (put4 n b q x) c d
    else
      if r == 2 then .node a b (put4 n c q x) d else .node a b c (put4 n d q x)

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Replay.Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Replay.Sat f x) :
    Good4 f (put4 n s i x) := by
  induction n generalizing s i with
  | zero => intro _; exact hx
  | succ n ih =>
    cases s with
    | tip v =>
      have hv : Good4 f (.tip v) := h
      have t := ih hv (i / 4)
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first | exact t (k / 4) | exact hv 0)
    | node a b c d =>
      have ha : Good4 f a := fun j => by
        have := h (4 * j); simpa [get4, show (4 * j) % 4 = 0 by omega, show (4 * j) / 4 = j by omega] using this
      have hb : Good4 f b := fun j => by
        have := h (4 * j + 1); simpa [get4, show (4 * j + 1) % 4 = 1 by omega, show (4 * j + 1) / 4 = j by omega] using this
      have hc : Good4 f c := fun j => by
        have := h (4 * j + 2); simpa [get4, show (4 * j + 2) % 4 = 2 by omega, show (4 * j + 2) / 4 = j by omega] using this
      have hd : Good4 f d := fun j => by
        have := h (4 * j + 3); simpa [get4, show (4 * j + 3) % 4 = 3 by omega, show (4 * j + 3) / 4 = j by omega] using this
      intro k; simp only [put4]
      split <;> split <;> (rw [get4]; split <;> split <;> first
        | exact ih ha (i / 4) (k / 4) | exact ih hb (i / 4) (k / 4)
        | exact ih hc (i / 4) (k / 4) | exact ih hd (i / 4) (k / 4)
        | exact ha (k / 4) | exact hb (k / 4) | exact hc (k / 4) | exact hd (k / 4))

def fromStore2 : Replay.Store → Store4
  | .tip v => .tip v
  | .fork (.tip v) (.tip w) => .node (.tip v) (.tip w) (.tip v) (.tip w)
  | .fork (.tip v) (.fork b d) => .node (.tip v) (fromStore2 b) (.tip v) (fromStore2 d)
  | .fork (.fork a c) (.tip w) => .node (fromStore2 a) (.tip w) (fromStore2 c) (.tip w)
  | .fork (.fork a c) (.fork b d) => .node (fromStore2 a) (fromStore2 b) (fromStore2 c) (fromStore2 d)

theorem get4_fromStore2 (s : Replay.Store) : ∀ i, get4 (fromStore2 s) i = Replay.get s i := by
  match s with
  | .tip v => intro i; rfl
  | .fork (.tip v) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.tip v) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have ihb := get4_fromStore2 b (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have : i % 2 = 0 := by omega
      simp [h0, this]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have : i % 2 = 0 := by omega
          simp [h2, this]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]
  | .fork (.fork a c) (.tip w) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have : i % 2 = 1 := by omega
        simp [h1, this]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have : i % 2 = 1 := by omega
          simp [h3, this]
  | .fork (.fork a c) (.fork b d) =>
    intro i; simp only [fromStore2, get4, Replay.get]
    have iha := get4_fromStore2 a (i / 4)
    have ihb := get4_fromStore2 b (i / 4)
    have ihc := get4_fromStore2 c (i / 4)
    have ihd := get4_fromStore2 d (i / 4)
    by_cases h0 : i % 4 = 0
    · have h2 : i % 2 = 0 := by omega
      have h3 : (i / 2) % 2 = 0 := by omega
      have h4 : (i / 2) / 2 = i / 4 := by omega
      simp [h0, h2, h3, h4, iha]
    · by_cases h1 : i % 4 = 1
      · have h2 : i % 2 = 1 := by omega
        have h3 : (i / 2) % 2 = 0 := by omega
        have h4 : (i / 2) / 2 = i / 4 := by omega
        simp [h1, h2, h3, h4, ihb]
      · by_cases h2 : i % 4 = 2
        · have h3 : i % 2 = 0 := by omega
          have h4 : (i / 2) % 2 = 1 := by omega
          have h5 : (i / 2) / 2 = i / 4 := by omega
          simp [h2, h3, h4, h5, ihc]
        · have h3 : i % 4 = 3 := by omega
          have h4 : i % 2 = 1 := by omega
          have h5 : (i / 2) % 2 = 1 := by omega
          have h6 : (i / 2) / 2 = i / 4 := by omega
          simp [h3, h4, h5, h6, ihd]

theorem good4_fromStore2 {f : Nat → Bool} {s : Replay.Store} (h : Replay.Good f s) :
    Good4 f (fromStore2 s) := fun i => by rw [get4_fromStore2]; exact h i

inductive Prog where
  | w4 : Nat → Nat → Nat → Nat → Prog
  | seq : Prog → Prog → Prog

def stepTok (depth : Nat) (mask : Nat) (st : Store4 × Nat) (tok : Nat) : Store4 × Nat :=
  let tag := tok &&& 3
  let slot := tok >>> 2
  if tag == 0 then st
  else if tag == 1 then (st.1, get4 st.1 slot)
  else if tag == 2 then (st.1, res mask st.2 (get4 st.1 slot))
  else (put4 depth st.1 slot st.2, st.2)

def stepWord (depth : Nat) (mask : Nat) (st : Store4 × Nat) (w : Nat) : Store4 × Nat :=
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Replay.Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Replay.Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Replay.Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Replay.Sat f (runProg depth (evenMask n) st p).2 := by
  induction p generalizing st with
  | w4 a b c d =>
    unfold runProg; dsimp only
    have h1 := stepWord_sound depth n hs ha a
    have h2 := stepWord_sound depth n h1.1 h1.2 b
    have h3 := stepWord_sound depth n h2.1 h2.2 c
    exact stepWord_sound depth n h3.1 h3.2 d
  | seq p q ihp ihq =>
    unfold runProg
    have h1 := ihp hs ha
    exact ihq h1.1 h1.2

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Replay.Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast
namespace C6PackedCovered
open LeafLink
private def evens : List Nat → List Nat
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evens t
private def mkStore : Nat → List Nat → Replay.Store
  | 0, xs => .tip (Replay.readBits 16 (xs.headD 0))
  | _+1, [] => .tip 0
  | _+1, [a] => .tip (Replay.readBits 16 a)
  | d+1, a::b::t => .fork (mkStore d (evens (a::b::t))) (mkStore d (evens (b::t)))
private def oldStore1 : Replay.Store := mkStore 7 [0x2680d,0x4680d,0x13c1780f,0x4780f,0x1540c815,0x2542a815,0xae0dc0c817,0x12e0dc0c817,0x4604c0580700640b014,0x14825,0x52825,0x14e0dc17827,0x2581b01200c,0xe41b819,0xaa13424845,0xae13c24847,0xa40c80d016024844,0xa40c80d016024846,0xa40c80b012423044,0xa4919,0x5306606c0b81342200c,0xa6949,0xa70ce0bc13c2300e,0xa7949,0xb215c2a819,0xb215424819,0x1b21642a819,0x1ba1742a84d,0x1a424829,0x3a434849,0x3a434829,0x3684d,0x7686d,0x5c036068,0xb8919,0xb892d,0xb8949,0xb894d,0x2a44c889,0x3244c889,0x46889,0x6888d,0x68889,0x3504a814,0x1ae2dc4c897,0xb613c2604b816,0xd813225044018,0x6d09e,0x4f897,0x6f89f,0x52824,0x16c2b853826,0xe815229044028,0xe815229844028,0xe815229852028,0x2bc5382f,0x2dc4b837,0x5b8af,0x5b89f,0x5789f,0xe81b032444048,0xd81a032444048,0xe81b034064848,0xec1a03344604c,0xdc1a03344604c,0xec1b83406684c,0x3b46e8cd,0xee1a033c4704e,0x688cf,0x688cd,0x688c9,0x1ba3544a855,0x1ea3544a855,0xf41b83606a854,0xf61b035c4b056,0xde1b035c4b056,0x6c8d7,0x6c8d5,0x6c8c9,0x6c899,0x37c6e8db,0x3ec6f8db,0x6e8db,0x6e8d5,0x6e8cd,0x6e85d,0x37c6d8d7,0x37c6d8cf,0x37c6d85f,0x37c6b89f,0x37c6789f,0x3706c0d0,0x3786c0d0,0x3786e0d0,0x3786e0d8,0x3a4648a9,0x3a464869,0x3a454869,0x1d232054068,0x3b46606c,0x778ce,0x7a8d5,0x3dc6b8b7,0x1f43d0760dc,0x4c018,0x54028,0x5702e,0x5b036,0x64048,0x6604c,0x6704e,0x6a054,0x6b056]
private def oldProg1 : ReplayFast.Prog := (.seq (ReplayFast.packedGroup 4 0x414085810d01da027c07780ff006203d407480fd020a036c00e80e3000200fc02580470092041c072810300aa03c407c80ea81e3023404480f101b9038e07180f30085038e02180d301f2013403440ff81c2033402c809481db027c07680ef006603d2076c0ed01f203cc069804d01fe01bc07d40ff80d6034a076c09f01ea03b407e80fe81db027c077810501b6039c01f808d0086040c025801d000200fc083410d81aa027c08680f901da00e4069804d01d201a2086c10d01de027c07a803301c603dc08780af016a017a087c077011a03f406e80ff01e20384056805e81c703bc04f80f5003a00cc071808d0116039c01580bd007e000401b802881c7027c05c410d820a036a085c0ef01ee042c02080c68217015402e810b021a03bc04780e2821b043404880cf00c6028c02f410d814e02f2085c0e301dd042607c803901d9041e05480ab0051041604580a9016d040e04f80b68203029402f40ff8092010a07ec041007e036c05480db0116020a07dc0d701aa005c03340ed81b2027407640f98076030406c40f7816e02e4050806300bd03d606c804f011a01ea079c039007a03b2078c0d9003e008a077c0df014e037c04d80cb012503b606c807900aa01f2075c06901a503a600a806481cf007401040e580260062071c00b00ad) (.seq (ReplayFast.packedGroup 3 0x3f4074810501a203bc08080f700a60154046810d01b2000401980eb01fa0392075c0eb01f2010c02480ef01ce0362086c0db0116020207bc10100be03dc04480af017503de06480dd01fa03a408280d101de03dc05d80350132027405880e101b2007c08680d901ba03bc00e8025004e00bc085802d01ae001c076800500e60352076c08701b9043608680f9018a02fc06180430092008a086c0fd021a03b406d805500a20202076c00301ca03aa086c0db00fe021404040e58212039402380428217041406880ef02160184007807100b5042e08580090062006c00680108217038404c8097015a02cc02f4105813e) (ReplayFast.packedGroup 0 0x7480fd020a01d403b80d701f6042c022804301f2042403680d2820b)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem oldCert1 : (ReplayFast.runProg 4 (ReplayFast.evenMask 3) (ReplayFast.fromStore2 oldStore1, ReplayFast.get4 (ReplayFast.fromStore2 oldStore1) 0) oldProg1).2 = 0 := by decide +kernel
private def oldStore2 : Replay.Store := mkStore 8 [0x40803004,0xb40e80d,0x1341680d,0x8800c,0xe815,0xa805,0xf817,0xb807,0x1b817,0x8c014,0x8c016,0x8c911,0x1d81d,0x1d81f,0x2d83b,0x11a0b40e80f01c,0x4f81f,0xdc14827,0xdc13807,0x19c1b827,0x29c1b827,0xec1682b,0x1ac1682b,0x97026,0x9702a,0x97919,0x32845,0x22805,0x52064044,0xa4919,0x14a0d41682604b,0xa591b,0xa705e,0xa704a,0xa7919,0x39853,0x1561ac1d829016,0xab919,0x2f85b,0x33865,0x35865,0x39865,0x35867,0x39867,0x3986b,0x1620e41a833064,0xb1903,0x1ac2582b,0x1dc39837,0x32454889,0x4f89d,0x5d89d,0x5d89f,0x1b42e84f09c,0x2d853826,0x15229844028,0x5e8bb,0x5e8ad,0x5e89d,0x5f8b7,0x5f0bc,0x6c8d7,0x3ec6e8db,0x3ec6f8db,0x6f8db,0x6f85f,0x6f0d8,0x6f0dc,0x7b8b7,0x1f43d86f0be,0x54028,0x5602c,0x5b036,0x102004,0x295205,0x103006,0x150295a07,0x2ab541,0x2b5557,0x2c056b,0x2ca581,0x8704e01c,0x2d4595,0x16aacaa1d,0x8784f01e,0x2de5a9,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x2e95bd,0x2ea5bf,0x2eb5c1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3075fb,0x3085fd,0x3095ff,0x31160f,0x312611,0x313613,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x33064d,0x33164f,0x33a661,0x33b663,0x344675,0x345677,0x34e689,0x34f68b,0x35869d,0x35969f,0x3626b1,0x3636b3,0x36c6c5,0x36d6c7,0x9686d05a,0x3776db,0x1bbb6ca5b,0x3816ef,0x132064,0x38b703,0x1c6381a65,0x133066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x13506a,0x3a172f,0x1d0b96a6b,0x397a6b,0x3ab743,0x139072,0x3aba73]
private def oldProg2 : ReplayFast.Prog := (.seq (ReplayFast.packedGroup 4 0x3400a41258016049409f8103026e04d40998131028201a4032812f024604e2097c12f019a04b40958127027204ec094801900d204f20a0c13f020604dc09a8133026203740a080d5019d05060a080c9018505060a080bd016d05060a0813b0286019c0914143825e0334096812b0286019c09c4143825e0334096812b024e04ec094801b0279050605480a30162029a092c00f0142027c092809d013504960928099012d049604a8092824302440908091005201b2090c121002200cc01d8045009600c40178125004600ba092c043024a017c0138025011a0504031806e828301ec01c8141008e01840244141806e00d402d805d000104960428083008104860088014824704ac091812d024203340928141003a03f408080f88283035c06f80d2824b03d4078412181da03a2091c0e501c104fe083813f0246015402c81210216041408a8124827f041c091813f0282015c09041418226041408b810d021104fe089810b020a0464092413d827a035c06d80d0827b02fc06580c4827702a405780a48273028c05680a6826f03fc07d413581ee03ca099c0ef01d504c607380e2825f0364069412d818e0302095c0bb016904a605c80b2824f02ac052412582220422091c04f00a2014c0858113023a043c08b811f0235048608d811f0239) (.seq (ReplayFast.packedGroup 1 0x1cc0198045026e008404780310082010c0028003005600b4026801f007e00f209bc017000d04fe038807500d5049609280090025049600a8013024a) (ReplayFast.packedGroup 0 0x242022403b81250102022c03e807f010d049603c8125027e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem oldCert2 : (ReplayFast.runProg 4 (ReplayFast.evenMask 15) (ReplayFast.fromStore2 oldStore2, ReplayFast.get4 (ReplayFast.fromStore2 oldStore2) 0) oldProg2).2 = 0 := by decide +kernel
private def oldStore3 : Replay.Store := mkStore 7 [0x2782f,0x2d83b,0x14825,0x12805,0x1501a014824,0x36024,0x1fc1f82f,0x4003e,0x24845,0x2e845,0xae13c24847,0xae12423807,0x1901a024844,0x19012423044,0xd012423044,0x1981b02e044,0x3085d,0x2e81d,0xc217c2b84f,0x1be1842f857,0x1be1842f84f,0x1c02003085c,0x1c01842f05c,0x33865,0x35865,0x39865,0x35867,0x39867,0x3986b,0x2043f861,0x68889,0xe81b032444048,0xe81b034064848,0x1dc3786784e,0x1dc3406784e,0x688cf,0x708d1,0xf61bc3606b856,0x3846c8d7,0x3846c8c9,0x3846e85d,0x1fe3846f8d7,0x1fe3846f8cf,0x1fe37c6b8cf,0xe11b836068060,0x748c9,0x748a9,0x74869,0x768cd,0x7686d,0x3fc778cf,0x3fc778af,0x3bc678af,0x3b0740d0,0x3b8740d0,0x3fc7b8d7,0x3d0740d8,0x7a8ed,0xff1ec3b86f07e,0x54028,0x5702e,0x64048,0x6704e,0x6b056,0x70060,0x7f07e,0x102004,0x295205,0x103006,0x150295a07,0x2ab541,0x2b5557,0x2c056b,0x2ca581,0x10e01c,0x16aacaa1d,0x2df5ab,0x2ea5bf,0x2f45d5,0x2fe5e9,0x3085fd,0x312611,0x31c625,0x11d03a,0x326639,0x193b1ca3b,0x33064d,0x33164f,0x33a661,0x33b663,0x344675,0x345677,0x34e689,0x34f68b,0x35869d,0x35969f,0x3626b1,0x3636b3,0x36c6c5,0x36d6c7,0x12d05a,0x3776db,0x1bbb6ca5b,0x3816ef,0x132064,0x38b703,0x1c6381a65,0x133066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x13506a,0x3a172f,0x1d0b96a6b,0x397a6b,0x3ab743,0x139072,0x3aba73]
private def oldProg3 : ReplayFast.Prog := (.seq (ReplayFast.packedGroup 4 0xe407780d701a2038408040f581a603c407a8109006e03ba084c0df01a2038c06c80d481eb037c06b80d101ca040207cc0cf0196031c06180bf017602dc05980af012a025c04c809b013a027c05080a3014a02a405580ad016202d405c80bd0182031406680c90006029a07dc0170126024407d808f011903ee07d808b011103ee043808481ef01c4039806a82070124035410b8102042c01d8021020600b407b80fb005201fc03780f900e903de01080f700fa015c07a40f781ee03ec03f41038102020c010803b0055042e085810302120434010804901da013c082410d8212040c0248105009e0434083807b00b603ca086c05b00d5042e041810301ee042c08680f700be03e4024806c821b03f407f8011002a0072085c07f009a01fc037805300950426081805f01fe04240248013004203b4026804f00fe003c00680790216005400d410b80fa01a403e804700890426081805f009201ac07f810780c2018c008801e820b01ec008801882070204010802b0101040606e80d481ff01ec02780f300f503f602e8077000a002207bc07d00aa03da07dc02b005a00ec012802701ee020a07cc067000201e207bc07d01eb019402140f3807e00f402040f1805e00c401980d701be03a406d80e301d6039a077c0e701d603a2076c05100b1) (ReplayFast.packedGroup 1 0x216017c07e410b8216012408180ff01ee018c0838011009a013c0058023003601fc00380fb01f2034c07a80f1006a))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem oldCert3 : (ReplayFast.runProg 4 (ReplayFast.evenMask 15) (ReplayFast.fromStore2 oldStore3, ReplayFast.get4 (ReplayFast.fromStore2 oldStore3) 0) oldProg3).2 = 0 := by decide +kernel
private def oldStore4 : Replay.Store := mkStore 7 [0xe815,0xa805,0x1a815,0xf817,0xb807,0x1b817,0x1c014,0x1c016,0x1d81d,0x1d81f,0x2d83b,0x1c837,0x1c835,0x33865,0x35865,0x39865,0x35867,0x39867,0x3986b,0x3c839,0x3c861,0x4f89d,0x5d89d,0x5d89f,0x5089f,0x5089d,0x6e8db,0x6f8db,0x1bc37050060,0x7a8b5,0x7b8b7,0x3d87a078,0x5a034,0x5b036,0x102004,0x295205,0x103006,0x150295a07,0x2ab541,0x2b5557,0x2c056b,0x2ca581,0x8704e01c,0x2d4595,0x16aacaa1d,0x8784f01e,0x2de5a9,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x2e95bd,0x2ea5bf,0x2eb5c1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3075fb,0x3085fd,0x3095ff,0x31160f,0x312611,0x313613,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x33064d,0x33164f,0x33a661,0x33b663,0x344675,0x345677,0x34e689,0x34f68b,0x35869d,0x35969f,0x3626b1,0x3636b3,0x36c6c5,0x36d6c7,0x9686d05a,0x3776db,0x1bbb6ca5b,0x3816ef,0x132064,0x38b703,0x1c6381a65,0x133066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x13506a,0x3a172f,0x1d0b96a6b,0x397a6b,0x3ab743,0x139072,0x3aba73]
private def oldProg4 : ReplayFast.Prog := (.seq (ReplayFast.packedGroup 4 0x34e06980170016003a069c041008600ec06980270052035c019803101fe02d407780ed01d603a404780e501c6037c07d800d001e000c07c80f501f9035e06b8035006e00e206bc0fb001e003407c800301fa03fc05a80ef01da03ac07480d7005e00ac07380d501e1039e073807f01c2037406c80f101e6036c008802f01ed035e07f80b501de03b407580e9011e039407180df01ea03cc06b802d01a9035e073807f01c2037406b802d01e1035e073807f01c2037406c80f301b6004c07b40d3807a00fa06ac0dd01aa0384069807f01ae040400a80af016602aa080c0890122021206bc0a70145034e04f809a81ab025c04940ff817203fc06a8021004a034c05e80b7018e035a07fc0b901aa03fc080802301a5040606280b7019202fc05d40ff818a02f405b80cb01ad03f6004805300a203f4027804c81fb03f4025804881fb011c02240fb8002003207cc007001d03de07b8089011a020a07bc07100fa01da07ac05b00aa018c02c40f380b6018402b40f180aa017c02c40ef816202b2076c0a9014903ae050809c81d3026404a40e781160212072c0870101038e03d807481c301e403940df80de01a206ec06d00cd036e035806481b3017402b40d7818602ea06ac01b003a007c05e80c5019e030406480d10199034e06680d1019d) (ReplayFast.packedGroup 0 0x34c00c80050019))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem oldCert4 : (ReplayFast.runProg 4 (ReplayFast.evenMask 15) (ReplayFast.fromStore2 oldStore4, ReplayFast.get4 (ReplayFast.fromStore2 oldStore4) 0) oldProg4).2 = 0 := by decide +kernel
private def oldStore5 : Replay.Store := mkStore 7 [0x2680d,0x2780f,0x1540c815,0x2542a815,0x15c0c817,0x4604c0580700640b014,0x52825,0x14827,0x53827,0x940a80d00e014826,0x25c1b81300e,0x97919,0x97929,0x1c829,0x1c819,0xe414819,0x1e41c829,0xaa13424845,0x520640680b014024844,0xa4929,0x2983303605c0a01342200c,0xa6949,0x14426849,0x18428849,0x1c428849,0xb215c2a819,0xc21642a849,0xf21642a849,0xc21742a84d,0x1ba1842e855,0xe21a424829,0xf21a424829,0x3a438869,0x1c43684d,0x3886f,0x3784f,0x7786f,0x7b877,0x2a44c889,0x3244c889,0x3504a814,0xd813225044018,0x52824,0x53826,0xe815229044028,0xe815229844028,0xe815229852028,0x1b032444048,0x1d036064848,0x1d036064888,0x1d83706684c,0x6784e,0x770cf,0xf41b83606a854,0x3606b856,0x6c8d7,0x6c8d5,0x6c8c9,0x6c899,0x6e8d5,0x6e8cd,0x6c060,0x748c9,0x748a9,0x74869,0x768cd,0x3bc6706e,0x3b074070,0x3b874070,0x7a8d5,0x3dc6b076,0x1e83a06c078,0x1ec3a06c078,0x7a8ed,0x6b8a913215c14819,0x6b8cf13215c27819,0x1321e430819,0x19a1c43084d,0x1aa1c430855,0x1aa1e430855,0x4c018,0x54028,0x64048,0x6604c,0x6704e,0x6a054,0x6b056]
private def oldProg5 : ReplayFast.Prog := (ReplayFast.packedGroup 4 0x16202dc05980b5008e005c05d800f0006005205dc0a300fe017205ac0b500ea02ec05c80c9006a01ea064c07500f6032406080bc819301d405d80bd019200c405d40c9819202e404e80c7017200ec01c80a701060192063c0c7017e008c04d8053015e00ac06140af8086000401440b5814202e405a800500660074004800a816b02b4037806c817b031c03a80bb017a02d403a807b017201d405d8037019200bc057807501660312057c09f018e02fc0118053009a030c0518027004202ba05ac0b5009e01f403140b5817201ec05a8035010201fc0658027003602ba065c02d0046009205ac075011e024c04340bd81460134059807f00b503260648075013201ea064c0c9017a02d403f80ca816b02f406480750122032c02580b300ea013405a808d012a01b2065c0b70146000c00f800f0026006400a40c98182020403a80c90092011404440c981660314048804b011a01b404480b7012e0212063c0a70106029c03c8065014d031605d8081007e028c02680b48187013c012804f0149030602080c1007a028c02680b100b10306052807300c2029205fc0b9000e014205ec049008e01a405440bb814a013c02f40b9815601dc0558071011601aa05bc067015102d602d80a28167004402b40b1801a0152057c00f0025)
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem oldCert5 : (ReplayFast.runProg 4 (ReplayFast.evenMask 3) (ReplayFast.fromStore2 oldStore5, ReplayFast.get4 (ReplayFast.fromStore2 oldStore5) 0) oldProg5).2 = 0 := by decide +kernel
private def oldStore6 : Replay.Store := mkStore 9 [0x40803004,0x5c07807,0xa40c809,0x1240c809,0x12414809,0x44809,0x1680d,0x4680d,0xbc07807,0xbc0f80f,0x13c1780f,0x4780f,0x7809,0x1880d,0x10809,0x8803004003806008,0xaa0740c815,0xaa0640a805,0xaa0d40c815,0x12a1540c815,0x12a1541a815,0xae07c0c817,0x6e0640b807,0xae0dc0c817,0x12e15c1b817,0x13225c0c817,0x4604c0380400640a008,0x4604c0380400640b008,0x4604c0380320580a008,0x4604c0380400640b014,0x8c911,0x11a0b40e80f01c,0x4e81d,0x6d85b,0x8d903,0x7c0b80f,0x840f819,0x840e819,0x10410819,0x18410819,0x18420821,0x6a0b414825,0x14a0d414825,0x6a0b412805,0x14a0d416825,0x6e0bc14827,0x14e0dc17827,0x2502a0340380600a412008,0x2502a0340380600a413008,0x760bc1682b,0x2582b03603c0600b41200c,0x2582b03603c0600b41500c,0x96919,0x25c2b83703e0600bc1300e,0xc417829,0x1041882f,0xc416829,0x1041882d,0x1c41882d,0x10418829,0x1c418829,0x1c420831,0x26c2d83b03e0700dc13016,0x9b92f,0x720dc1a829,0x720dc1a819,0x820e41b829,0x820e41b819,0xf21041c837,0x820e41a829,0x820e41a819,0x720d414819,0xf20e41a829,0xf20e41a819,0x820e414819,0x1ec1e83b,0x820f41d82d,0x820f41a82d,0xfa1041e835,0x2782f03e03d0740d01601c,0x2f42083d,0x9e903,0x1041f837,0x1041f82f,0xfc1b82f,0x2fc1f82f,0x2fc2083f,0x1041f83d,0x1041f839,0x1041e839,0x2042083d,0x20420839,0x20420831,0x2802002083e0780e018020,0xa0919,0xa0929,0x15424845,0x1742a845,0xae13c24847,0xa40c80d012422008,0xa40c80d012423008,0xa40c809211822008,0xa4911,0xa4919,0xa4929,0xa492d,0xa4941,0x14a0d41682704b,0xa591b,0xa60cc0d81702200c,0xa60cc0d81282200c,0xa6911,0xa6919,0xa6929,0xa692d,0xa6941,0xa6949,0x5386706e0bc13c2300e,0xa7949,0x5506a0740b815422014,0xaa919,0xaa949,0xaa94d,0x1dc2f857,0x1ec2f85b,0x1742d855,0x1842e855,0x1f42e855,0x1742a81d,0x3742e855,0x1842f857,0x1842f84f,0x37c3085f,0x17c2b84f,0x37c2f857,0x37c2f84f,0x37c3085f,0xb00800c21782e020,0xb0949,0xf21c434849,0xf21c434829,0x1d21e438869,0xe21a424829,0x1d21c434829,0xf21a424829,0x3a438869,0x1c43682d,0x3b43886d,0x1c43784f,0x1c43782f,0x3bc3886f,0x3bc3782f,0x2043886f,0x2043886d,0x20438869,0x5c0400710dc1b034030,0xb892d,0xb8949,0xfa1d42a835,0x1e43b857,0x3dc3b857,0x3dc3b837,0x1ee1dc2b837,0x1e43b869,0x1e43a869,0x2043c869,0x1e434839,0x3ec3d86b,0x3ec3d83b,0x1f43d83d,0x1ec3b85f,0xbf0800ec1b82f03e,0xbf0800f41b82f03e,0xbf0800f41d83703e,0xbf911,0xbf919,0xbf92d,0xbf941,0xbf949,0xbf94d,0xbf961,0x2043e841,0x2043c841,0x20438861,0x20438841,0x20430841,0x2a44c889,0x3244c889,0x32454889,0xc815026044808,0xcc1582704680c,0x33c5788f,0x47889,0x23846088,0x16a2644a815,0xd41682704a814,0xd41382604a814,0xb41382604a814,0x1ae2dc4c897,0x16e2644b817,0x1ae2644b817,0x1ac2d84b816,0xd813225044018,0xd813225844018,0x5d89d,0x3685d09c,0x2f44e895,0x3744e895,0x2f44e88d,0x3745e89d,0x16a2b4548a5,0x16a2a452825,0x1682b052824,0x1682a052824,0x16e2bc548a7,0x15e2a453827,0x16e2a453827,0x16c2b853826,0x15229c52889,0xe815229044028,0xe815229844028,0xe815229852028,0x17a2b45288d,0x760bc15a2a85202c,0x1de2fc578a7,0x17e2bc5382f,0x1de2bc5388f,0x770be15e2984702e,0x1762dc5a8b3,0x17a2d452895,0x7a0bc16a2c84a034,0x7a0bc16a2c852034,0x1ee2fc5b8b3,0x17e2dc53897,0x1ee2fc5b8a7,0x17e2dc4b837,0x1ee2fc5b837,0x1ee2dc53897,0x2fc5e8bb,0x2fc5d8ab,0x3ec5f8bb,0x2f45d8b5,0x2f45d8ad,0x5e8bb,0x2f45d8b5,0x2f45a89d,0x5e8b5,0x5e8ad,0x5e89d,0x5e83d,0x2fc5d8b7,0x2fc5d8af,0x2fc5b8af,0x2fc5b83f,0x2fc5783f,0xbf1742d85703e,0x2fc5e841,0x5e040,0x5f040,0x5f0bc,0x1d032444048,0x1b032444048,0x1d036064848,0x1d036064888,0x1da3746688d,0x1dc33c4704e,0x1bc33c4704e,0x1dc3786784e,0x1ba3544a855,0xf41b83606a854,0xf41b83606a894,0x1ee37c6b897,0xf61b035c4b056,0xde1b035c4b056,0xf61bc3606b856,0x37c6c8d7,0x3dc6c8d7,0x6c8d7,0x6c8d5,0x3646a899,0x6c8c9,0x6c899,0x36464899,0x37c6e8db,0x3ec6f8db,0xfa1bc3706d85a,0x6e8db,0x6e8d5,0x6e8cd,0x6e89d,0x6e85d,0x37c6d8d7,0x37c6d8cf,0x37c6d85f,0x37c6b8cf,0x37c6b85f,0x37c6785f,0xdf1b43586705e,0x37c6c861,0x3706c060,0x3786c060,0x3786e060,0x1bc3706c060,0x3786e0d8,0x748c9,0x748a9,0x74869,0x3a4648a9,0x3a454869,0x3a4648a9,0x768cd,0x768ad,0x7686d,0x3bc678af,0x3bc5786f,0x1de3385706e,0x3bc768e9,0x3bc76871,0x3b074070,0x3b874070,0x3b876070,0x3b8760e8,0x7a8d5,0x7a8b5,0x7a875,0x3dc6b8b7,0x3dc6b877,0x1ee3585b076,0x3dc7a8e9,0x1e83a06c078,0x1ec3a06c078,0x1ec3d06c078,0x1ec3d074078,0x1f63685d07a,0x3ec7a8bd,0x3ec768bd,0x3d4768dd,0x3d4768bd,0x3d46e8bd,0x3b46e8bd,0xf41d83705e07c,0xfa1d83705e07c,0xfa1e83705e07c,0xfa1e83b05e07c,0xa913210414819,0xaf13210417819,0xc913212420819,0x19a26420819,0xcf13213c20819,0xd713215c20819,0x13218420819,0x1321c420819,0x1321e420819,0xc913218424819,0x1321c430819,0x1321e430819,0xfb14a1ec20825,0x1521e420829,0x16a1c420835,0x19218424841,0x1921c424841,0x1921f424841,0x33438841,0x3343e841,0xfb19e1ec27841,0x1aa1842a841,0x1aa1c42a841,0x1aa1f42a841,0x1ba1c42e841,0x1be1c42f841,0x1c430841,0x1ee1dc30841,0x1e430841,0x1f430841,0x1ea1d438841,0x1ee1dc38841,0x1e438841,0x1f61ec38841,0x1f438841,0x33438861,0x1aa1c430855,0x1aa1e430855,0x4c018,0x54028,0x5602c,0x5702e,0x5a034,0x5b036,0x64048,0x6704e,0x6a054,0x6b056,0x1ac3382b04e]
private def oldProg6 : ReplayFast.Prog := (.seq (.seq (ReplayFast.packedGroup 6 0xbac198811502260414088837306de0d4413c81e105220aba1a8c225061d0dbe082810702120d7c0ff830f031a088a1d2c257074e08f41d2834886d70814103833d03da0ee40608301060a0994131836b05fe034400480c686d70bfc004808b06d50db61db83bb04660a4c13e82a104ae05cc13f8367077608cc14a83c1070a0db402882e7063604140888107061e0dbc111835f06a60c1c1ab837b0606060400b835100de021402d837d00fe01aa1bec0a900b601f21b6c27d077608cc1b68292876f08cc1b283af00120eec1b0835d04060edc197831d064607cc1328263060a0c041988071001a014c06880d300ca017c138808105020c1c1b381f904ee0e041c8825e86930cb41a38307060602141a443af84660ef417f817504c60ebc0dc819706fa0e721d7c26304fd0e8e1e083a3051a055a1d1c3c1061e0504147815703f20e8c181431b822605a40ab43bb84660eec12b8259046e0dc411983bb074e095c12c8237063608cc1b283bd06ba09941d78121077e09fc1be82ff036a065c0ca839d062a08641cd820686370d741b28361065a0d1c1ab831b07320e9218dc307078208cc1b2830303fe0d5c197839901120d240ba82cb06350eee1ae823306ca0ef41dd823306ca0ef41ae8265075e04841df827f06fa0bfc0da8197032a0c541ce8205040e0b6c1cd43bb85d20bec18e8323075603041828301032a002c0ba83a105fe0344048836a873b074c1ce43bf84ca04841a6817505fd0e66005800906360bfa1e0c0ab03fa0c0a18ac35d0052061418243bd877a0c5411983c105660e641c343c187820efc1ab83bb02ea0ac418d43bb84660d9415a8315077e0c1c04383bd06b60d741d2834887830efc183831501520f021dec3bf060e0c54054823304ca0ef418a83bf046609941dd811d023e0d2a1ddc2ff02ea0d441ab82b3038608121dec3bd04660efc1dd832106ad0eee1d78364877b0c841d1829504fe050c13b828f077a0af41e043bd849a09621e0c205065e07fa18ac303062a0c84181431587320c541e0823306ca0e1c12b816d056a08dc1d38347040e0cf40f682a506020ef414943c186ba08cc1cc83650182001c1df830707820e641dd43c1870e095c05282b5056e040c19880d50782006c03b833505fe09c4131827c87830c1c043804d017602841038243047a0d1a18ac23304b20e661ae80fd057a080c197823306ca001c1cc82c306290e661ae82c707320424198804f022a044c0b783b7064607b41de830087330e0412f432186420b141dd4321877e0c1c1328321046609941a58121052608cc13e836d057a0a8412b432185fe05d40dc8321036e08cc1cc82bd04fe0e74102439984ae09fc1ce81c504fa081c0c1800f042206840de817c876f08cc149836d04f90efe1df83b7057a080a1dfc233076e095c1d38207047a0cb21ddc233057e0e1a1dbc233076e0d941dd83bf04660afc0b78386877f0d840f781ed06020ef41dc43bb876e08cc1dd8257077e09941cc43bf84660edc1dd8257073208cc1b283bb070e0ad4050804d04ae096411b81a306de0efc0868258877f0d6c13182ff00ee02541df83c1014e02ac10243c1817602fc06a83c105fe0ca41e181e303d6066a1e1c1e5060a0e5418043c186160c2406280c8877f08cc1b782bb06060d7c15c8252877b0c141ad835d04ca098c1da82fe87770af41198361009e0d941b78105070a044c0b4835b040a0c4c0fd8303077609941de813f02820a521dec3a302ad0eee1ae811506610ee614982a304f90ede11982c1058e0e1a1dac3a507290ece091811d06ed0ec608e811f061208d41a543af84ca04841d6c2ff02ea0d421d5c37f04050ea60f68343050e073c0e88206874f090c12b43a581a20cc21d1c12f025609fa1d0c00b02ee031c0bb8308873f09b413e439d838206ca1cdc19d0396061a1ccc2a505250e5e0f6828705510e56002808f06d50e4e092800d01b50e46124833304050e3e025802100690e3603c831887170094041802f0072007401d43898492096a1c3c20304b2095c19781a3046e066a1c2c0fd06b90cde046833687070cc41844381847a090c0cd437f83da0c141ae802903e207b40c3437d85fe0c840d8830686f700cc1bd819100620c3a1bdc307031e0bf21bcc15d003d0d5e1ab830686ef0c24118834a86eb08c40bc826b041d0dce084810706890dc6199820686df0c3c145818d04410db6151820286d7014c038805e86d307041ab436784ea04bc1814355825204ac096830b06aa0c0a1b2c31506110d8e08b811906120bfc0bc8117023608221b0c17704c2083a1afc30b04e60d54185435d861a08fc186822d050a086a1adc00b000e001417f83598612099c1044357860601740d9435582fe084a1a9c21506150d460dc82fe869f0c24130820c869b06dc17f434b841a0c221a4c2ff00da016c030434783ee066a1a2c21706150d0e1438298868301ec0b880ba867f00fc0228000867b07bc103433b86020c1402c81a88673013c19bc02500690cd606380e901b50cce0f381f103350cc606080c6865f08140ee8202865b07d40cd432b806a01a403243298492066a193c1ed015a081a192c26f04f90c8e0f78202864301740d78302863f091412b431d83da080a18dc26303710c660298064862f08c412b431582ee082a189c1f90409) (ReplayFast.packedGroup 6 0x1341ca835d05ea0ed41c282d506120e9c06080d502ca033c074834106a60e3c01b8337006a0e4c0f98097005a008c04f80a300010dd61d883230602049403a8355072a0ef417e835b040604dc18e800d03e604e409d8305071a0bfc1ae837507050e561de82fd072a0c4c13283b106c60ecc115828b05290ece18783b305fe0dd41de82fd06ee001c1ae8395009a0bd4060835f072a0ec417a83bd05fa09941bb800707660bfc1b1835500f6013414382cd03da0ea410381a506b20d94180827b001a0e8c1bc435f860a023419b80bd019e032c062835f0606029c1a081f30136081c180826f06b10c4e1838087014a09941bb800706ba0ec41d9836306aa01340608313060e0a1c1a14313860a009419b80bd02be03c41a08313014a02741a0431385ba07cc04d8353040e0c04179836504de0aac17682e101dd0e5613283b106aa0d8c1d982ff040608141ca81ed03de0cea1cac1bb072a081410181f1065e0c4c19681d50702010c14c82a3053a0a0c11d839104ed0e56183836905060a8c1a1435985ca07d41c0825b05560bcc11c829a876b0b44130837687630ec41da838507620d6417f83b5077a0bf41ad8395077a0bf41da83b106b20bfc04a807706b60b5c193823105a60d3a193c309074e0c9c0b280e9015e054c1b8835306ce0a02193c35d05be0ef417e804d074e0c9c18483bd05fa0d74060833101e6009409e80ee864f0354182832701750e5619a823d04860e541de82fd06b6038c06883a704620c7c1b0834e863f098413e439586920cf4103830103da0e54182438586ba040407d80c301fe09141c283bd05fa01341ad831f04b608ac118822d061e0e9c1cb810d04b50e5e06780e9066e0e5c026802f010e00da1cbc305060e0a1c0f68397078206640f481c9039a009c0c443c1878207e410343c1855a09c4137826d060608e4180806f0536094c006814f02a20b641e080dd0026035c06c803e8783033400f4335866a08c41a782cf04ad0cd61de82fd009a0d6c1ae8309074e033c074833706c20e5c1824359877a0bf41ad837506b203a41d3435986b2098c1b0827c86b30c240bc8358874f0e0c1ae43b587620e7e1ae8203063a0c8c1828301001a0e7c1de82fd06b60d74131826105fe0ed4184439f84fa09fc1bb82a706ce03041cf8385063e096c18b822b06320c3a1cfc37706ba030413e82a704e20e7c1de82fd06b60e9c1de82fd06b60d741cf827d06ee09c41b882a30182038419a83c1060a0bf40498338878308c41308292874f0c5c19a434385320a4c0a18229051d0e8e00b83a3002a0c0c0d681f9038d0e8e109830a876309941bb83bd05fa0d741d8832504fe09f413883a3009a0c04006836701f604040618245070a0d6c18f825b045608c4187810d06860e9c132832504fe0d9c13e8271060200341d883a3048a0e1412d831f04560c3c086834306ee0ef417e835d01f604041ad814702420bfc1e080a5014e0c9c1838303067606b40dd43a7874e029c181832706be0c140628337019e032a1d3c073077a0bf4026835d0782050414c8287060a0cdc04d80bd01750f0603983bd05fa01341ae83c102ae02640af8379006a00dc1d3802b009200da1e0c15702c602ea1a1c30100e609941de82fd029a02cc04a8087011a02c417f8307060a0d0c1d481a7028201940b0815687470d9c1ae80c3048a0e14132831f04b6089c187837704620c661de82fd06b60d7418e839106320c1413b80c50626032c18380cf07150c66197830b07220e0412d43b184ca0ec4192830104fa0ddc1b083bd05fa0d6c1ae804d01c20cdc182828702ce09fc1b3839f03da0c9c103835306320ef417e814d012a0d9218cc319028e05541d18298863301cc1de82fd009a0034138835b06ba03041b0831901ce059c07083c10032011c01b43c181760f040ad80f902ad0f0601b838f006a02641d3431981b6037c00f43b184ca0c9413e827104fe0d9c1ae837701820d840b380f501ca0ec40a48289060200341018205063a07cc1b2830500e20c621d8c3bd05fa0d74101831d03e20a9c1518305004a062c077822d04390e9e0018023067d0d4e1a9815901ee056a1a9c15b02b20c3c11580f706a6093c128810f06210d4e187828d04490d961328299052608a418782ff04ca0e8c1b281d502820a3a1b2c10d02160d940c0835286cb09a40dc436184da0dc61ae80c104e209bc06d800d06010ef61de823304ae08f41b8836104660ef41c3825905c60d94168817100f6095c11e83a706aa0d741d883c104020cb41a3838106060d5c17881df07320cc40b280e90276055c1d580c1001a0494120824501b50eae1d582ef0602049c14a8297037e098c14382ff060a01540d543ab82e204ac09b43bd876208cc1b28361077a0d7417c82e5070a0c8c1d580c105ee0c040ca839301d20e821d8c23306c20ef413283b10236045c1a543b187620eb4149829506f608bc142829286f70bfc1438175032e06540db837b03b60c541bf83bb033e061a1ddc33b060e080c10383bb02e20c8a1ddc3bb028602941b4821f04ba0dcc094812d06890dce1c2805106e60c6a1ddc1d703250eb613283b107590d86119835d06ca0d841dd836b04660d841b2835d075e00241db836d04ca098c1d2836d04ca0edc100823306ca0ebc00483c106c20d741c2805102e6)) (.seq (ReplayFast.packedGroup 4 0xbf4026835b06ba09fc13e832504e20c04006836906020034138836706ee0ec405c80b5016e05cc1de82fd009a0d6c1ae81f903ea0c0c13b838104b60e2419480410656009419b832300d20384008801300ca015c180800d06ba09c41b0806701f6018c19f4323877a0bf401a803d003d0cae0fa830104020ec405c80b502da02dc0b583bd05fa01341ad835d060a0a1c14c82ad03a20a6c0e681cf004e0b241954369860e0da4191828705420c1419d8317069a0094029832a869b06ec0bd834c86470a641498229061e05140ec828e8667081c0f381ed06660e041828389062e096c19b830b0612091c067830f018a0304065431d86b60ec41ae831d04060c8c197830503e60ccc1808381001a0e7c099813102de04d41c3831704b60e241d3822b0612092c06780ed01a60c3c06083b9077a0bf41ae831d04060c140f8838b071a020c19c438d861e08ac1c6824704b10e3610181e703350ee61dc838d06320c1c1d182fe87730c2c06280ea873f080c1d8835d073e09940a5827f04fa0ddc1dc8367053e0304115823106aa0c3c12a831886ab010c11d435b877a0d6c17e43b187620ef417e835b06aa0d041d8839506ea0ef417e835b06ba0bd41da838505aa0cd418483a7047a090c06080e9065a0e4c19e830086830c1c1ba8087014a) (.seq (ReplayFast.packedGroup 1 0xbf41ae831d009a05cc19983b1063a05ac1ad832504ca098c13083a7070a0bfc0688335047a090c1a4432587620c7405c80b502da02dc0b88173077a) (ReplayFast.packedGroup 0 0x1ad83b1077a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem oldCert6 : (ReplayFast.runProg 5 (ReplayFast.evenMask 3) (ReplayFast.fromStore2 oldStore6, ReplayFast.get4 (ReplayFast.fromStore2 oldStore6) 0) oldProg6).2 = 0 := by decide +kernel
private def oldStore7 : Replay.Store := mkStore 10 [0x3805,0x40803004,0x940a805,0x1140a805,0x8204404805006005,0x5c07807,0x9c0b807,0x11c0b807,0x11c13807,0xb406805,0xb40e80d,0x1340e80d,0x1341680d,0x8604c05807006804,0xbc07807,0x13c07807,0xbc0f80f,0x13c0f80f,0x13c1780f,0x780d,0x1080f,0x1080d,0x28821,0x1100a00800700c,0x1540e815,0x1540a805,0x1541a815,0x2541a815,0x2542a815,0xaa0d40a805,0x4504a0540680700a804,0x1642a815,0x8a903,0x7c0b807,0xdc0f817,0x15c0f817,0x25c0f817,0xdc0b807,0x15c0b807,0x15c1b817,0x25c1b817,0x25c2b817,0x1642b817,0x2644b817,0x8c0980b00e010014,0x8c0980b00e010016,0x8c0980b00800b014,0x8c0980700800b014,0x8c0580700800b014,0x8c911,0xf81d,0x1d81d,0x2d81d,0x1d81f,0x2d83b,0x11a0b40e80f01c,0x4e81d,0x8d903,0xf40e815,0x2382702e03c0400740a00c,0x23c2782f03e04007c0b00e,0x1081f,0x1041081f,0x1841081f,0x1081d,0x1041081d,0x1841081d,0x20821,0x30821,0x18420821,0x6a0b414825,0x5a0a412805,0xca0b414825,0x14a0b414825,0x6a0a412805,0xca0d414825,0xca0a412805,0x14a0d416825,0x490520640680b012804,0x92903,0x9290d,0x6e0bc14827,0x5e0a413807,0xce0bc14827,0x14e0bc14827,0x6e0a413807,0xce0dc14827,0xce0a413807,0x14e0dc17827,0x4985306606c0b813806,0x93903,0x940a80d00e014824,0x940a80d00e014826,0x940a80d00a413024,0x940a80700a413024,0x940680700a413024,0x94905,0x94911,0x94919,0xd60bc1682b,0x4b05606c0780b41200c,0x4b05606c0780b41500c,0x4b05603c05a0a81200c,0x96911,0x96929,0x7e0bc15827,0xde0bc15827,0xde0bc1580f,0x4b85706e07c0bc1300e,0x4b85706e07c0bc15026,0xfe1bc1f82f,0x97929,0xe60dc1a833,0x990b20e40e81b033,0x9991b,0x2682d03a03c0700d412014,0x2682d03a03c0700d419014,0x9a929,0x9a92d,0x26c2d83b03e0700dc13016,0x820fc1c837,0xfe1dc1f837,0x9b919,0x820e41b835,0x820e41b829,0x1041c837,0xe41b829,0x820e41a829,0x1041c835,0xe41a829,0x1041c829,0x1721041c829,0x1e420839,0x2e420839,0x1ec1e83b,0x820f41d82d,0xfa1041e83b,0x820f41a82d,0xfa1041e835,0xfa1041e82d,0xfa1041e81d,0x17a1f42083d,0xfa0f41a82d,0x17a1f41e835,0xfa0f41681d,0x17a1f41e82d,0x1021f42083d,0xfe1041f83b,0x820fc1b82f,0xfe1041f837,0x17e1041f837,0x820fc1781f,0xfe1041f82f,0x17e1041f82f,0xfe1041f81f,0x17e1fc2083f,0xfe0fc1d82f,0xfe0fc1b82f,0x1021fc2083f,0x820fc1e839,0x1821041f83d,0x1821041f839,0x1821041e839,0x1822042083d,0x1021041c821,0x18220420821,0x500600800820f01c020,0x500600800820f81c020,0x500600800820f81e020,0x500600800820f81e038,0x5006004107c0f01c020,0x5004004107c0f01c020,0xa0911,0xa0919,0xa0929,0xa092f,0xa0935,0xa0937,0xaa13424845,0xca13424845,0x9a12422805,0xca15424845,0xaa12422805,0xaa13422805,0xba15426845,0xae13c24847,0x9e12423807,0xce15c24847,0xae12423807,0x520640680b014024844,0x520640680b014024846,0x520640680b012423044,0x520640680a012423044,0x520640580a012423044,0x290320340580a012423044,0x520340580a012423044,0xa4911,0xa4919,0xa4929,0xa492d,0xa492f,0xa4937,0xa4941,0xb613c2684b,0xd613c2684b,0xba13425845,0x2983303605c0a01342200c,0x2983303605c0a01342500c,0x2983302e05009a1282200c,0xa692f,0xa6941,0xa6949,0x29c3383705e0a013c2300e,0x29c3383705e0a013c2500e,0x29c1b82f05009e1282300e,0xa7919,0xa7949,0xa794d,0x1442784d,0x14427849,0x1c42884f,0x14426849,0x1842884d,0x1c42884d,0x18428849,0x1c428849,0x1c430851,0x1520e41682a053,0xea15422815,0x2a83503a05c0b015422014,0x2a83503a05c0b015429044,0xaa941,0x1ae1dc2c857,0xee15c29847,0xee15c23817,0x2ac3583b05e0b015c23016,0x2ac3583b05e0b015c29016,0xfe1dc2f857,0xab919,0xab937,0xb215c2a849,0x1642b855,0xc21642b849,0x1842c857,0x1642b849,0x1842c855,0x1642a849,0x1e42c855,0x3642c855,0x1842c849,0x1e430859,0x1e42c849,0x1ec2e85b,0x1ec2d84b,0xba16c2a84d,0xfa1742d855,0xc21742a84d,0xfa1842e855,0x1ba1842e855,0xfa1842e84d,0x1ba1842e84d,0x1ba1f43085d,0xfa1742a84d,0xba1542681d,0x1ba1742a84d,0xfa1742a81d,0x1ba1f42e855,0xfa1742681d,0x1ba1f42e84d,0x2b83703005d0b41502601c,0xae91b,0xc217c2b84f,0xfe1842f857,0x1be1842f857,0xfe1842f84f,0x1be1fc3085f,0xfe17c2b84f,0xfe17c2b81f,0x1be1fc2f857,0x1be1fc2f84f,0x1842f85d,0x1842e821,0x2c02003085e0b816028020,0xb0919,0xb0929,0xb0941,0xb0949,0xb0955,0x33865,0x35865,0x39865,0x35867,0x39867,0x3986b,0x1620e41a833064,0xb1903,0xb191b,0xb1953,0x5983b06e0d019c23026,0xe21a433849,0xd219c24829,0xe21a432849,0xd219424829,0xf21c434849,0x1d21e438869,0xe21a424829,0x1d21c434849,0x1d21c434829,0xf21a424829,0x1d21a424829,0x1bc3686b,0x1ec3584b,0x1ec3582b,0xfa1c43686b,0xfa1b43582d,0xda1ac2682d,0xfa1c43684d,0xfa1c43682d,0x1da1f43886d,0xe21b42682d,0x1da1c43684d,0x1da1c43682d,0xfa1b42682d,0x1da1f43684d,0x1da1b42682d,0x1021f43886d,0xfe1c43784f,0xfe1c43782f,0x1de1fc3886f,0xe21bc2782f,0x1de1c43782f,0xfe1bc2782f,0x1de1fc3782f,0x1021fc3886f,0x1e23bc3886f,0x1e22043886f,0x1e22043886d,0x5c0780800e21b034050,0x5c0780800e21b834050,0x5c0780800e21b836050,0x5c0780710dc1b034050,0x5c0780800e21b836068,0x2e03c0400710dc1b034050,0x5c0400710dc1b034050,0xb8911,0xb8919,0xb891d,0xb891f,0xb8929,0xb892d,0xb892f,0xb8935,0xb8937,0xb8941,0xb8949,0xb894d,0xb894f,0xb8955,0xb8957,0xb8961,0xb8967,0x1ec3a873,0xfa1d439855,0xfa1d439835,0xfa1e43a855,0xfa1e43a835,0x1ea1e43a835,0xfa1d432855,0xfa1d432835,0xfa1d42a835,0x1ea1f43a855,0x1ea1f43a835,0x2e83d03c0750e41902a034,0xba903,0xfe1e43b857,0xfe1e43b837,0x1ee1fc3c877,0xf21dc2b837,0x1ee1e43b837,0xfe1dc39837,0xfe1dc33857,0xfe1dc33837,0xfe1dc2b837,0x1ee1fc3b857,0x1ee1fc3b837,0x1ee1dc2b837,0x1e43a869,0x1e434839,0x2f02003c8760e81a02c038,0xbc919,0xbc971,0xfe1f43d873,0xfe1f43d86b,0xfe1f43d85b,0xfe1f43d83b,0xfa1ec3a83d,0x2f83f04007d0e81b02e03c,0x2f83f04007d0f41b02e03c,0x2f83f04007d0f41d02e03c,0x2f83f04007d0f41d03603c,0x2f83f04007d0f41d03605c,0xbe919,0xbe941,0xbe949,0xbe971,0xfe1ec3b83f,0xfe1ec2f83f,0x2fc3f84007f0ec1b82f03e,0x2fc3f84007f0f41b82f03e,0x2fc3f84007f0f41d82f03e,0x2fc3f84007f0f41d83703e,0x2fc3f84007f0f41d83705e,0xbf911,0xbf919,0xbf941,0xbf949,0xbf961,0xbf971,0xbf97d,0x1021fc3e879,0x1021fc3e871,0x1021fc3e841,0x1021fc3c871,0x1021fc3c861,0x1021fc3c841,0x1021fc38861,0x1021fc38841,0x1021fc30841,0x1021f43c871,0x1021f43c841,0x1021f438861,0x1021f438841,0x1021f430841,0x1021e438861,0x1021e438841,0x1021e430841,0x1021c430841,0x3004004087e0f81e038060,0xc0903,0x16a2744c895,0x1aa2744c895,0x1aa2d44c895,0x1aa2644a815,0x1aa2d44a815,0xd41382604a814,0xb41382604a814,0x1ea3545a895,0x16e27c4c897,0x1ae2dc4c897,0x16e27c4b817,0x1ae27c4b817,0x1ae2dc4b817,0xd613c2604b816,0xb613c2604b816,0x1b235c4c897,0x2644b895,0x2e44c897,0x2e44c895,0x3645c899,0x4f89d,0x5d89d,0x6d89d,0x5d89f,0x6d89f,0x6d8bb,0x1b42e84f09c,0x2f44e895,0x3744e895,0x3745e89d,0x37c4f897,0x16a2b4548a5,0x16a2a452825,0x16a2b452825,0x1682b052824,0x1582a052824,0x16e2bc548a7,0x16e2bc53827,0x16c2b853826,0x15c2a053826,0x1d22a453829,0x740b815229852028,0x3b45682d,0x578ad,0x578a9,0x608af,0x788af,0x568a9,0x608ad,0x788ad,0x608a9,0x788a9,0x788c1,0x1762dc5a8b3,0x1762dc59833,0x1722dc5a8b3,0x17a2d459895,0x3d05e0b816a2904a034,0x3d05e0b51642904a034,0x3d05e0b816a2c852034,0x2f05c0b51642904a034,0x1722dc4b837,0x17e2dc4b837,0x16e29c4b837,0x3d85f0b816e2984b036,0x3d85f0b816e2c853036,0x2f85c0b71642984b036,0x2e45b8b5,0x1822e45b899,0x3045c8b7,0x2e45b8a9,0x2e45b899,0x2e45b839,0x3045c8b5,0x2e45a8a9,0x2e45a899,0x3045c8a9,0x3045c899,0x3045c839,0x2e454899,0x2e44c839,0x2f45d8b3,0x3ec5e8bb,0x1822f45d8b5,0x1fa3045e8bb,0x17a2ec5a8ad,0x1fa2f45d8b5,0x1822f45a8ad,0x1822f45a89d,0x1fa3045e8b5,0x1822f45a83d,0x1fa3045e8ad,0x1822f45683d,0x1fa3045e89d,0x1fa2f45a8ad,0x1fa2f45a89d,0x1fa2f45a83d,0x3f05e8ba1682b04e03c,0x1822fc5d8b7,0x1822fc5b8af,0x1822fc5b89f,0x1fe3045f8b7,0x1fe2fc5b8af,0x1fe2fc5b83f,0x3045c841,0x40460841,0x800c117c2f05c040,0x1d236464849,0x3a064848,0x36064848,0x1d036064848,0x3a06c0c9,0x1d83706684c,0x3b06684c,0x3706684c,0x1d83706684c,0x3b06e0cd,0x1dc3786784e,0x3b86784e,0x3786784e,0x1dc3786784e,0x3b86f0cf,0x1fe3bc6f8cf,0x1ea3746a895,0xf41b03544a054,0xdc1b03544a054,0xf41b83606a854,0x3746c8d5,0x1fa3d46e8d5,0x1ee37c6b897,0xf61bc35c4b056,0xf61b035c4b056,0xde1b035c4b056,0xf61bc3606b856,0xf61bc3606b896,0x37c6c8d7,0x3dc6c8d7,0x1fe3dc6f8d7,0x3646b8d5,0x3646b8d5,0x6c8d7,0x3646b899,0x3646b899,0x3646a8c9,0x6c8d5,0x3646a899,0x3646a8c9,0x1b235464899,0x3646a899,0x3646a859,0x6c8c9,0x36464899,0x6c899,0x6c859,0x36464899,0x3644c859,0x37c6e8db,0x3746d8d5,0x3746d8cd,0x3f46e8db,0x3746a8cd,0x3f46e8d5,0x3746a89d,0x3746a85d,0x3f46e8cd,0x3746689d,0x3f46e89d,0x3f46e85d,0x1ba3546685d,0x1fa3746a85d,0x1fa3746685d,0x37c6d8d7,0x37c6d8cf,0x3fc6f8db,0x37c6b8cf,0x3fc6f8d7,0x37c6b89f,0x37c6b85f,0x3fc6f8cf,0x37c6789f,0x37c6785f,0x3fc6f89f,0x3fc6f85f,0x1fe37c6b85f,0x37c6e8d9,0x4046f8dd,0x37c6e861,0x4046e861,0x2003706c060,0x2003786c060,0x2003786e060,0x1bc3706c060,0x1001bc3706c060,0x2003786e0d8,0x3c4748c9,0x3c4748a9,0x3c474869,0x3a4648a9,0x3a464869,0x3a454869,0xf01d232054068,0x1fa3c4768cd,0x1fa3c4768ad,0x1fa3c47686d,0x1e23b4668ad,0x1e23b46686d,0x1fa3b4668ad,0x1fa3b46686d,0x1fa3b45686d,0xfc1e03b45606c,0x1fe3c4778cf,0x1e23bc678af,0x1e23bc5786f,0x1fe3bc678af,0x1fe3bc6786f,0xfe1de3385706e,0xfe1e03bc5706e,0x3c4778ed,0x3c4778e9,0x3c477871,0x3c4768e9,0x3c474871,0x800f11dc3b074070,0x3f47a8d5,0x3f47a8b5,0x3f47a875,0x3d46a8b5,0x3d46a875,0x3fc7b8d7,0x3fc7b8b7,0x3fc7b877,0x3dc6b8b7,0x3dc6b877,0x3dc5b877,0x1fe3dc6b8b7,0x4047b8f5,0x3dc7a8e9,0x3dc7a8b9,0x3dc7a879,0x4047b8e9,0x3dc748b9,0x4047a8e9,0x4047a879,0x3d4748b9,0x800f41d03605c078,0x800f61d03605c078,0x7b0f41d03605c078,0x800f61e83605c078,0x800f61e83a05c078,0x800f61e83a06c078,0x800f61e83a06c0b8,0x1fa3ec5d87b,0xfc1f63685d07a,0x1fa3d4768bd,0x1fa3d46e8bd,0x1fa3d46e87d,0x4007e8f41d83705e07c,0x4007e8fa1e83b05e07c,0x4007e8fa1e83b06e07c,0x4007f8f61dc3785f07e,0x4007f8fa1ec3785f07e,0x4047f8fd,0x2023fc7e8c1,0x4047f8f1,0x808ff,0x4047f8c1,0x4047f8f1,0x4047f8c1,0x4047e8f1,0x808fd,0x4047e8c1,0x4047e8f1,0x4047e8c1,0x808f1,0x40478881,0x808c1,0x80881,0x40460881,0x404788c1,0xd712e1e42b817,0xff1522643f829,0x16e26430837,0xc918226424841,0xd71822642b841,0x18226430841,0x1822643c841,0xcd19226426849,0x19226430849,0x1922643c849,0x1ae26430857,0x1ae2643c857,0x1e226438861,0x2643c861,0x6b8c116e15c20837,0xd716e1e42b837,0x16e1e430837,0x668c918213424841,0xc918218424841,0x788c91821c424841,0x7b8c91821dc24841,0xef1821bc30841,0x1921e430849,0xf11921e438849,0x1ae1e430857,0xfb1ae1ec3c857,0x54028,0x1682b01a02c,0x5602c,0x1982b02602c,0x1e02b03802c,0x5702e,0x5a034,0x5b036,0x60040,0x64048,0x6604c,0x6704e,0x6a054,0x6b056,0x78070,0x7e07c,0x7f07e,0x1a83302a04c,0x1e03303804c,0x1f83303e04c,0x1ac3382b04e,0x1f83503e054,0x102004,0x295205,0x103006,0x29f52b,0x29f207,0x150295a07,0x2aa53f,0x2ab541,0x2b4555,0x2b5557,0x2bf569,0x2c056b,0x2c957f,0x2ca581,0x8704e01c,0x2d3593,0x2d4595,0x16a2c9a1d,0x16aacaa1d,0x8784f01e,0x2de5a9,0x16f2d3a1f,0x2df5ab,0x16fad4a1f,0x1702d5a1f,0x2e95bd,0x2ea5bf,0x2eb5c1,0x2f35d3,0x2f45d5,0x2f55d7,0x2fd5e7,0x2fe5e9,0x2ff5eb,0x3075fb,0x3085fd,0x3095ff,0x31160f,0x312611,0x313613,0x31b623,0x31c625,0x31d627,0x8e85d03a,0x326639,0x19331ba3b,0x32763b,0x193b1ca3b,0x33064d,0x33164f,0x33a661,0x33b663,0x344675,0x345677,0x34e689,0x34f68b,0x35869d,0x35969f,0x3626b1,0x3636b3,0x36c6c5,0x36d6c7,0x9686d05a,0x3776db,0x1bbb6ca5b,0x3816ef,0x132064,0x38b703,0x1c6381a65,0x133066,0x396719,0x1cb38ba67,0x1cbb8ca67,0x13506a,0x3a172f,0x1d0b96a6b,0x397a6b,0x3ab743,0x139072,0x3aba73]
private def oldProg7 : ReplayFast.Prog := (.seq (.seq (.seq (ReplayFast.packedGroup 6 0x8d239dc45d0bcd1ce622985e48e6f070439a81c5038217b427985e28e6b112c2f147338112016c37a873180a211d2397c3d70bd91cb62f484850e261ca4395c52d096211aa394c5ef06ba1c9e1b087178e0e17b2357c5ef0bc214cc29a85dd022a053419283188dcb12c425785ef04f21792390c03d0082000a389c70f0e26174439085ed04c6070c2f484830e0a1b942ca85e90906139c2ca870f0e26174439085ed04c6070c2f484830e0a12c425785ef0bca09e435886af0be11b962f080870d7a12c425785ef0bca0d7c13c82a30586053c09486e48d7b178404385d10bda17a423586b508d214b429a85dd0e3217bc08a835f029a05740b082c3016e02e435d80e90d7a0a8c13682a48d7b025c05680ab0006038435c46b18ba217b41a486ef05860ae405c80a30dcb1b7c2ed47218e0e17a424187210e0e17a424186ad0bde1b9438985d10e1e09a435885f10e0a021c09583d70796053c2ed815d0d651c862c884e90996179c26886b10be21ab42f7870f0e261744382808702560d2c390826b0d7a0cf438d832f0a7e0bf423a8559072211d41f4870c8d7b17c41a586e28e431c1438985e909061ac42f8859109d2132c2f383cb025617442ed80a3052e009436680b88e3b1c641bd471b852e1c7e1e585da8dc70f5c0a7470787ae178238cc377006e1772387c5e90bc6120c22447138bd2120c39286ff0e2617a4241853f0e1e177438c87130bd2120c383853f099a1c2423d81d10dc51c662f882fd0e32045404385e909061c1c29f870501e60bf41a5847508f2014426585e70e3e14fc20683fb0e191c7e38f84fd09ea17b437882c30d4d1c7e2ac84e10e3e0e3c234471f810e17a42ca84e102a611a40ad803700bd1c6623a85ef0a5a1c62392c4490bc51c4e38785dd0bd2120c38287130dfe021c39281e90e1217c4095871f0bd2120c38485f10256021c2ee84b3096217bc08a834b0e36132c26885e70e3a0c94390471d8e46119c01b837b07261c7414686f1067a0cba38ec4e10e391c6e2f484af0bca12c404385dd090611dc23c871b0e311c7e23584690a5a00dc2f7811506961c7c23a8051071e017c0ad87208e4b1c4c38785dd0bd2120c38286e30e4a1c4c37180870e1e17742f484830e0a12cc25884af0bde179408a81bb0d7a12c42f78115095e179404384830e3611d423d804f099a17c4095834b0e2e0c9419181530b4a016a35ec467006e0dec1c986bd00c2056c39385370be204ac1a581530de2165438e472788f613842ae472588d61c7c23a804f0dae139a391c4af0bca12c438b472187a6054a38fc54509cd1c762f684f50aad1c6e2f781150a6e17c4095834b0e2e0c940ab46e3810e1c3c2ee85e909061c1402887190a5a1b5c37185ef0a6e11c408a85f109de04ac1a584af0bca1c5c19281530de217b42cd84e88dc7014438785dd0bd2120c38286d709ce14b42f78483095e17940dd86e30722156427e84f50e291b8e2f7808700b60c8c38b834b06be1b8a38cc5e908ce11ac25985dd006e0e3c1bd46d78bd214b42f78115010e16542c885970bda05340ad832500c200dc23484af0dae179238bc5ef0dae1c461ea85ec8e2b17b41af84af0bca09e436b832905451c4e38785dd0bd2120c38287130e1e1c142f484830e2a177401b81f7090612cc25884af06f617bc2f285b3071e0b6c372870908ee17c426587110bcd1c56235855309cd1c4e2348467096212bc2f285530dfe13a40fb85ef06b60b7426584cd0bce17c4388c3d5037617b412f8279051a0c2418682ac8e0f0bbc17982f50e0e17c2387c70f0bd2120c35a84af0bca12c425487050a66119c1bb837307a607dc2f785e1010e0d6c02c815b05661c440dd85910afe17b42f8825f04f21bba388c711025604b42f88537099a11e423d85770b3a16ec1c585cf073a159a388c14f0bc11c3e2f484830d6a12bc2f281bb096217bc38285330806119c1bb837307a6178404386bd00be056c38785970afe1b0c2f8470f8bc2157429b85f102560d2c0a7470d88f211d4267870b80a20e2a384c5370e0f133423c46bd809e014423a86bd08ea120423b46bd88ee14fc2f884e109961344095834b0aae179c27a84fd0bda09e414686bd05451c1607d80fd0dfe1742381c3d30ba11c0610582090e02130410284c3041217ca380c4bf0bed1bfe1e985e08dfb090412182450d0e1a3c34c868b0d261a6c34b46fb8252028c0a9815d01791be60dd816502f51bde1f2837d07cd1bd604481e7009e016a379c28f06920a9a378c35502ad1bbe151829b05511bb6037807300051bae187831106260c54374c24d04a201ba373c6970d361a62372c359068e1b8e2f686b10be11b8608b83cd0ba91b7e1e483c50bc2175404386dd822e053236dc263016d1b66162817a8daf045413c82190ada0b9c18c46d5850a045c18c46d3880214cc2ae46d1891614dc2ac46cf811a02f2366c0df01b11b2e30c86230c56187a364c433086e0e8a363c4d308b11b1614782a48d8704ac0a746c18262053a35fc2a50d7b0d0c19746bb812a02da35cc24f04991ade04680c88d6b11a41be846a8d67028c05c46b18b061abe26684e88d5b163425884e68d57134c2c184e88d53093412780028d4f0a340dc82a48d4b126c27346a389ea13dc05c46a1861e0c44126469f84f209f434ec4510bc9) (ReplayFast.packedGroup 6 0x1da43bd87788f0b17a424785d10bda1d7c04487130bd6013c0f3870500b60acc2f487630efa0a8c3c086e50bde1bfe13c87388ee71dcc2f484970e521d7a3b9c75f0ee61db42ee87050e2617ac0f3804f0dfe17a424b87810bde02242d38115029a056c19280610e32119c39184688ee717443b985e9092e1c143af80890e2617ac02785a10eea178c3c283cb0ebe17a424b87750bc617443b987630e0a02242f6826309fe1e1c2d386bd0e02139425886e50d5e155a3c3c3c90bc11e162ed80a30f0a098c13585ed0b22156418187770b4e04a4387816301dd1e162f185d10bd21d7c3b187050e2617ac0f380890172031411c818d05721e140be871902e6119c234852d0e02138c2f782350eae08842f847858112013c07e80608e531e04394478389f211323c0c72b0bd11dfe10f817303ad1df613182670e691dee279844c8ef3178c0b9817c8eef1d642f047758b5a11223b9c5b70ebd1db62f4875f0ec61c1438985eb03ce0224027876700b6056c11b876d0bc21dcc3b685e10ebe022438985eb009e079c382876700b608dc0ad85e90ec61dd424785e88eeb1ad438084b10bde0d8438782350bb6087c3b447738bda0da40a7870f0256176c2f88773043e08d424787010d691dce2f385190d8d1dc62f3851308b51dbe3b485da8edb0f4c3ac85d10ebe022438985eb009e079c382876700b61dae06280b901461c323b4c5e70a2a1bd23b3c5e90a66125c1b984668eb30f5c2f683d30ba21d641338765888e178a3b1c1c10e6e124c2f147618bce1cec231845a8eaf179c22f851b0a2617b434f835d054d1d6e38c837300b91d7e38285e9091e1d543af875b0bc2021c2f48757096217bc25a848f0e2617ac3aa81e9009e0f541e385ed0bb61b941af8129029e1abc0ad84670e3201823afc5d10ebe1d843ad85e1010e1d542f48757095e17940dd84b10bde12a438985eb03d2013c3b186910d2a1a5c347869b04961a623b1c5d10ebe098c12c825d0bda1a1c34083d107961a342ea85db0d0a006408b8129014619fc0aa815902b605740178763004a00ba3b1c061017a008400e85e70e32001404684d50c4618042fe87210bfe01a430386790c1619f430786750c2619c430b866d0c3a19a431586650c62198431b865d0c7a19543a486428ec3098c27486df8b2217b23afc75b0bc21d542f48757095e17940dd84b10bde1c4c2f581e9009e1d7c09485db079617b4372835f05460b0c36f475f8bc2021c2f484b10bde123c3af85d10bc2021c2f484b10bde04540aa815b02ba018405b8719011a119c2ea83d10e291d7e2ee853308ce1c64030815b0ebb0554092814e8eb717a4247859509d21d5c3aa875b0eb21d523adc3d3095e17940dd85d1096217bc1eb83c90bda176c37280a301720ae437982a90be20a4c26985e68eb30f4c1eb85d104c617b23abc5e9091e1c4c2f5875503d2013c27386d78bd2123c35a85dd08d6165436b85e08eab17a42f1848d08911d4e2f184f90926112a3a7c4550bc91d362f2850908a11d2632786488deb116c2f3473187aa1742387c5e10252053a396c3d10ba91c4e38980890e0a17a4242872d0e1e1cc429b85f10dea1c3c2f087310a6e17c409587130e5a022438287490476053a3a4c5e90e321c3c2f087310a6e17c40958713090a1cb404487050e921c04271874d0e9e079c23b805100be056c0a747498bd21c6438785e10e6214dc2f8812b0e26121439b872d01121c1423586b50a5a151c2ee85ef022a054c0ad873503e601643a682270e811bd623484670e02151c3a8873503e61d3a398c70f0bc21c4c2f484850e6e1cb404487050e621c3c38985e9090a1cb40448705046e1bd43a884668e631cc4044870109c611e40f3874904691cc623586b508d214b42ee86f50bde1cfe08a815b02991bd604487190dea0e3c39f46f58dea1cc402f475184761784299852d0bba17bc358c11502991c361e485da8e67023405b474f8e6e022439ec2350e8f0894113873a8e1f1c3c2f487130e8e1c0439e84850e5a1c143a784650e321ccc2f484850a6e16042ae85610bd2100420485550e3a119a399c5f109c61cdc044874d00b208dc11a82250e751d3e38287130bd2121438784670e5a1cf43a387010e9e1cdc04483f9081215243998237046a138c3a4870c8e9f165429685ef0a66177424287370e9e14b42f784850e6e14dc2f883d307ae0f3c39285d10bda1754131827b0d611d3e2ac83d307ae0f3c1e487250ba217b42ea85db04d609ec04680a305460ae405d474d871e16c423b474b87a60f3c2e885d5011a1b6a3a4c21f0e751c761d3871c8e1f1c4c0f9870e8e8f1c4c2f484850e6e1cb4382846b08d214b438c85ef0e8e14b42f784850e6e02241c7873f0a6e151c2f885b108ee089c39a81f30e8217bc16783d307ae0f3c2e885ed0baa098c13d82a28e8f1d1c1cb83a50e921d0c3a585370a7a17c43858227044211da3a5c47908f6088438585f107d60fe42dc858108851d263a281f30e491d1e2f486b50e3a11a23a2c08900b208dc3a04743844e13742f84741846a081c39c473f8b6211d239ec7130e7a08dc0fa85e9090a1c1439f854b0b6e1cca39fc1f50bd2121404484670e3216dc02c473d83ea17a42428737011216dc2e685bd0e7a1734384473d8e1a17c42a5846b0e02138c39d834f044a)) (.seq (ReplayFast.packedGroup 6 0xacc38a853308ce1c6439385e90eaa1c5429984670e3217b425785e5037e1b9415182c505660ca404384b10bde12d43d58755010e17b42f484b10dca12d43b985df03d207dc2f5853d08f213843a085ed0bd212bc2f281bf09621dcc2ef83f90da61e3c2ee47418e820ffc1fa86af0e391d062f684af0bca06fc258878f0aba14cc2ee47ab8eb601640828109020217443c1817b02fa05a40b3800f00060bac370831906360b4c17447278ea61744082805900be01543d685ea8d6317842ca86c907f2110c3ac872507a60f3c1e487970ba2175419482c705760b3409180190196032418c831b033e09c404680910a6a0b4c0fd85dd08ce0f7c358874b07e20fcc2a085390a7a0e0c1d585f10bd613a40f382210e4d1ac620a841f07451b5e2f48739037e1ad42ee846b0ee6177c3c085350bde1b5c35885ef0bda06fc043811502021eac1618329029a0c642ca820709cd1eae15182a70efa1c4c2e883fb09fa1eaa358c5e10b2a1ac43ac87250f2e139c0f987408e97176c2e880a907791eb629e838708e91c562f685e9095e17940df84b10bde1d542ee87150e391e5e2f682a304f61d423aac5ed0eaa1e5c39285e10b321d9c2ee85e90f0217bc1ae828b0d621eb425783d3079e17942e885d5011a006408180c901a21d2a3d6c5e90922139a3cbc7250f021d542f087590ee6177c3d0879703ca17bc3aa85e10ece17741fe85ed0f0a17a435887ad0eaa17843b385dd0ee6177c1fe85ef0b2a1ac42f485ed0dae1e5c3d08785096a12bc27182a30bca07942f787730bbe17a419482c7059e0b341688319063614d416d82d705c215742a085390a7a17c4110870f062a0c4418982350e4e01fc042879d0dd6003400782548f3b00b4015819f033a07ec0b486ec8f5b11ac29a87ac8dff14e42ae47978eaa17843cb87590bd212bc2f287550bc21d9c2ee85ef0d6217b436b878505460aec1e983cf0ba2175400c86b68f2f1d542f0859509cd1d563aa85ed0f361e5c2f4846b0a5a17bc3b385dd022a14d43b985df0f420ff43c286ff03ca1eb237fc5ed0f361e5c2f4846b0a5a17bc37f87670bba14d43c2879d09ce1654353825b04ae1e9c2f7811505860ca43d187a5063d1a9e2f687850ee6177c3d0879b0f2e17a4235852d0a6a1d9c2ee85ef022a11a41b8879d09ce16542a8857f0dfe0dd435382c306520b2415f82c506320c7c0fc8315061e1e8c014807d0e0a177408a85ed042e01bc07287af0f0a0a340b98229035a066c22681808f5f179c27684c709aa0e8c3d785df07b6038a3d7c0e901fe17441e3845b0522147a382c08300de087410d46a78bda0a942f686a70e091eb62f685ef0dfe1d0415182a704ca1c4c3d5c7a90f0e17c23d4c57f0a7215623d3c787054d1e9603e80830dd51e8e0a8814d026203fc3c485da8f4317ac29e879f870211d23cec5f10afe139a3cdc35f0f0217ba3cac131078e176a3ccc5eb0a7a1e323cbc5ed0ece17743c285e90f0217bc08a87970b2a15fc2f887990586021c080814c8f3317b437284e10e1e0a9a3cbc5e90bda1b9439287810ece17743b985df07fa1e143cb85390a7a17c42f5808702021e6408080870bde04542f485ed0dca1c943c2872b0efa0b0c3ca85a302991e662e887830f2a1d641e385db06aa04c4147814f05860a9a3cbc5ed0f1e099438985588f2b07a408080870bde04542f484af0bca17b437284b50e2a0a8c23382c306520ad416287190de205f43c8813502ee17bc18c831b05c21baa3c9c22d09d11e4600b8071010601da3c7c5ef022a17b437284b50e2a0a8c2ae832905b60c623c6c4790bd51e2e28b82990bb51d7e0f2870109c61d7c11a46d78dca1bfa3bfc5ef0daa1cb2363c28d051e1dba3c4c3c70ba11cae2f6877d0ddd1c9e0eb81d902ee071c129824c8f0f0a3438247418bda17bc37f81c506520b3c18c823304621d02358c11d0ea30f3c2ea476d8ba20f041f683c70bb602c41dd470f851a0a4423085e68e131c242f5471384c2097c39a470585221bd23c2c1c30e491ca6111875f8442087c2f885e70a26117a3b9c7730ebe17a424787288ee717a43b985e9091e1e143af87050e2617ac0f38089009e1c3c3b685e90ebe1d8c38287130bd6079c0448409072610142f0846708d2177408a8701029a1d441618235044217c410f82230ead1c3e02d815b07ae0f2c38785da8f0b1db43af85e90f0a125c2f685e90ec610342048393080a17442f0846708d217743be87148f0b1db438287130bd61d7c0f38089009e016c3c2815b080e100c2f086b10bb91dce35e85ee8edb17a43af87050e2617ac0f38089009e1db43b9805b018a1e1c39385dd0bd20da41ae85e10bde14b438e84930e96178a393c7270bde14b4247871c8f0f1e1c1ea85e9091e17a439585ed0bd21e1c3a9875f01121c4c2f5804f03ce1c143b9805b05661d8c3c4825f09fa1b1c2f487870ea61d7c04487130bd6013c0f387050ee6016c11b81dd0ec6087c3bf823506061c0436b85588d8f179c34f83c70bb60a9c37982950d8e17c23c4c5ed05661a7c151472b8e5617ba38ec5e908ce1c7423546bd8a5a12c4247846a8f0f17a424787730f0a1d7c04487130bd6013c0f3870500b617a42e881dd02b617ac2c8878709ee1cd4134855906061dfc3b485db07ae1c3a3c3c5d1031603143b186b30bb6) (.seq (ReplayFast.packedGroup 6 0x18c01747b78d0e1a0434887368f6b188c30c862d0c411ece311862b0c391ec630c86290c411ebe329865b0c9d1c1632986570c991e8e33c867d0ce91a9e33d86768f3b19cc337478f8ce219b23a0c66b0ccd1e4633486648eb7198c32f47ab8cc21972391c6550c9d1c6e328864a8edf191c32046f78c8a18fa390c6430c791c5631c86328eaf18dc31847438c6a18ba372c6250c391d8e30a86108e6f1a3434246ad8c2e184c356860f0c151ab638c86070c011d9e30686088e3317fc2fe47458bde1e6e35a8773841a085439c478389361e0a35ec26509f6178a3afc0f90d66174236bc189005d1ad635a86d70ebe1af42f7835b0e0d1d7e3af86d70e0e1dcc2ef85390d6a1b5c2c985e90d7a123c2f7836109ce1e6c1ff81050ab213d42e8479b8d6a1af42f781250bd2123c36b87810ee206dc04387730bbe14e42c984af0bca1e6c3a286d70bd2123c3c08771036e1c6435a86d70bd212443b3870706b60d9c35685ee8ecf17a424886d70ee6177c1fe87670bba1cdc2f887a90ec613d42e880ff0e0d1d8e3b385dd0ee6177c2f484910f420ff436b87630f521dc427984f509ee06dc2e886e50ee6177c2f484990dae1e040f487a08dcb1de40c686e48e331c2438c86d70bd212640f487808e331af42f780870ee6177c29c84f309ea13dc3bc8195031606343ae805900b610f438c805308ce15541f787010e951d162ac83fb07ea17442ee83cb07a2176c2ea802500320a14046802f019e03223afc5f10e6f1af42f786b50dae0d2c38346d382b200ba35ac6bd0dae164435a86d30f36178404385ef0dae1dcc2ef85e90ec6125c3b387a108d611a4273873703ca1ca429a83750e6217842ee811501fe05340b0823b01ce08d404682070baa1794283874e8d6b17a42f7848f0dae1e6c2f086d30ee6177c2f486b508d21e042ee871902021d7c3a281bd0e711d160f987450e5217ac29e87430f191d7e2f4848f09cd1af635e85e88d431a84375824f0086000a3b1c5e30bd212543924701876e0ee405c85d08ea70a1400c80c88eff0c6438ec5e508a2142414385e48da717a425a85e908da1dcc2ef86d307f217841fe808707ea17741ff86d70bd21c7423785350bde04540a68325095e1dfc2f246d38bd211b436986d70ea61e0438082690e611c0636b85e9095e179425885ef0b2212d4043875309ee155c29985350bba040408a877f064a0f5c0a6479987ae1b8e1e5814f0262176a393c1170e591d4e36986d70b221d4c39386e302121b5c3c087730bbe138c2e487990bd212bc2f286d7010e1e040f987010bd21d8c36b87810ee6177c27187990bd212c42f784af0bca170427186d70e521d7c1a0823d059e05f40bd877902f205dc0b381690bce1da43ab800308be176c2f8824f0b8e04c435083308e0312c438087630ebe08ec11b823d00b601640bd804d0e32001c38a814d00ea1c82393c753010e1b5c3c087730bbe17a425984af095212c42f285ef03761b8c0fb81090e4e1d4c37181090dae1e040fb85e9096217bc25785e5096a021c3b985df022a0b6c3cd87150bd61c2429e85f108ea0e1c02d815b06460c2c0a9831d06560c22393c5dd0a66119c1bb805902b60cec062818b06161e6c36e85d50e4e1b742ea85e90bba14cc36b87730bbe05340a7811b0dee1b5c3b985df09ea1e0c3b785628def1ac41d886f707b20e8c274871b0f26136c2f8471b89aa13642f385f105da0c2438d8317066d1c9e2f5853d08f2158c26784f50746174420c83d9016e0ec437b46af820a1742371c6d70f0217a425785e503761d4c04387730bbe1b8c2f484af0bca12c425a87530d5e1e6c38a46af8bd212c42f781010dae12bc2f284b5010e1dcc2ef85eb0a7a15743cd86af050a1cb2371c5dd0a66119c2ab855d06ee13d429e85d10bd604140f4805902b6062c37186d70ee6177c2ab855d09e61dba38ac6d70f0207a42f781150202021c2f4814d02b60c9402c871908ce14d43bf47538ece17743b985df0f421b5c3c085e9010e07a408087530ec61c04394823504761c542d4872d0226053238ac6d70bd21d4c3b180870e021dcc2ef87a10f0207a43948235047a08e411d87670bba1c542e880ff0e661d4436b87730bbe17a40a6814f022a17bc29685870e4e13cc2c385568e4f1dbc2ae47538dae17a43b385dd0d5a17bc08a8101010e1c542e8879b029a0574372471587aa1b5a3aac57d0a72157a358c0b70ba11dbe29c85f102621de43b746e58e661cb2369c7070dad1e062f184f308951e6e1eb86d78bd2123c2f686d70ee6177c2f4879b0bc216641fc87810ee6177c2f4836306ba0d4c2f785f10a5a1bfa3c0c7810bde0d641a485f10a7210e436983d3079e0f2422184e70baa1d2c1d4812307e2104421846d78bda1b5c2f685e9095e17940df84b10bde1b9425484b3096a1dcc2ef86b10bda17a425785e5037e1b943aa87730bbe1c543be87130ba20fec27e87a90be21e9c2f4877d0ba21d4c3b985df0e260fec27e872703d21ea42f8825704b6021c25885ef095e179437284b506520d0c15982b50e4614cc23387ab0ab61c643ad84e10a820164023870f0f22046409f86eb06691e462f787910dd60c6a3d5c2650e26155a391c5e90bba1c8c38e47278bd614f423c84e10ab11c563aa80870bda17a425785e5037e1b943b985df0546) (ReplayFast.packedGroup 6 0x139c22184bb095a1b22381c5ef107e0fdc1eb8703086a176c2f7869f0d6a083424f872502ca06ec0f686f3058e0b143ac86f90b561ffc3a847038eb21c0c34f83490d6a127c3928165037607b42d186d90f4d1c0e2ca84428f9b17943fb85ef07ae17b434f87cc8e9f177c09d874f05720af438186b30b3e206428f86f48e9f1b142f647e18be220c424f83d70bda1e143ed87e50fbe0aa441380250ec120ee2f2850708a120fe24f86b507ae17b43c2883f0e4a165441d83490bde10942ea87e50fee17940b287e10e561c0a41dc83f093e20ec3d083d70bda0fdc3a7849f0bda1e1435a88410d6a127c39281650b2a17b43c281e304fe1af420b84290fc21c3c0dc828d054d1c3e15385e70ff21c3a35ec5ed04fe1ad424f872502ca16543c285ef0e8a20bc3d38329058e0b1418c87ff05ca16ac2ab86bd0df121062ea841d084a109c2ee85ef0e8a1a7c171831906521e9a3a7c7d30f9b0f3c3ef47e1803209fc16387d70fa11e9e3d385ec907f0f5c2f683530112127c3c286b50f42078c110883f0d6a127c41d87a103c60f5c2f68785011208841a984250baa0fdc2c584210bba00d43f086bd107a17943e6850d0fbd1f8635a87e10aae1f8c2b585690a621d3c0b28201039608fc11a483f8bde080c11a82cf0ea217b413d87a6907b09fc10082a3059e08d241dc6b503de127c1e483d7079e1d6439285db0bda17542d7828f0f0a0d343f282a510731f7c16286f8906f179428087cc906b08a4116873a906713dc35e85ec8f2f0f5c3cb4831805a1ad41eb87c50bda0f3c3e1876103c617540b988310fca0b143ef8165030d20c61eb802d0792176c3ed8831005a0a9414582a890630aa42f7827f0f9d1f7e3ef85e4905f047c2118123084e174a416c6bd04c61d9239bc6830dfa1cdc41682490dcd20b634786810d261a2434247378d1e1a1c34086950e6d20ae13182670fc120a63d1878f0f221eac39186490e421d5c36587630e31209e00c87ba904b15bc412856f082615ca412c42d0745208e15183290635208614781310d7d207e0db8173035120762f381b702e600940d4481b891213a240cc5db0146009406c46c386aa1b0a40bc12901f61d72409c4030a5e155a3b3c025036e1b4a38cc71900021d9c30286008e331d9c3018718902b0e7c40a806700ca204c3d948158cb21c6c37b87150f6a1ec403588138f5e1d5c3248720902305e40be480f896e12c40e18165003209fc0ce87d7042217ea406c33103b60cd2405c2ed05fe1562404c2ed05fe1572403c6c505721ace07e86b2900b132c274480385aa0c3c190480187c60f741f047ff84fe00640ce47fd810200c402c47fb808e01ec02d46cd8276028c36686b28ff3135426383a28fef163c25b84e68feb134426b822f0bf11fce18983150dd91fc61d880930ba91fbe0ff831306351fb605580b88fd709cc18883208fd31c143b7863a8fcf127422647e584fe0a0c34e47e3892e14b42ab47e18bc6128c39a47d98bda1f6435e876504c617443f085ed0fb21af43b282630ba21e0c0e186b502ca1d841e383cd0bb6175401280190f8a05cc35a81e10306021c36b47e18bca1f4c1e687df8f9e144422847dd829a03c40a847db852a0a4c37a47d98bda1f0c0e187970d6a1f143e0876102e61f643e287c30ec205cc3e0857f0bda070c35a81650fb6061c0c582c50fba123c24f849b010e1f543e385dd0bbe14bc29c83f50fbe0a4c2ed83c7078a13fc2ea855f04fe0d9415147df8bda0a94154836506be1f7c2ee85ef0d6a09fc3f085d509761f8c01c83788fc70eb421583e08fc317bc140827f0ade10ac2ea47df89fe157a3eec7610bda069c16287dd0526176c1e285d504fe006415183690fae139a3eec2c503621d842f682a505520da413f84e90baa136c26983c5035200942ed47db8bda17bc1af85ed037e17bc34f82a30f860b1435a81650f821be40c3849b0e1205cc3b047d98bca1f4c3e784510bde14441af83cd07861f64162818702da05ac2e88087020a0ae416186b1029a045408c85dd076202743de87db0142006a3edc01f0f751f662f682a3055606e42f384d30a36117a3ebc4b7097a06723eac101006a01623e9c69f0bde1efc3e647cb8d6a078c02d8059009e00d42ef83f50bb91f162f584870e111f4624f84e68f2f17b43e181c30792176c1e785d50eb21e5c3e7827f00321f440a3814b06d21f140c782c50dae032c06b82a88f8b1f042bd86b50f8a126c3e547c58f8215ec3e286b48fa31f0c3e085ed03860f3c2ea87590f2e1ad413f81650fa20a8c2e086d88fa31f042f681c30af61ad43e882a309360b143e547d18f8217b40e1857b0d6a0a8c16287c48f9f179425b84528f9b179425b874e8f971c2427384e9096e134c2f285e70f9305940b981868f8f021c02780fb00b51f1637c85e5096e1f1427384a10936121c3bc85ea8f8b179c2c284d309d51e5e22085ed0bde0d7c35a83cf0eb21a7c2ea8511022e1e6c3cb82d906320ca415181bf0d391e5e2f7879b0f8617bc1e785d5022e0f4c2e883c90bb617b434f843f0eb20d7c35a81c30f2e0ca415c831905ca1d7c2ef85390f8a157422284fe8f8b0fe429c85810abd1f0e2f1849b08911f0635a84a103c21c223dfc5050a1a143c3df82830502175a3dfc5d9051217d23dec09f00051eee158802e8f73)))) (.seq (.seq (ReplayFast.packedGroup 6 0xc72366c6ed015e1bac3a6831e8e671adc24f87850fc2178434f873305860aba399c11501ee054a37fc837097612dc25e81650df21bfc2f387190ec600ac014807d01061b2c3ab87210c921c8c3d587910f1e1ccc0cc81970e6e19fc3d14733834206cc0d546ff832a1b0a3a9c6b70ebe1f142f887870ea51d7e24f875f0daa16443e0849f0efa1b4435b87850f0e1e4c37f86ab0ee21de40d887328dff1adc3f085e10f0e16443e0849f0f261d4c3ba85df07fa14a435b87870ea616443e0849f0f261f842f0880b065e04c438f475f8be21adc3c285910f8213a43be86d10ee21de40d886ab09b61d7c149871e8ebf1b54399c81d0e3d1dd617e812b065d1d4e24f877d0da21adc3c286d50d6a0cfc1a186f90fa60aba3e0c5b50d6d1df635b849f0efa1cc241cc5eb0f1a0e3423946b78fc2178435a85ed0d6e0f441e585d50bb620e43b880250f861b442be87c1036e1d4c3e7816500321be43ba808b0dad1dd636b81a70fa21dd42bc84ad099213aa3bac07d0106127c25d84b704221f5c27481a104ee13640cb87370cfe20a23a9c5ed10721dc43e181b707aa17443e0857d0da20f2c2ed802507a2175435b87e10bc21ad42f781170ea60d841ad8775093e1c2429386ab09d21de434e84db036206340c7816500320a1440f87330196052406a80b88e6705cc01281b70dae061a3a9c5ed10721dc43e181b70f821b4435b87530bde17b441c83d50ba215f41e585db07a2175435b87e10bc21ad4193818d0f9a1ccc3af82d905ca127c2ee85df080a1bfa3a9c7790f8920e62f683cb0bb60f542e886b70fc217842f8878b0f8620e42c3849f0ea60d5c36685f10fc217842f686b70f860f542e888390f9e1b4424f85870ea60d5c274879f0d6a1fe425d858d09cd1fe61e885d502ca06ec1e585db0f1607840bd81b1031a2074399875f0df61fe42ee85df0d62106c1ec84050a5e024c1f246cd8bd61e8440285df0bce03e401286cc8ea717c43f085e10bda1adc1ea85d1093e0f2c2ed878b0ea617c43f085e10bda1adc3e183d510721f3c368849f0b0e1ad40b281bb0796176c3c5813107a217540f0817b067e063439985dd080a14bc404832f0e521e4a3a9c7a10bbe1d7c07c86cd02ba00a436048398fc217842f885ef069617b41e885d5022e0f2c2ed813107aa174435b849f107217b43f085e10d6e17c42f7834b0da20f542e883d10baa045c1e585db0f1604c435a81e10ea61ad40f085ed0be21f842f083d10baa045c24f86d10dbe0d2c1e585db0f1604c435b85210a4e1bd40db87790452065419f832f02a6103c40547538d3a0a1437c8195064e0cfc0c8818f02a21fbc3a981390e560c540ed83308e570c5409c83348ea71d4c052801d01b11d4e3a9807d0106023c37648398f42177c3af80f902ba054a36ac5e3094611223bfc1db0fea17ac29f84788df71f8408285e08fc7021c0a746d189461dea3c5c78b052e1bd235bc5ed0fc2178435a883307aa0f441e587650ba217542ed82690d6e1f042be87750f9e06ec0b280190ee200943688107072a0ff4202844d0bbe17740518113011a1f8c36786fb0116034406f818d0efe05bc01d80c100111dfe3a9877f0bb6009414b813101b11dfe3bf817503051dfe1b5836d00051f8e0468019017a030c01746d18d6a05940dd857d0f821f842f086d10bd605cc24f87e70f5215640c185df0a76064c07c804f014604a407746b78bda0f542e888330eca09a41e585db07a217543f085e10d6a17c409885910d6e1f3c0b280190fc6041c1fe84050bbe17740518113011a1b3c0ae80d102aa03243bf85050f1614aa3bfc0290276028c06c80df01791f8e2c8849f0fc2178409885d10baa1ad42ab87e30a6214bc2ee80ff02261dfc1ab87d1097a021c0f6803502aa073c0e5477f8ba217542ee808d0fc2178408980ff0d6a1dfc0b080eb01da054c0a680bd0056034c066477f806a039a35bc3d50ba21f841e583d10baa127c2f885db0bc217bc08b834b0d6e041c1fe84050bbe177404686fa8d6f17842f885ef06960f442ea811707aa1744419876504d20f2c2c885db0262097412c86b50dde156435b85e107a217542f781170f36022c0a883250efe081c36a46b789d21e7c3e68325068a1adc0a9807d010603e437585df0a820ccc06e83368d6f04c40a8477587aa17441e585db07a217543f085e10bde045c3ba810707fa10142ef85dd014604a404686cf02ba03440aa87530056179434e8509023a1ada3bac57d0eca1f041e585db07aa17443f085e10da217ac3b8849f02e61ea42ac85df0a7603e402780a302521dd439484db09d11dd60eb81df01dd1f361e885d50bde045c3cd86d50efd1d3e35a85e502ca06ec3a787bf050e17ba3a7c503033a00642ea46ef860a0b942ab47478be20d4c3a386be8f3f1e4c3fa47338ba203fc39947f78fee0bb4178879f0bd51fde17785de8e1b1ad437c85e28fc31d641e783c90bb617543f083d70eb2127c39285ed093e1e1435a870d0b320d4c1a485ef0fee0f3c2f285d504fe1bbc3e882c7101d1c361e4870d0bda0a3c24f87850e9e1ad43e681eb093e1c943ba81c107ae0f4c1e787590bda17442ea87e510721caa3e6c49f0f9a1cbc381849f0e4a1ad40f6883f07ee1bcc2d183d70bda0d542f686b502ca06ec1e487590bb61b6436246f38b1e) (.seq (ReplayFast.packedGroup 6 0x7400180c70d711dfe38885d0901b203419a83310bd6121c3bf47258fc21ad43fe805900b600cc35046ef860a0b94377847f0abd1f863f084a50d6a07b439247e18fc2178435b849f0f0a1b443ec85f106aa1e1c3df85eb0f42177c0958713054a0b0c3c685890e8e174407c814f0116206c3c685890f7e17ac24f87e10bc21b443ec85f10f42177c09586b706aa1e143c38713054a0b0c3a385d101f2053c04588050bce0ae436a80b9015a020c03e80290db6054c37480f90fd91ba616483430d7e0cc40d582f7021a09bc0fd86e901321bb23a3c78d0b121c4c3f085e10da21f642f8849f0f7e1e842ef812b0bd61adc3c383550f0a1d1c3c687830fee1e3435b849f0f0a1b443f085e10fb217c41aa87870e260a9416282c30f7e1e842ef812b0daa1ad407b81530226175437c85e5096e142c22747f78bba14bc2068589093e1efc3d085df0fc2178436887d90be21fdc180855c8e8f1afc3a3881b8fea206a3c6c6b7093e1e1436887e10bc21f642f883550f0e1c4c15282c505820d0c19482c30f7e1e842ef812b0bd61b5435a85ef0e8a1a7c3c687f50efe20e423b8747066a015c40d854d0e661f9c07c817b02fa054c077816d02d6004418b80ad0fd60c8418786a88e671efc3f085e10da21f642f8878d0fea20e42f586b7093e1e142f7871306aa1e1c3d085df02561dfc3a3881b0a9a11dc39985dd080a0a9416185d10dc21db43ee83ad075e00ac2ea811704f6032415d82a28f1b1adc2f7869f0da21d1424f87850fc217843ec85f106aa1e1c38982a506861efc3d085df025617ac35f83310f1a0bec18087a5099e132c26284750232179c02b882b00fa008c15b807890571c643b1861b10561d0c31d876f062a0c4c18887370cfe1e8c414878f07321e443d587049057189c311478d85fa0c043c647138fc2178436887d90be2127c3df87a10bbe04ac2f586b70f0e0d5441987131056174420687930b12204c2ac83010f821f842f086d10fb217c424f87bf0f42177c35b882b0ba21e4c2c487e310660c1c07b88130bb91f8e0958355067a1f8a3e0c32f0fea11dc3b683cd0baa177404d83b28f271adc41586d504ae1f842f086d10fb217c424f87bf0f42177c095878706aa1e142f787450d3e1b8415383290f4a0c6a3dfc6d10fc217843ec87bf0f261f0425e85890fa21ad410182010f9e17ba3e0c6b7093e1e1436887e10bc21f642f883550f0e1f0415282c50daa0d0c3df87750bbe0ff43c98589059e0b1c16586b50ffe022c11a47ff8fa212dc25885e502ca061c3ff85d5104220240e985310399208641083c50bb51efe41a85f08f271b4435b849f0f0a1f842f087d90be20d543c387c1054a17bc16187930fc2178435b86d10fb217c41aa8787093e1e143e082a506861dd42ef83fd0e8a0ca435a85ef0d3e200c37382b90daa1c643b182ed05fe0be43df86fb0daa177c1fe86d10e8a1adc24f87850fc217843ec85f106aa1e1c3e082a506521ad42f7869f10060b1415c83430f062044405817b04861fac188816d05c60b94411880d0f7a1d2405a80028e93156c08b8749022a045c2ea83ad0bb91d2609f8131077e027405980be8df71bec09b832b0262049c09a88230642176c08a811b023204fc16f82e50bba1c0436d87b707e20fbc3f8867f07b20dfc40086a706de1e7436587410eae1d6c31e86530c86196c3a446fb8f7e1f842f086d10fb217c435b83550f0e127c3c287c1054a0b0c37d87e28f2720843df86fb0f26176c3f085e1022e0f142ea4793810e05323d2c5ef06520b0c3f085e10d6e0d5435a831902a20b7c3d247bf8fc2178436887d90be217443ca86b7093e1e1436887e10bc21f642f883550f0e1f0415282c50daa17443c183430e8a0ca435a85ef0d3e200c198831110171ad4408817b02fa05b40b581770d511f063f085e10da21f642f8849f0f82162440587c10d6e127c41585d10fc2178436887d90be21e1c1aa878506860a9c3df87e10bc21f642f886b7079a1e1c34e85d504fe0a9a405c80b04421e4a405c6b7105617442068833093e1f842f086d10fb217c43e0858910161e1c1aa87888f831adc41586d504ae096c3f085e10da21f642f8878706aa127c3c285ef0e8a1a7c15382c306521b8418d87c104560cb4375808302a11f063f085e10da21f642f888330d6e127c389882b0ba2103435a85ef06aa1a7c3a287870f0a0a9c19486e106320b942ad82ff06861e2619781310bb61adc41587888dc31b842e846d18d6e127c3c286d50fc2178435a86d10b221f043e884e90efa1d7c150829f06be0d542f785f1106e12dc25e87090d561dc426d816502e606140d381b1033a009c40f475f8b221f043e8849f09d21df425386d10d6e1e1436a87e10bc21ad43af85eb0f8a1e8440284d1099e17c42ef878702561d4c20784050bba1ccc37f85ee8ea71d7c3e285f1093e1e842ef85910f8213a42f584d10fc2178409586b70f0e1d4c19783010fee133c40287d10efa129c36887850daa1ad42ac84f50ba203e437f87e10bc2127c3af87a10bbe1f142f885910f8213a42f584d102561adc3c38753065e1fdc180855909ea174407c86d50aba0cc43be86d10f0a1ad42f7869f062a0b9415782c306520ae4162814f01721b6c37c807d0bde178435a883b0baa1b7408b808f0122020c36681ff0626) (ReplayFast.packedGroup 6 0x1cfc2ef812b0d86056c19e805b00b21f2c3fe8045009600cc3e287f310191d163b985ef0e221a7c3c387dd0d6a102c20083f9080e17742ef85d105c60f5c3a282ab06520ae43f588030f4e1fb435d86b1015a025c35447a7820602e23eec7730bde1c443f086b5106620b42e8840307f6101c3b285dd0bbe17840f68115010e1f540ad87dc8ee717bc38887e10d6a1dcc3a287a70e32021c3c3869f05560b0c19482b3058a200c3cf880b0f3e1c442f787730e8a1e9c38c869f0f0e0aac15c82b306520b0c3f080870d6a046408a81110236177437685ef0e32045c2ea81150bba1e7c38887730e8a1e9c34f86b50f0e0aac19482b905660d0c3ec87e1010e07b436d87e10d6a07b408c87110d3e1e1c15582b30586021c3708105029e1b0c02c805b026a177c01987f3009a1eb236dc321101a0b7c172812b027e177c02c805b0f5a00e402686db022a177408b811b0baa0eb41f046db8db60ec400287bd01391b6e36d85d08ddb178c3b287830ba2041436186b10172177c3f8875100b21bb401c831310020b9419046ed8bba1f8435a805900b600cc01c800d07c21bb42a387fb00921e62405c7dd029a0c6418d85df020a0c442e887830bc6070c0f6880b02f61eb40e4805c8ea31f8435a81e3007e1eb402f479f8bde1c443b987450f4e1c6434f86b50f0e0aac19488030f3e17bc38c81170ea11e7e18c831b0f860c4435a82e505be0b6438885950d3e1e1c15582c505720b3c15987d90fc2021c0e181ed0f3e1ad40f684870936202c2f5479f8aba1e7c2f8808b0e791e7e274879f0ec61e0c2e285d10d7e041409a87fd00b21c9405c8033015e1fca3b1c7e10d6a07b4043817b101607242f580590a7a03ec2ef47198f4e1dcc3a285ef0e221c643b186b50bc21e1c34f82ab06521b2441783190fde0c6c17183150622177439b841d082a107c33f85d50d4e1e540388081002a084c0188121056a01da3cac79d0f2a1d043a1875b0c761ebc3b786490e0a1c843d587570f221e3c3d1839f0d961b1c03d80810d951b1e3e187110baa1e1c15585e103860f243ef85db0042209a3cac6190c4a187a364c7110bde1dcc3a287a70bc21e1c34f82ab058e165435a844307a60f3c3e183c90ba2175428887df0386176c00c8165033a201c22b85df097212ac36447a78ee617bc38888330eee021c34f882d0eca17440e187a705861e542f787730e221a7c3bb88330eca070c3d382b306860ca412b825b0d6a07b4363825f0bc6097c13084468d8f1e1c3ec80870e8a165436387110f0e021c0a281410efd1b1e18c831b0d8e021c2f78711025603ec378815b064a1c9418d46c785ca1bbc39285df0abe17ac0a18541106a0cba3cac6e10f2a05423b9c5ef0d6a1dcc36387310e211b1e2f787110d3e1c1c3f080870d721b1c35a883b0f06126c38e85c30ef51c762e88781020a070c2e5871d055e1e6c16182b305720b940a787fd00b2016c05c8321026a00cc00687f28f3716442798556907717bc388869f0fc2021c35c86c70d6a178c0e1871d055e200c15982c50e1a05ec41d85d5022e0c6418d81c90622017402c880b01f61eb42ef477b89e61d92398c82d0e611c7638886c706520aba388c7110bda1cbc38e849b0ef51c7638b85d1020a17b438e88370d72021c3cd86e28e3b1ad42f7871d0d6e1cbc2f785ed0d721c5c043873f0fe91c763b986b70e5e1c5c04387f50d6e1cbc2f686b90fc21c5c043879b0e3a13cc3a687170d6e1cbc2f785ed0d72021c3cd81170baa1b8c41d474d829a056c0ca805b0e1a1eb43a685e30fc21ad42f68717010e1ae402c803300b61ff42f7879b0ff601343f9831b064a0c9c0ab81310bb61da40db87788e3b1d9c3b286b70e5e17bc2f686b90fc21c5c043879b0d6a1c742f785ed0e4e1c5a38ec14d02b6065419280590ffa016c386871d0d6a00cc2f785ed0b221ae43cd831906360b6416f81c90d421e14243853d0ab11e160bf81770bd51cfe3f080870d6a0fd42ee873f0fa91fd62ef812b029e1c5c09586b70bde17b435c87e1010e1ad40ad833d00b21ff402d87c70066012c02280510bd61f143cc87f3090e0c0423b87f506651b8e38681950dc51eb62f584870f591ade2f68717020a1cc235cc6b503e207b43c04767893611323ccc5eb08e611f423a479b8fc217b435a88330f36163441b87990ece1ad41018205040217bc2f2850108a91d9e25e8171041e07f41eb83d507a20f2c3b284e709d617842e885d50bb607b40dd847d010e041400c81310f161b043b385eb02b606543b888350d4a016c0c181d50fc2021c35a86b9065e043c19d86b700b2016c3fd800b00661bb235bc339005d1ae6197833d02ad1e662f6879b106e163441987e10d6a1e642f6879b106e20cc35a83d707aa0f441e587650bc217442ea85db03da021c12c825d020a0064098878b0d821d9c0ad833d0ee21dfa3ccc3d707aa0f441e587650bc217442ea85db03da021c082801902621e2c3cc815b034a0cf43b387d50d7214043a746b98bce1dc439d85dd098e1354406852f0d72106c2b285708d73209425684bb07451dfe392880c8f3717bc3cd87e10d6a20cc3b281ed0bde17b438b80870efe096412e810507a20f2c3cc85d50bb6056c0af8325022e04c43c5872500b21f3418d803305aa09d435c80a5014e1aa235cc0d901b6))) (.seq (ReplayFast.packedGroup 6 0x1774085834b06ae0d5409e83f5080617bc2f685df0ba220dc1e585db0f161f1c05185eb100a1ae441984f30d4606343864805890e201427385e70a3a12dc25e88190a56068c3a7469d8f861b0c2cb869d0d6a1f0c0f686c30fb61784043834b06aa17bc2f688370ef60f441e585d50bb600643ea8835106613cc291870d0dea009436b48358d861f6c2f083550bda0f2c2ed878b069617bc41b83d10baa00643bd8351010e1f0c2cb85dd0a5e155c24385eb106a1f840d787b9103a009422d873b0a42137c26384d510491f8636187db0bc20d2c2f783550bda0f541e885dd0fc217443f883b48fc314bc2e887e1020a0f2c2ed87c70e6e0f6420d83e48e6f021c35a87c303da1cdc33f86a70f3a1d043ad805b0ff601643fe804d006600e435683e10e3610b440a469d8be21d840db87590bc2021c3ec83d507a20f2c2e885d50bb6041401287c502b61ee400c88370d3a1ce42f7852106b6205c3ae85df026614e42ba84df0a4e1ea23e2c7e10eb217843ec83d50ba2041404387c50d6a1f0c0f687370cfe1a9c3ce87410eb6016c02c804d006620c435683a107362052418c7e10d6a1ff402d805910621f843fd8045009217ac3cc85430bbd20c6019871b0d591d663e18761036e0f5c1e783c90eb217b42ea85db10620a4c01287e50552209c3ef47d58fc21f6c2f086c306aa17b41ea85d1020a0f442ea813d010e1ad43e181ed0faa044c0ad81548fb71ad43e181ed0d86165c1eb83cf07921d642f685d50bb61f6c0e1834906a61f9415485ef0fbe0b1c162880f0d4a1c323e3c5df0d860d542f686b90fc21f1c02782fd01ea04ec05180ee8ef720dc0dd877b0bc51c6e39b867f0d4e1e743a0875b0e360e741cb87230f561ec2391c7230c921c843ab86e50f621ecc3a18067073a1fa238dc7370cfe1a9c3ce87410eb6196438d86f70e2a1ed43d9879107321eaa3c8c7230c921c843ab879107321ec23c8c7230c921c843ab86e50f661d0c03587e88f571d5c3d587210f2219243c787af00da1e8a39bc6830e6e1bf4123824b0dce1eda361c7e10d8617c43aa876b0eee1d5436185f10fc21ad435c87070d721f843bb87550d8617c435a8833106e1dc43e28765036a05940b987590bc2021c08587670f951c1e41b87710f8a06d4383808702161f2c0c5870d09361f243c0476b8fb217843b587070bda17843aa882d080e17423b5c83108160fe420387c50bbe17443b587ca8eef1ddc36185f10fb21f843aa87770216021c2f786c30be21f143e5815b0dba1f843bb80870eaa042c36185f10f8a1f2c0ad85ef08020fe42ee85df022a055c094871e8dbb1b7439647558eaa1b0c2f8872f0eee1eec3cb87d9106e1ae43f080870d6a13d427985d10e1a04140ca818b031a053402c86b10faa00e42ee852f085e1fc41f047558d8617c439787770f761e5c3ec8771106e06d43e286b90fc2021c35a876502e605940c3819503161f543e385dd0bbe14bc29c87550212016c02983d50796053c3a5843d07dd1eee35a87d9106e20cc3b281650f8a1dc40b981b50d721d9c35a87d910661f1435c87e1010e1f543e385dd0bbe14bc3dd87548ecf062c3b381828eef1b0c2f885e1079e17541e485db0e0e17b43f2875910621d843ef8025037e209c151472f8d8617c43f0872f0eee021c3ec86b90f8a1dc4398871709ea13cc2e885e3020a06dc0b987cd0ef206540c5814f0f8e016c02985df0a7210f41f783b90e951f36279826b0d4606340be47178d8617c43bb87d90ee21f1435c872f0eca06dc38b86c30be21ddc3ec85ef0f9a1a7c3b88765036e1f142be86b90fc21cbc0c5818d058a1f1c15785df053a0a4c29c85db08761c0426685370ae91c062ba84d90e0217ac02983888e030fbc38083b70d5d1f3636185f10f8a1ddc3ec87710eca06dc35c872f0e2e1cc436185f10eee1f6404381950f9a1ddc2f787270bd91f361ea86af02991c5e3b387788e631b0c2f887970eef1cbc2f786c30be2178441887070bda1a7c1e485db0f860f3c3b087df0fb6070c2ea8025104e0aaa397c6c30be21cbc3bb87310fb11cbe39787170f7617b238bc717010e17b42f786c30be20f541e885d10baa041436e815b064a1f342be86b90fc220cc35a82e50dde1d542f587c70bbd1eee1ea85d109ee09a43b246c38d861eec3b987110fc21ad43eb80870f0e1b043e982b3058e0b143e187cf038607b40b286f90faa1e0c24d85dd10020f3c2e085bf0baa09fc00c819d0b1e12f427348018fc2174408287730a5e021c3dd86b505860acc15c814d0faa016405b842f00721fc440046c38bbe1b043eb80fb010e1c443dd87870fa60b0c36187bb0e221f0c1e983c90386174440385da8d831c443eb80870ee620dc1eb83d507a20f2c29285d10baa176c37a810500321b040dc80250da51f5e3dd87730e221ad42f0858b0f0e0f3c2ea87e50e0e1f4c16382c50f861f7c0e181ed02ca006438687d70936139c2788089044e20f23ddc8330eca1c440e1882d0ba21e1c3bb80870ee60f341ea83c70f9e17543ec85db0a3e1f9400c86f5054e00943dd47d3854a0aac0df87d28ee71c443f086b50bde1dcc3ee87870d3e1d142f0808702161cfc0f881ed03c600fc35c87350bd60aac2a782b30f32017c3a883850e16177a39fc7e10ee61d142f0810b0e22021c3c385ef0d6a) (.seq (ReplayFast.packedGroup 1 0x17442ea85db004a1ee400c8013002a179441b87390bde12ac40b875d0bbe04bc1fa871b0bba1b3c05286ac8d871a743e186c30b2e17c43ed87d50bc2) (ReplayFast.packedGroup 0 0x1f0c34e86c30ec21d643e281b70bc2056c06280870fb2042c1ea83d10796)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem oldCert7 : (ReplayFast.runProg 6 (ReplayFast.evenMask 15) (ReplayFast.fromStore2 oldStore7, ReplayFast.get4 (ReplayFast.fromStore2 oldStore7) 0) oldProg7).2 = 0 := by decide +kernel
set_option maxHeartbeats 4000000 in
theorem budget (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 2) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 15:= by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48):= by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1):= by
        split
        · rename_i ok
          split
          · rename_i mem
            have m:= List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l:= (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p:= by
    have nd : l.Nodup:= List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩:= List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9:= by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have:= sub (adjacent 0); have x1:= sub (adjacent 12); have x2:= sub (adjacent 48); omega)

set_option maxHeartbeats 4000000 in
theorem tight (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 1) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 14:= by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48):= by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1):= by
        split
        · rename_i ok
          split
          · rename_i mem
            have m:= List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l:= (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p:= by
    have nd : l.Nodup:= List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩:= List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9:= by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have:= sub (adjacent 0); have x1:= sub (adjacent 12); have x2:= sub (adjacent 48); omega)

set_option maxHeartbeats 4000000 in
theorem strictBound (adjacent : Nat → Nat → Bool) (odd : Nat → Bool)
    (pool : Nat → Nat → Nat → Bool)
    (ident : ∀ i j u, pool i j u = (adjacent 0 u || adjacent 12 u || adjacent 48 u || u == i || u == j)) (w : List Nat) (x y : Nat)
    (bal : ((List.range 64).filter fun u => !w.contains u).countP (fun u => odd u == true) = 9)
    (a : w.countP (adjacent 0) ≤ 0) (b : w.countP (adjacent 12) ≤ 2)
    (c : w.countP (adjacent 48) ≤ 2) (hx : x ∉ w) (hy : y ∉ w) :
    ((List.range 64).filter odd).countP (pool x y) ≤ 13:= by
  have cover (l : List Nat) :
      l.countP (pool x y) ≤ (l.filter fun u => !w.contains u).length +
      (l.filter w.contains).countP (adjacent 0) + (l.filter w.contains).countP (adjacent 12) +
      (l.filter w.contains).countP (adjacent 48):= by
    induction l with
    | nil => simp
    | cons u l ih =>
      have step : (if pool x y u then 1 else 0) ≤ (if w.contains u then
          (if adjacent 0 u then 1 else 0)+(if adjacent 12 u then 1 else 0)+(if adjacent 48 u then 1 else 0) else 1):= by
        split
        · rename_i ok
          split
          · rename_i mem
            have m:= List.contains_iff_mem.mp mem
            simp [ident,show u ≠ x by intro e; exact hx (e ▸ m),show u ≠ y by intro e; exact hy (e ▸ m)] at ok
            split <;> split <;> split <;> simp_all
          · omega
        · omega
      cases e : w.contains u <;> simp only [List.filter_cons,List.countP_cons,List.length_cons,e,Bool.not_true,Bool.not_false,ite_true,ite_false,Bool.false_eq_true] at * <;> omega
  let l:= (List.range 64).filter odd
  have sub (p : Nat → Bool) : (l.filter w.contains).countP p ≤ w.countP p:= by
    have nd : l.Nodup:= List.nodup_range.sublist List.filter_sublist
    simp only [List.countP_eq_length_filter]
    apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
    intro u hu
    obtain ⟨mem,ok⟩:= List.mem_filter.mp hu
    exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp (List.mem_filter.mp mem).2,ok⟩
  have bound : (l.filter fun u => !w.contains u).length = 9:= by
    simpa [l,List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
  exact Nat.le_trans (cover l) (by have:= sub (adjacent 0); have x1:= sub (adjacent 12); have x2:= sub (adjacent 48); omega)
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 10000 in
theorem sharedRootFacts :
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d

 let track : List Nat:= [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31,32,35,37,38,41,42,44,47,49,50,52,55,56,59,61,62]
 let c:= fun i j : Nat => j ≤ (track.take i).countP (fun x => !w.contains x)
 ((¬f 2 → ¬f 3 → ¬f 5 → ¬f 9 → ¬f 17 → ¬f 33 → ¬f 129 → False)) ∧
 ((f 3 → f 7 → f 11 → False)) ∧
 ((f 6 → f 14 → f 22 → False)) ∧
 ((f 6 → f 22 → f 38 → False)) ∧
 ((f 3 → f 7 → f 23 → False)) ∧
 ((f 7 → f 15 → f 23 → False)) ∧
 ((f 7 → f 23 → f 39 → False)) ∧
 ((¬f 4 → ¬f 6 → ¬f 7 → ¬f 16 → ¬f 24 → ¬f 40 → ¬f 136 → False)) ∧
 ((f 10 → f 12 → f 14 → f 42 → False)) ∧
 ((f 2 → f 10 → f 12 → f 42 → False)) ∧
 ((f 10 → f 12 → f 26 → f 42 → False)) ∧
 ((f 10 → f 12 → f 42 → f 74 → False)) ∧
 ((f 11 → f 12 → f 15 → f 43 → False)) ∧
 ((f 3 → f 11 → f 12 → f 27 → False)) ∧
 ((f 3 → f 11 → f 12 → f 43 → False)) ∧
 ((f 11 → f 12 → f 27 → f 43 → False)) ∧
 ((f 11 → f 12 → f 27 → f 75 → False)) ∧
 ((f 11 → f 12 → f 75 → f 76 → False)) ∧
 ((¬f 4 → ¬f 10 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False)) ∧
 ((¬f 4 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False)) ∧
 ((f 136 → f 140 → False)) ∧
 ((f 14 → f 29 → False)) ∧
 ((f 15 → f 29 → False)) ∧
 ((f 29 → f 45 → False)) ∧
 ((¬f 5 → ¬f 9 → ¬f 14 → ¬f 15 → ¬f 29 → ¬f 45 → ¬f 141 → False)) ∧
 ((f 14 → f 78 → False)) ∧
 ((f 129 → f 141 → False)) ∧
 ((f 12 → f 15 → f 16 → False)) ∧
 ((f 12 → f 14 → f 16 → False)) ∧
 ((f 12 → f 16 → f 32 → False)) ∧
 ((f 12 → f 16 → f 48 → False)) ∧
 ((f 16 → f 32 → f 48 → False)) ∧
 ((f 18 → f 20 → f 22 → f 26 → False)) ∧
 ((f 18 → f 22 → f 26 → f 82 → False)) ∧
 ((f 19 → f 20 → f 23 → f 27 → False)) ∧
 ((f 19 → f 23 → f 27 → f 83 → False)) ∧
 ((¬f 4 → ¬f 18 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False)) ∧
 ((¬f 4 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False)) ∧
 ((f 140 → f 148 → False)) ∧
 ((f 21 → f 22 → f 23 → f 53 → False)) ∧
 ((¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False)) ∧
 ((¬f 6 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False)) ∧
 ((¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False)) ∧
 ((f 148 → f 151 → False)) ∧
 ((¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False)) ∧
 ((f 20 → f 27 → f 28 → f 32 → False)) ∧
 ((f 12 → f 27 → f 28 → f 32 → False)) ∧
 ((f 12 → f 20 → f 27 → f 28 → False)) ∧
 ((f 20 → f 26 → f 28 → f 32 → False)) ∧
 ((f 12 → f 26 → f 28 → f 32 → False)) ∧
 ((f 12 → f 20 → f 26 → f 28 → False)) ∧
 ((f 12 → f 20 → f 28 → f 32 → False)) ∧
 ((f 29 → f 30 → f 61 → False)) ∧
 ((f 22 → f 29 → f 30 → f 32 → False)) ∧
 ((f 22 → f 26 → f 30 → f 32 → False)) ∧
 ((f 26 → f 30 → f 32 → f 62 → False)) ∧
 ((f 27 → f 31 → f 32 → f 63 → False)) ∧
 ((f 23 → f 31 → f 32 → f 63 → False)) ∧
 ((f 23 → f 27 → f 31 → f 63 → False)) ∧
 ((f 30 → f 31 → f 32 → f 96 → False)) ∧
 ((f 28 → f 31 → f 32 → f 96 → False)) ∧
 ((f 28 → f 30 → f 32 → f 96 → False)) ∧
 ((f 30 → f 32 → f 64 → f 96 → False)) ∧
 ((¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 160 → False)) ∧
 ((f 140 → f 160 → False)) ∧
 ((f 148 → f 160 → False)) ∧
 ((f 34 → f 36 → f 38 → f 42 → False)) ∧
 ((f 34 → f 36 → f 42 → f 50 → False)) ∧
 ((f 2 → f 34 → f 36 → f 42 → False)) ∧
 ((f 34 → f 38 → f 42 → f 46 → False)) ∧
 ((f 35 → f 36 → f 39 → f 43 → False)) ∧
 ((f 3 → f 35 → f 36 → f 43 → False)) ∧
 ((¬f 4 → ¬f 34 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False)) ∧
 ((¬f 4 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False)) ∧
 ((¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 100 → ¬f 164 → False)) ∧
 ((¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 164 → False)) ∧
 ((f 136 → f 164 → False)) ∧
 ((f 140 → f 164 → False)) ∧
 ((f 148 → f 164 → False)) ∧
 ((f 150 → f 164 → False)) ∧
 ((f 160 → f 164 → False)) ∧
 ((¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False)) ∧
 ((f 160 → f 166 → False)) ∧
 ((f 164 → f 166 → False)) ∧
 ((¬f 7 → ¬f 35 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False)) ∧
 ((f 140 → f 167 → False)) ∧
 ((f 164 → f 167 → False)) ∧
 ((f 36 → f 38 → f 40 → False)) ∧
 ((f 36 → f 40 → f 48 → False)) ∧
 ((f 36 → f 40 → f 56 → False)) ∧
 ((¬f 10 → ¬f 34 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False)) ∧
 ((f 43 → f 47 → f 59 → f 63 → False)) ∧
 ((f 140 → f 171 → False)) ∧
 ((f 12 → f 42 → f 43 → f 44 → False)) ∧
 ((f 12 → f 36 → f 42 → f 44 → False)) ∧
 ((f 12 → f 42 → f 44 → f 108 → False)) ∧
 ((f 38 → f 42 → f 45 → f 46 → False)) ∧
 ((f 38 → f 42 → f 46 → f 48 → False)) ∧
 ((f 42 → f 46 → f 48 → f 110 → False)) ∧
 ((f 38 → f 42 → f 46 → f 62 → False)) ∧
 ((f 14 → f 38 → f 42 → f 46 → False)) ∧
 ((f 38 → f 42 → f 46 → f 110 → False)) ∧
 ((f 39 → f 43 → f 47 → f 48 → False)) ∧
 ((f 43 → f 47 → f 48 → f 63 → False)) ∧
 ((f 43 → f 47 → f 48 → f 111 → False)) ∧
 ((f 39 → f 47 → f 48 → f 63 → False)) ∧
 ((f 47 → f 48 → f 63 → f 111 → False)) ∧
 ((f 39 → f 43 → f 47 → f 63 → False)) ∧
 ((f 43 → f 47 → f 63 → f 111 → False)) ∧
 ((f 39 → f 47 → f 63 → f 111 → False)) ∧
 ((¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 176 → False)) ∧
 ((f 140 → f 176 → False)) ∧
 ((f 164 → f 176 → False)) ∧
 ((f 50 → f 51 → False)) ∧
 ((f 50 → f 53 → False)) ∧
 ((f 50 → f 57 → False)) ∧
 ((f 51 → f 53 → False)) ∧
 ((f 51 → f 57 → False)) ∧
 ((f 53 → f 57 → False)) ∧
 ((¬f 17 → ¬f 33 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 177 → False)) ∧
 ((f 129 → f 177 → False)) ∧
 ((f 36 → f 52 → f 56 → f 60 → False)) ∧
 ((f 52 → f 56 → f 60 → f 116 → False)) ∧
 ((f 20 → f 36 → f 52 → f 56 → False)) ∧
 ((f 36 → f 52 → f 56 → f 116 → False)) ∧
 ((f 20 → f 52 → f 56 → f 116 → False)) ∧
 ((f 20 → f 36 → f 52 → f 60 → False)) ∧
 ((f 22 → f 38 → f 54 → f 56 → False)) ∧
 ((f 22 → f 54 → f 56 → f 118 → False)) ∧
 ((f 39 → f 55 → f 56 → f 63 → False)) ∧
 ((f 23 → f 55 → f 56 → f 63 → False)) ∧
 ((f 55 → f 56 → f 63 → f 119 → False)) ∧
 ((f 23 → f 39 → f 55 → f 63 → False)) ∧
 ((f 23 → f 55 → f 63 → f 119 → False)) ∧
 ((f 55 → f 56 → f 63 → f 64 → False)) ∧
 ((f 55 → f 56 → f 64 → f 120 → False)) ∧
 ((f 54 → f 56 → f 64 → f 120 → False)) ∧
 ((¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 120 → ¬f 184 → False)) ∧
 ((¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 184 → False)) ∧
 ((f 140 → f 184 → False)) ∧
 ((f 150 → f 184 → False)) ∧
 ((f 164 → f 184 → False)) ∧
 ((f 166 → f 184 → False)) ∧
 ((f 26 → f 42 → f 58 → f 62 → False)) ∧
 ((f 43 → f 59 → f 60 → f 63 → False)) ∧
 ((f 43 → f 59 → f 63 → f 123 → False)) ∧
 ((f 27 → f 59 → f 63 → f 123 → False)) ∧
 ((f 27 → f 43 → f 59 → f 123 → False)) ∧
 ((f 52 → f 58 → f 60 → f 124 → False)) ∧
 ((f 28 → f 52 → f 60 → f 124 → False)) ∧
 ((¬f 31 → ¬f 47 → ¬f 55 → ¬f 59 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False)) ∧
 ((¬f 31 → ¬f 47 → ¬f 55 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False)) ∧
 ((¬f 31 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False)) ∧
 ((f 136 → f 191 → False)) ∧
 ((f 140 → f 191 → False)) ∧
 ((f 160 → f 191 → False)) ∧
 ((f 164 → f 191 → False)) ∧
 ((f 176 → f 191 → False)) ∧
 ((f 56 → f 62 → f 63 → f 64 → False)) ∧
 ((f 32 → f 62 → f 63 → f 64 → False)) ∧
 ((f 32 → f 60 → f 63 → f 64 → False)) ∧
 ((f 48 → f 56 → f 63 → f 64 → False)) ∧
 ((f 32 → f 56 → f 63 → f 64 → False)) ∧
 ((f 32 → f 48 → f 63 → f 64 → False)) ∧
 ((f 32 → f 56 → f 62 → f 64 → False)) ∧
 ((f 32 → f 48 → f 60 → f 64 → False)) ∧
 ((¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 106 → False)) ∧
 ((¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 90 → False)) ∧
 ((f 75 → f 76 → f 91 → f 107 → False)) ∧
 ((¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 91 → False)) ∧
 ((f 78 → f 79 → False)) ∧
 ((f 78 → f 93 → False)) ∧
 ((f 79 → f 93 → False)) ∧
 ((¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False)) ∧
 ((f 74 → f 78 → f 94 → False)) ∧
 ((f 74 → f 78 → f 110 → False)) ∧
 ((f 78 → f 94 → f 110 → False)) ∧
 ((f 82 → f 84 → f 86 → f 90 → False)) ∧
 ((f 18 → f 82 → f 84 → f 90 → False)) ∧
 ((¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 86 → ¬f 90 → ¬f 114 → False)) ∧
 ((f 83 → f 84 → f 87 → f 91 → False)) ∧
 ((¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 87 → ¬f 91 → ¬f 115 → False)) ∧
 ((f 89 → f 90 → f 91 → f 93 → False)) ∧
 ((¬f 26 → ¬f 82 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False)) ∧
 ((f 27 → f 75 → f 91 → f 95 → False)) ∧
 ((f 90 → f 93 → f 94 → f 96 → False)) ∧
 ((f 93 → f 94 → f 96 → f 126 → False)) ∧
 ((f 90 → f 93 → f 94 → f 126 → False)) ∧
 ((f 86 → f 90 → f 94 → f 96 → False)) ∧
 ((f 78 → f 90 → f 94 → f 96 → False)) ∧
 ((f 90 → f 94 → f 96 → f 126 → False)) ∧
 ((f 86 → f 94 → f 96 → f 126 → False)) ∧
 ((f 78 → f 94 → f 96 → f 126 → False)) ∧
 ((f 91 → f 93 → f 95 → f 96 → False)) ∧
 ((f 87 → f 91 → f 95 → f 96 → False)) ∧
 ((f 79 → f 91 → f 95 → f 96 → False)) ∧
 ((f 91 → f 95 → f 96 → f 127 → False)) ∧
 ((f 97 → f 98 → False)) ∧
 ((f 97 → f 99 → False)) ∧
 ((f 97 → f 101 → False)) ∧
 ((f 97 → f 105 → False)) ∧
 ((f 33 → f 97 → False)) ∧
 ((¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 116 → False)) ∧
 ((¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → False)) ∧
 ((¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False)) ∧
 ((¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False)) ∧
 ((¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 118 → False)) ∧
 ((¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → False)) ∧
 ((¬f 38 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False)) ∧
 ((¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False)) ∧
 ((¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → False)) ∧
 ((¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False)) ∧
 ((¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False)) ∧
 ((¬f 42 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False)) ∧
 ((f 75 → f 107 → f 111 → f 123 → False)) ∧
 ((¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 123 → False)) ∧
 ((¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → False)) ∧
 ((¬f 43 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False)) ∧
 ((f 107 → f 108 → f 111 → f 112 → False)) ∧
 ((f 107 → f 108 → f 123 → f 124 → False)) ∧
 ((f 107 → f 108 → f 112 → f 124 → False)) ∧
 ((f 106 → f 108 → f 112 → f 124 → False)) ∧
 ((f 76 → f 106 → f 108 → f 124 → False)) ∧
 ((f 100 → f 108 → f 112 → f 124 → False)) ∧
 ((f 76 → f 108 → f 112 → f 124 → False)) ∧
 ((f 76 → f 100 → f 108 → f 124 → False)) ∧
 ((f 109 → f 110 → f 111 → False)) ∧
 ((f 109 → f 110 → f 112 → f 126 → False)) ∧
 ((f 106 → f 110 → f 112 → f 126 → False)) ∧
 ((f 102 → f 110 → f 112 → f 126 → False)) ∧
 ((f 78 → f 110 → f 112 → f 126 → False)) ∧
 ((f 46 → f 110 → f 112 → f 126 → False)) ∧
 ((f 107 → f 109 → f 111 → f 112 → False)) ∧
 ((f 103 → f 109 → f 111 → f 112 → False)) ∧
 ((f 109 → f 111 → f 112 → f 127 → False)) ∧
 ((f 103 → f 107 → f 111 → f 112 → False)) ∧
 ((f 107 → f 111 → f 112 → f 127 → False)) ∧
 ((f 79 → f 107 → f 111 → f 112 → False)) ∧
 ((f 47 → f 107 → f 111 → f 112 → False)) ∧
 ((f 103 → f 111 → f 112 → f 127 → False)) ∧
 ((f 79 → f 103 → f 111 → f 112 → False)) ∧
 ((f 47 → f 103 → f 111 → f 112 → False)) ∧
 ((f 47 → f 111 → f 112 → f 127 → False)) ∧
 ((¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False)) ∧
 ((¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → ¬f 128 → False)) ∧
 ((¬f 48 → ¬f 80 → ¬f 104 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False)) ∧
 ((¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False)) ∧
 ((f 97 → f 114 → False)) ∧
 ((f 97 → f 115 → False)) ∧
 ((f 97 → f 117 → False)) ∧
 ((f 97 → f 121 → False)) ∧
 ((f 100 → f 116 → f 120 → f 124 → False)) ∧
 ((f 84 → f 116 → f 120 → f 124 → False)) ∧
 ((f 52 → f 116 → f 120 → f 124 → False)) ∧
 ((f 84 → f 100 → f 116 → f 124 → False)) ∧
 ((f 52 → f 100 → f 116 → f 124 → False)) ∧
 ((f 52 → f 84 → f 116 → f 124 → False)) ∧
 ((¬f 52 → ¬f 84 → ¬f 100 → ¬f 114 → ¬f 115 → f 116 → ¬f 120 → False)) ∧
 ((f 102 → f 118 → f 120 → f 126 → False)) ∧
 ((f 86 → f 118 → f 120 → f 126 → False)) ∧
 ((f 54 → f 118 → f 120 → f 126 → False)) ∧
 ((f 103 → f 119 → f 120 → f 127 → False)) ∧
 ((f 87 → f 103 → f 119 → f 120 → False)) ∧
 ((f 55 → f 87 → f 119 → f 120 → False)) ∧
 ((¬f 55 → ¬f 87 → ¬f 103 → ¬f 115 → ¬f 117 → f 119 → ¬f 127 → False)) ∧
 ((f 106 → f 122 → f 124 → f 126 → False)) ∧
 ((f 90 → f 122 → f 124 → f 126 → False)) ∧
 ((f 58 → f 122 → f 124 → f 126 → False)) ∧
 ((f 107 → f 123 → f 124 → f 127 → False)) ∧
 ((f 91 → f 123 → f 124 → f 127 → False)) ∧
 ((f 91 → f 107 → f 123 → f 124 → False)) ∧
 ((f 59 → f 107 → f 123 → f 124 → False)) ∧
 ((f 116 → f 122 → f 123 → f 124 → False)) ∧
 ((¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → f 124 → ¬f 128 → False)) ∧
 ((¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → f 124 → ¬f 128 → False)) ∧
 ((¬f 60 → ¬f 92 → ¬f 108 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False)) ∧
 ((¬f 60 → ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False)) ∧
 ((f 94 → f 118 → f 122 → f 126 → False)) ∧
 ((f 94 → f 110 → f 122 → f 126 → False)) ∧
 ((¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → ¬f 128 → False)) ∧
 ((¬f 62 → ¬f 94 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False)) ∧
 ((¬f 62 → ¬f 110 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False)) ∧
 ((¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 123 → f 127 → ¬f 128 → False)) ∧
 ((¬f 63 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False)) ∧
 ((f 120 → f 124 → f 126 → f 128 → False)) ∧
 ((f 12 → f 32 → f 36 → f 76 → f 96 → f 100 → False)) ∧
 ((f 12 → f 32 → f 43 → f 76 → f 96 → f 107 → False)) ∧
 ((f 12 → f 32 → f 48 → f 76 → f 96 → f 112 → False)) ∧
 ((f 12 → f 32 → f 60 → f 76 → f 96 → f 124 → False)) ∧
 ((f 12 → f 36 → f 48 → f 76 → f 100 → f 112 → False)) ∧
 ((f 12 → f 48 → f 56 → f 76 → f 112 → f 120 → False)) ∧
 ((f 12 → f 48 → f 60 → f 76 → f 112 → f 124 → False)) ∧
 ((f 32 → f 36 → f 48 → f 96 → f 100 → f 112 → False)) ∧
 ((f 32 → f 36 → f 56 → f 96 → f 100 → f 120 → False)) ∧
 ((f 17 → f 97 → False)) ∧
 ((f 81 → f 97 → False)) ∧
 ((¬f 20 → ¬f 84 → f 97 → False)) ∧
 ((¬f 22 → ¬f 86 → f 97 → False)) ∧
 ((¬f 23 → ¬f 87 → f 97 → False)) ∧
 ((¬f 26 → ¬f 90 → f 97 → False)) ∧
 ((¬f 27 → ¬f 91 → f 97 → False)) ∧
 ((¬f 36 → f 97 → ¬f 100 → False)) ∧
 ((¬f 38 → f 97 → ¬f 102 → False)) ∧
 ((¬f 39 → f 97 → ¬f 103 → False)) ∧
 ((¬f 42 → f 97 → ¬f 106 → False)) ∧
 ((¬f 43 → f 97 → ¬f 107 → False)) ∧
 ((¬f 63 → f 97 → ¬f 127 → False)) ∧
 ((¬f 39 → ¬f 43 → ¬f 103 → ¬f 107 → False)) ∧
 ((¬f 2 → ¬f 66 → ¬(1 ∉ w) → False)) ∧
 ((1 ∉ w) → ¬c 1 1 → False) ∧
 ((¬f 3 → ¬f 67 → ¬(2 ∉ w) → False)) ∧
 (((2 ∉ w) → c 1 1 → ¬c 2 2 → False)) ∧
 ((¬f 5 → ¬f 69 → ¬(4 ∉ w) → False)) ∧
 (((4 ∉ w) → c 2 2 → ¬c 3 3 → False)) ∧
 ((c 3 3 → ¬c 4 3 → False)) ∧
 ((¬f 9 → ¬f 73 → ¬(8 ∉ w) → False)) ∧
 (((8 ∉ w) → c 4 3 → ¬c 5 4 → False)) ∧
 ((c 5 4 → ¬c 6 4 → False)) ∧
 ((¬f 14 → ¬f 78 → ¬(13 ∉ w) → False)) ∧
 ((c 6 4 → ¬c 7 4 → False)) ∧
 (((13 ∉ w) → c 6 4 → ¬c 7 5 → False)) ∧
 ((¬f 15 → ¬f 79 → ¬(14 ∉ w) → False)) ∧
 ((c 7 4 → ¬c 8 4 → False)) ∧
 ((c 7 5 → ¬c 8 5 → False)) ∧
 (((14 ∉ w) → c 7 4 → ¬c 8 5 → False)) ∧
 (((14 ∉ w) → c 7 5 → ¬c 8 6 → False)) ∧
 ((¬f 17 → ¬f 81 → ¬(16 ∉ w) → False)) ∧
 (((16 ∉ w) → c 8 4 → ¬c 9 5 → False)) ∧
 (((16 ∉ w) → c 8 5 → ¬c 9 6 → False)) ∧
 (((16 ∉ w) → c 8 6 → ¬c 9 7 → False)) ∧
 ((c 9 5 → ¬c 10 5 → False)) ∧
 ((c 9 6 → ¬c 10 6 → False)) ∧
 ((c 9 7 → ¬c 10 7 → False)) ∧
 ((c 10 5 → ¬c 11 5 → False)) ∧
 ((c 10 6 → ¬c 11 6 → False)) ∧
 ((c 10 7 → ¬c 11 7 → False)) ∧
 ((c 11 5 → ¬c 12 5 → False)) ∧
 ((c 11 6 → ¬c 12 6 → False)) ∧
 ((c 11 7 → ¬c 12 7 → False)) ∧
 ((c 12 5 → ¬c 13 5 → False)) ∧
 ((c 12 6 → ¬c 13 6 → False)) ∧
 ((c 12 7 → ¬c 13 7 → False)) ∧
 ((c 13 5 → ¬c 14 5 → False)) ∧
 ((c 13 6 → ¬c 14 6 → False)) ∧
 ((c 13 7 → ¬c 14 7 → False)) ∧
 ((¬f 29 → ¬f 93 → ¬(28 ∉ w) → False)) ∧
 ((c 14 6 → ¬c 15 6 → False)) ∧
 (((28 ∉ w) → c 14 5 → ¬c 15 6 → False)) ∧
 ((c 14 7 → ¬c 15 7 → False)) ∧
 (((28 ∉ w) → c 14 6 → ¬c 15 7 → False)) ∧
 ((c 15 6 → ¬c 16 6 → False)) ∧
 ((c 15 7 → ¬c 16 7 → False)) ∧
 ((c 16 6 → ¬c 17 6 → False)) ∧
 ((c 16 7 → ¬c 17 7 → False)) ∧
 ((c 17 6 → ¬c 18 6 → False)) ∧
 ((c 17 7 → ¬c 18 7 → False)) ∧
 ((c 18 6 → ¬c 19 6 → False)) ∧
 ((c 18 7 → ¬c 19 7 → False)) ∧
 ((c 19 6 → ¬c 20 6 → False)) ∧
 ((c 19 7 → ¬c 20 7 → False)) ∧
 ((c 20 6 → ¬c 21 6 → False)) ∧
 ((c 20 7 → ¬c 21 7 → False)) ∧
 ((c 21 6 → ¬c 22 6 → False)) ∧
 ((c 21 7 → ¬c 22 7 → False)) ∧
 ((¬f 45 → ¬f 109 → ¬(44 ∉ w) → False)) ∧
 ((c 22 7 → ¬c 23 7 → False)) ∧
 (((44 ∉ w) → c 22 6 → ¬c 23 7 → False)) ∧
 ((c 23 7 → ¬c 24 7 → False)) ∧
 ((¬f 50 → ¬f 114 → ¬(49 ∉ w) → False)) ∧
 ((c 24 7 → ¬c 25 7 → False)) ∧
 (((49 ∉ w) → c 24 7 → ¬c 25 8 → False)) ∧
 ((¬f 51 → ¬f 115 → ¬(50 ∉ w) → False)) ∧
 ((c 25 8 → ¬c 26 8 → False)) ∧
 (((50 ∉ w) → c 25 7 → ¬c 26 8 → False)) ∧
 (((50 ∉ w) → c 25 8 → ¬c 26 9 → False)) ∧
 ((¬f 53 → ¬f 117 → ¬(52 ∉ w) → False)) ∧
 ((c 26 9 → ¬c 27 9 → False)) ∧
 (((52 ∉ w) → c 26 8 → ¬c 27 9 → False)) ∧
 (((52 ∉ w) → c 26 9 → ¬c 27 10 → False)) ∧
 ((c 27 9 → ¬c 28 9 → False)) ∧
 ((c 27 10 → ¬c 28 10 → False)) ∧
 ((¬f 57 → ¬f 121 → ¬(56 ∉ w) → False)) ∧
 ((c 28 10 → ¬c 29 10 → False)) ∧
 (((56 ∉ w) → c 28 9 → ¬c 29 10 → False)) ∧
 ((c 29 10 → ¬c 30 10 → False)) ∧
 ((c 30 10 → ¬c 31 10 → False)) ∧
 ((c 31 10 → ¬c 32 10 → False)) ∧
 (c 32 10 → False) := by
  intro z w d h
  let f:= fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  have edge:= h.2.1
  have sub : ([0,12,48,7] : List Nat) ⊆ d:= h.2.2.2.2.2.2.2.2.2.2.2
  have basePin (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+1):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+1 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · exact ⟨i,by omega,by rw [if_pos e];omega⟩
    have e' : (z j).1=(z 0).1:= by
      revert c e
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    exact ⟨j,by omega,by rw [if_pos e'];omega⟩
  have alt (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+65):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+65 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · have ne : (z j).1 ≠ (z 0).1:= fun eq => c (e.trans eq.symm)
      exact ⟨j,by omega,by rw [if_neg ne];omega⟩
    exact ⟨i,by omega,by rw [if_neg e];omega⟩
  have upper (x a b c : Nat) (ok : x ≤ 128 ∧ a ≤ 128 ∧ b ≤ 128 ∧ c ≤ 128 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      (∀ y ∈ [a,b,c], ((x-1)/64≠(y-1)/64 ∧ (x-1)%64=(y-1)%64) ∨ (x-1)/64=(y-1)/64 ∧ [1,2,4,8,16,32].contains (((x-1)%64) ^^^ ((y-1)%64)) = true))
      (hx : f x) (ha : f a) (hb : f b) (hc : f c) : False:= by
    obtain ⟨bx,ba,bb,bc,ab,ac,bd,pa,pb,pc,near⟩:= ok
    simp only [f, if_pos bx, if_pos ba, if_pos bb, if_pos bc] at hx ha hb hc
    obtain ⟨i,xi,si⟩:= hx
    have next (y : Nat) (hy : y ∈ [a,b,c]) (j : Fin 52) (yj : (z j).2.val=(y-1)%64)
        (sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=(y-1)/64) :
        i.val+1=j.val ∨ j.val+1=i.val:= by
      apply (edge i j).mp
      rcases near y hy with ⟨ne,eq⟩|⟨e,r⟩
      · right; refine ⟨?_,Fin.ext (xi.trans (eq.trans yj.symm))⟩
        intro t; rw [t] at si; exact ne (si.symm.trans sj)
      left
      refine ⟨?_,by rw [xi,yj]; exact r⟩
      have eq:= si.trans (e.trans sj.symm)
      revert eq
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    obtain ⟨u,au,su⟩:= ha
    obtain ⟨v,bv,sv⟩:= hb
    obtain ⟨t,ct,st⟩:= hc
    have u1:= next a (by simp) u au su
    have v1:= next b (by simp) v bv sv
    have t1:= next c (by simp) t ct st
    have uv : u ≠ v:= by intro e; subst v; omega
    have ut : u ≠ t:= by intro e; subst t; omega
    have vt : v ≠ t:= by intro e; subst t; omega
    omega
  have absent (x : Nat) (b : x < 64) (a : ¬ f (x+1)) (c : ¬ f (x+65)) : x ∉ w:= by
    intro mem
    obtain ⟨i,t⟩:= (h.2.2.2.2.2.2.2.1 x).mp mem
    have eq : (x+65-1)%64=x:= by omega
    simp only [f,if_pos (show x+1 ≤ 128 by omega),if_pos (show x+65 ≤ 128 by omega)] at a c
    by_cases r : (z i).1=(z 0).1
    · exact a ⟨i,by omega,by rw [if_pos r];omega⟩
    exact c ⟨i,by omega,by rw [if_neg r];omega⟩
  have deg:= h.2.2.2.2.2.2.2.2.2.1
  let adjacent (x y : Nat):= [1,2,4,8,16,32].contains (x ^^^ y)
  let odd (x : Nat):= (List.range 6).countP x.testBit % 2 == 1
  let pool (x y : Nat) (u : Nat):= adjacent 0 u || adjacent 12 u || adjacent 48 u || u == x || u == y
  have pay:= budget adjacent odd pool (fun _ _ _ => rfl) w
  have pair (x y : Nat) (ok : x < 64 ∧ y < 64 ∧ ((List.range 64).filter odd).countP (pool x y) = 16)
      (a : ¬f (x+1)) (b : ¬f (y+1)) (c : ¬f (x+65)) (e : ¬f (y+65)) : False:= by
    have q:= pay x y (h.2.2.2.2.2.2.2.2.2.2.1 true) (deg 0 (sub (by simp))) (deg 12 (sub (by simp)))
      (deg 48 (sub (by simp))) (absent x ok.1 a c) (absent y ok.2.1 b e)
    rw [ok.2.2] at q
    omega

  have clash (x y : Nat) (ok : adjacent 0 x = true ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && u != x) || adjacent 12 u || adjacent 48 u || u == y || u == y) = 15)
      (mx : x ∈ w) (my : y ∉ w) : False:= by
    let trim:= fun v u => adjacent v u && (v != 0 || u != x)
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) ≤ l.countP (adjacent 0):= by
      induction l with
      | nil => simp
      | cons u l ih =>
        by_cases e : u = x
        · subst u
          simp [List.countP_cons,trim,ok.1] at *
          omega
        have ne:= Ne.symm e
        simp [List.countP_cons,trim,e,ne] at *
        omega
    have bound : w.countP (trim 0) ≤ 1:= by
      have t:= cut w
      rw [if_pos mx] at t
      have d0 : w.countP (adjacent 0) ≤ 2:= deg 0 (sub (by simp))
      omega
    have q:= tight trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w y y (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) my my
    have e:= ok.2
    simp only [trim,ne_eq,beq_self_eq_true,bne_iff_ne] at q
    simp [trim] at q
    simp at e
    omega
  let track : List Nat:= [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31,32,35,37,38,41,42,44,47,49,50,52,55,56,59,61,62]
  let c:= fun i j : Nat => j ≤ (track.take i).countP (fun x => !w.contains x)
  have stay (i j : Nat) (b : i < track.length) (t : c i j) : c (i+1) j:= by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    omega
  have twice (x : Nat) (ok : adjacent 0 x = true ∧ x ≠ 32 ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && (u != x && u != 32)) || adjacent 12 u || adjacent 48 u || u == 64 || u == 64) = 14)
      (mx : x ∈ w) (my : 32 ∈ w) : False:= by
    let trim:= fun v u => adjacent v u && (v != 0 || (u != x && u != 32))
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) + (if 32 ∈ l then 1 else 0) ≤ l.countP (adjacent 0):= by
      induction l with
      | nil => simp
      | cons u l ih =>
        have ne:= ok.2.1
        have nx:= ne.symm
        by_cases e : u = x
        · subst u; simp [List.countP_cons,trim,ok.1,ne,nx] at *; omega
        by_cases b : u = 32
        · subst u; simp [List.countP_cons,trim,show adjacent 0 32 = true by decide,ne,nx] at *; omega
        simp [List.countP_cons,trim,e,b,Ne.symm e,Ne.symm b] at *
        omega
    have bound : w.countP (trim 0) ≤ 0:= by
      have t:= cut w
      rw [if_pos mx, if_pos my] at t
      have d0 : w.countP (adjacent 0) ≤ 2:= deg 0 (sub (by simp))
      omega
    have no : 64 ∉ w:= by
      intro m
      obtain ⟨j,e⟩:= (h.2.2.2.2.2.2.2.1 64).mp m
      omega
    have q:= strictBound trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w 64 64 (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) no no
    have e:= ok.2.2
    simp [trim] at q
    simp at e
    omega
  have advance (i j : Nat) (b : i < track.length) (hx : track[i] ∉ w) (t : c i j) : c (i+1) (j+1):= by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    have miss : w.contains track[i] = false:= by simpa using hx
    simp only [List.countP_cons, miss, Bool.not_false, if_true, List.countP_nil]
    omega
  have tooMany : c 32 10 → False:= by
    intro bad
    have large:= bad
    have bound : (track.take 32).countP (fun x => !w.contains x) = 9:= by
      have table : track.take 32 = (List.range 64).filter odd:= by decide +kernel
      rw [table]
      have bal : ((List.range 64).filter fun x => !w.contains x).countP (fun x => odd x == true) = 9 :=
        h.2.2.2.2.2.2.2.2.2.2.1 true
      simpa [List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
    change 10 ≤ (track.take 32).countP (fun x => !w.contains x) at large
    rw [bound] at large
    omega
  have ends : odd (z 0).2.val ≠ odd (z 51).2.val:= by
    have flip : ∀ a b : Fin 64, adjacent a.val b.val = true → odd a.val ≠ odd b.val:= by decide +kernel
    let col:= fun i => ((z i).1 != odd (z i).2.val)
    have step (i j : Fin 52) (s : i.val+1=j.val) : col j = !(col i):= by
      rcases (edge i j).mpr (.inl s) with ⟨side,ad⟩|⟨side,same⟩
      · have v:= flip _ _ ad
        unfold col
        rw [side]
        revert v
        cases (z j).1 <;> cases odd (z i).2.val <;> cases odd (z j).2.val <;> decide
      unfold col
      rw [same]
      revert side
      cases (z i).1 <;> cases (z j).1 <;> cases odd (z j).2.val <;> decide
    have run (n : Nat) (b : n < 52) : col ⟨n,b⟩ = (if n%2=0 then col 0 else !(col 0)):= by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [step ⟨n,by omega⟩ ⟨n+1,b⟩ rfl, ih]
        split <;> split <;> first | rfl | omega | simp
    have eq : col 51 = !(col 0):= run 51 (by decide)
    intro same
    unfold col at eq
    rw [h.2.2.1,same] at eq
    revert eq
    cases (z 51).1 <;> cases odd (z 51).2.val <;> decide
  have exclude (x y : Nat) (ok : x < 64 ∧ y < 64 ∧ x ≠ y ∧ odd x = odd y)
      (a : f (x+129)) (b : f (y+129)) : False:= by
    simp only [f,if_neg (show ¬ x+129 ≤ 128 by omega),if_neg (show ¬ y+129 ≤ 128 by omega),
      if_pos (show x+129 ≤ 192 by omega),if_pos (show y+129 ≤ 192 by omega),Nat.add_sub_cancel] at a b
    obtain ⟨_,_,ne,same⟩:= ok
    rcases a with a|a <;> rcases b with b|b
    · exact ne (a.trans b.symm)
    · exact ends (a ▸ b ▸ same)
    · exact ends (b ▸ a ▸ same.symm)
    · exact ne (a.trans b.symm)
  have doubleAt (x : Nat) (lt : x < 64) (a : f (x+1)) (b : f (x+65)) : x ∈ d:= by
    simp only [f,if_pos (show x+1 ≤ 128 by omega),if_pos (show x+65 ≤ 128 by omega)] at a b
    obtain ⟨i,xi,si⟩:= a
    obtain ⟨j,xj,sj⟩:= b
    have ei : (z i).2.val = x:= by omega
    have ej : (z j).2.val = x:= by omega
    have ne : (z i).1 ≠ (z j).1:= by
      intro e
      rw [e] at si
      omega
    apply (h.2.2.2.2.2.2.2.2.1 x).mpr
    rcases (edge i j).mp (.inr ⟨ne, Fin.ext (ei.trans ej.symm)⟩) with r|r
    · exact ⟨i,j,r,ei,ej,ne⟩
    exact ⟨j,i,r,ej,ei,Ne.symm ne⟩
  have triple (x y r : Nat) (ok : x < 64 ∧ y < 64 ∧ r < 64 ∧ [0,12,48,7,x,y,r].Nodup)
      (a : f (x+1)) (b : f (y+1)) (e : f (r+1)) (u : f (x+65)) (v : f (y+65)) (q : f (r+65)) : False:= by
    have inc : [0,12,48,7,x,y,r] ⊆ d:= by
      intro m hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sub (by simp)
      · exact sub (by simp)
      · exact sub (by simp)
      · exact sub (by simp)
      · exact doubleAt _ ok.1 a u
      · exact doubleAt _ ok.2.1 b v
      · exact doubleAt _ ok.2.2.1 e q
    have len : 7 ≤ d.length:= List.Nodup.length_le_of_subset ok.2.2.2 inc
    rw [h.2.2.2.2.2.2.1] at len
    exact (by decide : ¬ 7 ≤ 6) len
  have sideFive (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+65)) (off : ¬ f (x.val+1)) (na : ¬f (a.val+65)) (nb : ¬f (b.val+65))
      (nc : ¬f (c.val+65)) (ne : ¬f (e.val+65)) (ng : ¬f (g.val+65)) : False:= by
    simp only [f, if_pos (show x.val+65 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; rw [if_pos eq] at si; omega
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1,m):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+65):= by
          simp only [f, if_pos (show u.val+65 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_neg diff];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1:= by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      apply False.elim
      apply off
      simp only [f, if_pos (show x.val+1 ≤ 128 by omega)]
      exact ⟨j,by rw [←same];omega,by rw [if_pos sj];omega⟩
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have lowFive (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+1)) (off : ¬ f (x.val+65)) (bound : ¬f (x.val+129)) (na : ¬f (a.val+1)) (nb : ¬f (b.val+1))
      (nc : ¬f (c.val+1)) (ne : ¬f (e.val+1)) (ng : ¬f (g.val+1)) : False:= by
    simp only [f, if_pos (show x.val+1 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have mainSide : (z i).1=(z 0).1:= by
      by_cases e : (z i).1=(z 0).1
      · exact e
      rw [if_neg e] at si
      omega
    simp only [f,if_neg (show ¬ x.val+129 ≤ 128 by omega),if_pos (show x.val+129 ≤ 192 by omega),Nat.add_sub_cancel] at bound
    have l : i ≠ 0:= by intro eq; subst i; exact bound (.inl xi'.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact bound (.inr xi'.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1,m):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+1):= by
          simp only [f, if_pos (show u.val+1 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_pos mainSide];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1 ≠ (z 0).1:= fun e => side (mainSide.trans e.symm)
      apply False.elim
      apply off
      simp only [f, if_pos (show x.val+65 ≤ 128 by omega)]
      exact ⟨j,by rw [←same];omega,by rw [if_neg sj];omega⟩
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have lowSix (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+1)) (bound : ¬f (x.val+129)) (na : ¬f (a.val+1)) (nb : ¬f (b.val+1))
      (nc : ¬f (c.val+1)) (ne : ¬f (e.val+1)) (ng : ¬f (g.val+1)) (nm : ¬f (m.val+1)) : False:= by
    simp only [f, if_pos (show x.val+1 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have mainSide : (z i).1=(z 0).1:= by
      by_cases e : (z i).1=(z 0).1
      · exact e
      rw [if_neg e] at si
      omega
    simp only [f,if_neg (show ¬ x.val+129 ≤ 128 by omega),if_pos (show x.val+129 ≤ 192 by omega),Nat.add_sub_cancel] at bound
    have l : i ≠ 0:= by intro eq; subst i; exact bound (.inl xi'.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact bound (.inr xi'.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1,x):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+1):= by
          simp only [f, if_pos (show u.val+1 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_pos mainSide];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact (nm (there _ t)).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←same]; exact xi'))
      change (z j).1 = !(z i).1
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have sideSix (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+65)) (na : ¬f (a.val+65)) (nb : ¬f (b.val+65))
      (nc : ¬f (c.val+65)) (ne : ¬f (e.val+65)) (ng : ¬f (g.val+65)) (nm : ¬f (m.val+65)) : False:= by
    simp only [f, if_pos (show x.val+65 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; rw [if_pos eq] at si; omega
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1,x):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+65):= by
          simp only [f, if_pos (show u.val+65 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_neg diff];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact (nm (there _ t)).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←same]; exact xi'))
      change (z j).1 = !(z i).1
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  let near:= fun x y : Nat => ((x-1)/64 ≠ (y-1)/64 ∧ (x-1)%64=(y-1)%64) ∨ ((x-1)/64=(y-1)/64 ∧ [1,2,4,8,16,32].contains (((x-1)%64) ^^^ ((y-1)%64)) = true)
  have square (a b c e : Nat) (ok : a ≤ 128 ∧ b ≤ 128 ∧ c ≤ 128 ∧ e ≤ 128 ∧
      (a-1)%64 ≠ (e-1)%64 ∧ (b-1)%64 ≠ (c-1)%64 ∧ near a b ∧ near a c ∧ near b e ∧ near c e)
      (ha : f a) (hb : f b) (hc : f c) (he : f e) : False:= by
    obtain ⟨ba,bb,bc,be,ae,bd,ab,ac,bt,ct⟩:= ok
    simp only [f,if_pos ba,if_pos bb,if_pos bc,if_pos be] at ha hb hc he
    obtain ⟨i,ei,si⟩:= ha
    obtain ⟨j,ej,sj⟩:= hb
    obtain ⟨k,ek,sk⟩:= hc
    obtain ⟨l,el,sl⟩:= he
    have step (x y : Nat) (i j : Fin 52) (q : near x y) (xi : (z i).2.val=(x-1)%64) (xj : (z j).2.val=(y-1)%64)
        (ui : (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(x-1)/64)
        (uj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=(y-1)/64) :
        i.val+1=j.val ∨ j.val+1=i.val:= by
      apply (edge i j).mp
      rcases q with ⟨ne,eq⟩|⟨e,r⟩
      · right; refine ⟨?_,Fin.ext (xi.trans (eq.trans xj.symm))⟩
        intro t; rw [t] at ui; exact ne (ui.symm.trans uj)
      left
      refine ⟨?_,by rw [xi,xj]; exact r⟩
      have eq:= ui.trans (e.trans uj.symm)
      revert eq
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    have t1:= step a b i j ab ei ej si sj
    have t2:= step a c i k ac ei ek si sk
    have t3:= step b e j l bt ej el sj sl
    have t4:= step c e k l ct ek el sk sl
    have d1 : i ≠ l:= by intro eq; subst l; omega
    have d2 : j ≠ k:= by intro eq; subst k; omega
    omega
  have p50 : (¬f 2 → ¬f 3 → ¬f 5 → ¬f 9 → ¬f 17 → ¬f 33 → ¬f 129 → False):= by
    intro n2 n3 n5 n9 n17 n33 n129
    have n1:= basePin 0 (by simp) (by decide)
    have r:= n1
    change ∃ i, (z i).2.val=0 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n129 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n129 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (0 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (0 ^^^ q.val) = true →
            q.val=1 ∨ q.val=2 ∨ q.val=4 ∨ q.val=8 ∨ q.val=16 ∨ q.val=32:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n2 ⟨j,t,sj⟩).elim
        · exact (n3 ⟨j,t,sj⟩).elim
        · exact (n5 ⟨j,t,sj⟩).elim
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n17 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p144 : (f 3 → f 7 → f 11 → False):= fun t3 t7 t11 => upper 3 1 7 11 (by decide) t3 (basePin 0 (by simp) (by decide)) t7 t11
  have p318 : (f 6 → f 14 → f 22 → False):= fun t6 t14 t22 => upper 6 8 14 22 (by decide) t6 (basePin 7 (by simp) (by decide)) t14 t22
  have p321 : (f 6 → f 22 → f 38 → False):= fun t6 t22 t38 => upper 6 8 22 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t22 t38
  have p359 : (f 3 → f 7 → f 23 → False):= fun t3 t7 t23 => upper 7 3 8 23 (by decide) t7 t3 (basePin 7 (by simp) (by decide)) t23
  have p362 : (f 7 → f 15 → f 23 → False):= fun t7 t15 t23 => upper 7 8 15 23 (by decide) t7 (basePin 7 (by simp) (by decide)) t15 t23
  have p365 : (f 7 → f 23 → f 39 → False):= fun t7 t23 t39 => upper 7 8 23 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t23 t39
  have p449 : (¬f 4 → ¬f 6 → ¬f 7 → ¬f 16 → ¬f 24 → ¬f 40 → ¬f 136 → False):= by
    intro n4 n6 n7 n16 n24 n40 n136
    have n8:= basePin 7 (by simp) (by decide)
    have r:= n8
    change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n136 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n136 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (7 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (7 ^^^ q.val) = true →
            q.val=3 ∨ q.val=5 ∨ q.val=6 ∨ q.val=15 ∨ q.val=23 ∨ q.val=39:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n4 ⟨j,t,sj⟩).elim
        · exact (n6 ⟨j,t,sj⟩).elim
        · exact (n7 ⟨j,t,sj⟩).elim
        · exact (n16 ⟨j,t,sj⟩).elim
        · exact (n24 ⟨j,t,sj⟩).elim
        · exact (n40 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p537 : (f 10 → f 12 → f 14 → f 42 → False):= fun t10 t12 t14 t42 => upper 10 12 14 42 (by decide) t10 t12 t14 t42
  have p540 : (f 2 → f 10 → f 12 → f 42 → False):= fun t2 t10 t12 t42 => upper 10 2 12 42 (by decide) t10 t2 t12 t42
  have p542 : (f 10 → f 12 → f 26 → f 42 → False):= fun t10 t12 t26 t42 => upper 10 12 26 42 (by decide) t10 t12 t26 t42
  have p544 : (f 10 → f 12 → f 42 → f 74 → False):= fun t10 t12 t42 t74 => upper 10 12 42 74 (by decide) t10 t12 t42 t74
  have p583 : (f 11 → f 12 → f 15 → f 43 → False):= fun t11 t12 t15 t43 => upper 11 12 15 43 (by decide) t11 t12 t15 t43
  have p585 : (f 3 → f 11 → f 12 → f 27 → False):= fun t3 t11 t12 t27 => upper 11 3 12 27 (by decide) t11 t3 t12 t27
  have p586 : (f 3 → f 11 → f 12 → f 43 → False):= fun t3 t11 t12 t43 => upper 11 3 12 43 (by decide) t11 t3 t12 t43
  have p588 : (f 11 → f 12 → f 27 → f 43 → False):= fun t11 t12 t27 t43 => upper 11 12 27 43 (by decide) t11 t12 t27 t43
  have p589 : (f 11 → f 12 → f 27 → f 75 → False):= fun t11 t12 t27 t75 => upper 11 12 27 75 (by decide) t11 t12 t27 t75
  have p621 : (f 11 → f 12 → f 75 → f 76 → False):= square 11 12 75 76 (by unfold near; decide)
  have p668 : (¬f 4 → ¬f 10 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n12 n16 n28 n44 n76 n140 => lowFive 11 3 9 15 27 43 10 (by decide +kernel) n12 n76 n140 n4 n10 n16 n28 n44
  have p669 : (¬f 4 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n11 n12 n16 n28 n44 n76 n140 => lowFive 11 3 10 15 27 43 9 (by decide +kernel) n12 n76 n140 n4 n11 n16 n28 n44
  have p684 : (f 136 → f 140 → False):= exclude 7 11 (by decide +kernel)
  have p699 : (f 14 → f 29 → False):= fun t14 t29 => upper 13 14 29 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t29 (alt 12 (by simp) (by decide))
  have p709 : (f 15 → f 29 → False):= fun t15 t29 => upper 13 15 29 77 (by decide) (basePin 12 (by simp) (by decide)) t15 t29 (alt 12 (by simp) (by decide))
  have p720 : (f 29 → f 45 → False):= fun t29 t45 => upper 13 29 45 77 (by decide) (basePin 12 (by simp) (by decide)) t29 t45 (alt 12 (by simp) (by decide))
  have p727 : (¬f 5 → ¬f 9 → ¬f 14 → ¬f 15 → ¬f 29 → ¬f 45 → ¬f 141 → False):= by
    intro n5 n9 n14 n15 n29 n45 n141
    have n13:= basePin 12 (by simp) (by decide)
    have r:= n13
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n141 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n141 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (12 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (12 ^^^ q.val) = true →
            q.val=4 ∨ q.val=8 ∨ q.val=13 ∨ q.val=14 ∨ q.val=28 ∨ q.val=44:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n5 ⟨j,t,sj⟩).elim
        · exact (n9 ⟨j,t,sj⟩).elim
        · exact (n14 ⟨j,t,sj⟩).elim
        · exact (n15 ⟨j,t,sj⟩).elim
        · exact (n29 ⟨j,t,sj⟩).elim
        · exact (n45 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p731 : (f 14 → f 78 → False):= fun n14 n78 => square 13 14 77 78 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n14 (alt 12 (by simp) (by decide)) n78
  have p738 : (f 129 → f 141 → False):= exclude 0 12 (by decide +kernel)
  have p858 : (f 12 → f 15 → f 16 → False):= fun t12 t15 t16 => upper 16 8 12 15 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t15
  have p868 : (f 12 → f 14 → f 16 → False):= fun t12 t14 t16 => upper 16 8 12 14 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t14
  have p878 : (f 12 → f 16 → f 32 → False):= fun t12 t16 t32 => upper 16 8 12 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t32
  have p879 : (f 12 → f 16 → f 48 → False):= fun t12 t16 t48 => upper 16 8 12 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t12 t48
  have p884 : (f 16 → f 32 → f 48 → False):= fun t16 t32 t48 => upper 16 8 32 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t32 t48
  have p985 : (f 18 → f 20 → f 22 → f 26 → False):= fun t18 t20 t22 t26 => upper 18 20 22 26 (by decide) t18 t20 t22 t26
  have p997 : (f 18 → f 22 → f 26 → f 82 → False):= fun t18 t22 t26 t82 => upper 18 22 26 82 (by decide) t18 t22 t26 t82
  have p1035 : (f 19 → f 20 → f 23 → f 27 → False):= fun t19 t20 t23 t27 => upper 19 20 23 27 (by decide) t19 t20 t23 t27
  have p1057 : (f 19 → f 23 → f 27 → f 83 → False):= fun t19 t23 t27 t83 => upper 19 23 27 83 (by decide) t19 t23 t27 t83
  have p1126 : (¬f 4 → ¬f 18 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n20 n24 n28 n52 n84 n148 => lowFive 19 3 17 23 27 51 18 (by decide +kernel) n20 n84 n148 n4 n18 n24 n28 n52
  have p1127 : (¬f 4 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n19 n20 n24 n28 n52 n84 n148 => lowFive 19 3 18 23 27 51 17 (by decide +kernel) n20 n84 n148 n4 n19 n24 n28 n52
  have p1144 : (f 140 → f 148 → False):= exclude 11 19 (by decide +kernel)
  have p1151 : (f 21 → f 22 → f 23 → f 53 → False):= fun t21 t22 t23 t53 => upper 21 22 23 53 (by decide) t21 t22 t23 t53
  have p1245 : (¬f 6 → ¬f 18 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n22 n24 n30 n54 n86 n150 => lowFive 21 5 17 23 29 53 20 (by decide +kernel) n22 n86 n150 n6 n18 n24 n30 n54
  have p1247 : (¬f 6 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 54 → ¬f 86 → ¬f 150 → False):= fun n6 n21 n22 n24 n30 n54 n86 n150 => lowFive 21 5 20 23 29 53 17 (by decide +kernel) n22 n86 n150 n6 n21 n24 n30 n54
  have p1304 : (¬f 7 → ¬f 19 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= fun n7 n19 n23 n24 n31 n55 n87 n151 => lowFive 22 6 18 23 30 54 20 (by decide +kernel) n23 n87 n151 n7 n19 n24 n31 n55
  have p1325 : (f 148 → f 151 → False):= exclude 19 22 (by decide +kernel)
  have p1543 : (¬f 11 → ¬f 19 → f 27 → ¬f 28 → ¬f 31 → ¬f 59 → ¬f 91 → ¬f 155 → False):= fun n11 n19 n27 n28 n31 n59 n91 n155 => lowFive 26 10 18 27 30 58 24 (by decide +kernel) n27 n91 n155 n11 n19 n28 n31 n59
  have p1573 : (f 20 → f 27 → f 28 → f 32 → False):= fun t20 t27 t28 t32 => upper 28 20 27 32 (by decide) t28 t20 t27 t32
  have p1574 : (f 12 → f 27 → f 28 → f 32 → False):= fun t12 t27 t28 t32 => upper 28 12 27 32 (by decide) t28 t12 t27 t32
  have p1577 : (f 12 → f 20 → f 27 → f 28 → False):= fun t12 t20 t27 t28 => upper 28 12 20 27 (by decide) t28 t12 t20 t27
  have p1583 : (f 20 → f 26 → f 28 → f 32 → False):= fun t20 t26 t28 t32 => upper 28 20 26 32 (by decide) t28 t20 t26 t32
  have p1584 : (f 12 → f 26 → f 28 → f 32 → False):= fun t12 t26 t28 t32 => upper 28 12 26 32 (by decide) t28 t12 t26 t32
  have p1587 : (f 12 → f 20 → f 26 → f 28 → False):= fun t12 t20 t26 t28 => upper 28 12 20 26 (by decide) t28 t12 t20 t26
  have p1593 : (f 12 → f 20 → f 28 → f 32 → False):= fun t12 t20 t28 t32 => upper 28 12 20 32 (by decide) t28 t12 t20 t32
  have p1638 : (f 29 → f 30 → f 61 → False):= fun t29 t30 t61 => upper 29 13 30 61 (by decide) t29 (basePin 12 (by simp) (by decide)) t30 t61
  have p1689 : (f 22 → f 29 → f 30 → f 32 → False):= fun t22 t29 t30 t32 => upper 30 22 29 32 (by decide) t30 t22 t29 t32
  have p1703 : (f 22 → f 26 → f 30 → f 32 → False):= fun t22 t26 t30 t32 => upper 30 22 26 32 (by decide) t30 t22 t26 t32
  have p1705 : (f 26 → f 30 → f 32 → f 62 → False):= fun t26 t30 t32 t62 => upper 30 26 32 62 (by decide) t30 t26 t32 t62
  have p1754 : (f 27 → f 31 → f 32 → f 63 → False):= fun t27 t31 t32 t63 => upper 31 27 32 63 (by decide) t31 t27 t32 t63
  have p1757 : (f 23 → f 31 → f 32 → f 63 → False):= fun t23 t31 t32 t63 => upper 31 23 32 63 (by decide) t31 t23 t32 t63
  have p1773 : (f 23 → f 27 → f 31 → f 63 → False):= fun t23 t27 t31 t63 => upper 31 23 27 63 (by decide) t31 t23 t27 t63
  have p1811 : (f 30 → f 31 → f 32 → f 96 → False):= fun t30 t31 t32 t96 => upper 32 30 31 96 (by decide) t32 t30 t31 t96
  have p1815 : (f 28 → f 31 → f 32 → f 96 → False):= fun t28 t31 t32 t96 => upper 32 28 31 96 (by decide) t32 t28 t31 t96
  have p1825 : (f 28 → f 30 → f 32 → f 96 → False):= fun t28 t30 t32 t96 => upper 32 28 30 96 (by decide) t32 t28 t30 t96
  have p1831 : (f 30 → f 32 → f 64 → f 96 → False):= fun t30 t32 t64 t96 => upper 32 30 64 96 (by decide) t32 t30 t64 t96
  have p1848 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 160 → False):= fun n16 n24 n28 n30 n31 n32 n64 n160 => lowSix 31 15 23 27 29 30 63 (by decide +kernel) n32 n160 n16 n24 n28 n30 n31 n64
  have p1855 : (f 140 → f 160 → False):= exclude 11 31 (by decide +kernel)
  have p1859 : (f 148 → f 160 → False):= exclude 19 31 (by decide +kernel)
  have p1953 : (f 34 → f 36 → f 38 → f 42 → False):= fun t34 t36 t38 t42 => upper 34 36 38 42 (by decide) t34 t36 t38 t42
  have p1957 : (f 34 → f 36 → f 42 → f 50 → False):= fun t34 t36 t42 t50 => upper 34 36 42 50 (by decide) t34 t36 t42 t50
  have p1958 : (f 2 → f 34 → f 36 → f 42 → False):= fun t2 t34 t36 t42 => upper 34 2 36 42 (by decide) t34 t2 t36 t42
  have p1984 : (f 34 → f 38 → f 42 → f 46 → False):= square 34 38 42 46 (by unfold near; decide)
  have p2011 : (f 35 → f 36 → f 39 → f 43 → False):= fun t35 t36 t39 t43 => upper 35 36 39 43 (by decide) t35 t36 t39 t43
  have p2016 : (f 3 → f 35 → f 36 → f 43 → False):= fun t3 t35 t36 t43 => upper 35 3 36 43 (by decide) t35 t3 t36 t43
  have p2110 : (¬f 4 → ¬f 34 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n36 n40 n44 n52 n100 n164 => lowFive 35 3 33 39 43 51 34 (by decide +kernel) n36 n100 n164 n4 n34 n40 n44 n52
  have p2111 : (¬f 4 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n35 n36 n40 n44 n52 n100 n164 => lowFive 35 3 34 39 43 51 33 (by decide +kernel) n36 n100 n164 n4 n35 n40 n44 n52
  have p2114 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n35 n36 n40 n44 n100 n164 => lowFive 35 3 33 34 39 43 51 (by decide +kernel) n36 n100 n164 n4 n34 n35 n40 n44
  have p2116 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 164 → False):= fun n4 n34 n35 n36 n40 n44 n52 n164 => lowSix 35 3 33 34 39 43 51 (by decide +kernel) n36 n164 n4 n34 n35 n40 n44 n52
  have p2126 : (f 136 → f 164 → False):= exclude 7 35 (by decide +kernel)
  have p2128 : (f 140 → f 164 → False):= exclude 11 35 (by decide +kernel)
  have p2132 : (f 148 → f 164 → False):= exclude 19 35 (by decide +kernel)
  have p2133 : (f 150 → f 164 → False):= exclude 21 35 (by decide +kernel)
  have p2138 : (f 160 → f 164 → False):= exclude 31 35 (by decide +kernel)
  have p2245 : (¬f 6 → ¬f 34 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n38 n40 n46 n54 n102 n166 => lowFive 37 5 33 39 45 53 36 (by decide +kernel) n38 n102 n166 n6 n34 n40 n46 n54
  have p2273 : (f 160 → f 166 → False):= exclude 31 37 (by decide +kernel)
  have p2275 : (f 164 → f 166 → False):= exclude 35 37 (by decide +kernel)
  have p2312 : (¬f 7 → ¬f 35 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n39 n40 n47 n55 n103 n167 => lowFive 38 6 34 39 46 54 36 (by decide +kernel) n39 n103 n167 n7 n35 n40 n47 n55
  have p2329 : (f 140 → f 167 → False):= exclude 11 38 (by decide +kernel)
  have p2341 : (f 164 → f 167 → False):= exclude 35 38 (by decide +kernel)
  have p2360 : (f 36 → f 38 → f 40 → False):= fun t36 t38 t40 => upper 40 8 36 38 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t38
  have p2369 : (f 36 → f 40 → f 48 → False):= fun t36 t40 t48 => upper 40 8 36 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t48
  have p2371 : (f 36 → f 40 → f 56 → False):= fun t36 t40 t56 => upper 40 8 36 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t56
  have p2514 : (¬f 10 → ¬f 34 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False):= fun n10 n34 n42 n44 n46 n58 n106 n170 => lowFive 41 9 33 43 45 57 40 (by decide +kernel) n42 n106 n170 n10 n34 n44 n46 n58
  have p2592 : (f 43 → f 47 → f 59 → f 63 → False):= square 43 47 59 63 (by unfold near; decide)
  have p2600 : (f 140 → f 171 → False):= exclude 11 42 (by decide +kernel)
  have p2619 : (f 12 → f 42 → f 43 → f 44 → False):= fun t12 t42 t43 t44 => upper 44 12 42 43 (by decide) t44 t12 t42 t43
  have p2636 : (f 12 → f 36 → f 42 → f 44 → False):= fun t12 t36 t42 t44 => upper 44 12 36 42 (by decide) t44 t12 t36 t42
  have p2640 : (f 12 → f 42 → f 44 → f 108 → False):= fun t12 t42 t44 t108 => upper 44 12 42 108 (by decide) t44 t12 t42 t108
  have p2757 : (f 38 → f 42 → f 45 → f 46 → False):= fun t38 t42 t45 t46 => upper 46 38 42 45 (by decide) t46 t38 t42 t45
  have p2767 : (f 38 → f 42 → f 46 → f 48 → False):= fun t38 t42 t46 t48 => upper 46 38 42 48 (by decide) t46 t38 t42 t48
  have p2770 : (f 42 → f 46 → f 48 → f 110 → False):= fun t42 t46 t48 t110 => upper 46 42 48 110 (by decide) t46 t42 t48 t110
  have p2777 : (f 38 → f 42 → f 46 → f 62 → False):= fun t38 t42 t46 t62 => upper 46 38 42 62 (by decide) t46 t38 t42 t62
  have p2778 : (f 14 → f 38 → f 42 → f 46 → False):= fun t14 t38 t42 t46 => upper 46 14 38 42 (by decide) t46 t14 t38 t42
  have p2779 : (f 38 → f 42 → f 46 → f 110 → False):= fun t38 t42 t46 t110 => upper 46 38 42 110 (by decide) t46 t38 t42 t110
  have p2824 : (f 39 → f 43 → f 47 → f 48 → False):= fun t39 t43 t47 t48 => upper 47 39 43 48 (by decide) t47 t39 t43 t48
  have p2825 : (f 43 → f 47 → f 48 → f 63 → False):= fun t43 t47 t48 t63 => upper 47 43 48 63 (by decide) t47 t43 t48 t63
  have p2827 : (f 43 → f 47 → f 48 → f 111 → False):= fun t43 t47 t48 t111 => upper 47 43 48 111 (by decide) t47 t43 t48 t111
  have p2828 : (f 39 → f 47 → f 48 → f 63 → False):= fun t39 t47 t48 t63 => upper 47 39 48 63 (by decide) t47 t39 t48 t63
  have p2832 : (f 47 → f 48 → f 63 → f 111 → False):= fun t47 t48 t63 t111 => upper 47 48 63 111 (by decide) t47 t48 t63 t111
  have p2844 : (f 39 → f 43 → f 47 → f 63 → False):= fun t39 t43 t47 t63 => upper 47 39 43 63 (by decide) t47 t39 t43 t63
  have p2848 : (f 43 → f 47 → f 63 → f 111 → False):= fun t43 t47 t63 t111 => upper 47 43 63 111 (by decide) t47 t43 t63 t111
  have p2851 : (f 39 → f 47 → f 63 → f 111 → False):= fun t39 t47 t63 t111 => upper 47 39 63 111 (by decide) t47 t39 t63 t111
  have p2928 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 64 → ¬f 176 → False):= fun n16 n40 n44 n46 n47 n48 n64 n176 => lowSix 47 15 39 43 45 46 63 (by decide +kernel) n48 n176 n16 n40 n44 n46 n47 n64
  have p2935 : (f 140 → f 176 → False):= exclude 11 47 (by decide +kernel)
  have p2947 : (f 164 → f 176 → False):= exclude 35 47 (by decide +kernel)
  have p2957 : (f 50 → f 51 → False):= fun t50 t51 => upper 49 50 51 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t51 (alt 48 (by simp) (by decide))
  have p2961 : (f 50 → f 53 → False):= fun t50 t53 => upper 49 50 53 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t53 (alt 48 (by simp) (by decide))
  have p2964 : (f 50 → f 57 → False):= fun t50 t57 => upper 49 50 57 113 (by decide) (basePin 48 (by simp) (by decide)) t50 t57 (alt 48 (by simp) (by decide))
  have p2971 : (f 51 → f 53 → False):= fun t51 t53 => upper 49 51 53 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t53 (alt 48 (by simp) (by decide))
  have p2974 : (f 51 → f 57 → False):= fun t51 t57 => upper 49 51 57 113 (by decide) (basePin 48 (by simp) (by decide)) t51 t57 (alt 48 (by simp) (by decide))
  have p2980 : (f 53 → f 57 → False):= fun t53 t57 => upper 49 53 57 113 (by decide) (basePin 48 (by simp) (by decide)) t53 t57 (alt 48 (by simp) (by decide))
  have p2994 : (¬f 17 → ¬f 33 → ¬f 50 → ¬f 51 → ¬f 53 → ¬f 57 → ¬f 177 → False):= by
    intro n17 n33 n50 n51 n53 n57 n177
    have n49:= basePin 48 (by simp) (by decide)
    have r:= n49
    change ∃ i, (z i).2.val=48 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=0 at r
    obtain ⟨i,xi,si⟩:= r
    have same : (z i).1=(z 0).1:= by by_cases e : (z i).1=(z 0).1; exact e; rw [if_neg e] at si; contradiction
    have l : i ≠ 0:= by intro eq; subst i; exact n177 (.inl xi.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact n177 (.inr xi.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1, (48 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,eq⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=0:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (48 ^^^ q.val) = true →
            q.val=16 ∨ q.val=32 ∨ q.val=49 ∨ q.val=50 ∨ q.val=52 ∨ q.val=56:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n17 ⟨j,t,sj⟩).elim
        · exact (n33 ⟨j,t,sj⟩).elim
        · exact (n50 ⟨j,t,sj⟩).elim
        · exact (n51 ⟨j,t,sj⟩).elim
        · exact (n53 ⟨j,t,sj⟩).elim
        · exact (n57 ⟨j,t,sj⟩).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←eq]; exact xi))
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p3005 : (f 129 → f 177 → False):= exclude 0 48 (by decide +kernel)
  have p3199 : (f 36 → f 52 → f 56 → f 60 → False):= fun t36 t52 t56 t60 => upper 52 36 56 60 (by decide) t52 t36 t56 t60
  have p3201 : (f 52 → f 56 → f 60 → f 116 → False):= fun t52 t56 t60 t116 => upper 52 56 60 116 (by decide) t52 t56 t60 t116
  have p3202 : (f 20 → f 36 → f 52 → f 56 → False):= fun t20 t36 t52 t56 => upper 52 20 36 56 (by decide) t52 t20 t36 t56
  have p3203 : (f 36 → f 52 → f 56 → f 116 → False):= fun t36 t52 t56 t116 => upper 52 36 56 116 (by decide) t52 t36 t56 t116
  have p3204 : (f 20 → f 52 → f 56 → f 116 → False):= fun t20 t52 t56 t116 => upper 52 20 56 116 (by decide) t52 t20 t56 t116
  have p3205 : (f 20 → f 36 → f 52 → f 60 → False):= fun t20 t36 t52 t60 => upper 52 20 36 60 (by decide) t52 t20 t36 t60
  have p3340 : (f 22 → f 38 → f 54 → f 56 → False):= fun t22 t38 t54 t56 => upper 54 22 38 56 (by decide) t54 t22 t38 t56
  have p3342 : (f 22 → f 54 → f 56 → f 118 → False):= fun t22 t54 t56 t118 => upper 54 22 56 118 (by decide) t54 t22 t56 t118
  have p3398 : (f 39 → f 55 → f 56 → f 63 → False):= fun t39 t55 t56 t63 => upper 55 39 56 63 (by decide) t55 t39 t56 t63
  have p3399 : (f 23 → f 55 → f 56 → f 63 → False):= fun t23 t55 t56 t63 => upper 55 23 56 63 (by decide) t55 t23 t56 t63
  have p3400 : (f 55 → f 56 → f 63 → f 119 → False):= fun t55 t56 t63 t119 => upper 55 56 63 119 (by decide) t55 t56 t63 t119
  have p3420 : (f 23 → f 39 → f 55 → f 63 → False):= fun t23 t39 t55 t63 => upper 55 23 39 63 (by decide) t55 t23 t39 t63
  have p3422 : (f 23 → f 55 → f 63 → f 119 → False):= fun t23 t55 t63 t119 => upper 55 23 63 119 (by decide) t55 t23 t63 t119
  have p3431 : (f 55 → f 56 → f 63 → f 64 → False):= square 55 56 63 64 (by unfold near; decide)
  have p3472 : (f 55 → f 56 → f 64 → f 120 → False):= fun t55 t56 t64 t120 => upper 56 55 64 120 (by decide) t56 t55 t64 t120
  have p3482 : (f 54 → f 56 → f 64 → f 120 → False):= fun t54 t56 t64 t120 => upper 56 54 64 120 (by decide) t56 t54 t64 t120
  have p3499 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n54 n55 n56 n120 n184 => lowFive 55 23 39 51 53 54 63 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n55
  have p3502 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 184 → False):= fun n24 n40 n52 n54 n55 n56 n64 n184 => lowSix 55 23 39 51 53 54 63 (by decide +kernel) n56 n184 n24 n40 n52 n54 n55 n64
  have p3509 : (f 140 → f 184 → False):= exclude 11 55 (by decide +kernel)
  have p3514 : (f 150 → f 184 → False):= exclude 21 55 (by decide +kernel)
  have p3521 : (f 164 → f 184 → False):= exclude 35 55 (by decide +kernel)
  have p3522 : (f 166 → f 184 → False):= exclude 37 55 (by decide +kernel)
  have p3635 : (f 26 → f 42 → f 58 → f 62 → False):= fun t26 t42 t58 t62 => upper 58 26 42 62 (by decide) t58 t26 t42 t62
  have p3686 : (f 43 → f 59 → f 60 → f 63 → False):= fun t43 t59 t60 t63 => upper 59 43 60 63 (by decide) t59 t43 t60 t63
  have p3709 : (f 43 → f 59 → f 63 → f 123 → False):= fun t43 t59 t63 t123 => upper 59 43 63 123 (by decide) t59 t43 t63 t123
  have p3710 : (f 27 → f 59 → f 63 → f 123 → False):= fun t27 t59 t63 t123 => upper 59 27 63 123 (by decide) t59 t27 t63 t123
  have p3714 : (f 27 → f 43 → f 59 → f 123 → False):= fun t27 t43 t59 t123 => upper 59 27 43 123 (by decide) t59 t27 t43 t123
  have p3775 : (f 52 → f 58 → f 60 → f 124 → False):= fun t52 t58 t60 t124 => upper 60 52 58 124 (by decide) t60 t52 t58 t124
  have p3787 : (f 28 → f 52 → f 60 → f 124 → False):= fun t28 t52 t60 t124 => upper 60 28 52 124 (by decide) t60 t28 t52 t124
  have p4010 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 59 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n31 n47 n55 n59 n63 n64 n127 n191 => lowFive 62 30 46 54 58 63 60 (by decide +kernel) n63 n127 n191 n31 n47 n55 n59 n64
  have p4011 : (¬f 31 → ¬f 47 → ¬f 55 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n31 n47 n55 n61 n63 n64 n127 n191 => lowFive 62 30 46 54 60 63 58 (by decide +kernel) n63 n127 n191 n31 n47 n55 n61 n64
  have p4013 : (¬f 31 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n31 n55 n59 n61 n63 n64 n127 n191 => lowFive 62 30 54 58 60 63 46 (by decide +kernel) n63 n127 n191 n31 n55 n59 n61 n64
  have p4020 : (f 136 → f 191 → False):= exclude 7 62 (by decide +kernel)
  have p4022 : (f 140 → f 191 → False):= exclude 11 62 (by decide +kernel)
  have p4032 : (f 160 → f 191 → False):= exclude 31 62 (by decide +kernel)
  have p4034 : (f 164 → f 191 → False):= exclude 35 62 (by decide +kernel)
  have p4040 : (f 176 → f 191 → False):= exclude 47 62 (by decide +kernel)
  have p4049 : (f 56 → f 62 → f 63 → f 64 → False):= fun t56 t62 t63 t64 => upper 64 56 62 63 (by decide) t64 t56 t62 t63
  have p4051 : (f 32 → f 62 → f 63 → f 64 → False):= fun t32 t62 t63 t64 => upper 64 32 62 63 (by decide) t64 t32 t62 t63
  have p4055 : (f 32 → f 60 → f 63 → f 64 → False):= fun t32 t60 t63 t64 => upper 64 32 60 63 (by decide) t64 t32 t60 t63
  have p4057 : (f 48 → f 56 → f 63 → f 64 → False):= fun t48 t56 t63 t64 => upper 64 48 56 63 (by decide) t64 t48 t56 t63
  have p4058 : (f 32 → f 56 → f 63 → f 64 → False):= fun t32 t56 t63 t64 => upper 64 32 56 63 (by decide) t64 t32 t56 t63
  have p4060 : (f 32 → f 48 → f 63 → f 64 → False):= fun t32 t48 t63 t64 => upper 64 32 48 63 (by decide) t64 t32 t48 t63
  have p4068 : (f 32 → f 56 → f 62 → f 64 → False):= fun t32 t56 t62 t64 => upper 64 32 56 62 (by decide) t64 t32 t56 t62
  have p4076 : (f 32 → f 48 → f 60 → f 64 → False):= fun t32 t48 t60 t64 => upper 64 32 48 60 (by decide) t64 t32 t48 t60
  have p4614 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 106 → False):= fun n10 n66 n73 n74 n76 n78 n106 => sideFive 9 1 8 11 13 41 25 (by decide +kernel) n74 n10 n66 n73 n76 n78 n106
  have p4615 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 76 → ¬f 78 → ¬f 90 → False):= fun n10 n66 n73 n74 n76 n78 n90 => sideFive 9 1 8 11 13 25 41 (by decide +kernel) n74 n10 n66 n73 n76 n78 n90
  have p4635 : (f 75 → f 76 → f 91 → f 107 → False):= fun t75 t76 t91 t107 => upper 75 76 91 107 (by decide) t75 t76 t91 t107
  have p4663 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 91 → False):= fun n11 n67 n73 n75 n76 n79 n91 => sideFive 10 2 8 11 14 26 42 (by decide +kernel) n75 n11 n67 n73 n76 n79 n91
  have p4720 : (f 78 → f 79 → False):= fun t78 t79 => upper 77 13 78 79 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t79
  have p4729 : (f 78 → f 93 → False):= fun t78 t93 => upper 77 13 78 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t93
  have p4739 : (f 79 → f 93 → False):= fun t79 t93 => upper 77 13 79 93 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t93
  have p4757 : (¬f 69 → ¬f 73 → ¬f 78 → ¬f 79 → ¬f 93 → ¬f 109 → False):= by
    intro n69 n73 n78 n79 n93 n109
    have n77:= alt 12 (by simp) (by decide)
    have r:= n77
    change ∃ i, (z i).2.val=12 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
    obtain ⟨i,xi,si⟩:= r
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; simp [eq] at si
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z 0).1, (12 : Fin 64)):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi] at near
        have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1:= by rw [←side]; exact si
        have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (12 ^^^ q.val) = true →
            q.val=4 ∨ q.val=8 ∨ q.val=13 ∨ q.val=14 ∨ q.val=28 ∨ q.val=44:= by decide +kernel
        rcases table _ near with t|t|t|t|t|t
        · exact (n69 ⟨j,t,sj⟩).elim
        · exact (n73 ⟨j,t,sj⟩).elim
        · exact (n78 ⟨j,t,sj⟩).elim
        · exact (n79 ⟨j,t,sj⟩).elim
        · exact (n93 ⟨j,t,sj⟩).elim
        · exact (n109 ⟨j,t,sj⟩).elim

      have eq : (z j).1=(z 0).1:= by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have p4770 : (f 74 → f 78 → f 94 → False):= fun t74 t78 t94 => upper 78 74 77 94 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t94
  have p4771 : (f 74 → f 78 → f 110 → False):= fun t74 t78 t110 => upper 78 74 77 110 (by decide) t78 t74 (alt 12 (by simp) (by decide)) t110
  have p4776 : (f 78 → f 94 → f 110 → False):= fun t78 t94 t110 => upper 78 77 94 110 (by decide) t78 (alt 12 (by simp) (by decide)) t94 t110
  have p4964 : (f 82 → f 84 → f 86 → f 90 → False):= fun t82 t84 t86 t90 => upper 82 84 86 90 (by decide) t82 t84 t86 t90
  have p4970 : (f 18 → f 82 → f 84 → f 90 → False):= fun t18 t82 t84 t90 => upper 82 18 84 90 (by decide) t82 t18 t84 t90
  have p4985 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 86 → ¬f 90 → ¬f 114 → False):= fun n18 n66 n81 n82 n86 n90 n114 => sideFive 17 1 16 21 25 49 19 (by decide +kernel) n82 n18 n66 n81 n86 n90 n114
  have p5002 : (f 83 → f 84 → f 87 → f 91 → False):= fun t83 t84 t87 t91 => upper 83 84 87 91 (by decide) t83 t84 t87 t91
  have p5032 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 87 → ¬f 91 → ¬f 115 → False):= fun n19 n67 n81 n83 n87 n91 n115 => sideFive 18 2 16 22 26 50 19 (by decide +kernel) n83 n19 n67 n81 n87 n91 n115
  have p5271 : (f 89 → f 90 → f 91 → f 93 → False):= fun t89 t90 t91 t93 => upper 89 90 91 93 (by decide) t89 t90 t91 t93
  have p5358 : (¬f 26 → ¬f 82 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False):= fun n26 n82 n89 n90 n92 n94 n122 => sideFive 25 17 24 27 29 57 9 (by decide +kernel) n90 n26 n82 n89 n92 n94 n122
  have p5393 : (f 27 → f 75 → f 91 → f 95 → False):= fun t27 t75 t91 t95 => upper 91 27 75 95 (by decide) t91 t27 t75 t95
  have p5497 : (f 90 → f 93 → f 94 → f 96 → False):= fun t90 t93 t94 t96 => upper 94 90 93 96 (by decide) t94 t90 t93 t96
  have p5500 : (f 93 → f 94 → f 96 → f 126 → False):= fun t93 t94 t96 t126 => upper 94 93 96 126 (by decide) t94 t93 t96 t126
  have p5504 : (f 90 → f 93 → f 94 → f 126 → False):= fun t90 t93 t94 t126 => upper 94 90 93 126 (by decide) t94 t90 t93 t126
  have p5512 : (f 86 → f 90 → f 94 → f 96 → False):= fun t86 t90 t94 t96 => upper 94 86 90 96 (by decide) t94 t86 t90 t96
  have p5513 : (f 78 → f 90 → f 94 → f 96 → False):= fun t78 t90 t94 t96 => upper 94 78 90 96 (by decide) t94 t78 t90 t96
  have p5514 : (f 90 → f 94 → f 96 → f 126 → False):= fun t90 t94 t96 t126 => upper 94 90 96 126 (by decide) t94 t90 t96 t126
  have p5517 : (f 86 → f 94 → f 96 → f 126 → False):= fun t86 t94 t96 t126 => upper 94 86 96 126 (by decide) t94 t86 t96 t126
  have p5519 : (f 78 → f 94 → f 96 → f 126 → False):= fun t78 t94 t96 t126 => upper 94 78 96 126 (by decide) t94 t78 t96 t126
  have p5540 : (f 91 → f 93 → f 95 → f 96 → False):= fun t91 t93 t95 t96 => upper 95 91 93 96 (by decide) t95 t91 t93 t96
  have p5545 : (f 87 → f 91 → f 95 → f 96 → False):= fun t87 t91 t95 t96 => upper 95 87 91 96 (by decide) t95 t87 t91 t96
  have p5546 : (f 79 → f 91 → f 95 → f 96 → False):= fun t79 t91 t95 t96 => upper 95 79 91 96 (by decide) t95 t79 t91 t96
  have p5547 : (f 91 → f 95 → f 96 → f 127 → False):= fun t91 t95 t96 t127 => upper 95 91 96 127 (by decide) t95 t91 t96 t127
  have p5637 : (f 97 → f 98 → False):= fun t97 t98 => upper 97 65 98 113 (by decide) t97 (alt 0 (by simp) (by decide)) t98 (alt 48 (by simp) (by decide))
  have p5647 : (f 97 → f 99 → False):= fun t97 t99 => upper 97 65 99 113 (by decide) t97 (alt 0 (by simp) (by decide)) t99 (alt 48 (by simp) (by decide))
  have p5653 : (f 97 → f 101 → False):= fun t97 t101 => upper 97 65 101 113 (by decide) t97 (alt 0 (by simp) (by decide)) t101 (alt 48 (by simp) (by decide))
  have p5656 : (f 97 → f 105 → False):= fun t97 t105 => upper 97 65 105 113 (by decide) t97 (alt 0 (by simp) (by decide)) t105 (alt 48 (by simp) (by decide))
  have p5659 : (f 33 → f 97 → False):= fun t33 t97 => upper 97 33 65 113 (by decide) t97 t33 (alt 0 (by simp) (by decide)) (alt 48 (by simp) (by decide))
  have p5811 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n104 n116 => sideFive 35 3 33 34 39 51 43 (by decide +kernel) n100 n36 n68 n98 n99 n104 n116
  have p5812 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → False):= fun n36 n68 n98 n99 n100 n104 n108 => sideFive 35 3 33 34 39 43 51 (by decide +kernel) n100 n36 n68 n98 n99 n104 n108
  have p5813 : (¬f 36 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n36 n98 n99 n100 n104 n108 n116 => sideFive 35 33 34 39 43 51 3 (by decide +kernel) n100 n36 n98 n99 n104 n108 n116
  have p5814 : (¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 104 → ¬f 108 → ¬f 116 → False):= fun n68 n98 n99 n100 n104 n108 n116 => sideSix 35 3 33 34 39 43 51 (by decide +kernel) n100 n68 n98 n99 n104 n108 n116
  have p5904 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 118 → False):= fun n38 n70 n98 n101 n102 n104 n118 => sideFive 37 5 33 36 39 53 45 (by decide +kernel) n102 n38 n70 n98 n101 n104 n118
  have p5905 : (¬f 38 → ¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → False):= fun n38 n70 n98 n101 n102 n104 n110 => sideFive 37 5 33 36 39 45 53 (by decide +kernel) n102 n38 n70 n98 n101 n104 n110
  have p5906 : (¬f 38 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False):= fun n38 n98 n101 n102 n104 n110 n118 => sideFive 37 33 36 39 45 53 5 (by decide +kernel) n102 n38 n98 n101 n104 n110 n118
  have p5949 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 119 → False):= fun n39 n71 n99 n101 n103 n104 n119 => sideFive 38 6 34 36 39 54 46 (by decide +kernel) n103 n39 n71 n99 n101 n104 n119
  have p5950 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → False):= fun n39 n71 n99 n101 n103 n104 n111 => sideFive 38 6 34 36 39 46 54 (by decide +kernel) n103 n39 n71 n99 n101 n104 n111
  have p5951 : (¬f 39 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n39 n99 n101 n103 n104 n111 n119 => sideFive 38 34 36 39 46 54 6 (by decide +kernel) n103 n39 n99 n101 n104 n111 n119
  have p5952 : (¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n71 n99 n101 n103 n104 n111 n119 => sideSix 38 6 34 36 39 46 54 (by decide +kernel) n103 n71 n99 n101 n104 n111 n119
  have p6087 : (¬f 42 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False):= fun n42 n98 n105 n106 n108 n110 n122 => sideFive 41 33 40 43 45 57 9 (by decide +kernel) n106 n42 n98 n105 n108 n110 n122
  have p6120 : (f 75 → f 107 → f 111 → f 123 → False):= fun t75 t107 t111 t123 => upper 107 75 111 123 (by decide) t107 t75 t111 t123
  have p6129 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 123 → False):= fun n43 n75 n99 n105 n107 n108 n123 => sideFive 42 10 34 40 43 58 46 (by decide +kernel) n107 n43 n75 n99 n105 n108 n123
  have p6131 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → False):= fun n43 n75 n99 n105 n107 n108 n111 => sideFive 42 10 34 40 43 46 58 (by decide +kernel) n107 n43 n75 n99 n105 n108 n111
  have p6132 : (¬f 43 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False):= fun n43 n99 n105 n107 n108 n111 n123 => sideFive 42 34 40 43 46 58 10 (by decide +kernel) n107 n43 n99 n105 n108 n111 n123
  have p6134 : (f 107 → f 108 → f 111 → f 112 → False):= square 107 108 111 112 (by unfold near; decide)
  have p6135 : (f 107 → f 108 → f 123 → f 124 → False):= square 107 108 123 124 (by unfold near; decide)
  have p6143 : (f 107 → f 108 → f 112 → f 124 → False):= fun t107 t108 t112 t124 => upper 108 107 112 124 (by decide) t108 t107 t112 t124
  have p6153 : (f 106 → f 108 → f 112 → f 124 → False):= fun t106 t108 t112 t124 => upper 108 106 112 124 (by decide) t108 t106 t112 t124
  have p6159 : (f 76 → f 106 → f 108 → f 124 → False):= fun t76 t106 t108 t124 => upper 108 76 106 124 (by decide) t108 t76 t106 t124
  have p6162 : (f 100 → f 108 → f 112 → f 124 → False):= fun t100 t108 t112 t124 => upper 108 100 112 124 (by decide) t108 t100 t112 t124
  have p6165 : (f 76 → f 108 → f 112 → f 124 → False):= fun t76 t108 t112 t124 => upper 108 76 112 124 (by decide) t108 t76 t112 t124
  have p6168 : (f 76 → f 100 → f 108 → f 124 → False):= fun t76 t100 t108 t124 => upper 108 76 100 124 (by decide) t108 t76 t100 t124
  have p6183 : (f 109 → f 110 → f 111 → False):= fun t109 t110 t111 => upper 109 77 110 111 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t111
  have p6227 : (f 109 → f 110 → f 112 → f 126 → False):= fun t109 t110 t112 t126 => upper 110 109 112 126 (by decide) t110 t109 t112 t126
  have p6241 : (f 106 → f 110 → f 112 → f 126 → False):= fun t106 t110 t112 t126 => upper 110 106 112 126 (by decide) t110 t106 t112 t126
  have p6244 : (f 102 → f 110 → f 112 → f 126 → False):= fun t102 t110 t112 t126 => upper 110 102 112 126 (by decide) t110 t102 t112 t126
  have p6247 : (f 78 → f 110 → f 112 → f 126 → False):= fun t78 t110 t112 t126 => upper 110 78 112 126 (by decide) t110 t78 t112 t126
  have p6248 : (f 46 → f 110 → f 112 → f 126 → False):= fun t46 t110 t112 t126 => upper 110 46 112 126 (by decide) t110 t46 t112 t126
  have p6268 : (f 107 → f 109 → f 111 → f 112 → False):= fun t107 t109 t111 t112 => upper 111 107 109 112 (by decide) t111 t107 t109 t112
  have p6269 : (f 103 → f 109 → f 111 → f 112 → False):= fun t103 t109 t111 t112 => upper 111 103 109 112 (by decide) t111 t103 t109 t112
  have p6270 : (f 109 → f 111 → f 112 → f 127 → False):= fun t109 t111 t112 t127 => upper 111 109 112 127 (by decide) t111 t109 t112 t127
  have p6273 : (f 103 → f 107 → f 111 → f 112 → False):= fun t103 t107 t111 t112 => upper 111 103 107 112 (by decide) t111 t103 t107 t112
  have p6274 : (f 107 → f 111 → f 112 → f 127 → False):= fun t107 t111 t112 t127 => upper 111 107 112 127 (by decide) t111 t107 t112 t127
  have p6275 : (f 79 → f 107 → f 111 → f 112 → False):= fun t79 t107 t111 t112 => upper 111 79 107 112 (by decide) t111 t79 t107 t112
  have p6276 : (f 47 → f 107 → f 111 → f 112 → False):= fun t47 t107 t111 t112 => upper 111 47 107 112 (by decide) t111 t47 t107 t112
  have p6277 : (f 103 → f 111 → f 112 → f 127 → False):= fun t103 t111 t112 t127 => upper 111 103 112 127 (by decide) t111 t103 t112 t127
  have p6278 : (f 79 → f 103 → f 111 → f 112 → False):= fun t79 t103 t111 t112 => upper 111 79 103 112 (by decide) t111 t79 t103 t112
  have p6279 : (f 47 → f 103 → f 111 → f 112 → False):= fun t47 t103 t111 t112 => upper 111 47 103 112 (by decide) t111 t47 t103 t112
  have p6281 : (f 47 → f 111 → f 112 → f 127 → False):= fun t47 t111 t112 t127 => upper 111 47 112 127 (by decide) t111 t47 t112 t127
  have p6346 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n108 n110 n112 n128 => sideFive 47 15 39 43 45 63 46 (by decide +kernel) n112 n48 n80 n104 n108 n110 n128
  have p6347 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n108 n111 n112 n128 => sideFive 47 15 39 43 46 63 45 (by decide +kernel) n112 n48 n80 n104 n108 n111 n128
  have p6348 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n80 n104 n110 n111 n112 n128 => sideFive 47 15 39 45 46 63 43 (by decide +kernel) n112 n48 n80 n104 n110 n111 n128
  have p6352 : (¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n80 n104 n108 n110 n111 n112 n128 => sideSix 47 15 39 43 45 46 63 (by decide +kernel) n112 n80 n104 n108 n110 n111 n128
  have p6366 : (f 97 → f 114 → False):= fun t97 t114 => upper 113 49 97 114 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t114
  have p6376 : (f 97 → f 115 → False):= fun t97 t115 => upper 113 49 97 115 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t115
  have p6382 : (f 97 → f 117 → False):= fun t97 t117 => upper 113 49 97 117 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t117
  have p6385 : (f 97 → f 121 → False):= fun t97 t121 => upper 113 49 97 121 (by decide) (alt 48 (by simp) (by decide)) (basePin 48 (by simp) (by decide)) t97 t121
  have p6516 : (f 100 → f 116 → f 120 → f 124 → False):= fun t100 t116 t120 t124 => upper 116 100 120 124 (by decide) t116 t100 t120 t124
  have p6517 : (f 84 → f 116 → f 120 → f 124 → False):= fun t84 t116 t120 t124 => upper 116 84 120 124 (by decide) t116 t84 t120 t124
  have p6518 : (f 52 → f 116 → f 120 → f 124 → False):= fun t52 t116 t120 t124 => upper 116 52 120 124 (by decide) t116 t52 t120 t124
  have p6522 : (f 84 → f 100 → f 116 → f 124 → False):= fun t84 t100 t116 t124 => upper 116 84 100 124 (by decide) t116 t84 t100 t124
  have p6523 : (f 52 → f 100 → f 116 → f 124 → False):= fun t52 t100 t116 t124 => upper 116 52 100 124 (by decide) t116 t52 t100 t124
  have p6524 : (f 52 → f 84 → f 116 → f 124 → False):= fun t52 t84 t116 t124 => upper 116 52 84 124 (by decide) t116 t52 t84 t124
  have p6529 : (¬f 52 → ¬f 84 → ¬f 100 → ¬f 114 → ¬f 115 → f 116 → ¬f 120 → False):= fun n52 n84 n100 n114 n115 n116 n120 => sideFive 51 19 35 49 50 55 59 (by decide +kernel) n116 n52 n84 n100 n114 n115 n120
  have p6598 : (f 102 → f 118 → f 120 → f 126 → False):= fun t102 t118 t120 t126 => upper 118 102 120 126 (by decide) t118 t102 t120 t126
  have p6599 : (f 86 → f 118 → f 120 → f 126 → False):= fun t86 t118 t120 t126 => upper 118 86 120 126 (by decide) t118 t86 t120 t126
  have p6600 : (f 54 → f 118 → f 120 → f 126 → False):= fun t54 t118 t120 t126 => upper 118 54 120 126 (by decide) t118 t54 t120 t126
  have p6631 : (f 103 → f 119 → f 120 → f 127 → False):= fun t103 t119 t120 t127 => upper 119 103 120 127 (by decide) t119 t103 t120 t127
  have p6634 : (f 87 → f 103 → f 119 → f 120 → False):= fun t87 t103 t119 t120 => upper 119 87 103 120 (by decide) t119 t87 t103 t120
  have p6636 : (f 55 → f 87 → f 119 → f 120 → False):= fun t55 t87 t119 t120 => upper 119 55 87 120 (by decide) t119 t55 t87 t120
  have p6657 : (¬f 55 → ¬f 87 → ¬f 103 → ¬f 115 → ¬f 117 → f 119 → ¬f 127 → False):= fun n55 n87 n103 n115 n117 n119 n127 => sideFive 54 22 38 50 52 62 55 (by decide +kernel) n119 n55 n87 n103 n115 n117 n127
  have p6768 : (f 106 → f 122 → f 124 → f 126 → False):= fun t106 t122 t124 t126 => upper 122 106 124 126 (by decide) t122 t106 t124 t126
  have p6769 : (f 90 → f 122 → f 124 → f 126 → False):= fun t90 t122 t124 t126 => upper 122 90 124 126 (by decide) t122 t90 t124 t126
  have p6770 : (f 58 → f 122 → f 124 → f 126 → False):= fun t58 t122 t124 t126 => upper 122 58 124 126 (by decide) t122 t58 t124 t126
  have p6801 : (f 107 → f 123 → f 124 → f 127 → False):= fun t107 t123 t124 t127 => upper 123 107 124 127 (by decide) t123 t107 t124 t127
  have p6802 : (f 91 → f 123 → f 124 → f 127 → False):= fun t91 t123 t124 t127 => upper 123 91 124 127 (by decide) t123 t91 t124 t127
  have p6807 : (f 91 → f 107 → f 123 → f 124 → False):= fun t91 t107 t123 t124 => upper 123 91 107 124 (by decide) t123 t91 t107 t124
  have p6808 : (f 59 → f 107 → f 123 → f 124 → False):= fun t59 t107 t123 t124 => upper 123 59 107 124 (by decide) t123 t59 t107 t124
  have p6839 : (f 116 → f 122 → f 123 → f 124 → False):= fun t116 t122 t123 t124 => upper 124 116 122 123 (by decide) t124 t116 t122 t123
  have p6873 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n122 n124 n128 => sideFive 59 27 43 51 57 63 58 (by decide +kernel) n124 n60 n92 n108 n116 n122 n128
  have p6874 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n116 n123 n124 n128 => sideFive 59 27 43 51 58 63 57 (by decide +kernel) n124 n60 n92 n108 n116 n123 n128
  have p6876 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n108 n122 n123 n124 n128 => sideFive 59 27 43 57 58 63 51 (by decide +kernel) n124 n60 n92 n108 n122 n123 n128
  have p6877 : (¬f 60 → ¬f 92 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n92 n116 n122 n123 n124 n128 => sideFive 59 27 51 57 58 63 43 (by decide +kernel) n124 n60 n92 n116 n122 n123 n128
  have p6949 : (f 94 → f 118 → f 122 → f 126 → False):= fun t94 t118 t122 t126 => upper 126 94 118 122 (by decide) t126 t94 t118 t122
  have p6951 : (f 94 → f 110 → f 122 → f 126 → False):= fun t94 t110 t122 t126 => upper 126 94 110 122 (by decide) t126 t94 t110 t122
  have p6958 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 122 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n118 n122 n126 n128 => sideFive 61 29 45 53 57 63 60 (by decide +kernel) n126 n62 n94 n110 n118 n122 n128
  have p6962 : (¬f 62 → ¬f 94 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n118 n122 n125 n126 n128 => sideFive 61 29 53 57 60 63 45 (by decide +kernel) n126 n62 n94 n118 n122 n125 n128
  have p6963 : (¬f 62 → ¬f 110 → ¬f 118 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n110 n118 n122 n125 n126 n128 => sideFive 61 45 53 57 60 63 29 (by decide +kernel) n126 n62 n110 n118 n122 n125 n128
  have p7001 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 119 → ¬f 123 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n119 n123 n127 n128 => sideFive 62 30 46 54 58 63 60 (by decide +kernel) n127 n63 n95 n111 n119 n123 n128
  have p7003 : (¬f 63 → ¬f 95 → ¬f 111 → ¬f 123 → ¬f 125 → f 127 → ¬f 128 → False):= fun n63 n95 n111 n123 n125 n127 n128 => sideFive 62 30 46 58 60 63 54 (by decide +kernel) n127 n63 n95 n111 n123 n125 n128
  have p7022 : (f 120 → f 124 → f 126 → f 128 → False):= fun t120 t124 t126 t128 => upper 128 120 124 126 (by decide) t128 t120 t124 t126
  have p8981 : (f 12 → f 32 → f 36 → f 76 → f 96 → f 100 → False):= triple 11 31 35 (by decide +kernel)
  have p8987 : (f 12 → f 32 → f 43 → f 76 → f 96 → f 107 → False):= triple 11 31 42 (by decide +kernel)
  have p8991 : (f 12 → f 32 → f 48 → f 76 → f 96 → f 112 → False):= triple 11 31 47 (by decide +kernel)
  have p8998 : (f 12 → f 32 → f 60 → f 76 → f 96 → f 124 → False):= triple 11 31 59 (by decide +kernel)
  have p9057 : (f 12 → f 36 → f 48 → f 76 → f 100 → f 112 → False):= triple 11 35 47 (by decide +kernel)
  have p9216 : (f 12 → f 48 → f 56 → f 76 → f 112 → f 120 → False):= triple 11 47 55 (by decide +kernel)
  have p9219 : (f 12 → f 48 → f 60 → f 76 → f 112 → f 124 → False):= triple 11 47 59 (by decide +kernel)
  have p14803 : (f 32 → f 36 → f 48 → f 96 → f 100 → f 112 → False):= triple 31 35 47 (by decide +kernel)
  have p14807 : (f 32 → f 36 → f 56 → f 96 → f 100 → f 120 → False):= triple 31 35 55 (by decide +kernel)
  have p17195 : (f 17 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17197 : (f 81 → f 97 → False):= by
    intro hit hit2
    change ∃ j, (z j).2.val=16 ∧ _ at hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit2
    obtain ⟨j,ej,_⟩:= hit
    obtain ⟨m,em,_⟩:= hit2
    exact twice 16 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
  have p17224 : (¬f 20 → ¬f 84 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 19 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 19 (by decide) lo hi)
  have p17240 : (¬f 22 → ¬f 86 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 21 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 21 (by decide) lo hi)
  have p17255 : (¬f 23 → ¬f 87 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 22 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 22 (by decide) lo hi)
  have p17269 : (¬f 26 → ¬f 90 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 25 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 25 (by decide) lo hi)
  have p17282 : (¬f 27 → ¬f 91 → f 97 → False):= by
    intro lo hi hit
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 26 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 26 (by decide) lo hi)
  have p17306 : (¬f 36 → f 97 → ¬f 100 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 35 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 35 (by decide) lo hi)
  have p17308 : (¬f 38 → f 97 → ¬f 102 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 37 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 37 (by decide) lo hi)
  have p17310 : (¬f 39 → f 97 → ¬f 103 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 38 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 38 (by decide) lo hi)
  have p17312 : (¬f 42 → f 97 → ¬f 106 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 41 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 41 (by decide) lo hi)
  have p17314 : (¬f 43 → f 97 → ¬f 107 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 42 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 42 (by decide) lo hi)
  have p17324 : (¬f 63 → f 97 → ¬f 127 → False):= by
    intro lo hit hi
    change ∃ j, (z j).2.val=32 ∧ _ at hit
    obtain ⟨j,ej,_⟩:= hit
    exact clash 32 62 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 62 (by decide) lo hi)
  have p17343 : (¬f 39 → ¬f 43 → ¬f 103 → ¬f 107 → False):= pair 38 42 (by decide +kernel)
  have p18043 : (¬f 2 → ¬f 66 → ¬(1 ∉ w) → False):= fun a b n => n (absent 1 (by decide) a b)
  have p18045 : (1 ∉ w) → ¬c 1 1 → False:= fun u h => h (advance 0 0 (by decide) u (Nat.zero_le _))
  have p18064 : (¬f 3 → ¬f 67 → ¬(2 ∉ w) → False):= fun a b n => n (absent 2 (by decide) a b)
  have p18068 : ((2 ∉ w) → c 1 1 → ¬c 2 2 → False):= fun m u h => h (advance 1 1 (by decide) m u)
  have p18085 : (¬f 5 → ¬f 69 → ¬(4 ∉ w) → False):= fun a b n => n (absent 4 (by decide) a b)
  have p18091 : ((4 ∉ w) → c 2 2 → ¬c 3 3 → False):= fun m u h => h (advance 2 2 (by decide) m u)
  have p18111 : (c 3 3 → ¬c 4 3 → False):= fun u h => h (stay 3 3 (by decide) u)
  have p18127 : (¬f 9 → ¬f 73 → ¬(8 ∉ w) → False):= fun a b n => n (absent 8 (by decide) a b)
  have p18135 : ((8 ∉ w) → c 4 3 → ¬c 5 4 → False):= fun m u h => h (advance 4 3 (by decide) m u)
  have p18155 : (c 5 4 → ¬c 6 4 → False):= fun u h => h (stay 5 4 (by decide) u)
  have p18169 : (¬f 14 → ¬f 78 → ¬(13 ∉ w) → False):= fun a b n => n (absent 13 (by decide) a b)
  have p18176 : (c 6 4 → ¬c 7 4 → False):= fun u h => h (stay 6 4 (by decide) u)
  have p18179 : ((13 ∉ w) → c 6 4 → ¬c 7 5 → False):= fun m u h => h (advance 6 4 (by decide) m u)
  have p18190 : (¬f 15 → ¬f 79 → ¬(14 ∉ w) → False):= fun a b n => n (absent 14 (by decide) a b)
  have p18197 : (c 7 4 → ¬c 8 4 → False):= fun u h => h (stay 7 4 (by decide) u)
  have p18199 : (c 7 5 → ¬c 8 5 → False):= fun u h => h (stay 7 5 (by decide) u)
  have p18200 : ((14 ∉ w) → c 7 4 → ¬c 8 5 → False):= fun m u h => h (advance 7 4 (by decide) m u)
  have p18202 : ((14 ∉ w) → c 7 5 → ¬c 8 6 → False):= fun m u h => h (advance 7 5 (by decide) m u)
  have p18211 : (¬f 17 → ¬f 81 → ¬(16 ∉ w) → False):= fun a b n => n (absent 16 (by decide) a b)
  have p18221 : ((16 ∉ w) → c 8 4 → ¬c 9 5 → False):= fun m u h => h (advance 8 4 (by decide) m u)
  have p18223 : ((16 ∉ w) → c 8 5 → ¬c 9 6 → False):= fun m u h => h (advance 8 5 (by decide) m u)
  have p18225 : ((16 ∉ w) → c 8 6 → ¬c 9 7 → False):= fun m u h => h (advance 8 6 (by decide) m u)
  have p18241 : (c 9 5 → ¬c 10 5 → False):= fun u h => h (stay 9 5 (by decide) u)
  have p18243 : (c 9 6 → ¬c 10 6 → False):= fun u h => h (stay 9 6 (by decide) u)
  have p18245 : (c 9 7 → ¬c 10 7 → False):= fun u h => h (stay 9 7 (by decide) u)
  have p18262 : (c 10 5 → ¬c 11 5 → False):= fun u h => h (stay 10 5 (by decide) u)
  have p18264 : (c 10 6 → ¬c 11 6 → False):= fun u h => h (stay 10 6 (by decide) u)
  have p18266 : (c 10 7 → ¬c 11 7 → False):= fun u h => h (stay 10 7 (by decide) u)
  have p18283 : (c 11 5 → ¬c 12 5 → False):= fun u h => h (stay 11 5 (by decide) u)
  have p18285 : (c 11 6 → ¬c 12 6 → False):= fun u h => h (stay 11 6 (by decide) u)
  have p18287 : (c 11 7 → ¬c 12 7 → False):= fun u h => h (stay 11 7 (by decide) u)
  have p18304 : (c 12 5 → ¬c 13 5 → False):= fun u h => h (stay 12 5 (by decide) u)
  have p18306 : (c 12 6 → ¬c 13 6 → False):= fun u h => h (stay 12 6 (by decide) u)
  have p18308 : (c 12 7 → ¬c 13 7 → False):= fun u h => h (stay 12 7 (by decide) u)
  have p18325 : (c 13 5 → ¬c 14 5 → False):= fun u h => h (stay 13 5 (by decide) u)
  have p18327 : (c 13 6 → ¬c 14 6 → False):= fun u h => h (stay 13 6 (by decide) u)
  have p18329 : (c 13 7 → ¬c 14 7 → False):= fun u h => h (stay 13 7 (by decide) u)
  have p18337 : (¬f 29 → ¬f 93 → ¬(28 ∉ w) → False):= fun a b n => n (absent 28 (by decide) a b)
  have p18348 : (c 14 6 → ¬c 15 6 → False):= fun u h => h (stay 14 6 (by decide) u)
  have p18349 : ((28 ∉ w) → c 14 5 → ¬c 15 6 → False):= fun m u h => h (advance 14 5 (by decide) m u)
  have p18350 : (c 14 7 → ¬c 15 7 → False):= fun u h => h (stay 14 7 (by decide) u)
  have p18351 : ((28 ∉ w) → c 14 6 → ¬c 15 7 → False):= fun m u h => h (advance 14 6 (by decide) m u)
  have p18369 : (c 15 6 → ¬c 16 6 → False):= fun u h => h (stay 15 6 (by decide) u)
  have p18371 : (c 15 7 → ¬c 16 7 → False):= fun u h => h (stay 15 7 (by decide) u)
  have p18390 : (c 16 6 → ¬c 17 6 → False):= fun u h => h (stay 16 6 (by decide) u)
  have p18392 : (c 16 7 → ¬c 17 7 → False):= fun u h => h (stay 16 7 (by decide) u)
  have p18411 : (c 17 6 → ¬c 18 6 → False):= fun u h => h (stay 17 6 (by decide) u)
  have p18413 : (c 17 7 → ¬c 18 7 → False):= fun u h => h (stay 17 7 (by decide) u)
  have p18432 : (c 18 6 → ¬c 19 6 → False):= fun u h => h (stay 18 6 (by decide) u)
  have p18434 : (c 18 7 → ¬c 19 7 → False):= fun u h => h (stay 18 7 (by decide) u)
  have p18453 : (c 19 6 → ¬c 20 6 → False):= fun u h => h (stay 19 6 (by decide) u)
  have p18455 : (c 19 7 → ¬c 20 7 → False):= fun u h => h (stay 19 7 (by decide) u)
  have p18474 : (c 20 6 → ¬c 21 6 → False):= fun u h => h (stay 20 6 (by decide) u)
  have p18476 : (c 20 7 → ¬c 21 7 → False):= fun u h => h (stay 20 7 (by decide) u)
  have p18495 : (c 21 6 → ¬c 22 6 → False):= fun u h => h (stay 21 6 (by decide) u)
  have p18497 : (c 21 7 → ¬c 22 7 → False):= fun u h => h (stay 21 7 (by decide) u)
  have p18505 : (¬f 45 → ¬f 109 → ¬(44 ∉ w) → False):= fun a b n => n (absent 44 (by decide) a b)
  have p18518 : (c 22 7 → ¬c 23 7 → False):= fun u h => h (stay 22 7 (by decide) u)
  have p18519 : ((44 ∉ w) → c 22 6 → ¬c 23 7 → False):= fun m u h => h (advance 22 6 (by decide) m u)
  have p18539 : (c 23 7 → ¬c 24 7 → False):= fun u h => h (stay 23 7 (by decide) u)
  have p18547 : (¬f 50 → ¬f 114 → ¬(49 ∉ w) → False):= fun a b n => n (absent 49 (by decide) a b)
  have p18560 : (c 24 7 → ¬c 25 7 → False):= fun u h => h (stay 24 7 (by decide) u)
  have p18563 : ((49 ∉ w) → c 24 7 → ¬c 25 8 → False):= fun m u h => h (advance 24 7 (by decide) m u)
  have p18568 : (¬f 51 → ¬f 115 → ¬(50 ∉ w) → False):= fun a b n => n (absent 50 (by decide) a b)
  have p18583 : (c 25 8 → ¬c 26 8 → False):= fun u h => h (stay 25 8 (by decide) u)
  have p18584 : ((50 ∉ w) → c 25 7 → ¬c 26 8 → False):= fun m u h => h (advance 25 7 (by decide) m u)
  have p18586 : ((50 ∉ w) → c 25 8 → ¬c 26 9 → False):= fun m u h => h (advance 25 8 (by decide) m u)
  have p18589 : (¬f 53 → ¬f 117 → ¬(52 ∉ w) → False):= fun a b n => n (absent 52 (by decide) a b)
  have p18606 : (c 26 9 → ¬c 27 9 → False):= fun u h => h (stay 26 9 (by decide) u)
  have p18607 : ((52 ∉ w) → c 26 8 → ¬c 27 9 → False):= fun m u h => h (advance 26 8 (by decide) m u)
  have p18609 : ((52 ∉ w) → c 26 9 → ¬c 27 10 → False):= fun m u h => h (advance 26 9 (by decide) m u)
  have p18627 : (c 27 9 → ¬c 28 9 → False):= fun u h => h (stay 27 9 (by decide) u)
  have p18629 : (c 27 10 → ¬c 28 10 → False):= fun u h => h (stay 27 10 (by decide) u)
  have p18631 : (¬f 57 → ¬f 121 → ¬(56 ∉ w) → False):= fun a b n => n (absent 56 (by decide) a b)
  have p18650 : (c 28 10 → ¬c 29 10 → False):= fun u h => h (stay 28 10 (by decide) u)
  have p18651 : ((56 ∉ w) → c 28 9 → ¬c 29 10 → False):= fun m u h => h (advance 28 9 (by decide) m u)
  have p18671 : (c 29 10 → ¬c 30 10 → False):= fun u h => h (stay 29 10 (by decide) u)
  have p18692 : (c 30 10 → ¬c 31 10 → False):= fun u h => h (stay 30 10 (by decide) u)
  have p18713 : (c 31 10 → ¬c 32 10 → False):= fun u h => h (stay 31 10 (by decide) u)
  have p18715 : c 32 10 → False:= tooMany
  exact ⟨p50,p144,p318,p321,p359,p362,p365,p449,p537,p540,p542,p544,p583,p585,p586,p588,p589,p621,p668,p669,p684,p699,p709,p720,p727,p731,p738,p858,p868,p878,p879,p884,p985,p997,p1035,p1057,p1126,p1127,p1144,p1151,p1245,p1247,p1304,p1325,p1543,p1573,p1574,p1577,p1583,p1584,p1587,p1593,p1638,p1689,p1703,p1705,p1754,p1757,p1773,p1811,p1815,p1825,p1831,p1848,p1855,p1859,p1953,p1957,p1958,p1984,p2011,p2016,p2110,p2111,p2114,p2116,p2126,p2128,p2132,p2133,p2138,p2245,p2273,p2275,p2312,p2329,p2341,p2360,p2369,p2371,p2514,p2592,p2600,p2619,p2636,p2640,p2757,p2767,p2770,p2777,p2778,p2779,p2824,p2825,p2827,p2828,p2832,p2844,p2848,p2851,p2928,p2935,p2947,p2957,p2961,p2964,p2971,p2974,p2980,p2994,p3005,p3199,p3201,p3202,p3203,p3204,p3205,p3340,p3342,p3398,p3399,p3400,p3420,p3422,p3431,p3472,p3482,p3499,p3502,p3509,p3514,p3521,p3522,p3635,p3686,p3709,p3710,p3714,p3775,p3787,p4010,p4011,p4013,p4020,p4022,p4032,p4034,p4040,p4049,p4051,p4055,p4057,p4058,p4060,p4068,p4076,p4614,p4615,p4635,p4663,p4720,p4729,p4739,p4757,p4770,p4771,p4776,p4964,p4970,p4985,p5002,p5032,p5271,p5358,p5393,p5497,p5500,p5504,p5512,p5513,p5514,p5517,p5519,p5540,p5545,p5546,p5547,p5637,p5647,p5653,p5656,p5659,p5811,p5812,p5813,p5814,p5904,p5905,p5906,p5949,p5950,p5951,p5952,p6087,p6120,p6129,p6131,p6132,p6134,p6135,p6143,p6153,p6159,p6162,p6165,p6168,p6183,p6227,p6241,p6244,p6247,p6248,p6268,p6269,p6270,p6273,p6274,p6275,p6276,p6277,p6278,p6279,p6281,p6346,p6347,p6348,p6352,p6366,p6376,p6382,p6385,p6516,p6517,p6518,p6522,p6523,p6524,p6529,p6598,p6599,p6600,p6631,p6634,p6636,p6657,p6768,p6769,p6770,p6801,p6802,p6807,p6808,p6839,p6873,p6874,p6876,p6877,p6949,p6951,p6958,p6962,p6963,p7001,p7003,p7022,p8981,p8987,p8991,p8998,p9057,p9216,p9219,p14803,p14807,p17195,p17197,p17224,p17240,p17255,p17269,p17282,p17306,p17308,p17310,p17312,p17314,p17324,p17343,p18043,p18045,p18064,p18068,p18085,p18091,p18111,p18127,p18135,p18155,p18169,p18176,p18179,p18190,p18197,p18199,p18200,p18202,p18211,p18221,p18223,p18225,p18241,p18243,p18245,p18262,p18264,p18266,p18283,p18285,p18287,p18304,p18306,p18308,p18325,p18327,p18329,p18337,p18348,p18349,p18350,p18351,p18369,p18371,p18390,p18392,p18411,p18413,p18432,p18434,p18453,p18455,p18474,p18476,p18495,p18497,p18505,p18518,p18519,p18539,p18547,p18560,p18563,p18568,p18583,p18584,p18586,p18589,p18606,p18607,p18609,p18627,p18629,p18631,p18650,p18651,p18671,p18692,p18713,p18715⟩
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 10000 in
theorem covered :
∀ (z : Fin 52 → Bool × Fin 64) (w d : List Nat), (Function.Injective z ∧
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) ∧
 (z 0).1=(z 51).1 ∧ w.Nodup ∧ d.Nodup ∧ w.length=46 ∧ d.length=6 ∧
 (∀ x,x ∈ w ↔ ∃ i,(z i).2.val=x) ∧
 (∀ x,x ∈ d ↔ ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) ∧
 (∀ x ∈ d,w.countP (fun y => [1,2,4,8,16,32].contains (x ^^^ y)) ≤ 2) ∧
 (∀ b : Bool, ((List.range 64).filter fun x => !w.contains x).countP
   (fun x => (((List.range 6).countP x.testBit % 2 == 1) == b)) = 9) ∧
 ([0,12,48,7] : List Nat) ⊆ d) →
 let f := fun n : Nat => if n ≤ 128 then
  ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
 else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
 let g := f
 ∀ m ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325,662247732249915130834586356385012797448] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m := by
  intro z w d h
  let f:= fun n : Nat => if n ≤ 128 then
    ∃ i, (z i).2.val=(n-1)%64 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(n-1)/64
   else if n ≤ 192 then n-129=(z 0).2.val ∨ n-129=(z 51).2.val else n-193 ∈ d
  have edge:= h.2.1
  have sub : ([0,12,48,7] : List Nat) ⊆ d:= h.2.2.2.2.2.2.2.2.2.2.2
  have basePin (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+1):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+1 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · exact ⟨i,by omega,by rw [if_pos e];omega⟩
    have e' : (z j).1=(z 0).1:= by
      revert c e
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    exact ⟨j,by omega,by rw [if_pos e'];omega⟩
  have alt (x : Nat) (m : x ∈ [0,12,48,7]) (lt : x < 64) : f (x+65):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp (sub m)
    simp only [f,if_pos (show x+65 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · have ne : (z j).1 ≠ (z 0).1:= fun eq => c (e.trans eq.symm)
      exact ⟨j,by omega,by rw [if_neg ne];omega⟩
    exact ⟨i,by omega,by rw [if_neg e];omega⟩
  have upper (x a b c : Nat) (ok : x ≤ 128 ∧ a ≤ 128 ∧ b ≤ 128 ∧ c ≤ 128 ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      (∀ y ∈ [a,b,c], ((x-1)/64≠(y-1)/64 ∧ (x-1)%64=(y-1)%64) ∨ (x-1)/64=(y-1)/64 ∧ [1,2,4,8,16,32].contains (((x-1)%64) ^^^ ((y-1)%64)) = true))
      (hx : f x) (ha : f a) (hb : f b) (hc : f c) : False:= by
    obtain ⟨bx,ba,bb,bc,ab,ac,bd,pa,pb,pc,near⟩:= ok
    simp only [f, if_pos bx, if_pos ba, if_pos bb, if_pos bc] at hx ha hb hc
    obtain ⟨i,xi,si⟩:= hx
    have next (y : Nat) (hy : y ∈ [a,b,c]) (j : Fin 52) (yj : (z j).2.val=(y-1)%64)
        (sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=(y-1)/64) :
        i.val+1=j.val ∨ j.val+1=i.val:= by
      apply (edge i j).mp
      rcases near y hy with ⟨ne,eq⟩|⟨e,r⟩
      · right; refine ⟨?_,Fin.ext (xi.trans (eq.trans yj.symm))⟩
        intro t; rw [t] at si; exact ne (si.symm.trans sj)
      left
      refine ⟨?_,by rw [xi,yj]; exact r⟩
      have eq:= si.trans (e.trans sj.symm)
      revert eq
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    obtain ⟨u,au,su⟩:= ha
    obtain ⟨v,bv,sv⟩:= hb
    obtain ⟨t,ct,st⟩:= hc
    have u1:= next a (by simp) u au su
    have v1:= next b (by simp) v bv sv
    have t1:= next c (by simp) t ct st
    have uv : u ≠ v:= by intro e; subst v; omega
    have ut : u ≠ t:= by intro e; subst t; omega
    have vt : v ≠ t:= by intro e; subst t; omega
    omega
  have absent (x : Nat) (b : x < 64) (a : ¬ f (x+1)) (c : ¬ f (x+65)) : x ∉ w:= by
    intro mem
    obtain ⟨i,t⟩:= (h.2.2.2.2.2.2.2.1 x).mp mem
    have eq : (x+65-1)%64=x:= by omega
    simp only [f,if_pos (show x+1 ≤ 128 by omega),if_pos (show x+65 ≤ 128 by omega)] at a c
    by_cases r : (z i).1=(z 0).1
    · exact a ⟨i,by omega,by rw [if_pos r];omega⟩
    exact c ⟨i,by omega,by rw [if_neg r];omega⟩
  have deg:= h.2.2.2.2.2.2.2.2.2.1
  let adjacent (x y : Nat):= [1,2,4,8,16,32].contains (x ^^^ y)
  let odd (x : Nat):= (List.range 6).countP x.testBit % 2 == 1
  let pool (x y : Nat) (u : Nat):= adjacent 0 u || adjacent 12 u || adjacent 48 u || u == x || u == y
  have pay:= budget adjacent odd pool (fun _ _ _ => rfl) w
  have pair (x y : Nat) (ok : x < 64 ∧ y < 64 ∧ ((List.range 64).filter odd).countP (pool x y) = 16)
      (a : ¬f (x+1)) (b : ¬f (y+1)) (c : ¬f (x+65)) (e : ¬f (y+65)) : False:= by
    have q:= pay x y (h.2.2.2.2.2.2.2.2.2.2.1 true) (deg 0 (sub (by simp))) (deg 12 (sub (by simp)))
      (deg 48 (sub (by simp))) (absent x ok.1 a c) (absent y ok.2.1 b e)
    rw [ok.2.2] at q
    omega

  have clash (x y : Nat) (ok : adjacent 0 x = true ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && u != x) || adjacent 12 u || adjacent 48 u || u == y || u == y) = 15)
      (mx : x ∈ w) (my : y ∉ w) : False:= by
    let trim:= fun v u => adjacent v u && (v != 0 || u != x)
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) ≤ l.countP (adjacent 0):= by
      induction l with
      | nil => simp
      | cons u l ih =>
        by_cases e : u = x
        · subst u
          simp [List.countP_cons,trim,ok.1] at *
          omega
        have ne:= Ne.symm e
        simp [List.countP_cons,trim,e,ne] at *
        omega
    have bound : w.countP (trim 0) ≤ 1:= by
      have t:= cut w
      rw [if_pos mx] at t
      have d0 : w.countP (adjacent 0) ≤ 2:= deg 0 (sub (by simp))
      omega
    have q:= tight trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w y y (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) my my
    have e:= ok.2
    simp only [trim,ne_eq,beq_self_eq_true,bne_iff_ne] at q
    simp [trim] at q
    simp at e
    omega
  let track : List Nat:= [1,2,4,7,8,11,13,14,16,19,21,22,25,26,28,31,32,35,37,38,41,42,44,47,49,50,52,55,56,59,61,62]
  let c:= fun i j : Nat => j ≤ (track.take i).countP (fun x => !w.contains x)
  have stay (i j : Nat) (b : i < track.length) (t : c i j) : c (i+1) j:= by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    omega
  have twice (x : Nat) (ok : adjacent 0 x = true ∧ x ≠ 32 ∧
      ((List.range 64).filter odd).countP (fun u => (adjacent 0 u && (u != x && u != 32)) || adjacent 12 u || adjacent 48 u || u == 64 || u == 64) = 14)
      (mx : x ∈ w) (my : 32 ∈ w) : False:= by
    let trim:= fun v u => adjacent v u && (v != 0 || (u != x && u != 32))
    have cut (l : List Nat) : l.countP (trim 0) + (if x ∈ l then 1 else 0) + (if 32 ∈ l then 1 else 0) ≤ l.countP (adjacent 0):= by
      induction l with
      | nil => simp
      | cons u l ih =>
        have ne:= ok.2.1
        have nx:= ne.symm
        by_cases e : u = x
        · subst u; simp [List.countP_cons,trim,ok.1,ne,nx] at *; omega
        by_cases b : u = 32
        · subst u; simp [List.countP_cons,trim,show adjacent 0 32 = true by decide,ne,nx] at *; omega
        simp [List.countP_cons,trim,e,b,Ne.symm e,Ne.symm b] at *
        omega
    have bound : w.countP (trim 0) ≤ 0:= by
      have t:= cut w
      rw [if_pos mx, if_pos my] at t
      have d0 : w.countP (adjacent 0) ≤ 2:= deg 0 (sub (by simp))
      omega
    have no : 64 ∉ w:= by
      intro m
      obtain ⟨j,e⟩:= (h.2.2.2.2.2.2.2.1 64).mp m
      omega
    have q:= strictBound trim odd (fun a b u => trim 0 u || trim 12 u || trim 48 u || u == a || u == b)
      (fun _ _ _ => rfl) w 64 64 (h.2.2.2.2.2.2.2.2.2.2.1 true) bound
      (by simpa [trim,adjacent] using deg 12 (sub (by simp)))
      (by simpa [trim,adjacent] using deg 48 (sub (by simp))) no no
    have e:= ok.2.2
    simp [trim] at q
    simp at e
    omega
  have advance (i j : Nat) (b : i < track.length) (hx : track[i] ∉ w) (t : c i j) : c (i+1) (j+1):= by
    unfold c at *
    rw [List.take_succ_eq_append_getElem b, List.countP_append]
    have miss : w.contains track[i] = false:= by simpa using hx
    simp only [List.countP_cons, miss, Bool.not_false, if_true, List.countP_nil]
    omega
  have tooMany : c 32 10 → False:= by
    intro bad
    have large:= bad
    have bound : (track.take 32).countP (fun x => !w.contains x) = 9:= by
      have table : track.take 32 = (List.range 64).filter odd:= by decide +kernel
      rw [table]
      have bal : ((List.range 64).filter fun x => !w.contains x).countP (fun x => odd x == true) = 9 :=
        h.2.2.2.2.2.2.2.2.2.2.1 true
      simpa [List.countP_eq_length_filter,List.filter_filter,Bool.and_comm] using bal
    change 10 ≤ (track.take 32).countP (fun x => !w.contains x) at large
    rw [bound] at large
    omega
  have ends : odd (z 0).2.val ≠ odd (z 51).2.val:= by
    have flip : ∀ a b : Fin 64, adjacent a.val b.val = true → odd a.val ≠ odd b.val:= by decide +kernel
    let col:= fun i => ((z i).1 != odd (z i).2.val)
    have step (i j : Fin 52) (s : i.val+1=j.val) : col j = !(col i):= by
      rcases (edge i j).mpr (.inl s) with ⟨side,ad⟩|⟨side,same⟩
      · have v:= flip _ _ ad
        unfold col
        rw [side]
        revert v
        cases (z j).1 <;> cases odd (z i).2.val <;> cases odd (z j).2.val <;> decide
      unfold col
      rw [same]
      revert side
      cases (z i).1 <;> cases (z j).1 <;> cases odd (z j).2.val <;> decide
    have run (n : Nat) (b : n < 52) : col ⟨n,b⟩ = (if n%2=0 then col 0 else !(col 0)):= by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [step ⟨n,by omega⟩ ⟨n+1,b⟩ rfl, ih]
        split <;> split <;> first | rfl | omega | simp
    have eq : col 51 = !(col 0):= run 51 (by decide)
    intro same
    unfold col at eq
    rw [h.2.2.1,same] at eq
    revert eq
    cases (z 51).1 <;> cases odd (z 51).2.val <;> decide
  have exclude (x y : Nat) (ok : x < 64 ∧ y < 64 ∧ x ≠ y ∧ odd x = odd y)
      (a : f (x+129)) (b : f (y+129)) : False:= by
    simp only [f,if_neg (show ¬ x+129 ≤ 128 by omega),if_neg (show ¬ y+129 ≤ 128 by omega),
      if_pos (show x+129 ≤ 192 by omega),if_pos (show y+129 ≤ 192 by omega),Nat.add_sub_cancel] at a b
    obtain ⟨_,_,ne,same⟩:= ok
    rcases a with a|a <;> rcases b with b|b
    · exact ne (a.trans b.symm)
    · exact ends (a ▸ b ▸ same)
    · exact ends (b ▸ a ▸ same.symm)
    · exact ne (a.trans b.symm)
  have doubleAt (x : Nat) (lt : x < 64) (a : f (x+1)) (b : f (x+65)) : x ∈ d:= by
    simp only [f,if_pos (show x+1 ≤ 128 by omega),if_pos (show x+65 ≤ 128 by omega)] at a b
    obtain ⟨i,xi,si⟩:= a
    obtain ⟨j,xj,sj⟩:= b
    have ei : (z i).2.val = x:= by omega
    have ej : (z j).2.val = x:= by omega
    have ne : (z i).1 ≠ (z j).1:= by
      intro e
      rw [e] at si
      omega
    apply (h.2.2.2.2.2.2.2.2.1 x).mpr
    rcases (edge i j).mp (.inr ⟨ne, Fin.ext (ei.trans ej.symm)⟩) with r|r
    · exact ⟨i,j,r,ei,ej,ne⟩
    exact ⟨j,i,r,ej,ei,Ne.symm ne⟩
  have triple (x y r : Nat) (ok : x < 64 ∧ y < 64 ∧ r < 64 ∧ [0,12,48,7,x,y,r].Nodup)
      (a : f (x+1)) (b : f (y+1)) (e : f (r+1)) (u : f (x+65)) (v : f (y+65)) (q : f (r+65)) : False:= by
    have inc : [0,12,48,7,x,y,r] ⊆ d:= by
      intro m hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact sub (by simp)
      · exact sub (by simp)
      · exact sub (by simp)
      · exact sub (by simp)
      · exact doubleAt _ ok.1 a u
      · exact doubleAt _ ok.2.1 b v
      · exact doubleAt _ ok.2.2.1 e q
    have len : 7 ≤ d.length:= List.Nodup.length_le_of_subset ok.2.2.2 inc
    rw [h.2.2.2.2.2.2.1] at len
    exact (by decide : ¬ 7 ≤ 6) len
  have apart (x y : Nat) (hx : x ∈ d) (hy : y ∈ d) : adjacent x y = false:= by
    obtain ⟨i,j,ij,xi,xj,si⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp hx
    obtain ⟨k,l,kl,yk,yl,sk⟩:= (h.2.2.2.2.2.2.2.2.1 y).mp hy
    apply Classical.byContradiction
    intro bad
    have near : adjacent x y = true:= by cases e : adjacent x y; exact (bad e).elim; rfl
    have ne : x ≠ y:= by intro eq; rw [eq] at near; simp [adjacent] at near
    have diff : i.val ≠ k.val:= by
      intro e
      have : i = k:= Fin.ext e
      subst k
      exact ne (xi.symm.trans yk)
    by_cases same : (z i).1 = (z k).1
    · have a:= (edge i k).mp (.inl ⟨same,by rw [xi,yk]; exact near⟩)
      have b:= (edge j l).mp (.inl ⟨by revert si sk same; cases (z i).1 <;> cases (z j).1 <;> cases (z k).1 <;> cases (z l).1 <;> decide,by rw [xj,yl]; exact near⟩)
      have dk : j.val ≠ k.val:= by
        intro e
        have : j = k:= Fin.ext e
        subst k
        exact ne (xj.symm.trans yk)
      have dl : i.val ≠ l.val:= by
        intro e
        have : i = l:= Fin.ext e
        subst l
        exact ne (xi.symm.trans yl)
      omega
    have a:= (edge i l).mp (.inl ⟨by revert sk same; cases (z i).1 <;> cases (z k).1 <;> cases (z l).1 <;> decide,by rw [xi,yl]; exact near⟩)
    have b:= (edge j k).mp (.inl ⟨by revert si same; cases (z i).1 <;> cases (z j).1 <;> cases (z k).1 <;> decide,by rw [xj,yk]; exact near⟩)
    omega
  have extras (m : Nat) (bound : m < 64) (none : ∀ x ∈ ([9,10,11,17,18,19,20,21,22,24,25,26,27,29,30,31,33,34,35,36,37,38,40,41,42,43,45,46,47,51,53,54,55,57,58,59,60,61,62,63] : List Nat), x ≠ m → x ∉ d) : False:= by
    have inc : d ⊆ [0,12,48,7,m]:= by
      intro x hx
      have lt : x < 64:= by
        obtain ⟨i,_,_,xi,_⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp hx
        rw [← xi]; exact (z i).2.isLt
      have table : ∀ u : Fin 64, adjacent u.val 0 = false → adjacent u.val 12 = false → adjacent u.val 48 = false → adjacent u.val 7 = false →
          u.val ∈ [0,12,48,7] ∨ u.val ∈ [9,10,11,17,18,19,20,21,22,24,25,26,27,29,30,31,33,34,35,36,37,38,40,41,42,43,45,46,47,51,53,54,55,57,58,59,60,61,62,63]:= by decide +kernel
      rcases table ⟨x,lt⟩ (apart _ _ hx (sub (by simp))) (apart _ _ hx (sub (by simp))) (apart _ _ hx (sub (by simp))) (apart _ _ hx (sub (by simp))) with old|new
      · exact List.mem_append_left [m] old
      by_cases e : x = m
      · simp [e]
      exact (none _ new e hx).elim
    have len : d.length ≤ 5:= List.Nodup.length_le_of_subset h.2.2.2.2.1 inc
    rw [h.2.2.2.2.2.2.1] at len
    exact (by decide : ¬ 6 ≤ 5) len
  have sideFive (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+65)) (off : ¬ f (x.val+1)) (na : ¬f (a.val+65)) (nb : ¬f (b.val+65))
      (nc : ¬f (c.val+65)) (ne : ¬f (e.val+65)) (ng : ¬f (g.val+65)) : False:= by
    simp only [f, if_pos (show x.val+65 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; rw [if_pos eq] at si; omega
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1,m):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+65):= by
          simp only [f, if_pos (show u.val+65 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_neg diff];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1=(z 0).1:= by
        revert side diff
        cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
      apply False.elim
      apply off
      simp only [f, if_pos (show x.val+1 ≤ 128 by omega)]
      exact ⟨j,by rw [←same];omega,by rw [if_pos sj];omega⟩
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have cross0 (x : Nat) (lt : x < 64) (m : x ∈ d) : f (x+1):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp m
    simp only [f,if_pos (show x+1 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · exact ⟨i,by omega,by rw [if_pos e];omega⟩
    have e' : (z j).1=(z 0).1:= by
      revert c e
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    exact ⟨j,by omega,by rw [if_pos e'];omega⟩
  have cross1 (x : Nat) (lt : x < 64) (m : x ∈ d) : f (x+65):= by
    obtain ⟨i,j,_,a,b,c⟩:= (h.2.2.2.2.2.2.2.2.1 x).mp m
    simp only [f,if_pos (show x+65 ≤ 128 by omega)]
    by_cases e : (z i).1=(z 0).1
    · have ne : (z j).1 ≠ (z 0).1:= fun eq => c (e.trans eq.symm)
      exact ⟨j,by omega,by rw [if_neg ne];omega⟩
    exact ⟨i,by omega,by rw [if_neg e];omega⟩
  have lowFive (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+1)) (off : ¬ f (x.val+65)) (bound : ¬f (x.val+129)) (na : ¬f (a.val+1)) (nb : ¬f (b.val+1))
      (nc : ¬f (c.val+1)) (ne : ¬f (e.val+1)) (ng : ¬f (g.val+1)) : False:= by
    simp only [f, if_pos (show x.val+1 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have mainSide : (z i).1=(z 0).1:= by
      by_cases e : (z i).1=(z 0).1
      · exact e
      rw [if_neg e] at si
      omega
    simp only [f,if_neg (show ¬ x.val+129 ≤ 128 by omega),if_pos (show x.val+129 ≤ 192 by omega),Nat.add_sub_cancel] at bound
    have l : i ≠ 0:= by intro eq; subst i; exact bound (.inl xi'.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact bound (.inr xi'.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = ((z i).1,m):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+1):= by
          simp only [f, if_pos (show u.val+1 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_pos mainSide];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact Prod.ext side.symm (Fin.ext t)
      have sj : (z j).1 ≠ (z 0).1:= fun e => side (mainSide.trans e.symm)
      apply False.elim
      apply off
      simp only [f, if_pos (show x.val+65 ≤ 128 by omega)]
      exact ⟨j,by rw [←same];omega,by rw [if_neg sj];omega⟩
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have lowSix (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+1)) (bound : ¬f (x.val+129)) (na : ¬f (a.val+1)) (nb : ¬f (b.val+1))
      (nc : ¬f (c.val+1)) (ne : ¬f (e.val+1)) (ng : ¬f (g.val+1)) (nm : ¬f (m.val+1)) : False:= by
    simp only [f, if_pos (show x.val+1 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have mainSide : (z i).1=(z 0).1:= by
      by_cases e : (z i).1=(z 0).1
      · exact e
      rw [if_neg e] at si
      omega
    simp only [f,if_neg (show ¬ x.val+129 ≤ 128 by omega),if_pos (show x.val+129 ≤ 192 by omega),Nat.add_sub_cancel] at bound
    have l : i ≠ 0:= by intro eq; subst i; exact bound (.inl xi'.symm)
    have r : i ≠ 51:= by intro eq; subst i; exact bound (.inr xi'.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1,x):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+1):= by
          simp only [f, if_pos (show u.val+1 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_pos mainSide];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact (nm (there _ t)).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←same]; exact xi'))
      change (z j).1 = !(z i).1
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  have sideSix (x a b c e g m : Fin 64)
      (table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (x.val ^^^ q.val) = true →
        q.val=a.val ∨ q.val=b.val ∨ q.val=c.val ∨ q.val=e.val ∨ q.val=g.val ∨ q.val=m.val)
      (hit : f (x.val+65)) (na : ¬f (a.val+65)) (nb : ¬f (b.val+65))
      (nc : ¬f (c.val+65)) (ne : ¬f (e.val+65)) (ng : ¬f (g.val+65)) (nm : ¬f (m.val+65)) : False:= by
    simp only [f, if_pos (show x.val+65 ≤ 128 by omega)] at hit
    obtain ⟨i,xi,si⟩:= hit
    have xi' : (z i).2.val=x.val:= by omega
    have diff : (z i).1 ≠ (z 0).1:= by intro eq; rw [if_pos eq] at si; omega
    have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
    have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
    have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
        z j = (!(z i).1,x):= by
      rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
      · rw [xi'] at near
        have there (u : Fin 64) (eq : (z j).2.val=u.val) : f (u.val+65):= by
          simp only [f, if_pos (show u.val+65 ≤ 128 by omega)]
          exact ⟨j,by omega,by rw [←side,if_neg diff];omega⟩
        rcases table _ near with t|t|t|t|t|t
        · exact (na (there _ t)).elim
        · exact (nb (there _ t)).elim
        · exact (nc (there _ t)).elim
        · exact (ne (there _ t)).elim
        · exact (ng (there _ t)).elim
        exact (nm (there _ t)).elim
      refine Prod.ext ?_ (Fin.ext (by rw [←same]; exact xi'))
      change (z j).1 = !(z i).1
      revert side; cases (z i).1 <;> cases (z j).1 <;> decide
    have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
    have bad : i.val-1=i.val+1:= congrArg Fin.val eq
    omega
  let near:= fun x y : Nat => ((x-1)/64 ≠ (y-1)/64 ∧ (x-1)%64=(y-1)%64) ∨ ((x-1)/64=(y-1)/64 ∧ [1,2,4,8,16,32].contains (((x-1)%64) ^^^ ((y-1)%64)) = true)
  have square (a b c e : Nat) (ok : a ≤ 128 ∧ b ≤ 128 ∧ c ≤ 128 ∧ e ≤ 128 ∧
      (a-1)%64 ≠ (e-1)%64 ∧ (b-1)%64 ≠ (c-1)%64 ∧ near a b ∧ near a c ∧ near b e ∧ near c e)
      (ha : f a) (hb : f b) (hc : f c) (he : f e) : False:= by
    obtain ⟨ba,bb,bc,be,ae,bd,ab,ac,bt,ct⟩:= ok
    simp only [f,if_pos ba,if_pos bb,if_pos bc,if_pos be] at ha hb hc he
    obtain ⟨i,ei,si⟩:= ha
    obtain ⟨j,ej,sj⟩:= hb
    obtain ⟨k,ek,sk⟩:= hc
    obtain ⟨l,el,sl⟩:= he
    have step (x y : Nat) (i j : Fin 52) (q : near x y) (xi : (z i).2.val=(x-1)%64) (xj : (z j).2.val=(y-1)%64)
        (ui : (if (z i).1=(z 0).1 then 0 else 1 : Nat)=(x-1)/64)
        (uj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=(y-1)/64) :
        i.val+1=j.val ∨ j.val+1=i.val:= by
      apply (edge i j).mp
      rcases q with ⟨ne,eq⟩|⟨e,r⟩
      · right; refine ⟨?_,Fin.ext (xi.trans (eq.trans xj.symm))⟩
        intro t; rw [t] at ui; exact ne (ui.symm.trans uj)
      left
      refine ⟨?_,by rw [xi,xj]; exact r⟩
      have eq:= ui.trans (e.trans uj.symm)
      revert eq
      cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
    have t1:= step a b i j ab ei ej si sj
    have t2:= step a c i k ac ei ek si sk
    have t3:= step b e j l bt ej el sj sl
    have t4:= step c e k l ct ek el sk sl
    have d1 : i ≠ l:= by intro eq; subst l; omega
    have d2 : j ≠ k:= by intro eq; subst k; omega
    omega
  obtain ⟨p50,p144,p318,p321,p359,p362,p365,p449,p537,p540,p542,p544,p583,p585,p586,p588,p589,p621,p668,p669,p684,p699,p709,p720,p727,p731,p738,p858,p868,p878,p879,p884,p985,p997,p1035,p1057,p1126,p1127,p1144,p1151,p1245,p1247,p1304,p1325,p1543,p1573,p1574,p1577,p1583,p1584,p1587,p1593,p1638,p1689,p1703,p1705,p1754,p1757,p1773,p1811,p1815,p1825,p1831,p1848,p1855,p1859,p1953,p1957,p1958,p1984,p2011,p2016,p2110,p2111,p2114,p2116,p2126,p2128,p2132,p2133,p2138,p2245,p2273,p2275,p2312,p2329,p2341,p2360,p2369,p2371,p2514,p2592,p2600,p2619,p2636,p2640,p2757,p2767,p2770,p2777,p2778,p2779,p2824,p2825,p2827,p2828,p2832,p2844,p2848,p2851,p2928,p2935,p2947,p2957,p2961,p2964,p2971,p2974,p2980,p2994,p3005,p3199,p3201,p3202,p3203,p3204,p3205,p3340,p3342,p3398,p3399,p3400,p3420,p3422,p3431,p3472,p3482,p3499,p3502,p3509,p3514,p3521,p3522,p3635,p3686,p3709,p3710,p3714,p3775,p3787,p4010,p4011,p4013,p4020,p4022,p4032,p4034,p4040,p4049,p4051,p4055,p4057,p4058,p4060,p4068,p4076,p4614,p4615,p4635,p4663,p4720,p4729,p4739,p4757,p4770,p4771,p4776,p4964,p4970,p4985,p5002,p5032,p5271,p5358,p5393,p5497,p5500,p5504,p5512,p5513,p5514,p5517,p5519,p5540,p5545,p5546,p5547,p5637,p5647,p5653,p5656,p5659,p5811,p5812,p5813,p5814,p5904,p5905,p5906,p5949,p5950,p5951,p5952,p6087,p6120,p6129,p6131,p6132,p6134,p6135,p6143,p6153,p6159,p6162,p6165,p6168,p6183,p6227,p6241,p6244,p6247,p6248,p6268,p6269,p6270,p6273,p6274,p6275,p6276,p6277,p6278,p6279,p6281,p6346,p6347,p6348,p6352,p6366,p6376,p6382,p6385,p6516,p6517,p6518,p6522,p6523,p6524,p6529,p6598,p6599,p6600,p6631,p6634,p6636,p6657,p6768,p6769,p6770,p6801,p6802,p6807,p6808,p6839,p6873,p6874,p6876,p6877,p6949,p6951,p6958,p6962,p6963,p7001,p7003,p7022,p8981,p8987,p8991,p8998,p9057,p9216,p9219,p14803,p14807,p17195,p17197,p17224,p17240,p17255,p17269,p17282,p17306,p17308,p17310,p17312,p17314,p17324,p17343,p18043,p18045,p18064,p18068,p18085,p18091,p18111,p18127,p18135,p18155,p18169,p18176,p18179,p18190,p18197,p18199,p18200,p18202,p18211,p18221,p18223,p18225,p18241,p18243,p18245,p18262,p18264,p18266,p18283,p18285,p18287,p18304,p18306,p18308,p18325,p18327,p18329,p18337,p18348,p18349,p18350,p18351,p18369,p18371,p18390,p18392,p18411,p18413,p18432,p18434,p18453,p18455,p18474,p18476,p18495,p18497,p18505,p18518,p18519,p18539,p18547,p18560,p18563,p18568,p18583,p18584,p18586,p18589,p18606,p18607,p18609,p18627,p18629,p18631,p18650,p18651,p18671,p18692,p18713,p18715⟩ := sharedRootFacts z w d h
  let g := f
  have resultA : ∀ m ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m := by
    have p212 : (f 4 → f 12 → f 20 → False):= fun t4 t12 t20 => upper 4 8 12 20 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t20
    have p213 : (f 4 → f 12 → f 36 → False):= fun t4 t12 t36 => upper 4 8 12 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t12 t36
    have p215 : (f 4 → f 20 → f 36 → False):= fun t4 t20 t36 => upper 4 8 20 36 (by decide) t4 (basePin 7 (by simp) (by decide)) t20 t36
    have p232 : (f 4 → f 68 → False):= fun n4 n68 => square 4 8 68 72 (by unfold near; decide) n4 (basePin 7 (by simp) (by decide)) n68 (alt 7 (by simp) (by decide))
    have p344 : (f 6 → f 70 → False):= fun n6 n70 => square 6 8 70 72 (by unfold near; decide) n6 (basePin 7 (by simp) (by decide)) n70 (alt 7 (by simp) (by decide))
    have p398 : (f 7 → f 71 → False):= fun n7 n71 => square 7 8 71 72 (by unfold near; decide) n7 (basePin 7 (by simp) (by decide)) n71 (alt 7 (by simp) (by decide))
    have p416 : (f 4 → f 7 → False):= fun t4 t7 => upper 8 4 7 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t7 (alt 7 (by simp) (by decide))
    have p431 : (f 6 → f 24 → False):= fun t6 t24 => upper 8 6 24 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t24 (alt 7 (by simp) (by decide))
    have p435 : (f 4 → f 16 → False):= fun t4 t16 => upper 8 4 16 72 (by decide) (basePin 7 (by simp) (by decide)) t4 t16 (alt 7 (by simp) (by decide))
    have p554 : (f 10 → f 26 → f 42 → f 74 → False):= fun t10 t26 t42 t74 => upper 10 26 42 74 (by decide) t10 t26 t42 t74
    have p610 : (f 11 → f 27 → f 43 → f 75 → False):= fun t11 t27 t43 t75 => upper 11 27 43 75 (by decide) t11 t27 t43 t75
    have p670 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n11 n12 n28 n44 n76 n140 => lowFive 11 3 9 10 27 43 15 (by decide +kernel) n12 n76 n140 n4 n10 n11 n28 n44
    have p671 : (¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n10 n11 n12 n16 n28 n44 n76 n140 => lowFive 11 9 10 15 27 43 3 (by decide +kernel) n12 n76 n140 n10 n11 n16 n28 n44
    have p734 : (f 15 → f 79 → False):= fun n15 n79 => square 13 15 77 79 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n15 (alt 12 (by simp) (by decide)) n79
    have p737 : (f 45 → f 109 → False):= fun n45 n109 => square 13 45 77 109 (by unfold near; decide) (basePin 12 (by simp) (by decide)) n45 (alt 12 (by simp) (by decide)) n109
    have p813 : (f 7 → f 11 → f 15 → False):= fun t7 t11 t15 => upper 15 7 11 13 (by decide) t15 t7 t11 (basePin 12 (by simp) (by decide))
    have p991 : (f 18 → f 20 → f 26 → f 82 → False):= fun t18 t20 t26 t82 => upper 18 20 26 82 (by decide) t18 t20 t26 t82
    have p995 : (f 2 → f 18 → f 22 → f 26 → False):= fun t2 t18 t22 t26 => upper 18 2 22 26 (by decide) t18 t2 t22 t26
    have p1055 : (f 3 → f 19 → f 23 → f 27 → False):= fun t3 t19 t23 t27 => upper 19 3 23 27 (by decide) t19 t3 t23 t27
    have p1056 : (f 19 → f 23 → f 27 → f 51 → False):= fun t19 t23 t27 t51 => upper 19 23 27 51 (by decide) t19 t23 t27 t51
    have p1149 : (f 21 → f 22 → f 23 → f 29 → False):= fun t21 t22 t23 t29 => upper 21 22 23 29 (by decide) t21 t22 t23 t29
    have p1263 : (f 140 → f 150 → False):= exclude 11 21 (by decide +kernel)
    have p1305 : (¬f 7 → ¬f 21 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= fun n7 n21 n23 n24 n31 n55 n87 n151 => lowFive 22 6 20 23 30 54 18 (by decide +kernel) n23 n87 n151 n7 n21 n24 n31 n55
    have p1321 : (f 140 → f 151 → False):= exclude 11 22 (by decide +kernel)
    have p1329 : (f 22 → f 23 → f 24 → False):= fun t22 t23 t24 => upper 24 8 22 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t23
    have p1333 : (f 20 → f 23 → f 24 → False):= fun t20 t23 t24 => upper 24 8 20 23 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t23
    have p1336 : (f 23 → f 24 → f 32 → False):= fun t23 t24 t32 => upper 24 8 23 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t23 t32
    have p1343 : (f 20 → f 22 → f 24 → False):= fun t20 t22 t24 => upper 24 8 20 22 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t22
    have p1346 : (f 22 → f 24 → f 32 → False):= fun t22 t24 t32 => upper 24 8 22 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t32
    have p1349 : (f 22 → f 24 → f 56 → False):= fun t22 t24 t56 => upper 24 8 22 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t22 t56
    have p1352 : (f 20 → f 24 → f 32 → False):= fun t20 t24 t32 => upper 24 8 20 32 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t32
    have p1355 : (f 20 → f 24 → f 56 → False):= fun t20 t24 t56 => upper 24 8 20 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t20 t56
    have p1358 : (f 24 → f 32 → f 56 → False):= fun t24 t32 t56 => upper 24 8 32 56 (by decide) t24 (basePin 7 (by simp) (by decide)) t32 t56
    have p1566 : (f 151 → f 155 → False):= exclude 22 26 (by decide +kernel)
    have p1569 : (f 20 → f 26 → f 27 → f 28 → False):= fun t20 t26 t27 t28 => upper 28 20 26 27 (by decide) t28 t20 t26 t27
    have p1570 : (f 12 → f 26 → f 27 → f 28 → False):= fun t12 t26 t27 t28 => upper 28 12 26 27 (by decide) t28 t12 t26 t27
    have p1575 : (f 27 → f 28 → f 32 → f 60 → False):= fun t27 t28 t32 t60 => upper 28 27 32 60 (by decide) t28 t27 t32 t60
    have p1588 : (f 20 → f 26 → f 28 → f 60 → False):= fun t20 t26 t28 t60 => upper 28 20 26 60 (by decide) t28 t20 t26 t60
    have p1590 : (f 12 → f 26 → f 28 → f 60 → False):= fun t12 t26 t28 t60 => upper 28 12 26 60 (by decide) t28 t12 t26 t60
    have p1724 : (¬f 14 → ¬f 22 → ¬f 26 → ¬f 29 → f 30 → ¬f 62 → ¬f 94 → ¬f 158 → False):= fun n14 n22 n26 n29 n30 n62 n94 n158 => lowFive 29 13 21 25 28 61 31 (by decide +kernel) n30 n94 n158 n14 n22 n26 n29 n62
    have p1731 : (f 30 → f 32 → f 94 → f 96 → False):= square 30 32 94 96 (by unfold near; decide)
    have p1733 : (f 129 → f 158 → False):= exclude 0 29 (by decide +kernel)
    have p1780 : (f 23 → f 31 → f 63 → f 95 → False):= fun t23 t31 t63 t95 => upper 31 23 63 95 (by decide) t31 t23 t63 t95
    have p1790 : (f 31 → f 32 → f 95 → f 96 → False):= square 31 32 95 96 (by unfold near; decide)
    have p1821 : (f 31 → f 32 → f 64 → f 96 → False):= fun t31 t32 t64 t96 => upper 32 31 64 96 (by decide) t32 t31 t64 t96
    have p1837 : (f 28 → f 32 → f 64 → f 96 → False):= fun t28 t32 t64 t96 => upper 32 28 64 96 (by decide) t32 t28 t64 t96
    have p1840 : (f 24 → f 32 → f 64 → f 96 → False):= fun t24 t32 t64 t96 => upper 32 24 64 96 (by decide) t32 t24 t64 t96
    have p2175 : (¬f 5 → ¬f 33 → f 37 → ¬f 39 → ¬f 45 → ¬f 53 → ¬f 101 → ¬f 165 → False):= fun n5 n33 n37 n39 n45 n53 n101 n165 => lowFive 36 4 32 38 44 52 37 (by decide +kernel) n37 n101 n165 n5 n33 n39 n45 n53
    have p2176 : (¬f 5 → ¬f 33 → f 37 → ¬f 38 → ¬f 45 → ¬f 53 → ¬f 101 → ¬f 165 → False):= fun n5 n33 n37 n38 n45 n53 n101 n165 => lowFive 36 4 32 37 44 52 38 (by decide +kernel) n37 n101 n165 n5 n33 n38 n45 n53
    have p2198 : (f 141 → f 165 → False):= exclude 12 36 (by decide +kernel)
    have p2248 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n37 n38 n40 n54 n102 n166 => lowFive 37 5 33 36 39 53 45 (by decide +kernel) n38 n102 n166 n6 n34 n37 n40 n54
    have p2261 : (f 136 → f 166 → False):= exclude 7 37 (by decide +kernel)
    have p2263 : (f 140 → f 166 → False):= exclude 11 37 (by decide +kernel)
    have p2267 : (f 148 → f 166 → False):= exclude 19 37 (by decide +kernel)
    have p2268 : (f 150 → f 166 → False):= exclude 21 37 (by decide +kernel)
    have p2314 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n35 n37 n39 n40 n55 n103 n167 => lowFive 38 6 34 36 39 54 46 (by decide +kernel) n39 n103 n167 n7 n35 n37 n40 n55
    have p2409 : (f 41 → f 42 → f 43 → f 57 → False):= fun t41 t42 t43 t57 => upper 41 42 43 57 (by decide) t41 t42 t43 t57
    have p2532 : (f 140 → f 170 → False):= exclude 11 41 (by decide +kernel)
    have p2544 : (f 164 → f 170 → False):= exclude 35 41 (by decide +kernel)
    have p2545 : (f 166 → f 170 → False):= exclude 37 41 (by decide +kernel)
    have p2584 : (¬f 11 → ¬f 35 → ¬f 41 → f 43 → ¬f 44 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n41 n43 n44 n59 n107 n171 => lowFive 42 10 34 40 43 58 46 (by decide +kernel) n43 n107 n171 n11 n35 n41 n44 n59
    have p2631 : (f 36 → f 42 → f 44 → f 48 → False):= fun t36 t42 t44 t48 => upper 44 36 42 48 (by decide) t44 t36 t42 t48
    have p2635 : (f 36 → f 42 → f 44 → f 60 → False):= fun t36 t42 t44 t60 => upper 44 36 42 60 (by decide) t44 t36 t42 t60
    have p2704 : (f 45 → f 47 → f 61 → False):= fun t45 t47 t61 => upper 45 13 47 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t47 t61
    have p2830 : (f 39 → f 47 → f 48 → f 111 → False):= fun t39 t47 t48 t111 => upper 47 39 48 111 (by decide) t47 t39 t48 t111
    have p2834 : (f 39 → f 43 → f 45 → f 47 → False):= fun t39 t43 t45 t47 => upper 47 39 43 45 (by decide) t47 t39 t43 t45
    have p2862 : (f 47 → f 48 → f 111 → f 112 → False):= square 47 48 111 112 (by unfold near; decide)
    have p2922 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → f 48 → ¬f 64 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n44 n46 n48 n64 n112 n176 => lowFive 47 15 39 43 45 63 46 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n64
    have p2926 : (¬f 16 → ¬f 40 → ¬f 44 → ¬f 46 → ¬f 47 → f 48 → ¬f 112 → ¬f 176 → False):= fun n16 n40 n44 n46 n47 n48 n112 n176 => lowFive 47 15 39 43 45 46 63 (by decide +kernel) n48 n112 n176 n16 n40 n44 n46 n47
    have p3200 : (f 20 → f 52 → f 56 → f 60 → False):= fun t20 t52 t56 t60 => upper 52 20 56 60 (by decide) t52 t20 t56 t60
    have p3217 : (f 52 → f 56 → f 116 → f 120 → False):= square 52 56 116 120 (by unfold near; decide)
    have p3272 : (f 21 → f 37 → f 53 → False):= fun t21 t37 t53 => upper 53 21 37 49 (by decide) t53 t21 t37 (basePin 48 (by simp) (by decide))
    have p3361 : (f 54 → f 56 → f 118 → f 120 → False):= square 54 56 118 120 (by unfold near; decide)
    have p3488 : (f 52 → f 56 → f 64 → f 120 → False):= fun t52 t56 t64 t120 => upper 56 52 64 120 (by decide) t56 t52 t64 t120
    have p3702 : (f 27 → f 43 → f 57 → f 59 → False):= fun t27 t43 t57 t59 => upper 59 27 43 57 (by decide) t59 t27 t43 t57
    have p3765 : (f 52 → f 59 → f 60 → f 124 → False):= fun t52 t59 t60 t124 => upper 60 52 59 124 (by decide) t60 t52 t59 t124
    have p3781 : (f 52 → f 60 → f 64 → f 124 → False):= fun t52 t60 t64 t124 => upper 60 52 64 124 (by decide) t60 t52 t64 t124
    have p3784 : (f 28 → f 60 → f 64 → f 124 → False):= fun t28 t60 t64 t124 => upper 60 28 64 124 (by decide) t60 t28 t64 t124
    have p3847 : (f 53 → f 61 → f 63 → f 125 → False):= fun t53 t61 t63 t125 => upper 61 53 63 125 (by decide) t61 t53 t63 t125
    have p3850 : (f 29 → f 61 → f 63 → f 125 → False):= fun t29 t61 t63 t125 => upper 61 29 63 125 (by decide) t61 t29 t63 t125
    have p3915 : (f 30 → f 61 → f 62 → f 126 → False):= fun t30 t61 t62 t126 => upper 62 30 61 126 (by decide) t62 t30 t61 t126
    have p3990 : (f 47 → f 59 → f 61 → f 63 → False):= fun t47 t59 t61 t63 => upper 63 47 59 61 (by decide) t63 t47 t59 t61
    have p4027 : (f 150 → f 191 → False):= exclude 21 62 (by decide +kernel)
    have p4035 : (f 166 → f 191 → False):= exclude 37 62 (by decide +kernel)
    have p4059 : (f 56 → f 63 → f 64 → f 128 → False):= fun t56 t63 t64 t128 => upper 64 56 63 128 (by decide) t64 t56 t63 t128
    have p4135 : (f 66 → f 97 → False):= fun t66 t97 => upper 65 1 66 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t66 t97
    have p4145 : (f 67 → f 97 → False):= fun t67 t97 => upper 65 1 67 97 (by decide) (alt 0 (by simp) (by decide)) (basePin 0 (by simp) (by decide)) t67 t97
    have p4307 : (f 68 → f 76 → f 84 → False):= fun t68 t76 t84 => upper 68 72 76 84 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t84
    have p4308 : (f 68 → f 76 → f 100 → False):= fun t68 t76 t100 => upper 68 72 76 100 (by decide) t68 (alt 7 (by simp) (by decide)) t76 t100
    have p4310 : (f 68 → f 84 → f 100 → False):= fun t68 t84 t100 => upper 68 72 84 100 (by decide) t68 (alt 7 (by simp) (by decide)) t84 t100
    have p4319 : (¬f 4 → ¬f 66 → ¬f 67 → f 68 → ¬f 76 → ¬f 84 → ¬f 100 → False):= fun n4 n66 n67 n68 n76 n84 n100 => sideFive 3 1 2 11 19 35 7 (by decide +kernel) n68 n4 n66 n67 n76 n84 n100
    have p4418 : (¬f 6 → ¬f 66 → ¬f 69 → f 70 → ¬f 78 → ¬f 86 → ¬f 102 → False):= fun n6 n66 n69 n70 n78 n86 n102 => sideFive 5 1 4 13 21 37 7 (by decide +kernel) n70 n6 n66 n69 n78 n86 n102
    have p4442 : (f 71 → f 87 → f 103 → False):= fun t71 t87 t103 => upper 71 72 87 103 (by decide) t71 (alt 7 (by simp) (by decide)) t87 t103
    have p4486 : (f 68 → f 71 → False):= fun t68 t71 => upper 72 8 68 71 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t71
    have p4496 : (f 68 → f 70 → False):= fun t68 t70 => upper 72 8 68 70 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t70
    have p4502 : (f 70 → f 104 → False):= fun t70 t104 => upper 72 8 70 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t104
    have p4508 : (f 68 → f 104 → False):= fun t68 t104 => upper 72 8 68 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t104
    have p4519 : (¬f 68 → ¬f 70 → ¬f 71 → ¬f 80 → ¬f 88 → ¬f 104 → False):= by
      intro n68 n70 n71 n80 n88 n104
      have n72:= alt 7 (by simp) (by decide)
      have r:= n72
      change ∃ i, (z i).2.val=7 ∧ (if (z i).1=(z 0).1 then 0 else 1 : Nat)=1 at r
      obtain ⟨i,xi,si⟩:= r
      have diff : (z i).1 ≠ (z 0).1:= by intro eq; simp [eq] at si
      have l : i ≠ 0:= by intro eq; exact diff (by rw [eq])
      have r : i ≠ 51:= by intro eq; exact diff (by rw [eq]; exact h.2.2.1.symm)
      have only (j : Fin 52) (adj : i.val+1=j.val ∨ j.val+1=i.val) :
          z j = ((z 0).1, (7 : Fin 64)):= by
        rcases (edge i j).mpr adj with ⟨side,near⟩|⟨side,same⟩
        · rw [xi] at near
          have sj : (if (z j).1=(z 0).1 then 0 else 1 : Nat)=1:= by rw [←side]; exact si
          have table : ∀ q : Fin 64, [1,2,4,8,16,32].contains (7 ^^^ q.val) = true →
              q.val=3 ∨ q.val=5 ∨ q.val=6 ∨ q.val=15 ∨ q.val=23 ∨ q.val=39:= by decide +kernel
          rcases table _ near with t|t|t|t|t|t
          · exact (n68 ⟨j,t,sj⟩).elim
          · exact (n70 ⟨j,t,sj⟩).elim
          · exact (n71 ⟨j,t,sj⟩).elim
          · exact (n80 ⟨j,t,sj⟩).elim
          · exact (n88 ⟨j,t,sj⟩).elim
          · exact (n104 ⟨j,t,sj⟩).elim

        have eq : (z j).1=(z 0).1:= by
          revert side diff
          cases (z i).1 <;> cases (z j).1 <;> cases (z 0).1 <;> decide
        exact Prod.ext eq (Fin.ext (by rw [←same];exact xi))
      have eq:= h.1 ((only ⟨i.val-1,by omega⟩ (by simp;omega)).trans (only ⟨i.val+1,by omega⟩ (by simp)).symm)
      have bad : i.val-1=i.val+1:= congrArg Fin.val eq
      omega
    have p4598 : (f 10 → f 74 → f 76 → f 90 → False):= fun t10 t74 t76 t90 => upper 74 10 76 90 (by decide) t74 t10 t76 t90
    have p4611 : (¬f 10 → ¬f 66 → ¬f 73 → f 74 → ¬f 78 → ¬f 90 → ¬f 106 → False):= fun n10 n66 n73 n74 n78 n90 n106 => sideFive 9 1 8 13 25 41 11 (by decide +kernel) n74 n10 n66 n73 n78 n90 n106
    have p4636 : (f 11 → f 75 → f 76 → f 91 → False):= fun t11 t75 t76 t91 => upper 75 11 76 91 (by decide) t75 t11 t76 t91
    have p4637 : (f 11 → f 75 → f 76 → f 107 → False):= fun t11 t75 t76 t107 => upper 75 11 76 107 (by decide) t75 t11 t76 t107
    have p4658 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 79 → ¬f 91 → ¬f 107 → False):= fun n11 n67 n73 n75 n79 n91 n107 => sideFive 10 2 8 14 26 42 11 (by decide +kernel) n75 n11 n67 n73 n79 n91 n107
    have p4706 : (¬f 12 → ¬f 68 → ¬f 74 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n74 n76 n80 n92 n108 => sideFive 11 3 9 15 27 43 10 (by decide +kernel) n76 n12 n68 n74 n80 n92 n108
    have p4707 : (¬f 12 → ¬f 68 → ¬f 75 → f 76 → ¬f 80 → ¬f 92 → ¬f 108 → False):= fun n12 n68 n75 n76 n80 n92 n108 => sideFive 11 3 10 15 27 43 9 (by decide +kernel) n76 n12 n68 n75 n80 n92 n108
    have p4734 : (f 73 → f 79 → False):= fun t73 t79 => upper 77 13 73 79 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t73 t79
    have p4773 : (f 70 → f 78 → f 94 → False):= fun t70 t78 t94 => upper 78 70 77 94 (by decide) t78 t70 (alt 12 (by simp) (by decide)) t94
    have p4825 : (f 75 → f 79 → f 95 → False):= fun t75 t79 t95 => upper 79 75 77 95 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t95
    have p4828 : (f 71 → f 79 → f 95 → False):= fun t71 t79 t95 => upper 79 71 77 95 (by decide) t79 t71 (alt 12 (by simp) (by decide)) t95
    have p4831 : (f 79 → f 95 → f 111 → False):= fun t79 t95 t111 => upper 79 77 95 111 (by decide) t79 (alt 12 (by simp) (by decide)) t95 t111
    have p4864 : (f 79 → f 80 → f 112 → False):= fun t79 t80 t112 => upper 80 72 79 112 (by decide) t80 (alt 7 (by simp) (by decide)) t79 t112
    have p4874 : (f 78 → f 80 → f 112 → False):= fun t78 t80 t112 => upper 80 72 78 112 (by decide) t80 (alt 7 (by simp) (by decide)) t78 t112
    have p4986 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 84 → ¬f 90 → ¬f 114 → False):= fun n18 n66 n81 n82 n84 n90 n114 => sideFive 17 1 16 19 25 49 21 (by decide +kernel) n82 n18 n66 n81 n84 n90 n114
    have p5005 : (f 19 → f 83 → f 84 → f 87 → False):= fun t19 t83 t84 t87 => upper 83 19 84 87 (by decide) t83 t19 t84 t87
    have p5008 : (f 19 → f 83 → f 84 → f 91 → False):= fun t19 t83 t84 t91 => upper 83 19 84 91 (by decide) t83 t19 t84 t91
    have p5047 : (f 68 → f 82 → f 83 → f 84 → False):= fun t68 t82 t83 t84 => upper 84 68 82 83 (by decide) t84 t68 t82 t83
    have p5080 : (¬f 20 → ¬f 68 → ¬f 82 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n82 n84 n88 n92 n116 => sideFive 19 3 17 23 27 51 18 (by decide +kernel) n84 n20 n68 n82 n88 n92 n116
    have p5081 : (¬f 20 → ¬f 68 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n83 n84 n88 n92 n116 => sideFive 19 3 18 23 27 51 17 (by decide +kernel) n84 n20 n68 n83 n88 n92 n116
    have p5084 : (¬f 20 → ¬f 82 → ¬f 83 → f 84 → ¬f 88 → ¬f 92 → ¬f 116 → False):= fun n20 n82 n83 n84 n88 n92 n116 => sideFive 19 17 18 23 27 51 3 (by decide +kernel) n84 n20 n82 n83 n88 n92 n116
    have p5163 : (f 70 → f 82 → f 86 → f 94 → False):= fun t70 t82 t86 t94 => upper 86 70 82 94 (by decide) t86 t70 t82 t94
    have p5177 : (¬f 22 → ¬f 82 → ¬f 85 → f 86 → ¬f 88 → ¬f 94 → ¬f 118 → False):= fun n22 n82 n85 n86 n88 n94 n118 => sideFive 21 17 20 23 29 53 5 (by decide +kernel) n86 n22 n82 n85 n88 n94 n118
    have p5209 : (f 83 → f 87 → f 95 → f 119 → False):= fun t83 t87 t95 t119 => upper 87 83 95 119 (by decide) t87 t83 t95 t119
    have p5210 : (f 23 → f 83 → f 87 → f 95 → False):= fun t23 t83 t87 t95 => upper 87 23 83 95 (by decide) t87 t23 t83 t95
    have p5211 : (f 71 → f 83 → f 87 → f 119 → False):= fun t71 t83 t87 t119 => upper 87 71 83 119 (by decide) t87 t71 t83 t119
    have p5219 : (¬f 23 → ¬f 71 → ¬f 83 → f 87 → ¬f 88 → ¬f 95 → ¬f 119 → False):= fun n23 n71 n83 n87 n88 n95 n119 => sideFive 22 6 18 23 30 54 20 (by decide +kernel) n87 n23 n71 n83 n88 n95 n119
    have p5344 : (f 74 → f 82 → f 90 → f 94 → False):= fun t74 t82 t90 t94 => upper 90 74 82 94 (by decide) t90 t74 t82 t94
    have p5357 : (¬f 26 → ¬f 74 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False):= fun n26 n74 n89 n90 n92 n94 n122 => sideFive 25 9 24 27 29 57 17 (by decide +kernel) n90 n26 n74 n89 n92 n94 n122
    have p5381 : (f 89 → f 91 → f 95 → f 123 → False):= fun t89 t91 t95 t123 => upper 91 89 95 123 (by decide) t91 t89 t95 t123
    have p5389 : (f 75 → f 83 → f 91 → f 95 → False):= fun t75 t83 t91 t95 => upper 91 75 83 95 (by decide) t91 t75 t83 t95
    have p5390 : (f 83 → f 91 → f 95 → f 123 → False):= fun t83 t91 t95 t123 => upper 91 83 95 123 (by decide) t91 t83 t95 t123
    have p5394 : (f 27 → f 91 → f 95 → f 123 → False):= fun t27 t91 t95 t123 => upper 91 27 95 123 (by decide) t91 t27 t95 t123
    have p5395 : (f 75 → f 83 → f 91 → f 123 → False):= fun t75 t83 t91 t123 => upper 91 75 83 123 (by decide) t91 t75 t83 t123
    have p5454 : (f 93 → f 94 → f 95 → False):= fun t93 t94 t95 => upper 93 77 94 95 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t95
    have p5471 : (f 85 → f 93 → f 95 → False):= fun t85 t93 t95 => upper 93 77 85 95 (by decide) t93 (alt 12 (by simp) (by decide)) t85 t95
    have p5474 : (f 93 → f 95 → f 125 → False):= fun t93 t95 t125 => upper 93 77 95 125 (by decide) t93 (alt 12 (by simp) (by decide)) t95 t125
    have p5498 : (f 86 → f 93 → f 94 → f 96 → False):= fun t86 t93 t94 t96 => upper 94 86 93 96 (by decide) t94 t86 t93 t96
    have p5521 : (f 30 → f 94 → f 96 → f 126 → False):= fun t30 t94 t96 t126 => upper 94 30 96 126 (by decide) t94 t30 t96 t126
    have p5541 : (f 87 → f 93 → f 95 → f 96 → False):= fun t87 t93 t95 t96 => upper 95 87 93 96 (by decide) t95 t87 t93 t96
    have p5548 : (f 31 → f 91 → f 95 → f 96 → False):= fun t31 t91 t95 t96 => upper 95 31 91 96 (by decide) t95 t31 t91 t96
    have p5549 : (f 79 → f 87 → f 95 → f 96 → False):= fun t79 t87 t95 t96 => upper 95 79 87 96 (by decide) t95 t79 t87 t96
    have p5551 : (f 31 → f 87 → f 95 → f 96 → False):= fun t31 t87 t95 t96 => upper 95 31 87 96 (by decide) t95 t31 t87 t96
    have p5552 : (f 79 → f 95 → f 96 → f 127 → False):= fun t79 t95 t96 t127 => upper 95 79 96 127 (by decide) t95 t79 t96 t127
    have p5553 : (f 31 → f 79 → f 95 → f 96 → False):= fun t31 t79 t95 t96 => upper 95 31 79 96 (by decide) t95 t31 t79 t96
    have p5575 : (¬f 31 → ¬f 79 → ¬f 87 → ¬f 91 → ¬f 93 → f 95 → ¬f 127 → False):= fun n31 n79 n87 n91 n93 n95 n127 => sideFive 30 14 22 26 28 62 31 (by decide +kernel) n95 n31 n79 n87 n91 n93 n127
    have p5587 : (f 32 → f 94 → f 95 → f 96 → False):= fun t32 t94 t95 t96 => upper 96 32 94 95 (by decide) t96 t32 t94 t95
    have p5618 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n92 n94 n96 n128 => sideFive 31 15 23 27 29 63 30 (by decide +kernel) n96 n32 n80 n88 n92 n94 n128
    have p5619 : (¬f 32 → ¬f 80 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n80 n88 n92 n95 n96 n128 => sideFive 31 15 23 27 30 63 29 (by decide +kernel) n96 n32 n80 n88 n92 n95 n128
    have p5624 : (¬f 80 → ¬f 88 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n80 n88 n92 n94 n95 n96 n128 => sideSix 31 15 23 27 29 30 63 (by decide +kernel) n96 n80 n88 n92 n94 n95 n128
    have p5810 : (¬f 36 → ¬f 68 → ¬f 98 → ¬f 99 → f 100 → ¬f 108 → ¬f 116 → False):= fun n36 n68 n98 n99 n100 n108 n116 => sideFive 35 3 33 34 43 51 39 (by decide +kernel) n100 n36 n68 n98 n99 n108 n116
    have p5897 : (f 70 → f 102 → f 110 → f 118 → False):= fun t70 t102 t110 t118 => upper 102 70 110 118 (by decide) t102 t70 t110 t118
    have p5910 : (f 102 → f 110 → f 118 → f 126 → False):= square 102 110 118 126 (by unfold near; decide)
    have p5946 : (¬f 39 → ¬f 71 → ¬f 99 → ¬f 101 → f 103 → ¬f 111 → ¬f 119 → False):= fun n39 n71 n99 n101 n103 n111 n119 => sideFive 38 6 34 36 46 54 39 (by decide +kernel) n103 n39 n71 n99 n101 n111 n119
    have p5966 : (f 103 → f 104 → f 112 → False):= fun t103 t104 t112 => upper 104 72 103 112 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t112
    have p5968 : (f 103 → f 104 → f 120 → False):= fun t103 t104 t120 => upper 104 72 103 120 (by decide) t104 (alt 7 (by simp) (by decide)) t103 t120
    have p5976 : (f 102 → f 104 → f 112 → False):= fun t102 t104 t112 => upper 104 72 102 112 (by decide) t104 (alt 7 (by simp) (by decide)) t102 t112
    have p5982 : (f 100 → f 104 → f 112 → False):= fun t100 t104 t112 => upper 104 72 100 112 (by decide) t104 (alt 7 (by simp) (by decide)) t100 t112
    have p5987 : (f 104 → f 112 → f 120 → False):= fun t104 t112 t120 => upper 104 72 112 120 (by decide) t104 (alt 7 (by simp) (by decide)) t112 t120
    have p6077 : (f 42 → f 74 → f 106 → f 110 → False):= fun t42 t74 t106 t110 => upper 106 42 74 110 (by decide) t106 t42 t74 t110
    have p6081 : (f 42 → f 74 → f 106 → f 122 → False):= fun t42 t74 t106 t122 => upper 106 42 74 122 (by decide) t106 t42 t74 t122
    have p6088 : (¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → ¬f 122 → False):= fun n74 n98 n105 n106 n108 n110 n122 => sideSix 41 9 33 40 43 45 57 (by decide +kernel) n106 n74 n98 n105 n108 n110 n122
    have p6192 : (f 109 → f 110 → f 125 → False):= fun t109 t110 t125 => upper 109 77 110 125 (by decide) t109 (alt 12 (by simp) (by decide)) t110 t125
    have p6202 : (f 109 → f 111 → f 125 → False):= fun t109 t111 t125 => upper 109 77 111 125 (by decide) t109 (alt 12 (by simp) (by decide)) t111 t125
    have p6220 : (¬f 45 → ¬f 101 → ¬f 105 → f 109 → ¬f 110 → ¬f 111 → ¬f 125 → False):= fun n45 n101 n105 n109 n110 n111 n125 => sideFive 44 36 40 45 46 60 12 (by decide +kernel) n109 n45 n101 n105 n110 n111 n125
    have p6272 : (f 47 → f 109 → f 111 → f 112 → False):= fun t47 t109 t111 t112 => upper 111 47 109 112 (by decide) t111 t47 t109 t112
    have p6293 : (f 103 → f 107 → f 111 → f 127 → False):= fun t103 t107 t111 t127 => upper 111 103 107 127 (by decide) t111 t103 t107 t127
    have p6303 : (¬f 47 → ¬f 79 → ¬f 103 → ¬f 107 → ¬f 109 → f 111 → ¬f 127 → False):= fun n47 n79 n103 n107 n109 n111 n127 => sideFive 46 14 38 42 44 62 47 (by decide +kernel) n111 n47 n79 n103 n107 n109 n127
    have p6319 : (f 48 → f 108 → f 111 → f 112 → False):= fun t48 t108 t111 t112 => upper 112 48 108 111 (by decide) t112 t48 t108 t111
    have p6349 : (¬f 48 → ¬f 80 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n80 n108 n110 n111 n112 n128 => sideFive 47 15 43 45 46 63 39 (by decide +kernel) n112 n48 n80 n108 n110 n111 n128
    have p6519 : (f 84 → f 100 → f 116 → f 120 → False):= fun t84 t100 t116 t120 => upper 116 84 100 120 (by decide) t116 t84 t100 t120
    have p6521 : (f 52 → f 84 → f 116 → f 120 → False):= fun t52 t84 t116 t120 => upper 116 52 84 120 (by decide) t116 t52 t84 t120
    have p6617 : (¬f 54 → ¬f 86 → ¬f 102 → ¬f 114 → ¬f 117 → f 118 → ¬f 120 → False):= fun n54 n86 n102 n114 n117 n118 n120 => sideFive 53 21 37 49 52 55 61 (by decide +kernel) n118 n54 n86 n102 n114 n117 n120
    have p6632 : (f 87 → f 119 → f 120 → f 127 → False):= fun t87 t119 t120 t127 => upper 119 87 120 127 (by decide) t119 t87 t120 t127
    have p6633 : (f 55 → f 119 → f 120 → f 127 → False):= fun t55 t119 t120 t127 => upper 119 55 120 127 (by decide) t119 t55 t120 t127
    have p6662 : (¬f 55 → ¬f 103 → ¬f 115 → ¬f 117 → f 119 → ¬f 120 → ¬f 127 → False):= fun n55 n103 n115 n117 n119 n120 n127 => sideFive 54 38 50 52 55 62 22 (by decide +kernel) n119 n55 n103 n115 n117 n120 n127
    have p6665 : (f 116 → f 118 → f 119 → f 120 → False):= fun t116 t118 t119 t120 => upper 120 116 118 119 (by decide) t120 t116 t118 t119
    have p6669 : (f 56 → f 118 → f 119 → f 120 → False):= fun t56 t118 t119 t120 => upper 120 56 118 119 (by decide) t120 t56 t118 t119
    have p6700 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n116 n118 n120 n128 => sideFive 55 23 39 51 53 63 54 (by decide +kernel) n120 n56 n88 n104 n116 n118 n128
    have p6701 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 116 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n116 n119 n120 n128 => sideFive 55 23 39 51 54 63 53 (by decide +kernel) n120 n56 n88 n104 n116 n119 n128
    have p6702 : (¬f 56 → ¬f 88 → ¬f 104 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n88 n104 n118 n119 n120 n128 => sideFive 55 23 39 53 54 63 51 (by decide +kernel) n120 n56 n88 n104 n118 n119 n128
    have p6706 : (¬f 88 → ¬f 104 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n88 n104 n116 n118 n119 n120 n128 => sideSix 55 23 39 51 53 54 63 (by decide +kernel) n120 n88 n104 n116 n118 n119 n128
    have p6830 : (¬f 59 → ¬f 91 → ¬f 107 → ¬f 115 → ¬f 121 → f 123 → ¬f 127 → False):= fun n59 n91 n107 n115 n121 n123 n127 => sideFive 58 26 42 50 56 62 59 (by decide +kernel) n123 n59 n91 n107 n115 n121 n127
    have p6915 : (¬f 61 → ¬f 93 → ¬f 109 → ¬f 117 → ¬f 121 → f 125 → ¬f 127 → False):= fun n61 n93 n109 n117 n121 n125 n127 => sideFive 60 28 44 52 56 62 61 (by decide +kernel) n125 n61 n93 n109 n117 n121 n127
    have p6930 : (f 94 → f 122 → f 125 → f 126 → False):= fun t94 t122 t125 t126 => upper 126 94 122 125 (by decide) t126 t94 t122 t125
    have p6933 : (f 94 → f 118 → f 125 → f 126 → False):= fun t94 t118 t125 t126 => upper 126 94 118 125 (by decide) t126 t94 t118 t125
    have p6948 : (f 110 → f 118 → f 122 → f 126 → False):= fun t110 t118 t122 t126 => upper 126 110 118 122 (by decide) t126 t110 t118 t122
    have p6954 : (f 94 → f 110 → f 118 → f 126 → False):= fun t94 t110 t118 t126 => upper 126 94 110 118 (by decide) t126 t94 t110 t118
    have p6960 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 118 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n118 n125 n126 n128 => sideFive 61 29 45 53 60 63 57 (by decide +kernel) n126 n62 n94 n110 n118 n125 n128
    have p6961 : (¬f 62 → ¬f 94 → ¬f 110 → ¬f 122 → ¬f 125 → f 126 → ¬f 128 → False):= fun n62 n94 n110 n122 n125 n126 n128 => sideFive 61 29 45 57 60 63 53 (by decide +kernel) n126 n62 n94 n110 n122 n125 n128
    have p7007 : (f 124 → f 126 → f 127 → f 128 → False):= fun t124 t126 t127 t128 => upper 128 124 126 127 (by decide) t128 t124 t126 t127
    have p8693 : (f 12 → f 20 → f 32 → f 76 → f 84 → f 96 → False):= triple 11 19 31 (by decide +kernel)
    have p8702 : (f 12 → f 20 → f 43 → f 76 → f 84 → f 107 → False):= triple 11 19 42 (by decide +kernel)
    have p8789 : (f 12 → f 23 → f 32 → f 76 → f 87 → f 96 → False):= triple 11 22 31 (by decide +kernel)
    have p8983 : (f 12 → f 32 → f 38 → f 76 → f 96 → f 102 → False):= triple 11 31 37 (by decide +kernel)
    have p8984 : (f 12 → f 32 → f 39 → f 76 → f 96 → f 103 → False):= triple 11 31 38 (by decide +kernel)
    have p8995 : (f 12 → f 32 → f 56 → f 76 → f 96 → f 120 → False):= triple 11 31 55 (by decide +kernel)
    have p9110 : (f 12 → f 39 → f 43 → f 76 → f 103 → f 107 → False):= triple 11 38 42 (by decide +kernel)
    have p9629 : (f 18 → f 32 → f 61 → f 82 → f 96 → f 125 → False):= triple 17 31 60 (by decide +kernel)
    have p10784 : (f 20 → f 32 → f 60 → f 84 → f 96 → f 124 → False):= triple 19 31 59 (by decide +kernel)
    have p13111 : (f 26 → f 32 → f 56 → f 90 → f 96 → f 120 → False):= triple 25 31 55 (by decide +kernel)
    have p14812 : (f 32 → f 36 → f 62 → f 96 → f 100 → f 126 → False):= triple 31 35 61 (by decide +kernel)
    have p14846 : (f 32 → f 38 → f 56 → f 96 → f 102 → f 120 → False):= triple 31 37 55 (by decide +kernel)
    have p14851 : (f 32 → f 38 → f 62 → f 96 → f 102 → f 126 → False):= triple 31 37 61 (by decide +kernel)
    have p14868 : (f 32 → f 39 → f 61 → f 96 → f 103 → f 125 → False):= triple 31 38 60 (by decide +kernel)
    have p14893 : (f 32 → f 42 → f 48 → f 96 → f 106 → f 112 → False):= triple 31 41 47 (by decide +kernel)
    have p14897 : (f 32 → f 42 → f 56 → f 96 → f 106 → f 120 → False):= triple 31 41 55 (by decide +kernel)
    have p14902 : (f 32 → f 42 → f 62 → f 96 → f 106 → f 126 → False):= triple 31 41 61 (by decide +kernel)
    have p14939 : (f 32 → f 46 → f 56 → f 96 → f 110 → f 120 → False):= triple 31 45 55 (by decide +kernel)
    have p14951 : (f 32 → f 47 → f 56 → f 96 → f 111 → f 120 → False):= triple 31 46 55 (by decide +kernel)
    have p14962 : (f 32 → f 48 → f 56 → f 96 → f 112 → f 120 → False):= triple 31 47 55 (by decide +kernel)
    have p14964 : (f 32 → f 48 → f 59 → f 96 → f 112 → f 123 → False):= triple 31 47 58 (by decide +kernel)
    have p14965 : (f 32 → f 48 → f 60 → f 96 → f 112 → f 124 → False):= triple 31 47 59 (by decide +kernel)
    have p14967 : (f 32 → f 48 → f 62 → f 96 → f 112 → f 126 → False):= triple 31 47 61 (by decide +kernel)
    have p14997 : (f 32 → f 56 → f 58 → f 96 → f 120 → f 122 → False):= triple 31 55 57 (by decide +kernel)
    have p14998 : (f 32 → f 56 → f 59 → f 96 → f 120 → f 123 → False):= triple 31 55 58 (by decide +kernel)
    have p14999 : (f 32 → f 56 → f 60 → f 96 → f 120 → f 124 → False):= triple 31 55 59 (by decide +kernel)
    have p15000 : (f 32 → f 56 → f 61 → f 96 → f 120 → f 125 → False):= triple 31 55 60 (by decide +kernel)
    have p15001 : (f 32 → f 56 → f 62 → f 96 → f 120 → f 126 → False):= triple 31 55 61 (by decide +kernel)
    have p16017 : (f 38 → f 48 → f 56 → f 102 → f 112 → f 120 → False):= triple 37 47 55 (by decide +kernel)
    have p16426 : (f 42 → f 48 → f 56 → f 106 → f 112 → f 120 → False):= triple 41 47 55 (by decide +kernel)
    have p16429 : (f 42 → f 48 → f 60 → f 106 → f 112 → f 124 → False):= triple 41 47 59 (by decide +kernel)
    have p17074 : (f 5 → f 97 → False):= by
      intro hit hit2
      change ∃ j, (z j).2.val=4 ∧ _ at hit
      change ∃ j, (z j).2.val=32 ∧ _ at hit2
      obtain ⟨j,ej,_⟩:= hit
      obtain ⟨m,em,_⟩:= hit2
      exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
    have p17076 : (f 69 → f 97 → False):= by
      intro hit hit2
      change ∃ j, (z j).2.val=4 ∧ _ at hit
      change ∃ j, (z j).2.val=32 ∧ _ at hit2
      obtain ⟨j,ej,_⟩:= hit
      obtain ⟨m,em,_⟩:= hit2
      exact twice 4 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
    have p17139 : (f 9 → f 97 → False):= by
      intro hit hit2
      change ∃ j, (z j).2.val=8 ∧ _ at hit
      change ∃ j, (z j).2.val=32 ∧ _ at hit2
      obtain ⟨j,ej,_⟩:= hit
      obtain ⟨m,em,_⟩:= hit2
      exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
    have p17141 : (f 73 → f 97 → False):= by
      intro hit hit2
      change ∃ j, (z j).2.val=8 ∧ _ at hit
      change ∃ j, (z j).2.val=32 ∧ _ at hit2
      obtain ⟨j,ej,_⟩:= hit
      obtain ⟨m,em,_⟩:= hit2
      exact twice 8 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨m,em⟩)
    have p17171 : (¬f 12 → ¬f 76 → f 97 → False):= by
      intro lo hi hit
      change ∃ j, (z j).2.val=32 ∧ _ at hit
      obtain ⟨j,ej,_⟩:= hit
      exact clash 32 11 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 11 (by decide) lo hi)
    have p17316 : (¬f 48 → f 97 → ¬f 112 → False):= by
      intro lo hit hi
      change ∃ j, (z j).2.val=32 ∧ _ at hit
      obtain ⟨j,ej,_⟩:= hit
      exact clash 32 47 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 47 (by decide) lo hi)
    have p601053 : (¬f 4 → ¬f 32 → ¬f 40 → f 56 → f 63 → f 64 → ¬f 66 → ¬f 67 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → f 112 → ¬f 114 → ¬f 120 → f 124 → f 126 → ¬f 127 → False):= by
      intro h4 h32 h40 h56 h63 h64 h66 h67 h80 h88 h92 h96 h97 h112 h114 h120 h124 h126 h127
      have h55 : ¬f 55:= fun tmp => p3431 tmp h56 h63 h64
      have h62 : ¬f 62:= fun tmp => p4049 h56 tmp h63 h64
      have h48 : ¬f 48:= fun tmp => p4057 tmp h56 h63 h64
      have h128 : ¬f 128:= fun tmp => p4059 h56 h63 h64 tmp
      have h94 : f 94:= Classical.byContradiction (fun tmp => p5618 h32 h80 h88 h92 tmp h96 h128)
      have h95 : f 95:= Classical.byContradiction (fun tmp => p5619 h32 h80 h88 h92 tmp h96 h128)
      have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
      have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
      have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
      have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h69 : ¬f 69:= fun tmp => p17076 tmp h97
      have h73 : ¬f 73:= fun tmp => p17141 tmp h97
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h93 : ¬f 93:= fun tmp => p5454 tmp h94 h95
      have h90 : ¬f 90:= fun tmp => p5514 tmp h94 h96 h126
      have h86 : ¬f 86:= fun tmp => p5517 tmp h94 h96 h126
      have h78 : ¬f 78:= fun tmp => p5519 tmp h94 h96 h126
      have h30 : ¬f 30:= fun tmp => p5521 tmp h94 h96 h126
      have h22 : f 22:= Classical.byContradiction (fun tmp => p17240 tmp h86 h97)
      have h26 : f 26:= Classical.byContradiction (fun tmp => p17269 tmp h90 h97)
      have h24 : ¬f 24:= fun tmp => p1349 h22 tmp h56
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v21:= L2 F 13 77 (fun u0 u1 => p321 u0 h22 u1)
      have v246:= L2 F 13 141 p344
      have v167:= L3 F 15 47 79 p365
      have v134:= L2 F 15 143 p398
      have v124:= L3 F 21 25 85 (fun u0 u1 u2 => p542 u0 u1 h26 u2)
      have v155:= L3 F 21 85 149 (fun u0 u1 u2 => p554 u0 h26 u1 u2)
      have v111:= L4 F 23 25 55 87 p588
      have v264:= L4 F 23 25 55 151 p589
      have v110:= L7 F 20 22 25 56 88 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p670 h4 u0 u1 u2 u3 u4 u5 u6)
      have v397:= L2 F 37 41 (fun u0 u1 => p985 u0 u1 h22 h26)
      have v141:= L2 F 37 165 (fun u0 u1 => p997 u0 h22 h26 u1)
      have v170:= L4 F 39 47 55 167 p1057
      have v396:= L4 F 12 36 108 300 (fun u0 u1 u2 u3 => p1245 u0 u1 h22 h24 h30 u2 h86 u3)
      have v113:= L3 F 25 55 57 (fun u0 u1 u2 => p1570 u0 h26 u1 u2)
      have v13:= L4 F 69 73 77 85 p1953
      have v44:= L4 F 71 73 79 87 p2011
      have v242:= L6 F 68 73 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 => p2110 h4 u0 u1 h40 u2 u3 u4 u5)
      have v48:= L6 F 70 73 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 => p2111 h4 u0 u1 h40 u2 u3 u4 u5)
      have v260:= L6 F 68 70 73 88 200 328 (fun u0 u1 u2 u3 u4 u5 => p2114 h4 u0 u1 u2 h40 u3 u4 u5)
      have v77:= L2 F 281 329 p2128
      have v41:= L7 F 12 68 77 92 108 204 332 (fun u0 u1 u2 u3 u4 u5 u6 => p2245 u0 u1 u2 h40 u3 u4 u5 u6)
      have v144:= L2 F 329 333 p2275
      have v249:= L6 F 14 70 79 94 206 334 (fun u0 u1 u2 u3 u4 u5 => p2312 u0 u1 u2 h40 u3 h55 u4 u5)
      have v70:= L2 F 329 335 p2341
      have v43:= L4 F 25 85 87 89 p2619
      have v19:= L4 F 25 73 85 89 p2636
      have v291:= L4 F 25 85 89 217 p2640
      have v337:= L4 F 77 85 93 221 p2779
      have v22:= L3 F 41 73 105 (fun u0 u1 u2 => p3202 u0 u1 u2 h56)
      have v163:= L3 F 73 105 233 (fun u0 u1 u2 => p3203 u0 u1 h56 u2)
      have v181:= L3 F 41 105 233 (fun u0 u1 u2 => p3204 u0 u1 h56 u2)
      have v15:= L2 F 77 109 (fun u0 u1 => p3340 h22 u0 u1 h56)
      have v45:= L2 F 109 237 (fun u0 u1 => p3342 h22 u0 h56 u1)
      have v4:= L3 F 104 108 368 (fun u0 u1 u2 => p3499 h24 h40 u0 u1 h55 h56 h120 u2)
      have v367:= L2 F 281 369 p3509
      have v60:= L2 F 301 369 p3514
      have v16:= L2 F 329 369 p3521
      have v56:= L2 F 333 369 p3522
      have v31:= L3 F 137 153 169 p4307
      have v84:= L3 F 137 153 201 p4308
      have v114:= L2 F 137 141 p4496
      have v333:= L2 F 141 209 p4502
      have v11:= L2 F 137 209 p4508
      have v154:= L3 F 20 149 212 (fun u0 u1 u2 => p4611 u0 h66 h73 u1 h78 h90 u2)
      have v175:= L4 F 151 153 183 215 p4635
      have v273:= L5 F 22 151 152 158 182 (fun u0 u1 u2 u3 u4 => p4663 u0 h67 h73 u1 u2 u3 u4)
      have v85:= L5 F 24 136 148 153 216 (fun u0 u1 u2 u3 u4 => p4706 u0 u1 u2 u3 h80 h92 u4)
      have v7:= L2 F 158 218 (fun u0 u1 => p4757 h69 h73 h78 u0 h93 u1)
      have v311:= L2 F 151 159 (fun u0 u1 => p4825 u0 u1 h95)
      have v38:= L2 F 159 223 (fun u0 u1 => p4831 u0 h95 u1)
      have v140:= L2 F 36 165 (fun u0 u1 => p4985 u0 h66 h81 u1 h86 h90 h114)
      have v169:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => p5032 u0 h67 h81 u1 u2 u3 h115)
      have v27:= L5 F 40 136 164 169 232 (fun u0 u1 u2 u3 u4 => p5080 u0 u1 u2 u3 h88 h92 u4)
      have v317:= L5 F 40 136 166 169 232 (fun u0 u1 u2 u3 u4 => p5081 u0 u1 u2 u3 h88 h92 u4)
      have v300:= L5 F 40 164 166 169 232 (fun u0 u1 u2 u3 u4 => p5084 u0 u1 u2 u3 h88 h92 u4)
      have v252:= L3 F 47 167 175 (fun u0 u1 u2 => p5210 u0 u1 u2 h95)
      have v274:= L3 F 55 151 183 (fun u0 u1 u2 => p5393 u0 u1 u2 h95)
      have v171:= L2 F 175 183 (fun u0 u1 => p5545 u0 u1 h95 h96)
      have v373:= L2 F 159 183 (fun u0 u1 => p5546 u0 u1 h95 h96)
      have v61:= L2 F 159 175 (fun u0 u1 => p5549 u0 u1 h95 h96)
      have v387:= L5 F 72 136 201 216 232 (fun u0 u1 u2 u3 u4 => p5810 u0 u1 h98 h99 u2 u3 u4)
      have v82:= L5 F 72 136 201 208 216 (fun u0 u1 u2 u3 u4 => p5812 u0 u1 h98 h99 u2 u3 u4)
      have v386:= L5 F 72 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5813 u0 h98 h99 u1 u2 u3 u4)
      have v205:= L5 F 76 140 205 208 236 (fun u0 u1 u2 u3 u4 => p5904 u0 u1 h98 h101 u2 u3 u4)
      have v25:= L5 F 76 140 205 208 220 (fun u0 u1 u2 u3 u4 => p5905 u0 u1 h98 h101 u2 u3 u4)
      have v209:= L5 F 76 205 208 220 236 (fun u0 u1 u2 u3 u4 => p5906 u0 h98 h101 u1 u2 u3 u4)
      have v204:= L3 F 205 221 237 (fun u0 u1 u2 => p5910 u0 u1 u2 h126)
      have v68:= L5 F 78 142 207 208 238 (fun u0 u1 u2 u3 u4 => p5949 u0 u1 h99 h101 u2 u3 u4)
      have v42:= L2 F 207 209 (fun u0 u1 => p5966 u0 u1 h112)
      have v18:= L2 F 205 209 (fun u0 u1 => p5976 u0 u1 h112)
      have v8:= L2 F 201 209 (fun u0 u1 => p5982 u0 u1 h112)
      have v208:= L4 F 85 149 213 221 p6077
      have v81:= L4 F 85 149 213 245 p6081
      have v247:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
      have v174:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => p6129 u0 u1 h99 h105 u2 u3 u4)
      have v318:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => p6131 u0 u1 h99 h105 u2 u3 u4)
      have v65:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
      have v103:= L2 F 213 217 (fun u0 u1 => p6153 u0 u1 h112 h124)
      have v47:= L2 F 201 217 (fun u0 u1 => p6162 u0 u1 h112 h124)
      have v1:= L2 F 153 217 (fun u0 u1 => p6165 u0 u1 h112 h124)
      have v200:= L3 F 219 221 223 p6183
      have v99:= L3 F 219 223 251 p6202
      have v347:= L2 F 219 221 (fun u0 u1 => p6227 u0 u1 h112 h126)
      have v53:= L2 F 213 221 (fun u0 u1 => p6241 u0 u1 h112 h126)
      have v26:= L2 F 205 221 (fun u0 u1 => p6244 u0 u1 h112 h126)
      have v116:= L2 F 93 221 (fun u0 u1 => p6248 u0 u1 h112 h126)
      have v50:= L3 F 215 219 223 (fun u0 u1 u2 => p6268 u0 u1 u2 h112)
      have v37:= L3 F 207 219 223 (fun u0 u1 u2 => p6269 u0 u1 u2 h112)
      have v287:= L3 F 95 219 223 (fun u0 u1 u2 => p6272 u0 u1 u2 h112)
      have v379:= L3 F 159 215 223 (fun u0 u1 u2 => p6275 u0 u1 u2 h112)
      have v97:= L3 F 159 207 223 (fun u0 u1 u2 => p6278 u0 u1 u2 h112)
      have v23:= L3 F 208 216 220 (fun u0 u1 u2 => p6346 h48 h80 u0 u1 u2 h112 h128)
      have v36:= L3 F 208 216 222 (fun u0 u1 u2 => p6347 h48 h80 u0 u1 u2 h112 h128)
      have v40:= L3 F 208 220 222 (fun u0 u1 u2 => p6348 h48 h80 u0 u1 u2 h112 h128)
      have v46:= L3 F 216 220 222 (fun u0 u1 u2 => p6349 h48 h80 u0 u1 u2 h112 h128)
      have v392:= L3 F 169 201 233 (fun u0 u1 u2 => p6522 u0 u1 u2 h124)
      have v161:= L3 F 105 201 233 (fun u0 u1 u2 => p6523 u0 u1 u2 h124)
      have v394:= L3 F 105 169 233 (fun u0 u1 u2 => p6524 u0 u1 u2 h124)
      have v121:= L4 F 104 168 200 233 (fun u0 u1 u2 u3 => p6529 u0 u1 u2 h114 h115 u3 h120)
      have v138:= L3 F 108 204 237 (fun u0 u1 u2 => p6617 u0 h86 u1 h114 h117 u2 h120)
      have v316:= L2 F 206 239 (fun u0 u1 => p6662 h55 u0 h115 h117 u1 h120 h127)
      have v248:= L2 F 213 245 (fun u0 u1 => p6768 u0 u1 h124 h126)
      have v177:= L3 F 183 215 247 (fun u0 u1 u2 => p6807 u0 u1 u2 h124)
      have v71:= L4 F 220 236 244 250 (fun u0 u1 u2 u3 => p6963 h62 u0 u1 u2 u3 h126 h128)
      have v33:= L2 F 24 152 (fun u0 u1 => p17171 u0 u1 h97)
      have v9:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
      have v30:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
      have v29:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
      have v2:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
      have v6:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
      have v10:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
      have v39:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
      have v20:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
      have packedClaims : Replay.Claims (fun n => @decide (F n) (Classical.propDecidable _)) oldStore1 := ⟨⟨⟨⟨⟨⟨⟨v21,v25⟩,⟨v45,v161⟩⟩,⟨⟨v242,v200⟩,⟨v311,v20⟩⟩⟩,⟨⟨⟨v110,v81⟩,⟨v114,v33⟩⟩,⟨⟨v43,v287⟩,v274⟩⟩⟩,⟨⟨⟨⟨v124,v42⟩,⟨v16,v316⟩⟩,⟨⟨v41,v26⟩,v27⟩⟩,⟨⟨⟨v396,v65⟩,⟨v175,v2⟩⟩,⟨⟨v22,v36⟩,v387⟩⟩⟩⟩,⟨⟨⟨⟨⟨v167,v204⟩,⟨v367,v121⟩⟩,⟨⟨v260,v347⟩,v140⟩⟩,⟨⟨⟨v141,v174⟩,⟨v11,v30⟩⟩,⟨⟨v291,v97⟩,v373⟩⟩⟩,⟨⟨⟨⟨v111,v8⟩,⟨v31,v177⟩⟩,⟨⟨v249,v50⟩,v300⟩⟩,⟨⟨⟨v13,v47⟩,⟨v85,v10⟩⟩,⟨⟨v181,v46⟩,v386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v246,v209⟩,⟨v4,v394⟩⟩,⟨⟨v48,v99⟩,v38⟩⟩,⟨⟨⟨v397,v247⟩,⟨v333,v9⟩⟩,⟨⟨v19,v379⟩,v171⟩⟩⟩,⟨⟨⟨⟨v155,v18⟩,⟨v56,v248⟩⟩,⟨⟨v144,v116⟩,v317⟩⟩,⟨⟨⟨v113,v103⟩,⟨v273,v6⟩⟩,⟨⟨v163,v40⟩,v82⟩⟩⟩⟩,⟨⟨⟨⟨⟨v134,v68⟩,⟨v60,v138⟩⟩,⟨⟨v77,v53⟩,v169⟩⟩,⟨⟨⟨v170,v318⟩,⟨v154,v29⟩⟩,⟨⟨v337,v23⟩,v61⟩⟩⟩,⟨⟨⟨⟨v264,v208⟩,⟨v84,v71⟩⟩,⟨⟨v70,v37⟩,v252⟩⟩,⟨⟨⟨v44,v1⟩,⟨v7,v39⟩⟩,⟨⟨v15,v392⟩,v205⟩⟩⟩⟩⟩⟩
      have packedSat := ReplayFast.finish_target 4 3 (ReplayFast.good4_fromStore2 (Replay.init packedClaims)) oldProg1 oldCert1
      exact LeafLink.finish (f := F) packedSat
    have p602209 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 17 → ¬f 28 → f 32 → ¬f 33 → ¬f 35 → f 36 → f 39 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 48 → f 62 → ¬f 63 → f 64 → ¬f 76 → ¬f 80 → ¬f 88 → f 90 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 127 → ¬f 128 → False):= by
      intro h4 h5 h9 h12 h17 h28 h32 h33 h35 h36 h39 h40 h42 h43 h44 h48 h62 h63 h64 h76 h80 h88 h90 h92 h96 h97 h104 h112 h116 h120 h124 h127 h128
      have h16 : ¬f 16:= fun tmp => p878 h12 tmp h32
      have h31 : ¬f 31:= fun tmp => p1821 tmp h32 h64 h96
      have h24 : ¬f 24:= fun tmp => p1840 tmp h32 h64 h96
      have h56 : ¬f 56:= fun tmp => p4068 h32 tmp h62 h64
      have h66 : ¬f 66:= fun tmp => p4135 tmp h97
      have h67 : ¬f 67:= fun tmp => p4145 tmp h97
      have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
      have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
      have h119 : f 119:= Classical.byContradiction (fun tmp => p6701 h56 h88 h104 h116 tmp h120 h128)
      have h69 : ¬f 69:= fun tmp => p17076 tmp h97
      have h73 : ¬f 73:= fun tmp => p17141 tmp h97
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
      have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
      have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
      have h980 : ¬c 32 10:= fun tmp => p18715 tmp
      have h103 : ¬f 103:= fun tmp => p6631 tmp h119 h120 h127
      have h87 : ¬f 87:= fun tmp => p6632 tmp h119 h120 h127
      have h55 : ¬f 55:= fun tmp => p6633 tmp h119 h120 h127
      have h23 : f 23:= Classical.byContradiction (fun tmp => p17255 tmp h87 h97)
      have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
      have h7 : ¬f 7:= fun tmp => p365 tmp h23 h39
      have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
      have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
      have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
      have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v339:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
      have v53:= L3 F 13 29 45 p318
      have v55:= L3 F 13 45 77 p321
      have v343:= L2 F 12 272 (fun u0 u1 => p449 h4 u0 h7 h16 h24 h40 u1)
      have v238:= L2 F 21 29 (fun u0 u1 => p537 u0 h12 u1 h42)
      have v189:= L2 F 5 21 (fun u0 u1 => p540 u0 u1 h12 h42)
      have v299:= L2 F 23 31 (fun u0 u1 => p583 u0 h12 u1 h43)
      have v342:= L2 F 7 23 (fun u0 u1 => p586 u0 u1 h12 h43)
      have v18:= L2 F 23 55 (fun u0 u1 => p588 u0 h12 u1 h43)
      have v29:= L2 F 20 280 (fun u0 u1 => p668 h4 u0 h12 h16 h28 h44 h76 u1)
      have v5:= L2 F 22 280 (fun u0 u1 => p669 h4 u0 h12 h16 h28 h44 h76 u1)
      have v344:= L2 F 273 281 p684
      have v301:= L2 F 29 59 p699
      have v272:= L2 F 31 59 p709
      have v128:= L2 F 59 91 p720
      have v278:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => p727 h5 h9 u0 u1 u2 u3 u4)
      have v62:= L2 F 31 159 p734
      have v328:= L3 F 39 41 55 (fun u0 u1 u2 => p1035 u0 u1 h23 u2)
      have v96:= L3 F 7 39 55 (fun u0 u1 u2 => p1055 u0 u1 h23 u2)
      have v98:= L3 F 39 55 103 (fun u0 u1 u2 => p1056 u0 h23 u1 u2)
      have v233:= L3 F 39 55 167 (fun u0 u1 u2 => p1057 u0 h23 u1 u2)
      have v51:= L3 F 43 45 59 (fun u0 u1 u2 => p1149 u0 u1 h23 u2)
      have v49:= L3 F 43 45 107 (fun u0 u1 u2 => p1151 u0 u1 h23 u2)
      have v17:= L2 F 38 302 (fun u0 u1 => p1304 h7 u0 h23 h24 h31 h55 h87 u1)
      have v12:= L2 F 42 302 (fun u0 u1 => p1305 h7 u0 h23 h24 h31 h55 h87 u1)
      have v14:= L2 F 281 303 p1321
      have v323:= L2 F 69 101 (fun u0 u1 => p1957 u0 h36 h42 u1)
      have v325:= L2 F 5 69 (fun u0 u1 => p1958 u0 u1 h36 h42)
      have v87:= L3 F 68 200 328 (fun u0 u1 u2 => p2114 h4 u0 h35 h36 h40 h44 u1 u2)
      have v126:= L2 F 281 329 p2128
      have v276:= L5 F 75 76 90 106 330 (fun u0 u1 u2 u3 u4 => p2176 h5 h33 u0 u1 u2 u3 h101 u4)
      have v277:= L2 F 283 331 p2198
      have v11:= L2 F 94 334 (fun u0 u1 => p2312 h7 h35 h39 h40 u0 h55 h103 u1)
      have v10:= L2 F 74 334 (fun u0 u1 => p2314 h7 h35 u0 h39 h40 h55 h103 u1)
      have v13:= L2 F 281 335 p2329
      have v270:= L2 F 83 115 (fun u0 u1 => p2409 u0 h42 h43 u1)
      have v267:= L5 F 22 82 118 214 342 (fun u0 u1 u2 u3 u4 => p2584 u0 h35 u1 h43 h44 u2 u3 u4)
      have v110:= L2 F 281 343 p2600
      have v47:= L2 F 91 95 (fun u0 u1 => p2834 h39 h43 u0 u1)
      have v226:= L2 F 101 103 p2957
      have v224:= L2 F 101 107 p2961
      have v222:= L2 F 101 115 p2964
      have v170:= L2 F 103 107 p2971
      have v285:= L2 F 103 115 p2974
      have v168:= L2 F 107 115 p2980
      have v281:= L5 F 100 102 106 114 354 (fun u0 u1 u2 u3 u4 => p2994 h17 h33 u0 u1 u2 u3 u4)
      have v340:= L2 F 259 355 p3005
      have v248:= L3 F 43 75 107 p3272
      have v268:= L3 F 55 115 119 (fun u0 u1 u2 => p3702 u0 h43 u1 u2)
      have v330:= L3 F 137 169 201 p4310
      have v177:= L2 F 157 159 p4720
      have v30:= L2 F 157 187 p4729
      have v28:= L2 F 159 187 p4739
      have v249:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => p4757 h69 h73 u0 u1 u2 u3)
      have v232:= L3 F 38 167 182 (fun u0 u1 u2 => p5032 u0 h67 h81 u1 h87 u2 h115)
      have v329:= L4 F 40 136 166 169 (fun u0 u1 u2 u3 => p5081 u0 u1 u2 u3 h88 h92 h116)
      have v252:= L2 F 187 189 (fun u0 u1 => p5497 h90 u0 u1 h96)
      have v68:= L2 F 173 189 (fun u0 u1 => p5512 u0 h90 u1 h96)
      have v250:= L2 F 157 189 (fun u0 u1 => p5513 u0 h90 u1 h96)
      have v78:= L2 F 183 191 (fun u0 u1 => p5547 u0 u1 h96 h127)
      have v73:= L2 F 188 190 (fun u0 u1 => p5624 h80 h88 h92 u0 u1 h96 h128)
      have v90:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
      have v214:= L3 F 219 221 251 p6192
      have v212:= L3 F 219 223 251 p6202
      have v338:= L2 F 219 223 (fun u0 u1 => p6270 u0 u1 h112 h127)
      have v283:= L2 F 95 223 (fun u0 u1 => p6281 u0 u1 h112 h127)
      have v333:= L2 F 216 222 (fun u0 u1 => p6347 h48 h80 h104 u0 u1 h112 h128)
      have v211:= L2 F 220 222 (fun u0 u1 => p6348 h48 h80 h104 u0 u1 h112 h128)
      have v80:= L2 F 183 247 (fun u0 u1 => p6802 u0 u1 h124 h127)
      have v335:= L4 F 190 222 246 250 (fun u0 u1 u2 u3 => p7003 h63 u0 u1 u2 u3 h127 h128)
      have v241:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
      have v59:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
      have v19:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
      have v289:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
      have v290:= L2 F 517 1322 p18045
      have v293:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
      have v294:= L3 F 519 1323 1344 p18068
      have v291:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
      have v292:= L2 F 1367 1386 p18111
      have v317:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
      have v315:= L2 F 1409 1428 p18155
      have v37:= L3 F 28 156 540 p18169
      have v15:= L2 F 1429 1448 p18176
      have v16:= L3 F 541 1429 1450 p18179
      have v38:= L3 F 30 158 542 p18190
      have v81:= L2 F 1449 1468 p18197
      have v83:= L2 F 1451 1470 p18199
      have v82:= L3 F 543 1449 1470 p18200
      have v84:= L3 F 543 1451 1472 p18202
      have v93:= L2 F 1469 1490 (fun u0 u1 => p18221 h273 u0 u1)
      have v99:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
      have v103:= L2 F 1473 1494 (fun u0 u1 => p18225 h273 u0 u1)
      have v94:= L2 F 1491 1510 p18241
      have v100:= L2 F 1493 1512 p18243
      have v104:= L2 F 1495 1514 p18245
      have v312:= L2 F 1511 1530 p18262
      have v112:= L2 F 1513 1532 p18264
      have v116:= L2 F 1515 1534 p18266
      have v140:= L2 F 1531 1550 p18283
      have v113:= L2 F 1533 1552 p18285
      have v117:= L2 F 1535 1554 p18287
      have v141:= L2 F 1551 1570 p18304
      have v0:= L2 F 1553 1572 p18306
      have v142:= L2 F 1555 1574 p18308
      have v145:= L2 F 1571 1590 p18325
      have v20:= L2 F 1573 1592 p18327
      have v143:= L2 F 1575 1594 p18329
      have v35:= L3 F 58 186 570 p18337
      have v151:= L2 F 1593 1612 p18348
      have v146:= L3 F 571 1591 1612 p18349
      have v160:= L2 F 1595 1614 p18350
      have v152:= L3 F 571 1593 1614 p18351
      have v161:= L2 F 1613 1632 p18369
      have v171:= L2 F 1615 1634 p18371
      have v162:= L2 F 1633 1652 p18390
      have v172:= L2 F 1635 1654 p18392
      have v326:= L2 F 1653 1672 p18411
      have v331:= L2 F 1655 1674 p18413
      have v327:= L2 F 1673 1692 p18432
      have v332:= L2 F 1675 1694 p18434
      have v198:= L2 F 1693 1712 p18453
      have v196:= L2 F 1695 1714 p18455
      have v199:= L2 F 1713 1732 p18474
      have v197:= L2 F 1715 1734 p18476
      have v200:= L2 F 1733 1752 p18495
      have v202:= L2 F 1735 1754 p18497
      have v227:= L3 F 90 218 602 p18505
      have v203:= L2 F 1755 1774 p18518
      have v201:= L3 F 603 1753 1774 p18519
      have v25:= L2 F 1775 1794 p18539
      have v9:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
      have v40:= L2 F 1795 1814 p18560
      have v44:= L3 F 613 1795 1816 p18563
      have v8:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
      have v318:= L2 F 1817 1836 p18583
      have v216:= L3 F 615 1815 1836 p18584
      have v319:= L3 F 615 1817 1838 p18586
      have v7:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
      have v320:= L2 F 1839 1858 p18606
      have v31:= L3 F 619 1837 1858 p18607
      have v321:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
      have v32:= L2 F 1859 1878 p18627
      have v34:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
      have v33:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
      have packedClaims : Replay.Claims (fun n => @decide (F n) (Classical.propDecidable _)) oldStore2 := ⟨⟨⟨⟨⟨⟨⟨⟨v339,v201⟩,v338⟩,⟨v11,v112⟩⟩,⟨⟨v62,v315⟩,⟨v268,v161⟩⟩⟩,⟨⟨⟨⟨v18,v319⟩,v19⟩,⟨v224,v145⟩⟩,⟨⟨v12,v84⟩,⟨v252,v198⟩⟩⟩⟩,⟨⟨⟨⟨⟨v238,v44⟩,v80⟩,⟨v267,v117⟩⟩,⟨⟨v233,v38⟩,⟨v28,v326⟩⟩⟩,⟨⟨⟨⟨v301,v321⟩,v294⟩,⟨v168,v151⟩⟩,⟨⟨v87,v94⟩,⟨v73,v200⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v55,v9⟩,v333⟩,⟨v13,v140⟩⟩,⟨⟨v96,v15⟩,⟨v177,v162⟩⟩⟩,⟨⟨⟨⟨v5,v320⟩,v290⟩,⟨v170,v143⟩⟩,⟨⟨v323,v99⟩,⟨v250,v199⟩⟩⟩⟩,⟨⟨⟨⟨⟨v299,v318⟩,v241⟩,⟨v47,v0⟩⟩,⟨⟨v49,v83⟩,⟨v232,v327⟩⟩⟩,⟨⟨⟨⟨v128,v34⟩,v292⟩,⟨v340,v160⟩⟩,⟨⟨v276,v104⟩,⟨v214,v227⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨v53,v25⟩,v283⟩,⟨v10,v116⟩⟩,⟨⟨v328,v37⟩,⟨v330,v171⟩⟩⟩,⟨⟨⟨⟨v29,v7⟩,v289⟩,⟨v222,v20⟩⟩,⟨⟨v14,v93⟩,⟨v68,v196⟩⟩⟩⟩,⟨⟨⟨⟨⟨v189,v8⟩,v335⟩,⟨v110,v141⟩⟩,⟨⟨v51,v81⟩,⟨v249,v331⟩⟩⟩,⟨⟨⟨⟨v272,v32⟩,v291⟩,⟨v281,v146⟩⟩,⟨⟨v126,v100⟩,⟨v90,v202⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v343,v40⟩,v211⟩,⟨v270,v113⟩⟩,⟨⟨v98,v16⟩,⟨v30,v172⟩⟩⟩,⟨⟨⟨⟨v344,v31⟩,v293⟩,⟨v285,v35⟩⟩,⟨⟨v325,v103⟩,⟨v78,v197⟩⟩⟩⟩,⟨⟨⟨⟨⟨v342,v216⟩,v59⟩,⟨v226,v142⟩⟩,⟨⟨v17,v82⟩,⟨v329,v332⟩⟩⟩,⟨⟨⟨⟨v278,v33⟩,v317⟩,⟨v248,v152⟩⟩,⟨⟨v277,v312⟩,⟨v212,v203⟩⟩⟩⟩⟩⟩⟩
      have packedSat := ReplayFast.finish_target 4 15 (ReplayFast.good4_fromStore2 (Replay.init packedClaims)) oldProg2 oldCert2
      exact LeafLink.finish (f := F) packedSat
    have p600874 : (¬f 4 → f 12 → ¬f 15 → ¬f 16 → ¬f 24 → ¬f 30 → f 32 → f 38 → ¬f 40 → f 42 → ¬f 44 → ¬f 56 → ¬f 60 → ¬f 76 → ¬f 80 → ¬f 86 → ¬f 88 → ¬f 92 → ¬f 95 → f 96 → f 97 → ¬f 109 → f 120 → f 124 → f 126 → ¬f 128 → False):= by
      intro h4 h12 h15 h16 h24 h30 h32 h38 h40 h42 h44 h56 h60 h76 h80 h86 h88 h92 h95 h96 h97 h109 h120 h124 h126 h128
      have h66 : ¬f 66:= fun tmp => p4135 tmp h97
      have h67 : ¬f 67:= fun tmp => p4145 tmp h97
      have h94 : f 94:= Classical.byContradiction (fun tmp => p5624 h80 h88 h92 tmp h95 h96 h128)
      have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
      have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
      have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
      have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
      have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
      have h5 : ¬f 5:= fun tmp => p17074 tmp h97
      have h69 : ¬f 69:= fun tmp => p17076 tmp h97
      have h9 : ¬f 9:= fun tmp => p17139 tmp h97
      have h73 : ¬f 73:= fun tmp => p17141 tmp h97
      have h17 : ¬f 17:= fun tmp => p17195 tmp h97
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h22 : f 22:= Classical.byContradiction (fun tmp => p17240 tmp h86 h97)
      have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
      have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
      have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
      have h980 : ¬c 32 10:= fun tmp => p18715 tmp
      have h6 : ¬f 6:= fun tmp => p321 tmp h22 h38
      have h93 : ¬f 93:= fun tmp => p5500 tmp h94 h96 h126
      have h90 : ¬f 90:= fun tmp => p5514 tmp h94 h96 h126
      have h78 : ¬f 78:= fun tmp => p5519 tmp h94 h96 h126
      have h26 : f 26:= Classical.byContradiction (fun tmp => p17269 tmp h90 h97)
      have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
      have h10 : ¬f 10:= fun tmp => p542 tmp h12 h26 h42
      have h28 : ¬f 28:= fun tmp => p1584 h12 h26 tmp h32
      have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
      have h140 : f 140:= Classical.byContradiction (fun tmp => p668 h4 h10 h12 h16 h28 h44 h76 tmp)
      have h136 : ¬f 136:= fun tmp => p684 tmp h140
      have h148 : ¬f 148:= fun tmp => p1144 h140 tmp
      have h150 : ¬f 150:= fun tmp => p1263 h140 tmp
      have h160 : ¬f 160:= fun tmp => p1855 h140 tmp
      have h164 : ¬f 164:= fun tmp => p2128 h140 tmp
      have h166 : ¬f 166:= fun tmp => p2263 h140 tmp
      have h176 : ¬f 176:= fun tmp => p2935 h140 tmp
      have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
      have h7 : f 7:= Classical.byContradiction (fun tmp => p449 h4 h6 tmp h16 h24 h40 h136)
      have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
      have h71 : ¬f 71:= fun tmp => p398 h7 tmp
      have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v222:= L2 F 47 79 (fun u0 u1 => p365 h7 u0 u1)
      have v274:= L2 F 59 91 p720
      have v120:= L2 F 37 41 (fun u0 u1 => p985 u0 u1 h22 h26)
      have v181:= L2 F 5 37 (fun u0 u1 => p995 u0 u1 h22 h26)
      have v119:= L4 F 36 41 104 168 (fun u0 u1 u2 u3 => p1126 h4 u0 u1 h24 h28 u2 u3 h148)
      have v186:= L2 F 36 108 (fun u0 u1 => p1245 h6 u0 h22 h24 h30 u1 h86 h150)
      have v141:= L3 F 47 63 127 (fun u0 u1 u2 => p1757 u0 u1 h32 u2)
      have v158:= L2 F 62 128 (fun u0 u1 => p1848 h16 h24 h28 h30 u0 h32 u1 h160)
      have v9:= L2 F 69 73 (fun u0 u1 => p1953 u0 u1 h38 h42)
      have v172:= L2 F 69 93 (fun u0 u1 => p1984 u0 h38 h42 u1)
      have v40:= L4 F 71 73 79 87 p2011
      have v87:= L4 F 7 71 73 87 p2016
      have v227:= L4 F 68 73 104 200 (fun u0 u1 u2 u3 => p2110 h4 u0 u1 h40 h44 u2 u3 h164)
      have v37:= L4 F 68 70 73 200 (fun u0 u1 u2 u3 => p2114 h4 u0 u1 u2 h40 h44 u3 h164)
      have v269:= L4 F 68 70 73 104 (fun u0 u1 u2 u3 => p2116 h4 u0 u1 u2 h40 h44 u3 h164)
      have v90:= L4 F 68 92 108 204 (fun u0 u1 u2 u3 => p2245 h6 u0 h38 h40 u1 u2 u3 h166)
      have v1:= L2 F 93 97 (fun u0 u1 => p2767 h38 h42 u0 u1)
      have v185:= L2 F 29 93 (fun u0 u1 => p2778 u0 h38 h42 u1)
      have v109:= L4 F 79 87 95 97 p2824
      have v107:= L4 F 87 95 97 223 p2827
      have v153:= L4 F 79 95 97 223 p2830
      have v15:= L4 F 92 97 128 224 (fun u0 u1 u2 u3 => p2922 h16 h40 h44 u0 u1 u2 u3 h176)
      have v28:= L4 F 92 94 97 224 (fun u0 u1 u2 u3 => p2926 h16 h40 h44 u0 u1 u2 u3 h176)
      have v136:= L2 F 101 103 p2957
      have v134:= L2 F 101 107 p2961
      have v132:= L2 F 101 115 p2964
      have v101:= L2 F 103 107 p2971
      have v219:= L2 F 103 115 p2974
      have v99:= L2 F 107 115 p2980
      have v14:= L3 F 97 127 129 (fun u0 u1 u2 => p4060 h32 u0 u1 u2)
      have v300:= L2 F 137 209 p4508
      have v303:= L5 F 72 136 201 216 232 (fun u0 u1 u2 u3 u4 => p5810 u0 u1 h98 h99 u2 u3 u4)
      have v299:= L5 F 72 201 208 216 232 (fun u0 u1 u2 u3 u4 => p5813 u0 h98 h99 u1 u2 u3 u4)
      have v213:= L4 F 78 207 222 238 (fun u0 u1 u2 u3 => p5946 u0 h71 h99 h101 u1 u2 u3)
      have v80:= L4 F 78 207 208 238 (fun u0 u1 u2 u3 => p5949 u0 h71 h99 h101 u1 u2 u3)
      have v81:= L2 F 207 209 (fun u0 u1 => p5968 u0 u1 h120)
      have v0:= L2 F 209 225 (fun u0 u1 => p5987 u0 u1 h120)
      have v71:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6132 u0 h99 h105 u1 u2 u3 u4)
      have v18:= L3 F 215 217 225 (fun u0 u1 u2 => p6143 u0 u1 u2 h124)
      have v3:= L3 F 201 217 225 (fun u0 u1 u2 => p6162 u0 u1 u2 h124)
      have v218:= L3 F 93 221 225 (fun u0 u1 u2 => p6248 u0 u1 u2 h126)
      have v72:= L4 F 215 223 225 255 p6274
      have v92:= L4 F 207 223 225 255 p6277
      have v215:= L4 F 207 215 223 255 p6293
      have v217:= L5 F 96 208 216 220 225 (fun u0 u1 u2 u3 u4 => p6346 u0 h80 u1 u2 u3 u4 h128)
      have v21:= L2 F 201 233 (fun u0 u1 => p6516 u0 u1 h120 h124)
      have v237:= L2 F 169 233 (fun u0 u1 => p6517 u0 u1 h120 h124)
      have v10:= L2 F 105 233 (fun u0 u1 => p6518 u0 u1 h120 h124)
      have v79:= L2 F 205 237 (fun u0 u1 => p6598 u0 u1 h120 h126)
      have v36:= L2 F 109 237 (fun u0 u1 => p6600 u0 u1 h120 h126)
      have v214:= L3 F 207 239 255 (fun u0 u1 u2 => p6631 u0 u1 h120 u2)
      have v103:= L3 F 175 239 255 (fun u0 u1 u2 => p6632 u0 u1 h120 u2)
      have v224:= L3 F 175 207 239 (fun u0 u1 u2 => p6634 u0 u1 u2 h120)
      have v6:= L3 F 208 232 236 (fun u0 u1 u2 => p6700 h56 h88 u0 u1 u2 h120 h128)
      have v208:= L3 F 208 232 238 (fun u0 u1 u2 => p6701 h56 h88 u0 u1 u2 h120 h128)
      have v23:= L3 F 215 247 255 (fun u0 u1 u2 => p6801 u0 u1 h124 u2)
      have v161:= L3 F 216 232 244 (fun u0 u1 u2 => p6873 h60 h92 u0 u1 u2 h124 h128)
      have v88:= L2 F 237 245 (fun u0 u1 => p6949 h94 u0 u1 h126)
      have v249:= L5 F 126 222 238 246 255 (fun u0 u1 u2 u3 u4 => p7001 u0 h95 u1 u2 u3 u4 h128)
      have v121:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
      have v34:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
      have v7:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
      have v4:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
      have v2:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
      have v8:= L2 F 96 224 (fun u0 u1 => p17316 u0 h97 u1)
      have v12:= L2 F 126 254 (fun u0 u1 => p17324 u0 h97 u1)
      have v225:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
      have v226:= L2 F 517 1322 p18045
      have v230:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
      have v231:= L3 F 519 1323 1344 p18068
      have v228:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
      have v229:= L2 F 1367 1386 p18111
      have v252:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
      have v254:= L2 F 1409 1428 p18155
      have v321:= L2 F 28 540 (fun u0 u1 => p18169 u0 h78 u1)
      have v319:= L3 F 541 1429 1450 p18179
      have v317:= L2 F 1451 1470 p18199
      have v315:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
      have v313:= L2 F 1493 1512 p18243
      have v311:= L2 F 1513 1532 p18264
      have v309:= L2 F 1533 1552 p18285
      have v307:= L2 F 1553 1572 p18306
      have v305:= L2 F 1573 1592 p18327
      have v273:= L2 F 58 570 (fun u0 u1 => p18337 u0 h93 u1)
      have v297:= L2 F 1593 1612 p18348
      have v295:= L3 F 571 1593 1614 p18351
      have v292:= L2 F 1613 1632 p18369
      have v47:= L2 F 1615 1634 p18371
      have v290:= L2 F 1633 1652 p18390
      have v49:= L2 F 1635 1654 p18392
      have v288:= L2 F 1653 1672 p18411
      have v51:= L2 F 1655 1674 p18413
      have v286:= L2 F 1673 1692 p18432
      have v53:= L2 F 1675 1694 p18434
      have v284:= L2 F 1693 1712 p18453
      have v55:= L2 F 1695 1714 p18455
      have v282:= L2 F 1713 1732 p18474
      have v57:= L2 F 1715 1734 p18476
      have v280:= L2 F 1733 1752 p18495
      have v59:= L2 F 1735 1754 p18497
      have v275:= L2 F 90 602 (fun u0 u1 => p18505 u0 h109 u1)
      have v61:= L2 F 1755 1774 p18518
      have v279:= L3 F 603 1753 1774 p18519
      have v63:= L2 F 1775 1794 p18539
      have v19:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
      have v38:= L2 F 1795 1814 p18560
      have v44:= L3 F 613 1795 1816 p18563
      have v17:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
      have v255:= L2 F 1817 1836 p18583
      have v126:= L3 F 615 1815 1836 p18584
      have v256:= L3 F 615 1817 1838 p18586
      have v16:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
      have v257:= L2 F 1839 1858 p18606
      have v29:= L3 F 619 1837 1858 p18607
      have v258:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
      have v31:= L2 F 1859 1878 p18627
      have v33:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
      have v32:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
      have packedClaims : Replay.Claims (fun n => @decide (F n) (Classical.propDecidable _)) oldStore3 := ⟨⟨⟨⟨⟨⟨⟨v222,v8⟩,⟨v299,v282⟩⟩,⟨⟨v1,v309⟩,⟨v79,v257⟩⟩⟩,⟨⟨⟨v9,v252⟩,⟨v218,v19⟩⟩,⟨⟨v134,v290⟩,v161⟩⟩⟩,⟨⟨⟨⟨v119,v230⟩,⟨v0,v275⟩⟩,⟨⟨v153,v297⟩,⟨v224,v33⟩⟩⟩,⟨⟨⟨v227,v317⟩,⟨v217,v255⟩⟩,⟨⟨v99,v286⟩,v34⟩⟩⟩⟩,⟨⟨⟨⟨⟨v120,v225⟩,⟨v80,v280⟩⟩,⟨⟨v109,v305⟩,⟨v214,v258⟩⟩⟩,⟨⟨⟨v40,v321⟩,⟨v92,v44⟩⟩,⟨⟨v101,v288⟩,v249⟩⟩⟩,⟨⟨⟨⟨v141,v228⟩,⟨v18,v279⟩⟩,⟨⟨v28,v292⟩,v208⟩⟩,⟨⟨⟨v269,v313⟩,⟨v237,v256⟩⟩,⟨⟨v300,v284⟩,v4⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v274,v12⟩,⟨v213,v57⟩⟩,⟨⟨v185,v307⟩,⟨v36,v29⟩⟩⟩,⟨⟨⟨v172,v254⟩,⟨v72,v38⟩⟩,⟨⟨v132,v49⟩,v88⟩⟩⟩,⟨⟨⟨⟨v186,v231⟩,⟨v71,v61⟩⟩,⟨⟨v15,v295⟩,⟨v6,v32⟩⟩⟩,⟨⟨⟨v37,v315⟩,⟨v21,v126⟩⟩,⟨⟨v14,v53⟩,v7⟩⟩⟩⟩,⟨⟨⟨⟨⟨v181,v226⟩,⟨v81,v59⟩⟩,⟨⟨v107,v273⟩,⟨v103,v31⟩⟩⟩,⟨⟨⟨v87,v319⟩,⟨v215,v17⟩⟩,⟨⟨v219,v51⟩,v121⟩⟩⟩,⟨⟨⟨⟨v158,v229⟩,⟨v3,v63⟩⟩,⟨⟨v136,v47⟩,v23⟩⟩,⟨⟨⟨v90,v311⟩,⟨v10,v16⟩⟩,⟨⟨v303,v55⟩,v2⟩⟩⟩⟩⟩⟩
      have packedSat := ReplayFast.finish_target 4 15 (ReplayFast.good4_fromStore2 (Replay.init packedClaims)) oldProg3 oldCert3
      exact LeafLink.finish (f := F) packedSat
    have p602762 : (¬f 4 → f 12 → ¬f 16 → f 32 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → f 42 → f 43 → ¬f 44 → ¬f 52 → f 64 → ¬f 76 → ¬f 92 → f 97 → ¬f 104 → f 112 → ¬f 116 → f 120 → f 124 → f 126 → f 127 → False):= by
      intro h4 h12 h16 h32 h34 h35 h36 h40 h42 h43 h44 h52 h64 h76 h92 h97 h104 h112 h116 h120 h124 h126 h127
      have h164 : f 164:= Classical.byContradiction (fun tmp => p2116 h4 h34 h35 h36 h40 h44 h52 tmp)
      have h140 : ¬f 140:= fun tmp => p2128 tmp h164
      have h66 : ¬f 66:= fun tmp => p4135 tmp h97
      have h67 : ¬f 67:= fun tmp => p4145 tmp h97
      have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
      have h128 : ¬f 128:= fun tmp => p7007 h124 h126 h127 tmp
      have h5 : ¬f 5:= fun tmp => p17074 tmp h97
      have h69 : ¬f 69:= fun tmp => p17076 tmp h97
      have h9 : ¬f 9:= fun tmp => p17139 tmp h97
      have h73 : ¬f 73:= fun tmp => p17141 tmp h97
      have h17 : ¬f 17:= fun tmp => p17195 tmp h97
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
      have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
      have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
      have h980 : ¬c 32 10:= fun tmp => p18715 tmp
      have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
      have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
      have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
      have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
      have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v192:= L2 F 21 29 (fun u0 u1 => p537 u0 h12 u1 h42)
      have v20:= L2 F 5 21 (fun u0 u1 => p540 u0 u1 h12 h42)
      have v188:= L2 F 21 53 (fun u0 u1 => p542 u0 h12 u1 h42)
      have v233:= L2 F 23 31 (fun u0 u1 => p583 u0 h12 u1 h43)
      have v272:= L2 F 7 23 (fun u0 u1 => p586 u0 u1 h12 h43)
      have v222:= L2 F 23 55 (fun u0 u1 => p588 u0 h12 u1 h43)
      have v1:= L2 F 20 56 (fun u0 u1 => p668 h4 u0 h12 h16 u1 h44 h76 h140)
      have v0:= L2 F 22 56 (fun u0 u1 => p669 h4 u0 h12 h16 u1 h44 h76 h140)
      have v238:= L2 F 29 59 p699
      have v210:= L2 F 31 59 p709
      have v83:= L2 F 59 91 p720
      have v274:= L2 F 55 57 (fun u0 u1 => p1574 h12 u0 u1 h32)
      have v262:= L2 F 53 57 (fun u0 u1 => p1584 h12 u0 u1 h32)
      have v183:= L2 F 101 103 p2957
      have v181:= L2 F 101 107 p2961
      have v179:= L2 F 101 115 p2964
      have v123:= L2 F 103 107 p2971
      have v214:= L2 F 103 115 p2974
      have v121:= L2 F 107 115 p2980
      have v143:= L2 F 57 121 (fun u0 u1 => p3784 u0 u1 h64 h124)
      have v141:= L2 F 97 121 (fun u0 u1 => p4076 h32 u0 u1 h64)
      have v128:= L2 F 157 159 p4720
      have v33:= L2 F 157 187 p4729
      have v30:= L2 F 159 187 p4739
      have v65:= L2 F 159 161 (fun u0 u1 => p4864 u0 u1 h112)
      have v67:= L2 F 157 161 (fun u0 u1 => p4874 u0 u1 h112)
      have v268:= L2 F 219 221 (fun u0 u1 => p6227 u0 u1 h112 h126)
      have v266:= L2 F 219 223 (fun u0 u1 => p6270 u0 u1 h112 h127)
      have v265:= L4 F 96 160 220 222 (fun u0 u1 u2 u3 => p6348 u0 u1 h104 u2 u3 h112 h128)
      have v147:= L2 F 181 245 (fun u0 u1 => p6769 u0 u1 h124 h126)
      have v276:= L2 F 183 247 (fun u0 u1 => p6802 u0 u1 h124 h127)
      have v275:= L3 F 120 244 246 (fun u0 u1 u2 => p6877 u0 h92 h116 u1 u2 h124 h128)
      have v150:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
      have v148:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
      have v220:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
      have v221:= L2 F 517 1322 p18045
      have v226:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
      have v227:= L3 F 519 1323 1344 p18068
      have v223:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
      have v224:= L2 F 1367 1386 p18111
      have v250:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
      have v252:= L2 F 1409 1428 p18155
      have v40:= L3 F 28 156 540 p18169
      have v26:= L2 F 1429 1448 p18176
      have v27:= L3 F 541 1429 1450 p18179
      have v41:= L3 F 30 158 542 p18190
      have v68:= L2 F 1449 1468 p18197
      have v70:= L2 F 1451 1470 p18199
      have v69:= L3 F 543 1449 1470 p18200
      have v71:= L3 F 543 1451 1472 p18202
      have v72:= L2 F 1469 1490 (fun u0 u1 => p18221 h273 u0 u1)
      have v74:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
      have v76:= L2 F 1473 1494 (fun u0 u1 => p18225 h273 u0 u1)
      have v73:= L2 F 1491 1510 p18241
      have v75:= L2 F 1493 1512 p18243
      have v77:= L2 F 1495 1514 p18245
      have v47:= L2 F 1511 1530 p18262
      have v78:= L2 F 1513 1532 p18264
      have v80:= L2 F 1515 1534 p18266
      have v97:= L2 F 1531 1550 p18283
      have v79:= L2 F 1533 1552 p18285
      have v81:= L2 F 1535 1554 p18287
      have v98:= L2 F 1551 1570 p18304
      have v2:= L2 F 1553 1572 p18306
      have v89:= L2 F 1555 1574 p18308
      have v100:= L2 F 1571 1590 p18325
      have v28:= L2 F 1573 1592 p18327
      have v90:= L2 F 1575 1594 p18329
      have v38:= L3 F 58 186 570 p18337
      have v104:= L2 F 1593 1612 p18348
      have v101:= L3 F 571 1591 1612 p18349
      have v25:= L2 F 1595 1614 p18350
      have v105:= L3 F 571 1593 1614 p18351
      have v112:= L2 F 1613 1632 p18369
      have v117:= L2 F 1615 1634 p18371
      have v113:= L2 F 1633 1652 p18390
      have v118:= L2 F 1635 1654 p18392
      have v263:= L2 F 1653 1672 p18411
      have v132:= L2 F 1655 1674 p18413
      have v264:= L2 F 1673 1692 p18432
      have v133:= L2 F 1675 1694 p18434
      have v269:= L2 F 1693 1712 p18453
      have v156:= L2 F 1695 1714 p18455
      have v270:= L2 F 1713 1732 p18474
      have v157:= L2 F 1715 1734 p18476
      have v163:= L2 F 1733 1752 p18495
      have v160:= L2 F 1735 1754 p18497
      have v184:= L3 F 90 218 602 p18505
      have v161:= L2 F 1755 1774 p18518
      have v164:= L3 F 603 1753 1774 p18519
      have v9:= L2 F 1775 1794 p18539
      have v16:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
      have v43:= L2 F 1795 1814 p18560
      have v45:= L3 F 613 1795 1816 p18563
      have v15:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
      have v255:= L2 F 1817 1836 p18583
      have v173:= L3 F 615 1815 1836 p18584
      have v256:= L3 F 615 1817 1838 p18586
      have v14:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
      have v257:= L2 F 1839 1858 p18606
      have v34:= L3 F 619 1837 1858 p18607
      have v258:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
      have v35:= L2 F 1859 1878 p18627
      have v37:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
      have v36:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
      have packedClaims : Replay.Claims (fun n => @decide (F n) (Classical.propDecidable _)) oldStore4 := ⟨⟨⟨⟨⟨⟨⟨v192,v89⟩,⟨v150,v173⟩⟩,⟨⟨v123,v133⟩,v69⟩⟩,⟨⟨⟨v238,v105⟩,⟨v250,v36⟩⟩,⟨⟨v65,v161⟩,v47⟩⟩⟩,⟨⟨⟨⟨v272,v38⟩,⟨v226,v34⟩⟩,⟨⟨v141,v157⟩,v76⟩⟩,⟨⟨⟨v262,v118⟩,v27⟩,⟨⟨v265,v43⟩,v79⟩⟩⟩⟩,⟨⟨⟨⟨⟨v188,v28⟩,⟨v220,v14⟩⟩,⟨⟨v121,v156⟩,v72⟩⟩,⟨⟨⟨v83,v117⟩,v40⟩,⟨⟨v268,v9⟩,v80⟩⟩⟩,⟨⟨⟨⟨v1,v101⟩,⟨v223,v35⟩⟩,⟨⟨v33,v160⟩,v75⟩⟩,⟨⟨⟨v181,v132⟩,v68⟩,⟨⟨v276,v15⟩,v98⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v20,v100⟩,⟨v148,v256⟩⟩,⟨⟨v214,v269⟩,v71⟩⟩,⟨⟨⟨v210,v112⟩,v252⟩,⟨⟨v67,v164⟩,v78⟩⟩⟩,⟨⟨⟨⟨v222,v104⟩,⟨v227,v258⟩⟩,⟨⟨v128,v163⟩,v73⟩⟩,⟨⟨⟨v183,v263⟩,v41⟩,⟨⟨v147,v45⟩,v81⟩⟩⟩⟩,⟨⟨⟨⟨⟨v233,v90⟩,⟨v221,v257⟩⟩,⟨⟨v143,v270⟩,v74⟩⟩,⟨⟨⟨v274,v113⟩,v26⟩,⟨⟨v266,v16⟩,v97⟩⟩⟩,⟨⟨⟨⟨v0,v25⟩,⟨v224,v37⟩⟩,⟨⟨v30,v184⟩,v77⟩⟩,⟨⟨⟨v179,v264⟩,v70⟩,⟨⟨v275,v255⟩,v2⟩⟩⟩⟩⟩⟩
      have packedSat := ReplayFast.finish_target 4 15 (ReplayFast.good4_fromStore2 (Replay.init packedClaims)) oldProg4 oldCert4
      exact LeafLink.finish (f := F) packedSat
    have p600800 : (¬f 4 → ¬f 32 → f 63 → ¬f 66 → ¬f 67 → f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → ¬f 114 → f 120 → f 124 → f 126 → False):= by
      intro h4 h32 h63 h66 h67 h79 h80 h88 h92 h96 h97 h104 h112 h114 h120 h124 h126
      have h78 : ¬f 78:= fun tmp => p4720 tmp h79
      have h73 : ¬f 73:= fun tmp => p4734 tmp h79
      have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
      have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
      have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
      have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
      have h128 : ¬f 128:= fun tmp => p7022 h120 h124 h126 tmp
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h94 : f 94:= Classical.byContradiction (fun tmp => p5618 h32 h80 h88 h92 tmp h96 h128)
      have h95 : f 95:= Classical.byContradiction (fun tmp => p5619 h32 h80 h88 h92 tmp h96 h128)
      have h75 : ¬f 75:= fun tmp => p4825 tmp h79 h95
      have h71 : ¬f 71:= fun tmp => p4828 tmp h79 h95
      have h111 : ¬f 111:= fun tmp => p4831 h79 h95 tmp
      have h90 : ¬f 90:= fun tmp => p5514 tmp h94 h96 h126
      have h86 : ¬f 86:= fun tmp => p5517 tmp h94 h96 h126
      have h91 : ¬f 91:= fun tmp => p5546 h79 tmp h95 h96
      have h87 : ¬f 87:= fun tmp => p5549 h79 tmp h95 h96
      have h127 : ¬f 127:= fun tmp => p5552 h79 h95 h96 tmp
      have h31 : ¬f 31:= fun tmp => p5553 tmp h79 h95 h96
      have h22 : f 22:= Classical.byContradiction (fun tmp => p17240 tmp h86 h97)
      have h23 : f 23:= Classical.byContradiction (fun tmp => p17255 tmp h87 h97)
      have h26 : f 26:= Classical.byContradiction (fun tmp => p17269 tmp h90 h97)
      have h27 : f 27:= Classical.byContradiction (fun tmp => p17282 tmp h91 h97)
      have h24 : ¬f 24:= fun tmp => p1329 h22 h23 tmp
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v188:= L2 F 13 77 (fun u0 u1 => p321 u0 h22 u1)
      have v38:= L2 F 15 79 (fun u0 u1 => p365 u0 h23 u1)
      have v107:= L3 F 21 25 85 (fun u0 u1 u2 => p542 u0 u1 h26 u2)
      have v133:= L3 F 21 85 149 (fun u0 u1 u2 => p554 u0 h26 u1 u2)
      have v212:= L3 F 23 25 87 (fun u0 u1 u2 => p588 u0 u1 h27 u2)
      have v211:= L7 F 20 22 25 56 88 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p670 h4 u0 u1 u2 u3 u4 u5 u6)
      have v128:= L2 F 37 165 (fun u0 u1 => p997 u0 h22 h26 u1)
      have v13:= L2 F 39 41 (fun u0 u1 => p1035 u0 u1 h23 h27)
      have v142:= L2 F 39 167 (fun u0 u1 => p1057 u0 h23 h27 u1)
      have v29:= L6 F 38 41 56 104 168 296 (fun u0 u1 u2 u3 u4 u5 => p1127 h4 u0 u1 h24 u2 u3 u4 u5)
      have v35:= L4 F 14 38 110 302 (fun u0 u1 u2 u3 => p1304 u0 u1 h23 h24 h31 u2 h87 u3)
      have v153:= L2 F 281 303 p1321
      have v138:= L2 F 297 303 p1325
      have v218:= L2 F 41 57 (fun u0 u1 => p1569 u0 h26 h27 u1)
      have v90:= L2 F 25 57 (fun u0 u1 => p1570 u0 h26 h27 u1)
      have v201:= L3 F 25 41 57 (fun u0 u1 u2 => p1577 u0 u1 h27 u2)
      have v129:= L3 F 41 57 121 (fun u0 u1 u2 => p1588 u0 h26 u1 u2)
      have v14:= L4 F 69 73 77 85 p1953
      have v42:= L7 F 68 73 80 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2110 h4 u0 u1 u2 u3 u4 u5 u6)
      have v30:= L2 F 297 329 p2132
      have v187:= L8 F 12 68 77 80 92 108 204 332 p2245
      have v250:= L2 F 329 333 p2275
      have v94:= L3 F 73 77 81 p2360
      have v114:= L3 F 73 81 97 p2369
      have v101:= L3 F 73 81 113 p2371
      have v103:= L4 F 25 85 87 89 p2619
      have v45:= L4 F 73 85 89 97 p2631
      have v123:= L4 F 73 85 89 121 p2635
      have v144:= L4 F 77 85 93 97 p2767
      have v148:= L4 F 85 93 97 221 p2770
      have v63:= L4 F 41 73 105 113 p3202
      have v86:= L4 F 41 73 105 121 p3205
      have v61:= L3 F 105 113 233 (fun u0 u1 u2 => p3217 u0 u1 u2 h120)
      have v135:= L3 F 77 109 113 (fun u0 u1 u2 => p3340 h22 u0 u1 u2)
      have v69:= L2 F 111 113 (fun u0 u1 => p3399 h23 u0 u1 h63)
      have v24:= L2 F 79 111 (fun u0 u1 => p3420 h23 u0 u1 h63)
      have v23:= L2 F 111 239 (fun u0 u1 => p3422 h23 u0 h63 u1)
      have v44:= L2 F 119 247 (fun u0 u1 => p3710 h27 u0 h63 u1)
      have v5:= L3 F 137 153 169 p4307
      have v10:= L3 F 137 153 201 p4308
      have v132:= L3 F 20 149 212 (fun u0 u1 u2 => p4611 u0 h66 h73 u1 h78 h90 u2)
      have v32:= L5 F 24 136 148 153 216 (fun u0 u1 u2 u3 u4 => p4706 u0 u1 u2 u3 h80 h92 u4)
      have v127:= L2 F 36 165 (fun u0 u1 => p4985 u0 h66 h81 u1 h86 h90 h114)
      have v141:= L2 F 38 167 (fun u0 u1 => p5032 u0 h67 h81 u1 h87 h91 h115)
      have v180:= L5 F 40 136 164 169 232 (fun u0 u1 u2 u3 u4 => p5080 u0 u1 u2 u3 h88 h92 u4)
      have v39:= L5 F 40 136 166 169 232 (fun u0 u1 u2 u3 u4 => p5081 u0 u1 u2 u3 h88 h92 u4)
      have v229:= L5 F 40 164 166 169 232 (fun u0 u1 u2 u3 u4 => p5084 u0 u1 u2 u3 h88 h92 u4)
      have v183:= L4 F 72 136 201 216 (fun u0 u1 u2 u3 => p5812 u0 u1 h98 h99 u2 h104 u3)
      have v83:= L4 F 72 201 216 232 (fun u0 u1 u2 u3 => p5813 u0 h98 h99 u1 h104 u2 u3)
      have v168:= L4 F 136 201 216 232 (fun u0 u1 u2 u3 => p5814 u0 h98 h99 u1 h104 u2 u3)
      have v37:= L4 F 76 205 220 236 (fun u0 u1 u2 u3 => p5906 u0 h98 h101 u1 h104 u2 u3)
      have v54:= L2 F 78 207 (fun u0 u1 => p5950 u0 h71 h99 h101 u1 h104 h111)
      have v51:= L2 F 207 238 (fun u0 u1 => p5952 h71 h99 h101 u0 h104 h111 u1)
      have v185:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
      have v16:= L3 F 86 215 216 (fun u0 u1 u2 => p6131 u0 h75 h99 h105 u1 u2 h111)
      have v202:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
      have v80:= L2 F 213 217 (fun u0 u1 => p6153 u0 u1 h112 h124)
      have v206:= L2 F 201 217 (fun u0 u1 => p6162 u0 u1 h112 h124)
      have v0:= L2 F 153 217 (fun u0 u1 => p6165 u0 u1 h112 h124)
      have v162:= L2 F 213 221 (fun u0 u1 => p6241 u0 u1 h112 h126)
      have v209:= L2 F 205 221 (fun u0 u1 => p6244 u0 u1 h112 h126)
      have v6:= L2 F 96 216 (fun u0 u1 => p6347 u0 h80 h104 u1 h111 h112 h128)
      have v169:= L2 F 201 233 (fun u0 u1 => p6516 u0 u1 h120 h124)
      have v8:= L2 F 169 233 (fun u0 u1 => p6517 u0 u1 h120 h124)
      have v12:= L2 F 105 233 (fun u0 u1 => p6518 u0 u1 h120 h124)
      have v19:= L2 F 205 237 (fun u0 u1 => p6598 u0 u1 h120 h126)
      have v213:= L3 F 110 206 239 (fun u0 u1 u2 => p6657 u0 h87 u1 h115 h117 u2 h127)
      have v91:= L3 F 112 232 236 (fun u0 u1 u2 => p6700 u0 h88 h104 u1 u2 h120 h128)
      have v22:= L3 F 112 232 238 (fun u0 u1 u2 => p6701 u0 h88 h104 u1 u2 h120 h128)
      have v186:= L2 F 213 245 (fun u0 u1 => p6768 u0 u1 h124 h126)
      have v43:= L3 F 118 214 247 (fun u0 u1 u2 => p6830 u0 h91 u1 h115 h121 u2 h127)
      have v170:= L4 F 120 216 232 244 (fun u0 u1 u2 u3 => p6873 u0 h92 u1 u2 u3 h124 h128)
      have v21:= L4 F 120 216 232 246 (fun u0 u1 u2 u3 => p6874 u0 h92 u1 u2 u3 h124 h128)
      have v92:= L2 F 237 245 (fun u0 u1 => p6949 h94 u0 u1 h126)
      have v189:= L6 F 25 41 87 153 169 215 p8702
      have v214:= L6 F 25 79 87 153 207 215 p9110
      have v249:= L4 F 25 97 121 153 (fun u0 u1 u2 u3 => p9219 u0 u1 u2 u3 h112 h124)
      have v256:= L4 F 77 97 113 205 (fun u0 u1 u2 u3 => p16017 u0 u1 u2 u3 h112 h120)
      have v264:= L4 F 85 97 113 213 (fun u0 u1 u2 u3 => p16426 u0 u1 u2 u3 h112 h120)
      have v110:= L4 F 85 97 121 213 (fun u0 u1 u2 u3 => p16429 u0 u1 u2 u3 h112 h124)
      have v175:= L2 F 24 152 (fun u0 u1 => p17171 u0 u1 h97)
      have v1:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
      have v9:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
      have v7:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
      have v18:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
      have v27:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
      have v203:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
      have packedClaims : Replay.Claims (fun n => @decide (F n) (Classical.propDecidable _)) oldStore5 := ⟨⟨⟨⟨⟨⟨⟨v188,v12⟩,v61⟩,⟨⟨v129,v175⟩,v83⟩⟩,⟨⟨⟨v142,v21⟩,v132⟩,⟨v101,v80⟩⟩⟩,⟨⟨⟨⟨v212,v22⟩,v23⟩,⟨⟨v187,v18⟩,v51⟩⟩,⟨⟨⟨v138,v249⟩,v180⟩,⟨v144,v209⟩⟩⟩⟩,⟨⟨⟨⟨⟨v107,v213⟩,v69⟩,⟨⟨v42,v9⟩,v37⟩⟩,⟨⟨⟨v35,v189⟩,v127⟩,⟨v45,v0⟩⟩⟩,⟨⟨⟨⟨v128,v43⟩,v5⟩,⟨⟨v94,v203⟩,v16⟩⟩,⟨⟨⟨v90,v264⟩,v229⟩,⟨v63,v169⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v38,v19⟩,v135⟩,⟨⟨v14,v1⟩,v168⟩⟩,⟨⟨⟨v29,v92⟩,v32⟩,⟨v103,v206⟩⟩⟩,⟨⟨⟨⟨v211,v186⟩,v44⟩,⟨⟨v250,v27⟩,v185⟩⟩,⟨⟨⟨v218,v256⟩,v39⟩,⟨v148,v6⟩⟩⟩⟩,⟨⟨⟨⟨⟨v133,v91⟩,v24⟩,⟨⟨v30,v7⟩,v54⟩⟩,⟨⟨⟨v153,v214⟩,v141⟩,⟨v123,v162⟩⟩⟩,⟨⟨⟨⟨v13,v170⟩,v10⟩,⟨v114,v202⟩⟩,⟨⟨⟨v201,v110⟩,v183⟩,⟨v86,v8⟩⟩⟩⟩⟩⟩
      have packedSat := ReplayFast.finish_target 4 3 (ReplayFast.good4_fromStore2 (Replay.init packedClaims)) oldProg5 oldCert5
      exact LeafLink.finish (f := F) packedSat
    have p600775 : (f 38 → ¬f 40 → ¬f 44 → ¬f 79 → ¬f 80 → ¬f 88 → ¬f 92 → f 96 → f 97 → ¬f 104 → f 112 → f 120 → f 124 → f 126 → ¬f 127 → False):= by
      intro h38 h40 h44 h79 h80 h88 h92 h96 h97 h104 h112 h120 h124 h126 h127
      have h66 : ¬f 66:= fun tmp => p4135 tmp h97
      have h67 : ¬f 67:= fun tmp => p4145 tmp h97
      have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
      have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
      have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
      have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
      have h33 : ¬f 33:= fun tmp => p5659 tmp h97
      have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
      have h128 : ¬f 128:= fun tmp => p7022 h120 h124 h126 tmp
      have h5 : ¬f 5:= fun tmp => p17074 tmp h97
      have h69 : ¬f 69:= fun tmp => p17076 tmp h97
      have h9 : ¬f 9:= fun tmp => p17139 tmp h97
      have h73 : ¬f 73:= fun tmp => p17141 tmp h97
      have h17 : ¬f 17:= fun tmp => p17195 tmp h97
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h63 : f 63:= Classical.byContradiction (fun tmp => p17324 tmp h97 h127)
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v291:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
      have v807:= L3 F 7 15 23 p144
      have v236:= L3 F 9 25 41 p212
      have v63:= L3 F 9 25 73 p213
      have v73:= L3 F 9 41 73 p215
      have v113:= L2 F 9 137 p232
      have v20:= L2 F 13 45 (fun u0 u1 => p321 u0 u1 h38)
      have v1650:= L2 F 13 141 p344
      have v2081:= L3 F 7 15 47 p359
      have v260:= L3 F 15 31 47 p362
      have v1537:= L3 F 15 47 79 p365
      have v271:= L2 F 15 143 p398
      have v1548:= L2 F 9 15 p416
      have v1988:= L2 F 13 49 p431
      have v1749:= L2 F 9 33 p435
      have v129:= L6 F 8 12 14 32 48 272 (fun u0 u1 u2 u3 u4 u5 => p449 u0 u1 u2 u3 u4 h40 u5)
      have v2098:= L4 F 21 25 29 85 p537
      have v254:= L4 F 5 21 25 85 p540
      have v55:= L4 F 21 25 53 85 p542
      have v285:= L4 F 21 25 85 149 p544
      have v311:= L4 F 21 53 85 149 p554
      have v1816:= L4 F 23 25 31 87 p583
      have v663:= L4 F 7 23 25 55 p585
      have v297:= L4 F 23 25 55 87 p588
      have v921:= L4 F 23 55 87 151 p610
      have v1167:= L4 F 23 25 151 153 p621
      have v57:= L7 F 8 20 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p668 u0 u1 u2 u3 u4 h44 u5 u6)
      have v75:= L7 F 8 22 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p669 u0 u1 u2 u3 u4 h44 u5 u6)
      have v1750:= L7 F 8 20 22 25 56 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p670 u0 u1 u2 u3 u4 h44 u5 u6)
      have v1748:= L7 F 20 22 25 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 u6 => p671 u0 u1 u2 u3 u4 h44 u5 u6)
      have v951:= L2 F 273 281 p684
      have v294:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => p727 h5 h9 u0 u1 u2 u3 u4)
      have v2091:= L2 F 29 157 p731
      have v343:= L2 F 91 219 p737
      have v1752:= L2 F 259 283 p738
      have v1546:= L3 F 15 23 31 p813
      have v1814:= L3 F 25 31 33 p858
      have v2100:= L3 F 25 29 33 p868
      have v17:= L3 F 25 33 65 p878
      have v199:= L3 F 25 33 97 p879
      have v177:= L3 F 33 65 97 p884
      have v132:= L4 F 37 41 45 53 p985
      have v1722:= L4 F 37 41 53 165 p991
      have v2077:= L4 F 5 37 45 53 p995
      have v1736:= L4 F 37 45 53 165 p997
      have v141:= L4 F 39 41 47 55 p1035
      have v224:= L4 F 39 47 55 167 p1057
      have v227:= L8 F 8 36 41 48 56 104 168 296 p1126
      have v354:= L8 F 8 38 41 48 56 104 168 296 p1127
      have v1785:= L4 F 43 45 47 59 p1149
      have v96:= L8 F 12 36 45 48 60 108 172 300 p1245
      have v1410:= L8 F 12 42 45 48 60 108 172 300 p1247
      have v326:= L2 F 281 301 p1263
      have v1211:= L8 F 14 38 47 48 62 110 174 302 p1304
      have v655:= L3 F 41 47 49 p1333
      have v270:= L3 F 47 49 65 p1336
      have v148:= L3 F 41 45 49 p1343
      have v115:= L3 F 45 49 65 p1346
      have v526:= L3 F 45 49 113 p1349
      have v178:= L3 F 41 49 65 p1352
      have v373:= L3 F 41 49 113 p1355
      have v142:= L3 F 49 65 113 p1358
      have v1606:= L8 F 22 38 55 56 62 118 182 310 p1543
      have v1212:= L2 F 303 311 p1566
      have v1433:= L4 F 41 53 55 57 p1569
      have v320:= L4 F 25 53 55 57 p1570
      have v269:= L4 F 41 55 57 65 p1573
      have v66:= L4 F 25 55 57 65 p1574
      have v496:= L4 F 55 57 65 121 p1575
      have v1541:= L4 F 41 53 57 65 p1583
      have v146:= L4 F 25 53 57 65 p1584
      have v710:= L4 F 25 41 53 57 p1587
      have v714:= L4 F 41 53 57 121 p1588
      have v2150:= L4 F 25 53 57 121 p1590
      have v126:= L4 F 25 41 57 65 p1593
      have v665:= L3 F 59 61 123 p1638
      have v268:= L4 F 45 59 61 65 p1689
      have v144:= L4 F 45 53 61 65 p1703
      have v1363:= L4 F 53 61 65 125 p1705
      have v2046:= L8 F 28 44 52 58 61 124 188 316 p1724
      have v314:= L3 F 61 65 189 (fun u0 u1 u2 => p1731 u0 u1 u2 h96)
      have v1097:= L2 F 259 317 p1733
      have v67:= L3 F 55 63 65 (fun u0 u1 u2 => p1754 u0 u1 u2 h63)
      have v109:= L3 F 47 63 65 (fun u0 u1 u2 => p1757 u0 u1 u2 h63)
      have v216:= L3 F 47 55 63 (fun u0 u1 u2 => p1773 u0 u1 u2 h63)
      have v312:= L3 F 47 63 191 (fun u0 u1 u2 => p1780 u0 u1 h63 u2)
      have v2034:= L3 F 63 65 191 (fun u0 u1 u2 => p1790 u0 u1 u2 h96)
      have v1708:= L3 F 61 63 65 (fun u0 u1 u2 => p1811 u0 u1 u2 h96)
      have v1237:= L3 F 57 63 65 (fun u0 u1 u2 => p1815 u0 u1 u2 h96)
      have v1242:= L3 F 57 61 65 (fun u0 u1 u2 => p1825 u0 u1 u2 h96)
      have v194:= L3 F 61 65 129 (fun u0 u1 u2 => p1831 u0 u1 u2 h96)
      have v188:= L3 F 57 65 129 (fun u0 u1 u2 => p1837 u0 u1 u2 h96)
      have v195:= L3 F 49 65 129 (fun u0 u1 u2 => p1840 u0 u1 u2 h96)
      have v58:= L8 F 32 48 56 60 62 65 128 320 p1848
      have v145:= L2 F 281 321 p1855
      have v1382:= L2 F 297 321 p1859
      have v12:= L3 F 69 73 85 (fun u0 u1 u2 => p1953 u0 u1 h38 u2)
      have v190:= L3 F 69 85 93 (fun u0 u1 u2 => p1984 u0 h38 u1 u2)
      have v64:= L4 F 71 73 79 87 p2011
      have v124:= L6 F 8 68 73 104 200 328 (fun u0 u1 u2 u3 u4 u5 => p2110 u0 u1 u2 h40 h44 u3 u4 u5)
      have v844:= L6 F 8 70 73 104 200 328 (fun u0 u1 u2 u3 u4 u5 => p2111 u0 u1 u2 h40 h44 u3 u4 u5)
      have v110:= L6 F 8 68 70 73 200 328 (fun u0 u1 u2 u3 u4 u5 => p2114 u0 u1 u2 u3 h40 h44 u4 u5)
      have v1936:= L2 F 273 329 p2126
      have v46:= L2 F 281 329 p2128
      have v65:= L2 F 297 329 p2132
      have v281:= L2 F 301 329 p2133
      have v119:= L2 F 321 329 p2138
      have v577:= L5 F 75 78 90 106 330 (fun u0 u1 u2 u3 u4 => p2175 h5 h33 u0 u1 u2 u3 h101 u4)
      have v1160:= L2 F 283 331 p2198
      have v97:= L6 F 12 68 92 108 204 332 (fun u0 u1 u2 u3 u4 u5 => p2245 u0 u1 h38 h40 u2 u3 u4 u5)
      have v1013:= L6 F 12 68 74 108 204 332 (fun u0 u1 u2 u3 u4 u5 => p2248 u0 u1 u2 h38 h40 u3 u4 u5)
      have v954:= L2 F 273 333 p2261
      have v122:= L2 F 281 333 p2263
      have v897:= L2 F 297 333 p2267
      have v767:= L2 F 301 333 p2268
      have v818:= L2 F 321 333 p2273
      have v40:= L2 F 329 333 p2275
      have v1728:= L7 F 14 70 79 94 110 206 334 (fun u0 u1 u2 u3 u4 u5 u6 => p2312 u0 u1 u2 h40 u3 u4 u5 u6)
      have v961:= L2 F 329 335 p2341
      have v150:= L7 F 20 68 85 92 116 212 340 (fun u0 u1 u2 u3 u4 u5 u6 => p2514 u0 u1 u2 h44 u3 u4 u5 u6)
      have v446:= L2 F 281 341 p2532
      have v1787:= L2 F 329 341 p2544
      have v769:= L2 F 333 341 p2545
      have v280:= L3 F 87 95 119 (fun u0 u1 u2 => p2592 u0 u1 u2 h63)
      have v463:= L3 F 91 95 123 p2704
      have v131:= L3 F 85 91 93 (fun u0 u1 u2 => p2757 h38 u0 u1 u2)
      have v328:= L3 F 85 93 97 (fun u0 u1 u2 => p2767 h38 u0 u1 u2)
      have v1080:= L3 F 85 93 125 (fun u0 u1 u2 => p2777 h38 u0 u1 u2)
      have v191:= L3 F 29 85 93 (fun u0 u1 u2 => p2778 u0 h38 u1 u2)
      have v651:= L3 F 85 93 221 (fun u0 u1 u2 => p2779 h38 u0 u1 u2)
      have v121:= L3 F 87 95 97 (fun u0 u1 u2 => p2825 u0 u1 u2 h63)
      have v154:= L3 F 79 95 97 (fun u0 u1 u2 => p2828 u0 u1 u2 h63)
      have v153:= L3 F 95 97 223 (fun u0 u1 u2 => p2832 u0 u1 h63 u2)
      have v2051:= L3 F 79 87 95 (fun u0 u1 u2 => p2844 u0 u1 u2 h63)
      have v83:= L3 F 87 95 223 (fun u0 u1 u2 => p2848 u0 u1 h63 u2)
      have v1756:= L3 F 79 95 223 (fun u0 u1 u2 => p2851 u0 u1 h63 u2)
      have v276:= L3 F 95 97 223 (fun u0 u1 u2 => p2862 u0 u1 u2 h112)
      have v123:= L6 F 32 92 94 97 128 352 (fun u0 u1 u2 u3 u4 u5 => p2928 u0 h40 h44 u1 u2 u3 u4 u5)
      have v205:= L2 F 329 353 p2947
      have v139:= L4 F 73 105 113 121 p3199
      have v352:= L4 F 41 105 113 121 p3200
      have v242:= L4 F 105 113 121 233 p3201
      have v192:= L4 F 41 73 105 113 p3202
      have v292:= L4 F 41 105 113 233 p3204
      have v72:= L4 F 41 73 105 121 p3205
      have v1545:= L3 F 105 113 233 (fun u0 u1 u2 => p3217 u0 u1 u2 h120)
      have v159:= L3 F 45 109 113 (fun u0 u1 u2 => p3340 u0 h38 u1 u2)
      have v1947:= L3 F 109 113 237 (fun u0 u1 u2 => p3361 u0 u1 u2 h120)
      have v246:= L3 F 79 111 113 (fun u0 u1 u2 => p3398 u0 u1 u2 h63)
      have v149:= L3 F 47 111 113 (fun u0 u1 u2 => p3399 u0 u1 u2 h63)
      have v239:= L3 F 111 113 239 (fun u0 u1 u2 => p3400 u0 u1 h63 u2)
      have v296:= L3 F 47 111 239 (fun u0 u1 u2 => p3422 u0 u1 h63 u2)
      have v976:= L3 F 111 113 129 (fun u0 u1 u2 => p3472 u0 u1 u2 h120)
      have v978:= L3 F 109 113 129 (fun u0 u1 u2 => p3482 u0 u1 u2 h120)
      have v973:= L3 F 105 113 129 (fun u0 u1 u2 => p3488 u0 u1 u2 h120)
      have v237:= L7 F 48 104 108 110 113 128 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3502 u0 h40 u1 u2 u3 u4 u5 u6)
      have v514:= L2 F 301 369 p3514
      have v241:= L2 F 329 369 p3521
      have v2186:= L4 F 53 85 117 125 p3635
      have v2043:= L3 F 87 119 121 (fun u0 u1 u2 => p3686 u0 u1 u2 h63)
      have v85:= L3 F 87 119 247 (fun u0 u1 u2 => p3709 u0 u1 h63 u2)
      have v211:= L3 F 55 119 247 (fun u0 u1 u2 => p3710 u0 u1 h63 u2)
      have v1625:= L4 F 55 87 119 247 p3714
      have v305:= L3 F 105 119 121 (fun u0 u1 u2 => p3765 u0 u1 u2 h124)
      have v763:= L3 F 105 117 121 (fun u0 u1 u2 => p3775 u0 u1 u2 h124)
      have v940:= L3 F 105 121 129 (fun u0 u1 u2 => p3781 u0 u1 u2 h124)
      have v304:= L3 F 57 105 121 (fun u0 u1 u2 => p3787 u0 u1 u2 h124)
      have v1022:= L3 F 107 123 251 (fun u0 u1 u2 => p3847 u0 u1 h63 u2)
      have v1020:= L3 F 59 123 251 (fun u0 u1 u2 => p3850 u0 u1 h63 u2)
      have v1706:= L3 F 61 123 125 (fun u0 u1 u2 => p3915 u0 u1 u2 h126)
      have v1799:= L3 F 95 119 123 (fun u0 u1 u2 => p3990 u0 u1 u2 h63)
      have v37:= L6 F 62 94 110 118 128 382 (fun u0 u1 u2 u3 u4 u5 => p4010 u0 u1 u2 u3 h63 u4 h127 u5)
      have v346:= L6 F 62 94 110 122 128 382 (fun u0 u1 u2 u3 u4 u5 => p4011 u0 u1 u2 u3 h63 u4 h127 u5)
      have v151:= L6 F 62 110 118 122 128 382 (fun u0 u1 u2 u3 u4 u5 => p4013 u0 u1 u2 u3 h63 u4 h127 u5)
      have v950:= L2 F 273 383 p4020
      have v235:= L2 F 281 383 p4022
      have v1597:= L2 F 301 383 p4027
      have v702:= L2 F 321 383 p4032
      have v171:= L2 F 329 383 p4034
      have v175:= L2 F 333 383 p4035
      have v309:= L2 F 353 383 p4040
      have v293:= L3 F 65 125 129 (fun u0 u1 u2 => p4051 u0 u1 h63 u2)
      have v193:= L3 F 65 121 129 (fun u0 u1 u2 => p4055 u0 u1 h63 u2)
      have v185:= L3 F 97 113 129 (fun u0 u1 u2 => p4057 u0 u1 h63 u2)
      have v84:= L3 F 65 113 129 (fun u0 u1 u2 => p4058 u0 u1 h63 u2)
      have v98:= L3 F 65 97 129 (fun u0 u1 u2 => p4060 u0 u1 h63 u2)
      have v38:= L3 F 137 153 169 p4307
      have v137:= L3 F 137 153 201 p4308
      have v138:= L3 F 137 169 201 p4310
      have v2143:= L5 F 8 137 152 168 200 (fun u0 u1 u2 u3 u4 => p4319 u0 h66 h67 u1 u2 u3 u4)
      have v440:= L5 F 12 141 156 172 204 (fun u0 u1 u2 u3 u4 => p4418 u0 h66 h69 u1 u2 u3 u4)
      have v1557:= L3 F 143 175 207 p4442
      have v272:= L2 F 137 143 p4486
      have v1651:= L3 F 136 140 142 (fun u0 u1 u2 => p4519 u0 u1 u2 h80 h88 h104)
      have v1383:= L4 F 21 149 153 181 p4598
      have v172:= L5 F 20 149 156 180 212 (fun u0 u1 u2 u3 u4 => p4611 u0 h66 h73 u1 u2 u3 u4)
      have v1621:= L5 F 20 149 152 156 212 (fun u0 u1 u2 u3 u4 => p4614 u0 h66 h73 u1 u2 u3 u4)
      have v728:= L5 F 20 149 152 156 180 (fun u0 u1 u2 u3 u4 => p4615 u0 h66 h73 u1 u2 u3 u4)
      have v225:= L4 F 151 153 183 215 p4635
      have v2233:= L4 F 23 151 153 183 p4636
      have v923:= L4 F 23 151 153 215 p4637
      have v757:= L4 F 22 151 182 214 (fun u0 u1 u2 u3 => p4658 u0 h67 h73 u1 h79 u2 u3)
      have v86:= L5 F 24 136 148 153 216 (fun u0 u1 u2 u3 u4 => p4706 u0 u1 u2 u3 h80 h92 u4)
      have v117:= L5 F 24 136 150 153 216 (fun u0 u1 u2 u3 u4 => p4707 u0 u1 u2 u3 h80 h92 u4)
      have v487:= L2 F 157 187 p4729
      have v49:= L3 F 156 186 218 (fun u0 u1 u2 => p4757 h69 h73 u0 h79 u1 u2)
      have v705:= L3 F 149 157 189 p4770
      have v706:= L3 F 149 157 221 p4771
      have v443:= L3 F 141 157 189 p4773
      have v313:= L3 F 157 189 221 p4776
      have v362:= L4 F 165 169 173 181 p4964
      have v1230:= L4 F 37 165 169 181 p4970
      have v1735:= L4 F 36 165 172 180 (fun u0 u1 u2 u3 => p4985 u0 h66 h81 u1 u2 u3 h114)
      have v1721:= L4 F 36 165 168 180 (fun u0 u1 u2 u3 => p4986 u0 h66 h81 u1 u2 u3 h114)
      have v259:= L4 F 167 169 175 183 p5002
      have v1578:= L4 F 39 167 169 175 p5005
      have v2232:= L4 F 39 167 169 183 p5008
      have v223:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => p5032 u0 h67 h81 u1 u2 u3 h115)
      have v252:= L4 F 137 165 167 169 p5047
      have v180:= L5 F 40 136 164 169 232 (fun u0 u1 u2 u3 u4 => p5080 u0 u1 u2 u3 h88 h92 u4)
      have v89:= L5 F 40 136 166 169 232 (fun u0 u1 u2 u3 u4 => p5081 u0 u1 u2 u3 h88 h92 u4)
      have v174:= L5 F 40 164 166 169 232 (fun u0 u1 u2 u3 u4 => p5084 u0 u1 u2 u3 h88 h92 u4)
      have v441:= L4 F 141 165 173 189 p5163
      have v1941:= L6 F 44 164 170 173 188 236 (fun u0 u1 u2 u3 u4 u5 => p5177 u0 u1 u2 u3 h88 u4 u5)
      have v298:= L4 F 167 175 191 239 p5209
      have v2108:= L4 F 47 167 175 191 p5210
      have v1656:= L4 F 143 167 175 239 p5211
      have v564:= L6 F 46 142 166 175 190 238 (fun u0 u1 u2 u3 u4 u5 => p5219 u0 u1 u2 u3 h88 u4 u5)
      have v483:= L4 F 179 181 183 187 p5271
      have v703:= L4 F 149 165 181 189 p5344
      have v238:= L6 F 52 148 178 181 188 244 (fun u0 u1 u2 u3 u4 u5 => p5357 u0 u1 u2 u3 h92 u4 u5)
      have v286:= L6 F 52 164 178 181 188 244 (fun u0 u1 u2 u3 u4 u5 => p5358 u0 u1 u2 u3 h92 u4 u5)
      have v287:= L4 F 179 183 191 247 p5381
      have v585:= L4 F 151 167 183 191 p5389
      have v302:= L4 F 167 183 191 247 p5390
      have v758:= L4 F 55 151 183 191 p5393
      have v1623:= L4 F 55 183 191 247 p5394
      have v1881:= L4 F 151 167 183 247 p5395
      have v423:= L3 F 187 189 191 p5454
      have v1961:= L3 F 171 187 191 p5471
      have v1477:= L3 F 187 191 251 p5474
      have v1741:= L3 F 181 187 189 (fun u0 u1 u2 => p5497 u0 u1 u2 h96)
      have v1373:= L3 F 173 187 189 (fun u0 u1 u2 => p5498 u0 u1 u2 h96)
      have v197:= L2 F 187 189 (fun u0 u1 => p5500 u0 u1 h96 h126)
      have v485:= L3 F 181 187 189 (fun u0 u1 u2 => p5504 u0 u1 u2 h126)
      have v1739:= L3 F 157 181 189 (fun u0 u1 u2 => p5513 u0 u1 u2 h96)
      have v21:= L2 F 181 189 (fun u0 u1 => p5514 u0 u1 h96 h126)
      have v136:= L2 F 173 189 (fun u0 u1 => p5517 u0 u1 h96 h126)
      have v90:= L2 F 157 189 (fun u0 u1 => p5519 u0 u1 h96 h126)
      have v53:= L2 F 61 189 (fun u0 u1 => p5521 u0 u1 h96 h126)
      have v130:= L3 F 183 187 191 (fun u0 u1 u2 => p5540 u0 u1 u2 h96)
      have v532:= L3 F 175 187 191 (fun u0 u1 u2 => p5541 u0 u1 u2 h96)
      have v71:= L3 F 175 183 191 (fun u0 u1 u2 => p5545 u0 u1 u2 h96)
      have v1309:= L3 F 63 183 191 (fun u0 u1 u2 => p5548 u0 u1 u2 h96)
      have v1386:= L3 F 63 175 191 (fun u0 u1 u2 => p5551 u0 u1 u2 h96)
      have v152:= L5 F 62 174 182 186 191 (fun u0 u1 u2 u3 u4 => p5575 u0 h79 u1 u2 u3 u4 h127)
      have v206:= L3 F 65 189 191 (fun u0 u1 u2 => p5587 u0 u1 u2 h96)
      have v10:= L2 F 64 188 (fun u0 u1 => p5618 u0 h80 h88 h92 u1 h96 h128)
      have v28:= L2 F 64 190 (fun u0 u1 => p5619 u0 h80 h88 h92 u1 h96 h128)
      have v16:= L2 F 188 190 (fun u0 u1 => p5624 h80 h88 h92 u0 u1 h96 h128)
      have v230:= L4 F 72 136 201 232 (fun u0 u1 u2 u3 => p5811 u0 u1 h98 h99 u2 h104 u3)
      have v1717:= L4 F 72 136 201 216 (fun u0 u1 u2 u3 => p5812 u0 u1 h98 h99 u2 h104 u3)
      have v222:= L4 F 72 201 216 232 (fun u0 u1 u2 u3 => p5813 u0 h98 h99 u1 h104 u2 u3)
      have v332:= L4 F 136 201 216 232 (fun u0 u1 u2 u3 => p5814 u0 h98 h99 u1 h104 u2 u3)
      have v1648:= L4 F 141 205 221 237 p5897
      have v321:= L4 F 78 142 207 238 (fun u0 u1 u2 u3 => p5949 u0 u1 h99 h101 u2 h104 u3)
      have v1221:= L4 F 78 142 207 222 (fun u0 u1 u2 u3 => p5950 u0 u1 h99 h101 u2 h104 u3)
      have v2078:= L4 F 78 207 222 238 (fun u0 u1 u2 u3 => p5951 u0 h99 h101 u1 h104 u2 u3)
      have v628:= L4 F 85 149 213 221 p6077
      have v2107:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
      have v1561:= L5 F 148 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6088 u0 h98 h105 u1 u2 u3 u4)
      have v1864:= L4 F 151 215 223 247 p6120
      have v419:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => p6129 u0 u1 h99 h105 u2 u3 u4)
      have v275:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => p6131 u0 u1 h99 h105 u2 u3 u4)
      have v325:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6132 u0 h99 h105 u1 u2 u3 u4)
      have v1202:= L3 F 215 217 223 (fun u0 u1 u2 => p6134 u0 u1 u2 h112)
      have v210:= L3 F 215 217 247 (fun u0 u1 u2 => p6135 u0 u1 u2 h124)
      have v42:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
      have v189:= L2 F 213 217 (fun u0 u1 => p6153 u0 u1 h112 h124)
      have v1641:= L3 F 153 213 217 (fun u0 u1 u2 => p6159 u0 u1 u2 h124)
      have v31:= L2 F 201 217 (fun u0 u1 => p6162 u0 u1 h112 h124)
      have v1:= L2 F 153 217 (fun u0 u1 => p6165 u0 u1 h112 h124)
      have v1611:= L3 F 153 201 217 (fun u0 u1 u2 => p6168 u0 u1 u2 h124)
      have v93:= L3 F 219 221 223 p6183
      have v290:= L3 F 219 223 251 p6202
      have v342:= L5 F 90 219 220 222 250 (fun u0 u1 u2 u3 u4 => p6220 u0 h101 h105 u1 u2 u3 u4)
      have v41:= L2 F 219 221 (fun u0 u1 => p6227 u0 u1 h112 h126)
      have v1312:= L2 F 213 221 (fun u0 u1 => p6241 u0 u1 h112 h126)
      have v1069:= L2 F 205 221 (fun u0 u1 => p6244 u0 u1 h112 h126)
      have v70:= L2 F 157 221 (fun u0 u1 => p6247 u0 u1 h112 h126)
      have v79:= L2 F 93 221 (fun u0 u1 => p6248 u0 u1 h112 h126)
      have v256:= L3 F 215 219 223 (fun u0 u1 u2 => p6268 u0 u1 u2 h112)
      have v163:= L3 F 207 219 223 (fun u0 u1 u2 => p6269 u0 u1 u2 h112)
      have v964:= L3 F 95 219 223 (fun u0 u1 u2 => p6272 u0 u1 u2 h112)
      have v1216:= L3 F 207 215 223 (fun u0 u1 u2 => p6273 u0 u1 u2 h112)
      have v2045:= L3 F 95 215 223 (fun u0 u1 u2 => p6276 u0 u1 u2 h112)
      have v1758:= L3 F 95 207 223 (fun u0 u1 u2 => p6279 u0 u1 u2 h112)
      have v289:= L5 F 94 206 214 218 223 (fun u0 u1 u2 u3 u4 => p6303 u0 h79 u1 u2 u3 u4 h127)
      have v925:= L3 F 97 217 223 (fun u0 u1 u2 => p6319 u0 u1 u2 h112)
      have v19:= L3 F 96 216 220 (fun u0 u1 u2 => p6346 u0 h80 h104 u1 u2 h112 h128)
      have v44:= L3 F 96 216 222 (fun u0 u1 u2 => p6347 u0 h80 h104 u1 u2 h112 h128)
      have v29:= L3 F 96 220 222 (fun u0 u1 u2 => p6348 u0 h80 h104 u1 u2 h112 h128)
      have v1861:= L4 F 96 216 220 222 (fun u0 u1 u2 u3 => p6349 u0 h80 u1 u2 u3 h112 h128)
      have v250:= L3 F 216 220 222 (fun u0 u1 u2 => p6352 h80 h104 u0 u1 u2 h112 h128)
      have v54:= L2 F 201 233 (fun u0 u1 => p6516 u0 u1 h120 h124)
      have v25:= L2 F 169 233 (fun u0 u1 => p6517 u0 u1 h120 h124)
      have v5:= L2 F 105 233 (fun u0 u1 => p6518 u0 u1 h120 h124)
      have v425:= L3 F 169 201 233 (fun u0 u1 u2 => p6519 u0 u1 u2 h120)
      have v924:= L3 F 105 169 233 (fun u0 u1 u2 => p6521 u0 u1 u2 h120)
      have v1919:= L3 F 169 201 233 (fun u0 u1 u2 => p6522 u0 u1 u2 h124)
      have v187:= L2 F 205 237 (fun u0 u1 => p6598 u0 u1 h120 h126)
      have v81:= L2 F 173 237 (fun u0 u1 => p6599 u0 u1 h120 h126)
      have v24:= L2 F 109 237 (fun u0 u1 => p6600 u0 u1 h120 h126)
      have v660:= L3 F 175 207 239 (fun u0 u1 u2 => p6634 u0 u1 u2 h120)
      have v1180:= L3 F 111 175 239 (fun u0 u1 u2 => p6636 u0 u1 u2 h120)
      have v99:= L4 F 110 174 206 239 (fun u0 u1 u2 u3 => p6657 u0 u1 u2 h115 h117 u3 h127)
      have v1479:= L3 F 233 237 239 (fun u0 u1 u2 => p6665 u0 u1 u2 h120)
      have v357:= L3 F 113 237 239 (fun u0 u1 u2 => p6669 u0 u1 u2 h120)
      have v14:= L3 F 112 232 236 (fun u0 u1 u2 => p6700 u0 h88 h104 u1 u2 h120 h128)
      have v23:= L3 F 112 232 238 (fun u0 u1 u2 => p6701 u0 h88 h104 u1 u2 h120 h128)
      have v282:= L3 F 112 236 238 (fun u0 u1 u2 => p6702 u0 h88 h104 u1 u2 h120 h128)
      have v334:= L3 F 232 236 238 (fun u0 u1 u2 => p6706 h88 h104 u0 u1 u2 h120 h128)
      have v340:= L2 F 213 245 (fun u0 u1 => p6768 u0 u1 h124 h126)
      have v27:= L2 F 181 245 (fun u0 u1 => p6769 u0 u1 h124 h126)
      have v761:= L2 F 117 245 (fun u0 u1 => p6770 u0 u1 h124 h126)
      have v226:= L3 F 183 215 247 (fun u0 u1 u2 => p6807 u0 u1 u2 h124)
      have v266:= L3 F 119 215 247 (fun u0 u1 u2 => p6808 u0 u1 u2 h124)
      have v100:= L4 F 118 182 214 247 (fun u0 u1 u2 u3 => p6830 u0 u1 u2 h115 h121 u3 h127)
      have v1475:= L3 F 233 245 247 (fun u0 u1 u2 => p6839 u0 u1 u2 h124)
      have v26:= L4 F 120 216 232 244 (fun u0 u1 u2 u3 => p6873 u0 h92 u1 u2 u3 h124 h128)
      have v77:= L4 F 120 216 232 246 (fun u0 u1 u2 u3 => p6874 u0 h92 u1 u2 u3 h124 h128)
      have v1943:= L4 F 120 216 244 246 (fun u0 u1 u2 u3 => p6876 u0 h92 u1 u2 u3 h124 h128)
      have v50:= L4 F 120 232 244 246 (fun u0 u1 u2 u3 => p6877 u0 h92 u1 u2 u3 h124 h128)
      have v186:= L4 F 122 186 218 251 (fun u0 u1 u2 u3 => p6915 u0 u1 u2 h117 h121 u3 h127)
      have v1821:= L3 F 189 245 251 (fun u0 u1 u2 => p6930 u0 u1 u2 h126)
      have v933:= L3 F 189 237 251 (fun u0 u1 u2 => p6933 u0 u1 u2 h126)
      have v203:= L3 F 221 237 245 (fun u0 u1 u2 => p6948 u0 u1 u2 h126)
      have v76:= L3 F 189 237 245 (fun u0 u1 u2 => p6949 u0 u1 u2 h126)
      have v299:= L3 F 189 221 245 (fun u0 u1 u2 => p6951 u0 u1 u2 h126)
      have v166:= L3 F 189 221 237 (fun u0 u1 u2 => p6954 u0 u1 u2 h126)
      have v1931:= L5 F 124 188 220 236 244 (fun u0 u1 u2 u3 u4 => p6958 u0 u1 u2 u3 u4 h126 h128)
      have v233:= L5 F 124 188 220 236 250 (fun u0 u1 u2 u3 u4 => p6960 u0 u1 u2 u3 u4 h126 h128)
      have v288:= L5 F 124 188 220 244 250 (fun u0 u1 u2 u3 u4 => p6961 u0 u1 u2 u3 u4 h126 h128)
      have v1474:= L5 F 124 188 236 244 250 (fun u0 u1 u2 u3 u4 => p6962 u0 u1 u2 u3 u4 h126 h128)
      have v2159:= L5 F 25 41 65 153 169 (fun u0 u1 u2 u3 u4 => p8693 u0 u1 u2 u3 u4 h96)
      have v344:= L5 F 25 47 65 153 175 (fun u0 u1 u2 u3 u4 => p8789 u0 u1 u2 u3 u4 h96)
      have v135:= L5 F 25 65 73 153 201 (fun u0 u1 u2 u3 u4 => p8981 u0 u1 u2 u3 h96 u4)
      have v653:= L4 F 25 65 153 205 (fun u0 u1 u2 u3 => p8983 u0 u1 h38 u2 h96 u3)
      have v1362:= L5 F 25 65 79 153 207 (fun u0 u1 u2 u3 u4 => p8984 u0 u1 u2 u3 h96 u4)
      have v1368:= L5 F 25 65 87 153 215 (fun u0 u1 u2 u3 u4 => p8987 u0 u1 u2 u3 h96 u4)
      have v80:= L4 F 25 65 97 153 (fun u0 u1 u2 u3 => p8991 u0 u1 u2 u3 h96 h112)
      have v317:= L4 F 25 65 113 153 (fun u0 u1 u2 u3 => p8995 u0 u1 u2 u3 h96 h120)
      have v1218:= L4 F 25 65 121 153 (fun u0 u1 u2 u3 => p8998 u0 u1 u2 u3 h96 h124)
      have v1783:= L5 F 25 73 97 153 201 (fun u0 u1 u2 u3 u4 => p9057 u0 u1 u2 u3 u4 h112)
      have v1694:= L4 F 25 97 113 153 (fun u0 u1 u2 u3 => p9216 u0 u1 u2 u3 h112 h120)
      have v300:= L4 F 25 97 121 153 (fun u0 u1 u2 u3 => p9219 u0 u1 u2 u3 h112 h124)
      have v999:= L5 F 37 65 123 165 251 (fun u0 u1 u2 u3 u4 => p9629 u0 u1 u2 u3 h96 u4)
      have v492:= L4 F 41 65 121 169 (fun u0 u1 u2 u3 => p10784 u0 u1 u2 u3 h96 h124)
      have v367:= L4 F 53 65 113 181 (fun u0 u1 u2 u3 => p13111 u0 u1 u2 u3 h96 h120)
      have v886:= L4 F 65 73 97 201 (fun u0 u1 u2 u3 => p14803 u0 u1 u2 h96 u3 h112)
      have v324:= L4 F 65 73 113 201 (fun u0 u1 u2 u3 => p14807 u0 u1 u2 h96 u3 h120)
      have v1697:= L4 F 65 73 125 201 (fun u0 u1 u2 u3 => p14812 u0 u1 u2 h96 u3 h126)
      have v244:= L3 F 65 113 205 (fun u0 u1 u2 => p14846 u0 h38 u1 h96 u2 h120)
      have v857:= L3 F 65 125 205 (fun u0 u1 u2 => p14851 u0 h38 u1 h96 u2 h126)
      have v1018:= L5 F 65 79 123 207 251 (fun u0 u1 u2 u3 u4 => p14868 u0 u1 u2 h96 u3 u4)
      have v586:= L4 F 65 85 97 213 (fun u0 u1 u2 u3 => p14893 u0 u1 u2 h96 u3 h112)
      have v439:= L4 F 65 85 113 213 (fun u0 u1 u2 u3 => p14897 u0 u1 u2 h96 u3 h120)
      have v1692:= L4 F 65 85 125 213 (fun u0 u1 u2 u3 => p14902 u0 u1 u2 h96 u3 h126)
      have v426:= L4 F 65 93 113 221 (fun u0 u1 u2 u3 => p14939 u0 u1 u2 h96 u3 h120)
      have v1994:= L4 F 65 95 113 223 (fun u0 u1 u2 u3 => p14951 u0 u1 u2 h96 u3 h120)
      have v337:= L3 F 65 97 113 (fun u0 u1 u2 => p14962 u0 u1 u2 h96 h112 h120)
      have v849:= L4 F 65 97 119 247 (fun u0 u1 u2 u3 => p14964 u0 u1 u2 h96 h112 u3)
      have v737:= L3 F 65 97 121 (fun u0 u1 u2 => p14965 u0 u1 u2 h96 h112 h124)
      have v1491:= L3 F 65 97 125 (fun u0 u1 u2 => p14967 u0 u1 u2 h96 h112 h126)
      have v428:= L4 F 65 113 117 245 (fun u0 u1 u2 u3 => p14997 u0 u1 u2 h96 h120 u3)
      have v1949:= L4 F 65 113 119 247 (fun u0 u1 u2 u3 => p14998 u0 u1 u2 h96 h120 u3)
      have v1963:= L3 F 65 113 121 (fun u0 u1 u2 => p14999 u0 u1 u2 h96 h120 h124)
      have v234:= L4 F 65 113 123 251 (fun u0 u1 u2 u3 => p15000 u0 u1 u2 h96 h120 u3)
      have v107:= L3 F 65 113 125 (fun u0 u1 u2 => p15001 u0 u1 u2 h96 h120 h126)
      have v1908:= L3 F 97 113 205 (fun u0 u1 u2 => p16017 h38 u0 u1 u2 h112 h120)
      have v1915:= L4 F 85 97 113 213 (fun u0 u1 u2 u3 => p16426 u0 u1 u2 u3 h112 h120)
      have v735:= L4 F 85 97 121 213 (fun u0 u1 u2 u3 => p16429 u0 u1 u2 u3 h112 h124)
      have v2:= L2 F 24 152 (fun u0 u1 => p17171 u0 u1 h97)
      have v3:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
      have v7:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
      have v11:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
      have v6:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
      have v8:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
      have v15:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
      have v33:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
      have v301:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
      have v13:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
      have v1755:= L4 F 78 86 206 214 p17343
      have packedClaims : Replay.Claims (fun n => @decide (F n) (Classical.propDecidable _)) oldStore6 := ⟨⟨⟨⟨⟨⟨⟨⟨⟨v291,v206⟩,⟨v191,v7⟩⟩,⟨⟨v1433,v282⟩,v272⟩⟩,⟨⟨⟨v2091,v1069⟩,v85⟩,⟨⟨v12,v1218⟩,v298⟩⟩⟩,⟨⟨⟨⟨v2098,v419⟩,v72⟩,⟨⟨v314,v203⟩,v443⟩⟩,⟨⟨⟨v354,v54⟩,v1597⟩,⟨⟨v122,v426⟩,v1477⟩⟩⟩⟩,⟨⟨⟨⟨⟨v2081,v1648⟩,⟨v276,v1755⟩⟩,⟨⟨v714,v1475⟩,v923⟩⟩,⟨⟨⟨v177,v1758⟩,v1020⟩,⟨⟨v65,v324⟩,v287⟩⟩⟩,⟨⟨⟨⟨v921,v31⟩,v976⟩,⟨⟨v1237,v2159⟩,v2232⟩⟩,⟨⟨⟨v148,v24⟩,v84⟩,⟨⟨v446,v1963⟩,v90⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v73,v230⟩,⟨v153,v15⟩⟩,⟨⟨v496,v761⟩,v1621⟩⟩,⟨⟨⟨v1814,v163⟩,v763⟩,⟨⟨v844,v999⟩,v483⟩⟩⟩,⟨⟨⟨⟨v311,v210⟩,v246⟩,⟨⟨v216,v1931⟩,v1735⟩⟩,⟨⟨⟨v326,v924⟩,v309⟩,⟨⟨v40,v737⟩,v485⟩⟩⟩⟩,⟨⟨⟨⟨⟨v1548,v628⟩,v352⟩,⟨⟨v268,v50⟩,v487⟩⟩,⟨⟨⟨v1736,v44⟩,v346⟩,⟨⟨v1160,v1018⟩,v1623⟩⟩⟩,⟨⟨⟨⟨v1750,v290⟩,v514⟩,⟨⟨v195,v1362⟩,v89⟩⟩,⟨⟨⟨v373,v1479⟩,v138⟩,⟨⟨v463,v1915⟩,v71⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨v236,v28⟩,⟨v121,v6⟩⟩,⟨⟨v269,v340⟩,v1383⟩⟩,⟨⟨⟨v1752,v79⟩,v1625⟩,⟨⟨v64,v1694⟩,v1656⟩⟩⟩,⟨⟨⟨⟨v55,v325⟩,v159⟩,⟨⟨v67,v299⟩,v362⟩⟩,⟨⟨⟨v96,v5⟩,v171⟩,⟨⟨v767,v337⟩,v1373⟩⟩⟩⟩,⟨⟨⟨⟨⟨v1537,v1221⟩,v205⟩,⟨⟨v126,v77⟩,v86⟩⟩,⟨⟨⟨v1722,v925⟩,v1799⟩,⟨⟨v119,v244⟩,v302⟩⟩⟩,⟨⟨⟨⟨v57,v1611⟩,v973⟩,⟨⟨v194,v135⟩,v252⟩⟩,⟨⟨⟨v526,v1180⟩,v38⟩,⟨⟨v769,v107⟩,v130⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v20,v222⟩,⟨v83,v301⟩⟩,⟨⟨v146,v266⟩,v225⟩⟩,⟨⟨⟨v17,v1216⟩,v304⟩,⟨⟨v1936,v367⟩,v238⟩⟩⟩,⟨⟨⟨⟨v663,v189⟩,v239⟩,⟨⟨v2034,v288⟩,v259⟩⟩,⟨⟨⟨v655,v187⟩,v193⟩,⟨⟨v961,v428⟩,v21⟩⟩⟩⟩,⟨⟨⟨⟨⟨v1749,v1561⟩,v192⟩,⟨⟨v1363,v1821⟩,v705⟩⟩,⟨⟨⟨v224,v1861⟩,v950⟩,⟨⟨v1013,v439⟩,v423⟩⟩⟩,⟨⟨⟨⟨v951,v41⟩,v2186⟩,⟨⟨v145,v80⟩,v441⟩⟩,⟨⟨⟨v1606,v14⟩,v440⟩,⟨⟨v328,v2⟩,v1386⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨⟨v807,v10⟩,⟨v651,v11⟩⟩,⟨⟨v320,v334⟩,v1651⟩⟩,⟨⟨⟨v343,v70⟩,v211⟩,⟨⟨v190,v1783⟩,v2108⟩⟩⟩,⟨⟨⟨⟨v254,v275⟩,v1545⟩,⟨⟨v1097,v76⟩,v313⟩⟩,⟨⟨⟨v1785,v25⟩,v702⟩,⟨⟨v897,v1994⟩,v1741⟩⟩⟩⟩,⟨⟨⟨⟨⟨v260,v321⟩,v123⟩,⟨⟨v2150,v26⟩,v757⟩⟩,⟨⟨⟨v132,v289⟩,v1706⟩,⟨⟨v281,v1697⟩,v585⟩⟩⟩,⟨⟨⟨⟨v1167,v1⟩,v978⟩,⟨⟨v1242,v344⟩,v223⟩⟩,⟨⟨⟨v115,v660⟩,v98⟩,⟨⟨v1787,v234⟩,v53⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v113,v1717⟩,⟨v2051,v33⟩⟩,⟨⟨v1541,v226⟩,v728⟩⟩,⟨⟨⟨v2100,v964⟩,v940⟩,⟨⟨v110,v492⟩,v703⟩⟩⟩,⟨⟨⟨⟨v1816,v42⟩,v149⟩,⟨⟨v312,v233⟩,v1721⟩⟩,⟨⟨⟨v1211,v1919⟩,v293⟩,⟨⟨v1728,v1491⟩,v1739⟩⟩⟩⟩,⟨⟨⟨⟨⟨v1988,v2107⟩,v242⟩,⟨⟨v144,v186⟩,v49⟩⟩,⟨⟨⟨v141,v29⟩,v151⟩,⟨⟨v97,v586⟩,v1881⟩⟩⟩,⟨⟨⟨⟨v1748,v342⟩,v241⟩,⟨⟨v58,v1368⟩,v174⟩⟩,⟨⟨⟨v142,v357⟩,v2143⟩,⟨⟨v131,v735⟩,v1309⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨v63,v16⟩,⟨v154,v8⟩⟩,⟨⟨v66,v27⟩,v172⟩⟩,⟨⟨⟨v1546,v256⟩,v305⟩,⟨⟨v124,v300⟩,v564⟩⟩⟩,⟨⟨⟨⟨v285,v1202⟩,v1947⟩,⟨⟨v109,v166⟩,v1230⟩⟩,⟨⟨⟨v1410,v425⟩,v175⟩,⟨⟨v818,v849⟩,v197⟩⟩⟩⟩,⟨⟨⟨⟨⟨v271,v2078⟩,v139⟩,⟨⟨v665,v1943⟩,v117⟩⟩,⟨⟨⟨v2077,v19⟩,v37⟩,⟨⟨v577,v857⟩,v758⟩⟩⟩,⟨⟨⟨⟨v75,v93⟩,v237⟩,⟨⟨v188,v653⟩,v180⟩⟩,⟨⟨⟨v178,v99⟩,v137⟩,⟨⟨v280,v1908⟩,v532⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v1650,v332⟩,⟨v1756,v13⟩⟩,⟨⟨v710,v100⟩,v2233⟩⟩,⟨⟨⟨v199,v2045⟩,v1022⟩,⟨⟨v46,v886⟩,v286⟩⟩⟩,⟨⟨⟨⟨v297,v1641⟩,v296⟩,⟨⟨v1708,v1474⟩,v1578⟩⟩,⟨⟨⟨v270,v81⟩,v185⟩,⟨⟨v150,v1949⟩,v136⟩⟩⟩⟩,⟨⟨⟨⟨⟨v129,v1864⟩,v292⟩,⟨⟨v2046,v933⟩,v706⟩⟩,⟨⟨⟨v227,v250⟩,v235⟩,⟨⟨v954,v1692⟩,v1961⟩⟩⟩,⟨⟨⟨⟨v294,v1312⟩,v2043⟩,⟨⟨v1382,v317⟩,v1941⟩⟩,⟨⟨⟨v1212,v23⟩,v1557⟩,⟨⟨v1080,v3⟩,v152⟩⟩⟩⟩⟩⟩⟩⟩
      have packedSat := ReplayFast.finish_target 5 3 (ReplayFast.good4_fromStore2 (Replay.init packedClaims)) oldProg6 oldCert6
      exact LeafLink.finish (f := F) packedSat
    dsimp only
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl|rfl
    · exact p601053
    · exact p602209
    · exact p600874
    · exact p602762
    · exact p600800
    · exact p600775
  have resultB : ∀ m ∈ ([662247732249915130834586356385012797448] : List Nat), Nat.rec (motive := fun _ => Nat → Prop) (fun _ => False) (fun _ r v => if v=0 then False else (if v%2=0 then ¬g (v%2048/2) else g (v%2048/2)) → r (v/2048)) 40 m := by
    have p13 : (f 2 → f 3 → False):= fun t2 t3 => upper 1 2 3 65 (by decide) (basePin 0 (by simp) (by decide)) t2 t3 (alt 0 (by simp) (by decide))
    have p81 : (f 2 → f 10 → f 18 → False):= fun t2 t10 t18 => upper 2 1 10 18 (by decide) t2 (basePin 0 (by simp) (by decide)) t10 t18
    have p82 : (f 2 → f 10 → f 34 → False):= fun t2 t10 t34 => upper 2 1 10 34 (by decide) t2 (basePin 0 (by simp) (by decide)) t10 t34
    have p107 : (f 2 → ¬f 4 → ¬f 6 → ¬f 10 → ¬f 18 → ¬f 34 → ¬f 66 → ¬f 130 → False):= fun n2 n4 n6 n10 n18 n34 n66 n130 => lowFive 1 3 5 9 17 33 0 (by decide +kernel) n2 n66 n130 n4 n6 n10 n18 n34
    have p148 : (f 3 → f 11 → f 19 → False):= fun t3 t11 t19 => upper 3 1 11 19 (by decide) t3 (basePin 0 (by simp) (by decide)) t11 t19
    have p149 : (f 3 → f 11 → f 35 → False):= fun t3 t11 t35 => upper 3 1 11 35 (by decide) t3 (basePin 0 (by simp) (by decide)) t11 t35
    have p151 : (f 3 → f 19 → f 35 → False):= fun t3 t19 t35 => upper 3 1 19 35 (by decide) t3 (basePin 0 (by simp) (by decide)) t19 t35
    have p315 : (f 2 → f 6 → f 22 → False):= fun t2 t6 t22 => upper 6 2 8 22 (by decide) t6 t2 (basePin 7 (by simp) (by decide)) t22
    have p319 : (f 6 → f 14 → f 38 → False):= fun t6 t14 t38 => upper 6 8 14 38 (by decide) t6 (basePin 7 (by simp) (by decide)) t14 t38
    have p335 : (¬f 2 → ¬f 5 → f 6 → ¬f 14 → ¬f 22 → ¬f 38 → ¬f 70 → ¬f 134 → False):= fun n2 n5 n6 n14 n22 n38 n70 n134 => lowFive 5 1 4 13 21 37 7 (by decide +kernel) n6 n70 n134 n2 n5 n14 n22 n38
    have p360 : (f 3 → f 7 → f 39 → False):= fun t3 t7 t39 => upper 7 3 8 39 (by decide) t7 t3 (basePin 7 (by simp) (by decide)) t39
    have p363 : (f 7 → f 15 → f 39 → False):= fun t7 t15 t39 => upper 7 8 15 39 (by decide) t7 (basePin 7 (by simp) (by decide)) t15 t39
    have p412 : (f 6 → f 7 → False):= fun t6 t7 => upper 8 6 7 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t7 (alt 7 (by simp) (by decide))
    have p419 : (f 7 → f 16 → False):= fun t7 t16 => upper 8 7 16 72 (by decide) (basePin 7 (by simp) (by decide)) t7 t16 (alt 7 (by simp) (by decide))
    have p429 : (f 6 → f 16 → False):= fun t6 t16 => upper 8 6 16 72 (by decide) (basePin 7 (by simp) (by decide)) t6 t16 (alt 7 (by simp) (by decide))
    have p441 : (f 16 → f 40 → False):= fun t16 t40 => upper 8 16 40 72 (by decide) (basePin 7 (by simp) (by decide)) t16 t40 (alt 7 (by simp) (by decide))
    have p454 : (f 24 → f 88 → False):= fun n24 n88 => square 8 24 72 88 (by unfold near; decide) (basePin 7 (by simp) (by decide)) n24 (alt 7 (by simp) (by decide)) n88
    have p543 : (f 10 → f 12 → f 26 → f 74 → False):= fun t10 t12 t26 t74 => upper 10 12 26 74 (by decide) t10 t12 t26 t74
    have p551 : (f 2 → f 10 → f 26 → f 42 → False):= fun t2 t10 t26 t42 => upper 10 2 26 42 (by decide) t10 t2 t26 t42
    have p556 : (¬f 2 → ¬f 9 → f 10 → ¬f 14 → ¬f 26 → ¬f 42 → ¬f 74 → ¬f 138 → False):= fun n2 n9 n10 n14 n26 n42 n74 n138 => lowFive 9 1 8 13 25 41 11 (by decide +kernel) n10 n74 n138 n2 n9 n14 n26 n42
    have p564 : (f 10 → f 12 → f 42 → f 44 → False):= square 10 12 42 44 (by unfold near; decide)
    have p572 : (f 129 → f 138 → False):= exclude 0 9 (by decide +kernel)
    have p581 : (f 3 → f 11 → f 12 → f 15 → False):= fun t3 t11 t12 t15 => upper 11 3 12 15 (by decide) t11 t3 t12 t15
    have p582 : (f 11 → f 12 → f 15 → f 27 → False):= fun t11 t12 t15 t27 => upper 11 12 15 27 (by decide) t11 t12 t15 t27
    have p584 : (f 11 → f 12 → f 15 → f 75 → False):= fun t11 t12 t15 t75 => upper 11 12 15 75 (by decide) t11 t12 t15 t75
    have p590 : (f 11 → f 12 → f 43 → f 75 → False):= fun t11 t12 t43 t75 => upper 11 12 43 75 (by decide) t11 t12 t43 t75
    have p620 : (f 11 → f 12 → f 43 → f 44 → False):= square 11 12 43 44 (by unfold near; decide)
    have p672 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 44 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n44 n76 n140 => lowFive 11 3 9 10 15 43 27 (by decide +kernel) n12 n76 n140 n4 n10 n11 n16 n44
    have p673 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 76 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n28 n76 n140 => lowFive 11 3 9 10 15 27 43 (by decide +kernel) n12 n76 n140 n4 n10 n11 n16 n28
    have p674 : (¬f 4 → ¬f 10 → ¬f 11 → f 12 → ¬f 16 → ¬f 28 → ¬f 44 → ¬f 140 → False):= fun n4 n10 n11 n12 n16 n28 n44 n140 => lowSix 11 3 9 10 15 27 43 (by decide +kernel) n12 n140 n4 n10 n11 n16 n28 n44
    have p690 : (f 14 → f 15 → False):= fun t14 t15 => upper 13 14 15 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t15 (alt 12 (by simp) (by decide))
    have p700 : (f 14 → f 45 → False):= fun t14 t45 => upper 13 14 45 77 (by decide) (basePin 12 (by simp) (by decide)) t14 t45 (alt 12 (by simp) (by decide))
    have p750 : (f 10 → f 14 → f 30 → False):= fun t10 t14 t30 => upper 14 10 13 30 (by decide) t14 t10 (basePin 12 (by simp) (by decide)) t30
    have p779 : (¬f 6 → ¬f 10 → f 14 → ¬f 16 → ¬f 30 → ¬f 46 → ¬f 78 → ¬f 142 → False):= fun n6 n10 n14 n16 n30 n46 n78 n142 => lowFive 13 5 9 15 29 45 12 (by decide +kernel) n14 n78 n142 n6 n10 n16 n30 n46
    have p834 : (¬f 7 → ¬f 11 → f 15 → ¬f 16 → ¬f 31 → ¬f 47 → ¬f 79 → ¬f 143 → False):= fun n7 n11 n15 n16 n31 n47 n79 n143 => lowFive 14 6 10 15 30 46 12 (by decide +kernel) n15 n79 n143 n7 n11 n16 n31 n47
    have p862 : (f 15 → f 16 → f 32 → False):= fun t15 t16 t32 => upper 16 8 15 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t32
    have p863 : (f 15 → f 16 → f 48 → False):= fun t15 t16 t48 => upper 16 8 15 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t15 t48
    have p872 : (f 14 → f 16 → f 32 → False):= fun t14 t16 t32 => upper 16 8 14 32 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t32
    have p873 : (f 14 → f 16 → f 48 → False):= fun t14 t16 t48 => upper 16 8 14 48 (by decide) t16 (basePin 7 (by simp) (by decide)) t14 t48
    have p986 : (f 2 → f 18 → f 20 → f 22 → False):= fun t2 t18 t20 t22 => upper 18 2 20 22 (by decide) t18 t2 t20 t22
    have p987 : (f 18 → f 20 → f 22 → f 50 → False):= fun t18 t20 t22 t50 => upper 18 20 22 50 (by decide) t18 t20 t22 t50
    have p988 : (f 18 → f 20 → f 22 → f 82 → False):= fun t18 t20 t22 t82 => upper 18 20 22 82 (by decide) t18 t20 t22 t82
    have p989 : (f 2 → f 18 → f 20 → f 26 → False):= fun t2 t18 t20 t26 => upper 18 2 20 26 (by decide) t18 t2 t20 t26
    have p990 : (f 18 → f 20 → f 26 → f 50 → False):= fun t18 t20 t26 t50 => upper 18 20 26 50 (by decide) t18 t20 t26 t50
    have p992 : (f 2 → f 18 → f 20 → f 50 → False):= fun t2 t18 t20 t50 => upper 18 2 20 50 (by decide) t18 t2 t20 t50
    have p1006 : (¬f 2 → ¬f 17 → f 18 → ¬f 22 → ¬f 26 → ¬f 50 → ¬f 82 → ¬f 146 → False):= fun n2 n17 n18 n22 n26 n50 n82 n146 => lowFive 17 1 16 21 25 49 19 (by decide +kernel) n18 n82 n146 n2 n17 n22 n26 n50
    have p1022 : (f 129 → f 146 → False):= exclude 0 17 (by decide +kernel)
    have p1024 : (f 134 → f 146 → False):= exclude 5 17 (by decide +kernel)
    have p1036 : (f 3 → f 19 → f 20 → f 23 → False):= fun t3 t19 t20 t23 => upper 19 3 20 23 (by decide) t19 t3 t20 t23
    have p1037 : (f 19 → f 20 → f 23 → f 51 → False):= fun t19 t20 t23 t51 => upper 19 20 23 51 (by decide) t19 t20 t23 t51
    have p1038 : (f 19 → f 20 → f 23 → f 83 → False):= fun t19 t20 t23 t83 => upper 19 20 23 83 (by decide) t19 t20 t23 t83
    have p1039 : (f 3 → f 19 → f 20 → f 27 → False):= fun t3 t19 t20 t27 => upper 19 3 20 27 (by decide) t19 t3 t20 t27
    have p1040 : (f 19 → f 20 → f 27 → f 51 → False):= fun t19 t20 t27 t51 => upper 19 20 27 51 (by decide) t19 t20 t27 t51
    have p1042 : (f 3 → f 19 → f 20 → f 51 → False):= fun t3 t19 t20 t51 => upper 19 3 20 51 (by decide) t19 t3 t20 t51
    have p1065 : (¬f 3 → ¬f 17 → f 19 → ¬f 23 → ¬f 27 → ¬f 51 → ¬f 83 → ¬f 147 → False):= fun n3 n17 n19 n23 n27 n51 n83 n147 => lowFive 18 2 16 22 26 50 19 (by decide +kernel) n19 n83 n147 n3 n17 n23 n27 n51
    have p1082 : (f 129 → f 147 → False):= exclude 0 18 (by decide +kernel)
    have p1129 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 52 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n19 n20 n24 n52 n84 n148 => lowFive 19 3 17 18 23 51 27 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n52
    have p1131 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 84 → ¬f 148 → False):= fun n4 n18 n19 n20 n24 n28 n84 n148 => lowFive 19 3 17 18 23 27 51 (by decide +kernel) n20 n84 n148 n4 n18 n19 n24 n28
    have p1132 : (¬f 4 → ¬f 18 → ¬f 19 → f 20 → ¬f 24 → ¬f 28 → ¬f 52 → ¬f 148 → False):= fun n4 n18 n19 n20 n24 n28 n52 n148 => lowSix 19 3 17 18 23 27 51 (by decide +kernel) n20 n148 n4 n18 n19 n24 n28 n52
    have p1139 : (f 130 → f 148 → False):= exclude 1 19 (by decide +kernel)
    have p1142 : (f 136 → f 148 → False):= exclude 7 19 (by decide +kernel)
    have p1250 : (¬f 6 → ¬f 18 → ¬f 21 → f 22 → ¬f 24 → ¬f 30 → ¬f 86 → ¬f 150 → False):= fun n6 n18 n21 n22 n24 n30 n86 n150 => lowFive 21 5 17 20 23 29 53 (by decide +kernel) n22 n86 n150 n6 n18 n21 n24 n30
    have p1261 : (f 136 → f 150 → False):= exclude 7 21 (by decide +kernel)
    have p1267 : (f 148 → f 150 → False):= exclude 19 21 (by decide +kernel)
    have p1283 : (f 19 → f 21 → f 23 → f 31 → False):= fun t19 t21 t23 t31 => upper 23 19 21 31 (by decide) t23 t19 t21 t31
    have p1285 : (f 19 → f 21 → f 23 → f 55 → False):= fun t19 t21 t23 t55 => upper 23 19 21 55 (by decide) t23 t19 t21 t55
    have p1290 : (f 7 → f 21 → f 23 → f 55 → False):= fun t7 t21 t23 t55 => upper 23 7 21 55 (by decide) t23 t7 t21 t55
    have p1307 : (¬f 19 → ¬f 21 → f 23 → ¬f 24 → ¬f 31 → ¬f 55 → ¬f 87 → ¬f 151 → False):= fun n19 n21 n23 n24 n31 n55 n87 n151 => lowFive 22 18 20 23 30 54 6 (by decide +kernel) n23 n87 n151 n19 n21 n24 n31 n55
    have p1313 : (f 23 → f 31 → f 55 → f 63 → False):= square 23 31 55 63 (by unfold near; decide)
    have p1386 : (f 25 → f 26 → f 27 → f 57 → False):= fun t25 t26 t27 t57 => upper 25 26 27 57 (by decide) t25 t26 t27 t57
    have p1418 : (¬f 9 → ¬f 17 → f 25 → ¬f 27 → ¬f 29 → ¬f 57 → ¬f 89 → ¬f 153 → False):= fun n9 n17 n25 n27 n29 n57 n89 n153 => lowFive 24 8 16 26 28 56 25 (by decide +kernel) n25 n89 n153 n9 n17 n27 n29 n57
    have p1441 : (f 141 → f 153 → False):= exclude 12 24 (by decide +kernel)
    have p1482 : (¬f 10 → ¬f 18 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n18 n26 n28 n30 n58 n90 n154 => lowFive 25 9 17 27 29 57 24 (by decide +kernel) n26 n90 n154 n10 n18 n28 n30 n58
    have p1485 : (¬f 10 → ¬f 25 → f 26 → ¬f 28 → ¬f 30 → ¬f 58 → ¬f 90 → ¬f 154 → False):= fun n10 n25 n26 n28 n30 n58 n90 n154 => lowFive 25 9 24 27 29 57 17 (by decide +kernel) n26 n90 n154 n10 n25 n28 n30 n58
    have p1504 : (f 148 → f 154 → False):= exclude 19 25 (by decide +kernel)
    have p1505 : (f 150 → f 154 → False):= exclude 21 25 (by decide +kernel)
    have p1549 : (f 27 → f 28 → f 31 → f 32 → False):= square 27 28 31 32 (by unfold near; decide)
    have p1552 : (f 27 → f 31 → f 59 → f 63 → False):= square 27 31 59 63 (by unfold near; decide)
    have p1560 : (f 140 → f 155 → False):= exclude 11 26 (by decide +kernel)
    have p1568 : (f 26 → f 27 → f 28 → f 32 → False):= fun t26 t27 t28 t32 => upper 28 26 27 32 (by decide) t28 t26 t27 t32
    have p1595 : (f 20 → f 28 → f 32 → f 92 → False):= fun t20 t28 t32 t92 => upper 28 20 32 92 (by decide) t28 t20 t32 t92
    have p1596 : (f 12 → f 28 → f 32 → f 60 → False):= fun t12 t28 t32 t60 => upper 28 12 32 60 (by decide) t28 t12 t32 t60
    have p1597 : (f 12 → f 28 → f 32 → f 92 → False):= fun t12 t28 t32 t92 => upper 28 12 32 92 (by decide) t28 t12 t32 t92
    have p1691 : (f 29 → f 30 → f 32 → f 62 → False):= fun t29 t30 t32 t62 => upper 30 29 32 62 (by decide) t30 t29 t32 t62
    have p1708 : (f 22 → f 30 → f 32 → f 62 → False):= fun t22 t30 t32 t62 => upper 30 22 32 62 (by decide) t30 t22 t32 t62
    have p1710 : (f 14 → f 30 → f 32 → f 62 → False):= fun t14 t30 t32 t62 => upper 30 14 32 62 (by decide) t30 t14 t32 t62
    have p1712 : (f 30 → f 32 → f 62 → f 94 → False):= fun t30 t32 t62 t94 => upper 30 32 62 94 (by decide) t30 t32 t62 t94
    have p1714 : (f 22 → f 26 → f 30 → f 62 → False):= fun t22 t26 t30 t62 => upper 30 22 26 62 (by decide) t30 t22 t26 t62
    have p1718 : (f 26 → f 30 → f 62 → f 94 → False):= fun t26 t30 t62 t94 => upper 30 26 62 94 (by decide) t30 t26 t62 t94
    have p1719 : (f 14 → f 22 → f 30 → f 62 → False):= fun t14 t22 t30 t62 => upper 30 14 22 62 (by decide) t30 t14 t22 t62
    have p1721 : (f 22 → f 30 → f 62 → f 94 → False):= fun t22 t30 t62 t94 => upper 30 22 62 94 (by decide) t30 t22 t62 t94
    have p1730 : (f 30 → f 32 → f 62 → f 64 → False):= square 30 32 62 64 (by unfold near; decide)
    have p1750 : (f 29 → f 31 → f 32 → f 63 → False):= fun t29 t31 t32 t63 => upper 31 29 32 63 (by decide) t31 t29 t32 t63
    have p1752 : (f 23 → f 27 → f 31 → f 32 → False):= fun t23 t27 t31 t32 => upper 31 23 27 32 (by decide) t31 t23 t27 t32
    have p1755 : (f 27 → f 31 → f 32 → f 95 → False):= fun t27 t31 t32 t95 => upper 31 27 32 95 (by decide) t31 t27 t32 t95
    have p1756 : (f 15 → f 23 → f 31 → f 32 → False):= fun t15 t23 t31 t32 => upper 31 15 23 32 (by decide) t31 t15 t23 t32
    have p1758 : (f 23 → f 31 → f 32 → f 95 → False):= fun t23 t31 t32 t95 => upper 31 23 32 95 (by decide) t31 t23 t32 t95
    have p1759 : (f 15 → f 31 → f 32 → f 63 → False):= fun t15 t31 t32 t63 => upper 31 15 32 63 (by decide) t31 t15 t32 t63
    have p1761 : (f 31 → f 32 → f 63 → f 95 → False):= fun t31 t32 t63 t95 => upper 31 32 63 95 (by decide) t31 t32 t63 t95
    have p1767 : (f 23 → f 29 → f 31 → f 63 → False):= fun t23 t29 t31 t63 => upper 31 23 29 63 (by decide) t31 t23 t29 t63
    have p1789 : (f 31 → f 32 → f 63 → f 64 → False):= square 31 32 63 64 (by unfold near; decide)
    have p1807 : (f 28 → f 30 → f 31 → f 32 → False):= fun t28 t30 t31 t32 => upper 32 28 30 31 (by decide) t32 t28 t30 t31
    have p1835 : (f 16 → f 28 → f 32 → f 64 → False):= fun t16 t28 t32 t64 => upper 32 16 28 64 (by decide) t32 t16 t28 t64
    have p1841 : (f 16 → f 32 → f 64 → f 96 → False):= fun t16 t32 t64 t96 => upper 32 16 64 96 (by decide) t32 t16 t64 t96
    have p1842 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n30 n32 n64 n96 n160 => lowFive 31 15 23 27 29 63 30 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n64
    have p1843 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n31 n32 n64 n96 n160 => lowFive 31 15 23 27 30 63 29 (by decide +kernel) n32 n96 n160 n16 n24 n28 n31 n64
    have p1844 : (¬f 16 → ¬f 24 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n30 n31 n32 n64 n96 n160 => lowFive 31 15 23 29 30 63 27 (by decide +kernel) n32 n96 n160 n16 n24 n30 n31 n64
    have p1846 : (¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 64 → ¬f 96 → ¬f 160 → False):= fun n24 n28 n30 n31 n32 n64 n96 n160 => lowFive 31 23 27 29 30 63 15 (by decide +kernel) n32 n96 n160 n24 n28 n30 n31 n64
    have p1847 : (¬f 16 → ¬f 24 → ¬f 28 → ¬f 30 → ¬f 31 → f 32 → ¬f 96 → ¬f 160 → False):= fun n16 n24 n28 n30 n31 n32 n96 n160 => lowFive 31 15 23 27 29 30 63 (by decide +kernel) n32 n96 n160 n16 n24 n28 n30 n31
    have p1853 : (f 136 → f 160 → False):= exclude 7 31 (by decide +kernel)
    have p1861 : (f 151 → f 160 → False):= exclude 22 31 (by decide +kernel)
    have p1862 : (f 154 → f 160 → False):= exclude 25 31 (by decide +kernel)
    have p1863 : (f 155 → f 160 → False):= exclude 26 31 (by decide +kernel)
    have p1954 : (f 34 → f 36 → f 38 → f 50 → False):= fun t34 t36 t38 t50 => upper 34 36 38 50 (by decide) t34 t36 t38 t50
    have p1955 : (f 2 → f 34 → f 36 → f 38 → False):= fun t2 t34 t36 t38 => upper 34 2 36 38 (by decide) t34 t2 t36 t38
    have p1964 : (f 2 → f 34 → f 38 → f 42 → False):= fun t2 t34 t38 t42 => upper 34 2 38 42 (by decide) t34 t2 t38 t42
    have p2013 : (f 3 → f 35 → f 36 → f 39 → False):= fun t3 t35 t36 t39 => upper 35 3 36 39 (by decide) t35 t3 t36 t39
    have p2015 : (f 35 → f 36 → f 43 → f 51 → False):= fun t35 t36 t43 t51 => upper 35 36 43 51 (by decide) t35 t36 t43 t51
    have p2112 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n35 n36 n44 n52 n100 n164 => lowFive 35 3 33 34 43 51 39 (by decide +kernel) n36 n100 n164 n4 n34 n35 n44 n52
    have p2113 : (¬f 4 → ¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n4 n34 n35 n36 n40 n52 n100 n164 => lowFive 35 3 33 34 39 51 43 (by decide +kernel) n36 n100 n164 n4 n34 n35 n40 n52
    have p2115 : (¬f 34 → ¬f 35 → f 36 → ¬f 40 → ¬f 44 → ¬f 52 → ¬f 100 → ¬f 164 → False):= fun n34 n35 n36 n40 n44 n52 n100 n164 => lowFive 35 33 34 39 43 51 3 (by decide +kernel) n36 n100 n164 n34 n35 n40 n44 n52
    have p2134 : (f 151 → f 164 → False):= exclude 22 35 (by decide +kernel)
    have p2136 : (f 155 → f 164 → False):= exclude 26 35 (by decide +kernel)
    have p2141 : (f 37 → f 38 → f 39 → f 45 → False):= fun t37 t38 t39 t45 => upper 37 38 39 45 (by decide) t37 t38 t39 t45
    have p2142 : (f 37 → f 38 → f 39 → f 53 → False):= fun t37 t38 t39 t53 => upper 37 38 39 53 (by decide) t37 t38 t39 t53
    have p2215 : (f 34 → f 37 → f 38 → f 46 → False):= fun t34 t37 t38 t46 => upper 38 34 37 46 (by decide) t38 t34 t37 t46
    have p2247 : (¬f 6 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 54 → ¬f 102 → ¬f 166 → False):= fun n6 n37 n38 n40 n46 n54 n102 n166 => lowFive 37 5 36 39 45 53 33 (by decide +kernel) n38 n102 n166 n6 n37 n40 n46 n54
    have p2249 : (¬f 6 → ¬f 34 → ¬f 37 → f 38 → ¬f 40 → ¬f 46 → ¬f 102 → ¬f 166 → False):= fun n6 n34 n37 n38 n40 n46 n102 n166 => lowFive 37 5 33 36 39 45 53 (by decide +kernel) n38 n102 n166 n6 n34 n37 n40 n46
    have p2269 : (f 151 → f 166 → False):= exclude 22 37 (by decide +kernel)
    have p2313 : (¬f 7 → ¬f 37 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 103 → ¬f 167 → False):= fun n7 n37 n39 n40 n47 n55 n103 n167 => lowFive 38 6 36 39 46 54 34 (by decide +kernel) n39 n103 n167 n7 n37 n40 n47 n55
    have p2317 : (¬f 7 → ¬f 35 → ¬f 37 → f 39 → ¬f 40 → ¬f 47 → ¬f 55 → ¬f 167 → False):= fun n7 n35 n37 n39 n40 n47 n55 n167 => lowSix 38 6 34 36 39 46 54 (by decide +kernel) n39 n167 n7 n35 n37 n40 n47 n55
    have p2342 : (f 166 → f 167 → False):= exclude 37 38 (by decide +kernel)
    have p2346 : (f 38 → f 39 → f 40 → False):= fun t38 t39 t40 => upper 40 8 38 39 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t39
    have p2350 : (f 36 → f 39 → f 40 → False):= fun t36 t39 t40 => upper 40 8 36 39 (by decide) t40 (basePin 7 (by simp) (by decide)) t36 t39
    have p2355 : (f 39 → f 40 → f 56 → False):= fun t39 t40 t56 => upper 40 8 39 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t39 t56
    have p2363 : (f 38 → f 40 → f 48 → False):= fun t38 t40 t48 => upper 40 8 38 48 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t48
    have p2365 : (f 38 → f 40 → f 56 → False):= fun t38 t40 t56 => upper 40 8 38 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t38 t56
    have p2374 : (f 40 → f 48 → f 56 → False):= fun t40 t48 t56 => upper 40 8 48 56 (by decide) t40 (basePin 7 (by simp) (by decide)) t48 t56
    have p2443 : (¬f 9 → ¬f 33 → f 41 → ¬f 42 → ¬f 45 → ¬f 57 → ¬f 105 → ¬f 169 → False):= fun n9 n33 n41 n42 n45 n57 n105 n169 => lowFive 40 8 32 41 44 56 42 (by decide +kernel) n41 n105 n169 n9 n33 n42 n45 n57
    have p2510 : (f 10 → f 34 → f 42 → f 58 → False):= fun t10 t34 t42 t58 => upper 42 10 34 58 (by decide) t42 t10 t34 t58
    have p2519 : (¬f 34 → ¬f 41 → f 42 → ¬f 44 → ¬f 46 → ¬f 58 → ¬f 106 → ¬f 170 → False):= fun n34 n41 n42 n44 n46 n58 n106 n170 => lowFive 41 33 40 43 45 57 9 (by decide +kernel) n42 n106 n170 n34 n41 n44 n46 n58
    have p2542 : (f 160 → f 170 → False):= exclude 31 41 (by decide +kernel)
    have p2560 : (f 43 → f 44 → f 59 → f 107 → False):= fun t43 t44 t59 t107 => upper 43 44 59 107 (by decide) t43 t44 t59 t107
    have p2566 : (f 35 → f 41 → f 43 → f 59 → False):= fun t35 t41 t43 t59 => upper 43 35 41 59 (by decide) t43 t35 t41 t59
    have p2578 : (f 11 → f 35 → f 43 → f 59 → False):= fun t11 t35 t43 t59 => upper 43 11 35 59 (by decide) t43 t11 t35 t59
    have p2583 : (¬f 11 → ¬f 35 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n35 n43 n44 n47 n59 n107 n171 => lowFive 42 10 34 43 46 58 40 (by decide +kernel) n43 n107 n171 n11 n35 n44 n47 n59
    have p2585 : (¬f 11 → ¬f 41 → f 43 → ¬f 44 → ¬f 47 → ¬f 59 → ¬f 107 → ¬f 171 → False):= fun n11 n41 n43 n44 n47 n59 n107 n171 => lowFive 42 10 40 43 46 58 34 (by decide +kernel) n43 n107 n171 n11 n41 n44 n47 n59
    have p2608 : (f 155 → f 171 → False):= exclude 26 42 (by decide +kernel)
    have p2617 : (f 36 → f 42 → f 43 → f 44 → False):= fun t36 t42 t43 t44 => upper 44 36 42 43 (by decide) t44 t36 t42 t43
    have p2621 : (f 36 → f 43 → f 44 → f 48 → False):= fun t36 t43 t44 t48 => upper 44 36 43 48 (by decide) t44 t36 t43 t48
    have p2623 : (f 12 → f 43 → f 44 → f 48 → False):= fun t12 t43 t44 t48 => upper 44 12 43 48 (by decide) t44 t12 t43 t48
    have p2626 : (f 12 → f 36 → f 43 → f 44 → False):= fun t12 t36 t43 t44 => upper 44 12 36 43 (by decide) t44 t12 t36 t43
    have p2633 : (f 12 → f 42 → f 44 → f 48 → False):= fun t12 t42 t44 t48 => upper 44 12 42 48 (by decide) t44 t12 t42 t48
    have p2638 : (f 12 → f 42 → f 44 → f 60 → False):= fun t12 t42 t44 t60 => upper 44 12 42 60 (by decide) t44 t12 t42 t60
    have p2642 : (f 12 → f 36 → f 44 → f 48 → False):= fun t12 t36 t44 t48 => upper 44 12 36 48 (by decide) t44 t12 t36 t48
    have p2644 : (f 12 → f 44 → f 48 → f 60 → False):= fun t12 t44 t48 t60 => upper 44 12 48 60 (by decide) t44 t12 t48 t60
    have p2647 : (f 12 → f 36 → f 44 → f 60 → False):= fun t12 t36 t44 t60 => upper 44 12 36 60 (by decide) t44 t12 t36 t60
    have p2694 : (f 45 → f 46 → f 61 → False):= fun t45 t46 t61 => upper 45 13 46 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t46 t61
    have p2713 : (f 37 → f 45 → f 61 → False):= fun t37 t45 t61 => upper 45 13 37 61 (by decide) t45 (basePin 12 (by simp) (by decide)) t37 t61
    have p2758 : (f 42 → f 45 → f 46 → f 62 → False):= fun t42 t45 t46 t62 => upper 46 42 45 62 (by decide) t46 t42 t45 t62
    have p2768 : (f 42 → f 46 → f 48 → f 62 → False):= fun t42 t46 t48 t62 => upper 46 42 48 62 (by decide) t46 t42 t48 t62
    have p2771 : (f 38 → f 46 → f 48 → f 62 → False):= fun t38 t46 t48 t62 => upper 46 38 48 62 (by decide) t46 t38 t48 t62
    have p2773 : (f 38 → f 46 → f 48 → f 110 → False):= fun t38 t46 t48 t110 => upper 46 38 48 110 (by decide) t46 t38 t48 t110
    have p2775 : (f 46 → f 48 → f 62 → f 110 → False):= fun t46 t48 t62 t110 => upper 46 48 62 110 (by decide) t46 t48 t62 t110
    have p2780 : (f 14 → f 42 → f 46 → f 62 → False):= fun t14 t42 t46 t62 => upper 46 14 42 62 (by decide) t46 t14 t42 t62
    have p2781 : (f 42 → f 46 → f 62 → f 110 → False):= fun t42 t46 t62 t110 => upper 46 42 62 110 (by decide) t46 t42 t62 t110
    have p2783 : (f 14 → f 38 → f 46 → f 62 → False):= fun t14 t38 t46 t62 => upper 46 14 38 62 (by decide) t46 t14 t38 t62
    have p2784 : (f 38 → f 46 → f 62 → f 110 → False):= fun t38 t46 t62 t110 => upper 46 38 62 110 (by decide) t46 t38 t62 t110
    have p2791 : (¬f 14 → ¬f 38 → ¬f 42 → ¬f 45 → f 46 → ¬f 48 → ¬f 110 → ¬f 174 → False):= fun n14 n38 n42 n45 n46 n48 n110 n174 => lowFive 45 13 37 41 44 47 61 (by decide +kernel) n46 n110 n174 n14 n38 n42 n45 n48
    have p2803 : (f 141 → f 174 → False):= exclude 12 45 (by decide +kernel)
    have p2847 : (f 15 → f 43 → f 47 → f 63 → False):= fun t15 t43 t47 t63 => upper 47 15 43 63 (by decide) t47 t15 t43 t63
    have p2891 : (f 46 → f 47 → f 48 → f 112 → False):= fun t46 t47 t48 t112 => upper 48 46 47 112 (by decide) t48 t46 t47 t112
    have p2911 : (f 16 → f 46 → f 48 → f 112 → False):= fun t16 t46 t48 t112 => upper 48 16 46 112 (by decide) t48 t16 t46 t112
    have p2939 : (f 148 → f 176 → False):= exclude 19 47 (by decide +kernel)
    have p2945 : (f 160 → f 176 → False):= exclude 31 47 (by decide +kernel)
    have p2950 : (f 170 → f 176 → False):= exclude 41 47 (by decide +kernel)
    have p3011 : (f 141 → f 177 → False):= exclude 12 48 (by decide +kernel)
    have p3025 : (f 169 → f 177 → False):= exclude 40 48 (by decide +kernel)
    have p3137 : (¬f 19 → ¬f 35 → f 51 → ¬f 52 → ¬f 55 → ¬f 59 → ¬f 115 → ¬f 179 → False):= fun n19 n35 n51 n52 n55 n59 n115 n179 => lowFive 50 18 34 51 54 58 48 (by decide +kernel) n51 n115 n179 n19 n35 n52 n55 n59
    have p3180 : (f 36 → f 51 → f 52 → f 56 → False):= fun t36 t51 t52 t56 => upper 52 36 51 56 (by decide) t52 t36 t51 t56
    have p3186 : (f 20 → f 36 → f 51 → f 52 → False):= fun t20 t36 t51 t52 => upper 52 20 36 51 (by decide) t52 t20 t36 t51
    have p3190 : (f 36 → f 50 → f 52 → f 56 → False):= fun t36 t50 t52 t56 => upper 52 36 50 56 (by decide) t52 t36 t50 t56
    have p3196 : (f 20 → f 36 → f 50 → f 52 → False):= fun t20 t36 t50 t52 => upper 52 20 36 50 (by decide) t52 t20 t36 t50
    have p3208 : (f 20 → f 36 → f 52 → f 116 → False):= fun t20 t36 t52 t116 => upper 52 20 36 116 (by decide) t52 t20 t36 t116
    have p3244 : (f 53 → f 54 → f 55 → False):= fun t53 t54 t55 => upper 53 49 54 55 (by decide) t53 (basePin 48 (by simp) (by decide)) t54 t55
    have p3269 : (f 37 → f 53 → f 61 → False):= fun t37 t53 t61 => upper 53 37 49 61 (by decide) t53 t37 (basePin 48 (by simp) (by decide)) t61
    have p3270 : (f 21 → f 53 → f 61 → False):= fun t21 t53 t61 => upper 53 21 49 61 (by decide) t53 t21 (basePin 48 (by simp) (by decide)) t61
    have p3319 : (f 53 → f 54 → f 56 → f 62 → False):= fun t53 t54 t56 t62 => upper 54 53 56 62 (by decide) t54 t53 t56 t62
    have p3328 : (f 22 → f 53 → f 54 → f 62 → False):= fun t22 t53 t54 t62 => upper 54 22 53 62 (by decide) t54 t22 t53 t62
    have p3330 : (f 22 → f 38 → f 53 → f 54 → False):= fun t22 t38 t53 t54 => upper 54 22 38 53 (by decide) t54 t22 t38 t53
    have p3337 : (f 38 → f 54 → f 56 → f 62 → False):= fun t38 t54 t56 t62 => upper 54 38 56 62 (by decide) t54 t38 t56 t62
    have p3338 : (f 22 → f 54 → f 56 → f 62 → False):= fun t22 t54 t56 t62 => upper 54 22 56 62 (by decide) t54 t22 t56 t62
    have p3339 : (f 54 → f 56 → f 62 → f 118 → False):= fun t54 t56 t62 t118 => upper 54 56 62 118 (by decide) t54 t56 t62 t118
    have p3341 : (f 38 → f 54 → f 56 → f 118 → False):= fun t38 t54 t56 t118 => upper 54 38 56 118 (by decide) t54 t38 t56 t118
    have p3349 : (f 22 → f 38 → f 54 → f 62 → False):= fun t22 t38 t54 t62 => upper 54 22 38 62 (by decide) t54 t22 t38 t62
    have p3350 : (f 38 → f 54 → f 62 → f 118 → False):= fun t38 t54 t62 t118 => upper 54 38 62 118 (by decide) t54 t38 t62 t118
    have p3352 : (f 22 → f 38 → f 54 → f 118 → False):= fun t22 t38 t54 t118 => upper 54 22 38 118 (by decide) t54 t22 t38 t118
    have p3360 : (f 54 → f 56 → f 62 → f 64 → False):= square 54 56 62 64 (by unfold near; decide)
    have p3401 : (f 23 → f 39 → f 55 → f 56 → False):= fun t23 t39 t55 t56 => upper 55 23 39 56 (by decide) t55 t23 t39 t56
    have p3403 : (f 23 → f 55 → f 56 → f 119 → False):= fun t23 t55 t56 t119 => upper 55 23 56 119 (by decide) t55 t23 t56 t119
    have p3432 : (f 55 → f 56 → f 119 → f 120 → False):= square 55 56 119 120 (by unfold near; decide)
    have p3496 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 54 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n54 n56 n64 n120 n184 => lowFive 55 23 39 51 53 63 54 (by decide +kernel) n56 n120 n184 n24 n40 n52 n54 n64
    have p3497 : (¬f 24 → ¬f 40 → ¬f 52 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n52 n55 n56 n64 n120 n184 => lowFive 55 23 39 51 54 63 53 (by decide +kernel) n56 n120 n184 n24 n40 n52 n55 n64
    have p3498 : (¬f 24 → ¬f 40 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n40 n54 n55 n56 n64 n120 n184 => lowFive 55 23 39 53 54 63 51 (by decide +kernel) n56 n120 n184 n24 n40 n54 n55 n64
    have p3500 : (¬f 24 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n24 n52 n54 n55 n56 n64 n120 n184 => lowFive 55 23 51 53 54 63 39 (by decide +kernel) n56 n120 n184 n24 n52 n54 n55 n64
    have p3501 : (¬f 40 → ¬f 52 → ¬f 54 → ¬f 55 → f 56 → ¬f 64 → ¬f 120 → ¬f 184 → False):= fun n40 n52 n54 n55 n56 n64 n120 n184 => lowFive 55 39 51 53 54 63 23 (by decide +kernel) n56 n120 n184 n40 n52 n54 n55 n64
    have p3507 : (f 136 → f 184 → False):= exclude 7 55 (by decide +kernel)
    have p3510 : (f 142 → f 184 → False):= exclude 13 55 (by decide +kernel)
    have p3511 : (f 143 → f 184 → False):= exclude 14 55 (by decide +kernel)
    have p3513 : (f 148 → f 184 → False):= exclude 19 55 (by decide +kernel)
    have p3515 : (f 151 → f 184 → False):= exclude 22 55 (by decide +kernel)
    have p3516 : (f 154 → f 184 → False):= exclude 25 55 (by decide +kernel)
    have p3517 : (f 155 → f 184 → False):= exclude 26 55 (by decide +kernel)
    have p3519 : (f 160 → f 184 → False):= exclude 31 55 (by decide +kernel)
    have p3523 : (f 167 → f 184 → False):= exclude 38 55 (by decide +kernel)
    have p3524 : (f 170 → f 184 → False):= exclude 41 55 (by decide +kernel)
    have p3525 : (f 171 → f 184 → False):= exclude 42 55 (by decide +kernel)
    have p3527 : (f 176 → f 184 → False):= exclude 47 55 (by decide +kernel)
    have p3529 : (f 179 → f 184 → False):= exclude 50 55 (by decide +kernel)
    have p3536 : (f 57 → f 58 → f 61 → False):= fun t57 t58 t61 => upper 57 49 58 61 (by decide) t57 (basePin 48 (by simp) (by decide)) t58 t61
    have p3613 : (f 42 → f 57 → f 58 → f 62 → False):= fun t42 t57 t58 t62 => upper 58 42 57 62 (by decide) t58 t42 t57 t62
    have p3614 : (f 26 → f 57 → f 58 → f 62 → False):= fun t26 t57 t58 t62 => upper 58 26 57 62 (by decide) t58 t26 t57 t62
    have p3623 : (f 42 → f 58 → f 60 → f 62 → False):= fun t42 t58 t60 t62 => upper 58 42 60 62 (by decide) t58 t42 t60 t62
    have p3624 : (f 26 → f 58 → f 60 → f 62 → False):= fun t26 t58 t60 t62 => upper 58 26 60 62 (by decide) t58 t26 t60 t62
    have p3631 : (f 26 → f 58 → f 60 → f 122 → False):= fun t26 t58 t60 t122 => upper 58 26 60 122 (by decide) t58 t26 t60 t122
    have p3632 : (f 42 → f 50 → f 58 → f 62 → False):= fun t42 t50 t58 t62 => upper 58 42 50 62 (by decide) t58 t42 t50 t62
    have p3633 : (f 26 → f 50 → f 58 → f 62 → False):= fun t26 t50 t58 t62 => upper 58 26 50 62 (by decide) t58 t26 t50 t62
    have p3636 : (f 42 → f 58 → f 62 → f 122 → False):= fun t42 t58 t62 t122 => upper 58 42 62 122 (by decide) t58 t42 t62 t122
    have p3637 : (f 26 → f 58 → f 62 → f 122 → False):= fun t26 t58 t62 t122 => upper 58 26 62 122 (by decide) t58 t26 t62 t122
    have p3644 : (¬f 26 → ¬f 42 → ¬f 50 → ¬f 57 → f 58 → ¬f 60 → ¬f 122 → ¬f 186 → False):= fun n26 n42 n50 n57 n58 n60 n122 n186 => lowFive 57 25 41 49 56 59 61 (by decide +kernel) n58 n122 n186 n26 n42 n50 n57 n60
    have p3652 : (f 129 → f 186 → False):= exclude 0 57 (by decide +kernel)
    have p3687 : (f 27 → f 59 → f 60 → f 63 → False):= fun t27 t59 t60 t63 => upper 59 27 60 63 (by decide) t59 t27 t60 t63
    have p3688 : (f 59 → f 60 → f 63 → f 123 → False):= fun t59 t60 t63 t123 => upper 59 60 63 123 (by decide) t59 t60 t63 t123
    have p3692 : (f 27 → f 43 → f 59 → f 60 → False):= fun t27 t43 t59 t60 => upper 59 27 43 60 (by decide) t59 t27 t43 t60
    have p3694 : (f 27 → f 59 → f 60 → f 123 → False):= fun t27 t59 t60 t123 => upper 59 27 60 123 (by decide) t59 t27 t60 t123
    have p3697 : (f 27 → f 57 → f 59 → f 63 → False):= fun t27 t57 t59 t63 => upper 59 27 57 63 (by decide) t59 t27 t57 t63
    have p3705 : (f 43 → f 51 → f 59 → f 63 → False):= fun t43 t51 t59 t63 => upper 59 43 51 63 (by decide) t59 t43 t51 t63
    have p3706 : (f 27 → f 51 → f 59 → f 63 → False):= fun t27 t51 t59 t63 => upper 59 27 51 63 (by decide) t59 t27 t51 t63
    have p3708 : (f 27 → f 43 → f 59 → f 63 → False):= fun t27 t43 t59 t63 => upper 59 27 43 63 (by decide) t59 t27 t43 t63
    have p3795 : (¬f 28 → ¬f 44 → ¬f 52 → ¬f 58 → ¬f 59 → f 60 → ¬f 64 → ¬f 188 → False):= fun n28 n44 n52 n58 n59 n60 n64 n188 => lowSix 59 27 43 51 57 58 63 (by decide +kernel) n60 n188 n28 n44 n52 n58 n59 n64
    have p3802 : (f 140 → f 188 → False):= exclude 11 59 (by decide +kernel)
    have p3824 : (f 184 → f 188 → False):= exclude 55 59 (by decide +kernel)
    have p3826 : (f 57 → f 61 → f 62 → f 63 → False):= fun t57 t61 t62 t63 => upper 61 57 62 63 (by decide) t61 t57 t62 t63
    have p3827 : (f 53 → f 61 → f 62 → f 63 → False):= fun t53 t61 t62 t63 => upper 61 53 62 63 (by decide) t61 t53 t62 t63
    have p3828 : (f 45 → f 61 → f 62 → f 63 → False):= fun t45 t61 t62 t63 => upper 61 45 62 63 (by decide) t61 t45 t62 t63
    have p3829 : (f 29 → f 61 → f 62 → f 63 → False):= fun t29 t61 t62 t63 => upper 61 29 62 63 (by decide) t61 t29 t62 t63
    have p3908 : (f 30 → f 58 → f 61 → f 62 → False):= fun t30 t58 t61 t62 => upper 62 30 58 61 (by decide) t62 t30 t58 t61
    have p3936 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 58 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n58 n62 n64 n126 n190 => lowFive 61 29 45 53 57 63 60 (by decide +kernel) n62 n126 n190 n30 n46 n54 n58 n64
    have p3938 : (¬f 30 → ¬f 46 → ¬f 54 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n54 n61 n62 n64 n126 n190 => lowFive 61 29 45 53 60 63 57 (by decide +kernel) n62 n126 n190 n30 n46 n54 n61 n64
    have p3939 : (¬f 30 → ¬f 46 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n46 n58 n61 n62 n64 n126 n190 => lowFive 61 29 45 57 60 63 53 (by decide +kernel) n62 n126 n190 n30 n46 n58 n61 n64
    have p3940 : (¬f 30 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n30 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 29 53 57 60 63 45 (by decide +kernel) n62 n126 n190 n30 n54 n58 n61 n64
    have p3941 : (¬f 46 → ¬f 54 → ¬f 58 → ¬f 61 → f 62 → ¬f 64 → ¬f 126 → ¬f 190 → False):= fun n46 n54 n58 n61 n62 n64 n126 n190 => lowFive 61 45 53 57 60 63 29 (by decide +kernel) n62 n126 n190 n46 n54 n58 n61 n64
    have p3949 : (f 140 → f 190 → False):= exclude 11 61 (by decide +kernel)
    have p3959 : (f 160 → f 190 → False):= exclude 31 61 (by decide +kernel)
    have p3961 : (f 164 → f 190 → False):= exclude 35 61 (by decide +kernel)
    have p3971 : (f 184 → f 190 → False):= exclude 55 61 (by decide +kernel)
    have p3991 : (f 31 → f 59 → f 61 → f 63 → False):= fun t31 t59 t61 t63 => upper 63 31 59 61 (by decide) t63 t31 t59 t61
    have p3996 : (f 31 → f 47 → f 61 → f 63 → False):= fun t31 t47 t61 t63 => upper 63 31 47 61 (by decide) t63 t31 t47 t61
    have p4012 : (¬f 31 → ¬f 47 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n31 n47 n59 n61 n63 n64 n127 n191 => lowFive 62 30 46 58 60 63 54 (by decide +kernel) n63 n127 n191 n31 n47 n59 n61 n64
    have p4014 : (¬f 47 → ¬f 55 → ¬f 59 → ¬f 61 → f 63 → ¬f 64 → ¬f 127 → ¬f 191 → False):= fun n47 n55 n59 n61 n63 n64 n127 n191 => lowFive 62 46 54 58 60 63 30 (by decide +kernel) n63 n127 n191 n47 n55 n59 n61 n64
    have p4044 : (f 184 → f 191 → False):= exclude 55 62 (by decide +kernel)
    have p4047 : (f 190 → f 191 → False):= exclude 61 62 (by decide +kernel)
    have p4048 : (f 60 → f 62 → f 63 → f 64 → False):= fun t60 t62 t63 t64 => upper 64 60 62 63 (by decide) t64 t60 t62 t63
    have p4053 : (f 56 → f 60 → f 63 → f 64 → False):= fun t56 t60 t63 t64 => upper 64 56 60 63 (by decide) t64 t56 t60 t63
    have p4054 : (f 48 → f 60 → f 63 → f 64 → False):= fun t48 t60 t63 t64 => upper 64 48 60 63 (by decide) t64 t48 t60 t63
    have p4063 : (f 56 → f 60 → f 62 → f 64 → False):= fun t56 t60 t62 t64 => upper 64 56 60 62 (by decide) t64 t56 t60 t62
    have p4065 : (f 32 → f 60 → f 62 → f 64 → False):= fun t32 t60 t62 t64 => upper 64 32 60 62 (by decide) t64 t32 t60 t62
    have p4067 : (f 48 → f 56 → f 62 → f 64 → False):= fun t48 t56 t62 t64 => upper 64 48 56 62 (by decide) t64 t48 t56 t62
    have p4070 : (f 32 → f 48 → f 62 → f 64 → False):= fun t32 t48 t62 t64 => upper 64 32 48 62 (by decide) t64 t32 t48 t62
    have p4073 : (f 48 → f 56 → f 60 → f 64 → False):= fun t48 t56 t60 t64 => upper 64 48 56 60 (by decide) t64 t48 t56 t60
    have p4074 : (f 32 → f 56 → f 60 → f 64 → False):= fun t32 t56 t60 t64 => upper 64 32 56 60 (by decide) t64 t32 t56 t60
    have p4079 : (f 32 → f 48 → f 56 → f 64 → False):= fun t32 t48 t56 t64 => upper 64 32 48 56 (by decide) t64 t32 t48 t56
    have p4088 : (¬f 48 → ¬f 56 → ¬f 60 → ¬f 62 → ¬f 63 → f 64 → ¬f 128 → ¬f 192 → False):= fun n48 n56 n60 n62 n63 n64 n128 n192 => lowFive 63 47 55 59 61 62 31 (by decide +kernel) n64 n128 n192 n48 n56 n60 n62 n63
    have p4090 : (f 129 → f 192 → False):= exclude 0 63 (by decide +kernel)
    have p4491 : (f 71 → f 88 → False):= fun t71 t88 => upper 72 8 71 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t71 t88
    have p4501 : (f 70 → f 88 → False):= fun t70 t88 => upper 72 8 70 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t70 t88
    have p4507 : (f 68 → f 88 → False):= fun t68 t88 => upper 72 8 68 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t68 t88
    have p4510 : (f 80 → f 88 → False):= fun t80 t88 => upper 72 8 80 88 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t80 t88
    have p4512 : (f 88 → f 104 → False):= fun t88 t104 => upper 72 8 88 104 (by decide) (alt 7 (by simp) (by decide)) (basePin 7 (by simp) (by decide)) t88 t104
    have p4591 : (f 74 → f 76 → f 78 → f 90 → False):= fun t74 t76 t78 t90 => upper 74 76 78 90 (by decide) t74 t76 t78 t90
    have p4592 : (f 74 → f 76 → f 78 → f 106 → False):= fun t74 t76 t78 t106 => upper 74 76 78 106 (by decide) t74 t76 t78 t106
    have p4597 : (f 74 → f 76 → f 90 → f 106 → False):= fun t74 t76 t90 t106 => upper 74 76 90 106 (by decide) t74 t76 t90 t106
    have p4599 : (f 10 → f 74 → f 76 → f 106 → False):= fun t10 t74 t76 t106 => upper 74 10 76 106 (by decide) t74 t10 t76 t106
    have p4609 : (f 10 → f 74 → f 90 → f 106 → False):= fun t10 t74 t90 t106 => upper 74 10 90 106 (by decide) t74 t10 t90 t106
    have p4622 : (f 74 → f 90 → f 106 → f 122 → False):= square 74 90 106 122 (by unfold near; decide)
    have p4629 : (f 75 → f 76 → f 79 → f 91 → False):= fun t75 t76 t79 t91 => upper 75 76 79 91 (by decide) t75 t76 t79 t91
    have p4652 : (f 11 → f 75 → f 79 → f 91 → False):= fun t11 t75 t79 t91 => upper 75 11 79 91 (by decide) t75 t11 t79 t91
    have p4653 : (f 11 → f 75 → f 79 → f 107 → False):= fun t11 t75 t79 t107 => upper 75 11 79 107 (by decide) t75 t11 t79 t107
    have p4657 : (f 11 → f 75 → f 91 → f 107 → False):= fun t11 t75 t91 t107 => upper 75 11 91 107 (by decide) t75 t11 t91 t107
    have p4662 : (¬f 11 → ¬f 67 → ¬f 73 → f 75 → ¬f 76 → ¬f 79 → ¬f 107 → False):= fun n11 n67 n73 n75 n76 n79 n107 => sideFive 10 2 8 11 14 42 26 (by decide +kernel) n75 n11 n67 n73 n76 n79 n107
    have p4667 : (f 75 → f 76 → f 107 → f 108 → False):= square 75 76 107 108 (by unfold near; decide)
    have p4675 : (f 12 → f 74 → f 75 → f 76 → False):= fun t12 t74 t75 t76 => upper 76 12 74 75 (by decide) t76 t12 t74 t75
    have p4684 : (f 12 → f 75 → f 76 → f 92 → False):= fun t12 t75 t76 t92 => upper 76 12 75 92 (by decide) t76 t12 t75 t92
    have p4694 : (f 12 → f 74 → f 76 → f 92 → False):= fun t12 t74 t76 t92 => upper 76 12 74 92 (by decide) t76 t12 t74 t92
    have p4715 : (f 76 → f 92 → f 108 → f 124 → False):= square 76 92 108 124 (by unfold near; decide)
    have p4730 : (f 78 → f 109 → False):= fun t78 t109 => upper 77 13 78 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t78 t109
    have p4740 : (f 79 → f 109 → False):= fun t79 t109 => upper 77 13 79 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t79 t109
    have p4750 : (f 93 → f 109 → False):= fun t93 t109 => upper 77 13 93 109 (by decide) (alt 12 (by simp) (by decide)) (basePin 12 (by simp) (by decide)) t93 t109
    have p4826 : (f 75 → f 79 → f 111 → False):= fun t75 t79 t111 => upper 79 75 77 111 (by decide) t79 t75 (alt 12 (by simp) (by decide)) t111
    have p4976 : (f 18 → f 82 → f 86 → f 90 → False):= fun t18 t82 t86 t90 => upper 82 18 86 90 (by decide) t82 t18 t86 t90
    have p4987 : (¬f 18 → ¬f 66 → ¬f 81 → f 82 → ¬f 84 → ¬f 86 → ¬f 114 → False):= fun n18 n66 n81 n82 n84 n86 n114 => sideFive 17 1 16 19 21 49 25 (by decide +kernel) n82 n18 n66 n81 n84 n86 n114
    have p5024 : (f 19 → f 83 → f 87 → f 91 → False):= fun t19 t83 t87 t91 => upper 83 19 87 91 (by decide) t83 t19 t87 t91
    have p5035 : (¬f 19 → ¬f 67 → ¬f 81 → f 83 → ¬f 84 → ¬f 87 → ¬f 115 → False):= fun n19 n67 n81 n83 n84 n87 n115 => sideFive 18 2 16 19 22 50 26 (by decide +kernel) n83 n19 n67 n81 n84 n87 n115
    have p5059 : (f 20 → f 83 → f 84 → f 116 → False):= fun t20 t83 t84 t116 => upper 84 20 83 116 (by decide) t84 t20 t83 t116
    have p5082 : (¬f 20 → ¬f 68 → ¬f 82 → ¬f 83 → f 84 → ¬f 92 → ¬f 116 → False):= fun n20 n68 n82 n83 n84 n92 n116 => sideFive 19 3 17 18 27 51 23 (by decide +kernel) n84 n20 n68 n82 n83 n92 n116
    have p5162 : (f 22 → f 86 → f 88 → f 118 → False):= fun t22 t86 t88 t118 => upper 86 22 88 118 (by decide) t86 t22 t88 t118
    have p5230 : (f 86 → f 87 → f 88 → False):= fun t86 t87 t88 => upper 88 72 86 87 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t87
    have p5234 : (f 84 → f 87 → f 88 → False):= fun t84 t87 t88 => upper 88 72 84 87 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t87
    have p5237 : (f 87 → f 88 → f 96 → False):= fun t87 t88 t96 => upper 88 72 87 96 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t96
    have p5240 : (f 87 → f 88 → f 120 → False):= fun t87 t88 t120 => upper 88 72 87 120 (by decide) t88 (alt 7 (by simp) (by decide)) t87 t120
    have p5244 : (f 84 → f 86 → f 88 → False):= fun t84 t86 t88 => upper 88 72 84 86 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t86
    have p5247 : (f 86 → f 88 → f 96 → False):= fun t86 t88 t96 => upper 88 72 86 96 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t96
    have p5250 : (f 86 → f 88 → f 120 → False):= fun t86 t88 t120 => upper 88 72 86 120 (by decide) t88 (alt 7 (by simp) (by decide)) t86 t120
    have p5253 : (f 84 → f 88 → f 96 → False):= fun t84 t88 t96 => upper 88 72 84 96 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t96
    have p5256 : (f 84 → f 88 → f 120 → False):= fun t84 t88 t120 => upper 88 72 84 120 (by decide) t88 (alt 7 (by simp) (by decide)) t84 t120
    have p5259 : (f 88 → f 96 → f 120 → False):= fun t88 t96 t120 => upper 88 72 96 120 (by decide) t88 (alt 7 (by simp) (by decide)) t96 t120
    have p5289 : (f 25 → f 89 → f 91 → f 93 → False):= fun t25 t89 t91 t93 => upper 89 25 91 93 (by decide) t89 t25 t91 t93
    have p5313 : (f 89 → f 90 → f 91 → f 92 → False):= square 89 90 91 92 (by unfold near; decide)
    have p5325 : (f 74 → f 89 → f 90 → f 94 → False):= fun t74 t89 t90 t94 => upper 90 74 89 94 (by decide) t90 t74 t89 t94
    have p5354 : (¬f 26 → ¬f 74 → ¬f 82 → f 90 → ¬f 92 → ¬f 94 → ¬f 122 → False):= fun n26 n74 n82 n90 n92 n94 n122 => sideFive 25 9 17 27 29 57 24 (by decide +kernel) n90 n26 n74 n82 n92 n94 n122
    have p5355 : (¬f 26 → ¬f 74 → ¬f 82 → ¬f 89 → f 90 → ¬f 94 → ¬f 122 → False):= fun n26 n74 n82 n89 n90 n94 n122 => sideFive 25 9 17 24 29 57 27 (by decide +kernel) n90 n26 n74 n82 n89 n94 n122
    have p5359 : (¬f 26 → ¬f 74 → ¬f 82 → ¬f 89 → f 90 → ¬f 92 → ¬f 94 → False):= fun n26 n74 n82 n89 n90 n92 n94 => sideFive 25 9 17 24 27 29 57 (by decide +kernel) n90 n26 n74 n82 n89 n92 n94
    have p5377 : (f 27 → f 75 → f 91 → f 92 → False):= fun t27 t75 t91 t92 => upper 91 27 75 92 (by decide) t91 t27 t75 t92
    have p5396 : (f 27 → f 75 → f 83 → f 91 → False):= fun t27 t75 t83 t91 => upper 91 27 75 83 (by decide) t91 t27 t75 t83
    have p5400 : (¬f 27 → ¬f 75 → ¬f 83 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False):= fun n27 n75 n83 n91 n92 n95 n123 => sideFive 26 10 18 27 30 58 24 (by decide +kernel) n91 n27 n75 n83 n92 n95 n123
    have p5403 : (¬f 27 → ¬f 83 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → ¬f 123 → False):= fun n27 n83 n89 n91 n92 n95 n123 => sideFive 26 18 24 27 30 58 10 (by decide +kernel) n91 n27 n83 n89 n92 n95 n123
    have p5404 : (¬f 27 → ¬f 75 → ¬f 83 → ¬f 89 → f 91 → ¬f 92 → ¬f 95 → False):= fun n27 n75 n83 n89 n91 n92 n95 => sideFive 26 10 18 24 27 30 58 (by decide +kernel) n91 n27 n75 n83 n89 n92 n95
    have p5412 : (f 90 → f 91 → f 92 → f 124 → False):= fun t90 t91 t92 t124 => upper 92 90 91 124 (by decide) t92 t90 t91 t124
    have p5415 : (f 76 → f 91 → f 92 → f 96 → False):= fun t76 t91 t92 t96 => upper 92 76 91 96 (by decide) t92 t76 t91 t96
    have p5416 : (f 91 → f 92 → f 96 → f 124 → False):= fun t91 t92 t96 t124 => upper 92 91 96 124 (by decide) t92 t91 t96 t124
    have p5419 : (f 84 → f 91 → f 92 → f 124 → False):= fun t84 t91 t92 t124 => upper 92 84 91 124 (by decide) t92 t84 t91 t124
    have p5421 : (f 76 → f 91 → f 92 → f 124 → False):= fun t76 t91 t92 t124 => upper 92 76 91 124 (by decide) t92 t76 t91 t124
    have p5423 : (f 28 → f 91 → f 92 → f 124 → False):= fun t28 t91 t92 t124 => upper 92 28 91 124 (by decide) t92 t28 t91 t124
    have p5426 : (f 90 → f 92 → f 96 → f 124 → False):= fun t90 t92 t96 t124 => upper 92 90 96 124 (by decide) t92 t90 t96 t124
    have p5429 : (f 84 → f 90 → f 92 → f 124 → False):= fun t84 t90 t92 t124 => upper 92 84 90 124 (by decide) t92 t84 t90 t124
    have p5431 : (f 76 → f 90 → f 92 → f 124 → False):= fun t76 t90 t92 t124 => upper 92 76 90 124 (by decide) t92 t76 t90 t124
    have p5435 : (f 84 → f 92 → f 96 → f 124 → False):= fun t84 t92 t96 t124 => upper 92 84 96 124 (by decide) t92 t84 t96 t124
    have p5437 : (f 76 → f 92 → f 96 → f 124 → False):= fun t76 t92 t96 t124 => upper 92 76 96 124 (by decide) t92 t76 t96 t124
    have p5439 : (f 28 → f 92 → f 96 → f 124 → False):= fun t28 t92 t96 t124 => upper 92 28 96 124 (by decide) t92 t28 t96 t124
    have p5440 : (f 76 → f 84 → f 92 → f 124 → False):= fun t76 t84 t92 t124 => upper 92 76 84 124 (by decide) t92 t76 t84 t124
    have p5443 : (f 28 → f 76 → f 92 → f 124 → False):= fun t28 t76 t92 t124 => upper 92 28 76 124 (by decide) t92 t28 t76 t124
    have p5458 : (f 89 → f 93 → f 94 → False):= fun t89 t93 t94 => upper 93 77 89 94 (by decide) t93 (alt 12 (by simp) (by decide)) t89 t94
    have p5464 : (f 93 → f 94 → f 125 → False):= fun t93 t94 t125 => upper 93 77 94 125 (by decide) t93 (alt 12 (by simp) (by decide)) t94 t125
    have p5502 : (f 86 → f 90 → f 93 → f 94 → False):= fun t86 t90 t93 t94 => upper 94 86 90 93 (by decide) t94 t86 t90 t93
    have p5515 : (f 30 → f 90 → f 94 → f 96 → False):= fun t30 t90 t94 t96 => upper 94 30 90 96 (by decide) t94 t30 t90 t96
    have p5518 : (f 30 → f 86 → f 94 → f 96 → False):= fun t30 t86 t94 t96 => upper 94 30 86 96 (by decide) t94 t30 t86 t96
    have p5523 : (f 86 → f 90 → f 94 → f 126 → False):= fun t86 t90 t94 t126 => upper 94 86 90 126 (by decide) t94 t86 t90 t126
    have p5525 : (f 78 → f 90 → f 94 → f 126 → False):= fun t78 t90 t94 t126 => upper 94 78 90 126 (by decide) t94 t78 t90 t126
    have p5527 : (f 30 → f 90 → f 94 → f 126 → False):= fun t30 t90 t94 t126 => upper 94 30 90 126 (by decide) t94 t30 t90 t126
    have p5533 : (¬f 30 → ¬f 78 → ¬f 86 → ¬f 90 → ¬f 93 → f 94 → ¬f 126 → False):= fun n30 n78 n86 n90 n93 n94 n126 => sideFive 29 13 21 25 28 61 31 (by decide +kernel) n94 n30 n78 n86 n90 n93 n126
    have p5566 : (f 87 → f 91 → f 95 → f 127 → False):= fun t87 t91 t95 t127 => upper 95 87 91 127 (by decide) t95 t87 t91 t127
    have p5570 : (f 31 → f 91 → f 95 → f 127 → False):= fun t31 t91 t95 t127 => upper 95 31 91 127 (by decide) t95 t31 t91 t127
    have p5610 : (f 32 → f 88 → f 92 → f 96 → False):= fun t32 t88 t92 t96 => upper 96 32 88 92 (by decide) t96 t32 t88 t92
    have p5616 : (f 32 → f 88 → f 96 → f 128 → False):= fun t32 t88 t96 t128 => upper 96 32 88 128 (by decide) t96 t32 t88 t128
    have p5621 : (¬f 32 → ¬f 80 → ¬f 92 → ¬f 94 → ¬f 95 → f 96 → ¬f 128 → False):= fun n32 n80 n92 n94 n95 n96 n128 => sideFive 31 15 27 29 30 63 23 (by decide +kernel) n96 n32 n80 n92 n94 n95 n128
    have p5805 : (f 36 → f 100 → f 108 → f 116 → False):= fun t36 t100 t108 t116 => upper 100 36 108 116 (by decide) t100 t36 t108 t116
    have p5901 : (¬f 38 → ¬f 70 → ¬f 98 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False):= fun n38 n70 n98 n102 n104 n110 n118 => sideFive 37 5 33 39 45 53 36 (by decide +kernel) n102 n38 n70 n98 n104 n110 n118
    have p5907 : (¬f 70 → ¬f 98 → ¬f 101 → f 102 → ¬f 104 → ¬f 110 → ¬f 118 → False):= fun n70 n98 n101 n102 n104 n110 n118 => sideSix 37 5 33 36 39 45 53 (by decide +kernel) n102 n70 n98 n101 n104 n110 n118
    have p5947 : (¬f 39 → ¬f 71 → ¬f 99 → f 103 → ¬f 104 → ¬f 111 → ¬f 119 → False):= fun n39 n71 n99 n103 n104 n111 n119 => sideFive 38 6 34 39 46 54 36 (by decide +kernel) n103 n39 n71 n99 n104 n111 n119
    have p5955 : (f 103 → f 111 → f 119 → f 127 → False):= square 103 111 119 127 (by unfold near; decide)
    have p6075 : (f 74 → f 106 → f 110 → f 122 → False):= fun t74 t106 t110 t122 => upper 106 74 110 122 (by decide) t106 t74 t110 t122
    have p6084 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 122 → False):= fun n42 n74 n98 n105 n106 n108 n122 => sideFive 41 9 33 40 43 57 45 (by decide +kernel) n106 n42 n74 n98 n105 n108 n122
    have p6086 : (¬f 42 → ¬f 74 → ¬f 98 → ¬f 105 → f 106 → ¬f 108 → ¬f 110 → False):= fun n42 n74 n98 n105 n106 n108 n110 => sideFive 41 9 33 40 43 45 57 (by decide +kernel) n106 n42 n74 n98 n105 n108 n110
    have p6089 : (f 106 → f 108 → f 110 → f 112 → False):= square 106 108 110 112 (by unfold near; decide)
    have p6091 : (f 106 → f 110 → f 122 → f 126 → False):= square 106 110 122 126 (by unfold near; decide)
    have p6127 : (¬f 43 → ¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 111 → ¬f 123 → False):= fun n43 n75 n99 n105 n107 n111 n123 => sideFive 42 10 34 40 46 58 43 (by decide +kernel) n107 n43 n75 n99 n105 n111 n123
    have p6133 : (¬f 75 → ¬f 99 → ¬f 105 → f 107 → ¬f 108 → ¬f 111 → ¬f 123 → False):= fun n75 n99 n105 n107 n108 n111 n123 => sideSix 42 10 34 40 43 46 58 (by decide +kernel) n107 n75 n99 n105 n108 n111 n123
    have p6136 : (f 107 → f 111 → f 123 → f 127 → False):= square 107 111 123 127 (by unfold near; decide)
    have p6137 : (f 106 → f 107 → f 108 → f 112 → False):= fun t106 t107 t108 t112 => upper 108 106 107 112 (by decide) t108 t106 t107 t112
    have p6139 : (f 106 → f 107 → f 108 → f 124 → False):= fun t106 t107 t108 t124 => upper 108 106 107 124 (by decide) t108 t106 t107 t124
    have p6144 : (f 76 → f 107 → f 108 → f 112 → False):= fun t76 t107 t108 t112 => upper 108 76 107 112 (by decide) t108 t76 t107 t112
    have p6149 : (f 76 → f 107 → f 108 → f 124 → False):= fun t76 t107 t108 t124 => upper 108 76 107 124 (by decide) t108 t76 t107 t124
    have p6152 : (f 100 → f 106 → f 108 → f 112 → False):= fun t100 t106 t108 t112 => upper 108 100 106 112 (by decide) t108 t100 t106 t112
    have p6154 : (f 76 → f 106 → f 108 → f 112 → False):= fun t76 t106 t108 t112 => upper 108 76 106 112 (by decide) t108 t76 t106 t112
    have p6156 : (f 100 → f 106 → f 108 → f 124 → False):= fun t100 t106 t108 t124 => upper 108 100 106 124 (by decide) t108 t100 t106 t124
    have p6157 : (f 76 → f 100 → f 106 → f 108 → False):= fun t76 t100 t106 t108 => upper 108 76 100 106 (by decide) t108 t76 t100 t106
    have p6160 : (f 44 → f 106 → f 108 → f 124 → False):= fun t44 t106 t108 t124 => upper 108 44 106 124 (by decide) t108 t44 t106 t124
    have p6163 : (f 76 → f 100 → f 108 → f 112 → False):= fun t76 t100 t108 t112 => upper 108 76 100 112 (by decide) t108 t76 t100 t112
    have p6166 : (f 44 → f 108 → f 112 → f 124 → False):= fun t44 t108 t112 t124 => upper 108 44 112 124 (by decide) t108 t44 t112 t124
    have p6171 : (f 44 → f 76 → f 108 → f 124 → False):= fun t44 t76 t108 t124 => upper 108 44 76 124 (by decide) t108 t44 t76 t124
    have p6225 : (f 106 → f 109 → f 110 → f 112 → False):= fun t106 t109 t110 t112 => upper 110 106 109 112 (by decide) t110 t106 t109 t112
    have p6226 : (f 102 → f 109 → f 110 → f 112 → False):= fun t102 t109 t110 t112 => upper 110 102 109 112 (by decide) t110 t102 t109 t112
    have p6240 : (f 102 → f 106 → f 110 → f 112 → False):= fun t102 t106 t110 t112 => upper 110 102 106 112 (by decide) t110 t102 t106 t112
    have p6242 : (f 78 → f 106 → f 110 → f 112 → False):= fun t78 t106 t110 t112 => upper 110 78 106 112 (by decide) t110 t78 t106 t112
    have p6243 : (f 46 → f 106 → f 110 → f 112 → False):= fun t46 t106 t110 t112 => upper 110 46 106 112 (by decide) t110 t46 t106 t112
    have p6245 : (f 78 → f 102 → f 110 → f 112 → False):= fun t78 t102 t110 t112 => upper 110 78 102 112 (by decide) t110 t78 t102 t112
    have p6252 : (f 46 → f 102 → f 106 → f 110 → False):= fun t46 t102 t106 t110 => upper 110 46 102 106 (by decide) t110 t46 t102 t106
    have p6254 : (f 46 → f 106 → f 110 → f 126 → False):= fun t46 t106 t110 t126 => upper 110 46 106 126 (by decide) t110 t46 t106 t126
    have p6257 : (f 46 → f 102 → f 110 → f 126 → False):= fun t46 t102 t110 t126 => upper 110 46 102 126 (by decide) t110 t46 t102 t126
    have p6280 : (f 79 → f 111 → f 112 → f 127 → False):= fun t79 t111 t112 t127 => upper 111 79 112 127 (by decide) t111 t79 t112 t127
    have p6297 : (f 47 → f 107 → f 111 → f 127 → False):= fun t47 t107 t111 t127 => upper 111 47 107 127 (by decide) t111 t47 t107 t127
    have p6311 : (f 108 → f 110 → f 111 → f 112 → False):= fun t108 t110 t111 t112 => upper 112 108 110 111 (by decide) t112 t108 t110 t111
    have p6313 : (f 110 → f 111 → f 112 → f 128 → False):= fun t110 t111 t112 t128 => upper 112 110 111 128 (by decide) t112 t110 t111 t128
    have p6315 : (f 48 → f 110 → f 111 → f 112 → False):= fun t48 t110 t111 t112 => upper 112 48 110 111 (by decide) t112 t48 t110 t111
    have p6334 : (f 48 → f 110 → f 112 → f 128 → False):= fun t48 t110 t112 t128 => upper 112 48 110 128 (by decide) t112 t48 t110 t128
    have p6350 : (¬f 48 → ¬f 80 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → False):= fun n48 n80 n104 n108 n110 n111 n112 => sideFive 47 15 39 43 45 46 63 (by decide +kernel) n112 n48 n80 n104 n108 n110 n111
    have p6351 : (¬f 48 → ¬f 104 → ¬f 108 → ¬f 110 → ¬f 111 → f 112 → ¬f 128 → False):= fun n48 n104 n108 n110 n111 n112 n128 => sideFive 47 39 43 45 46 63 15 (by decide +kernel) n112 n48 n104 n108 n110 n111 n128
    have p6601 : (f 86 → f 102 → f 118 → f 120 → False):= fun t86 t102 t118 t120 => upper 118 86 102 120 (by decide) t118 t86 t102 t120
    have p6602 : (f 54 → f 102 → f 118 → f 120 → False):= fun t54 t102 t118 t120 => upper 118 54 102 120 (by decide) t118 t54 t102 t120
    have p6610 : (f 86 → f 102 → f 118 → f 126 → False):= fun t86 t102 t118 t126 => upper 118 86 102 126 (by decide) t118 t86 t102 t126
    have p6611 : (f 54 → f 102 → f 118 → f 126 → False):= fun t54 t102 t118 t126 => upper 118 54 102 126 (by decide) t118 t54 t102 t126
    have p6612 : (f 54 → f 86 → f 118 → f 126 → False):= fun t54 t86 t118 t126 => upper 118 54 86 126 (by decide) t118 t54 t86 t126
    have p6618 : (¬f 54 → ¬f 86 → ¬f 114 → ¬f 117 → f 118 → ¬f 120 → ¬f 126 → False):= fun n54 n86 n114 n117 n118 n120 n126 => sideFive 53 21 49 52 55 61 37 (by decide +kernel) n118 n54 n86 n114 n117 n120 n126
    have p6653 : (f 87 → f 103 → f 119 → f 127 → False):= fun t87 t103 t119 t127 => upper 119 87 103 127 (by decide) t119 t87 t103 t127
    have p6654 : (f 55 → f 103 → f 119 → f 127 → False):= fun t55 t103 t119 t127 => upper 119 55 103 127 (by decide) t119 t55 t103 t127
    have p6661 : (¬f 55 → ¬f 87 → ¬f 115 → ¬f 117 → f 119 → ¬f 120 → ¬f 127 → False):= fun n55 n87 n115 n117 n119 n120 n127 => sideFive 54 22 50 52 55 62 38 (by decide +kernel) n119 n55 n87 n115 n117 n120 n127
    have p6668 : (f 88 → f 118 → f 119 → f 120 → False):= fun t88 t118 t119 t120 => upper 120 88 118 119 (by decide) t120 t88 t118 t119
    have p6672 : (f 88 → f 116 → f 119 → f 120 → False):= fun t88 t116 t119 t120 => upper 120 88 116 119 (by decide) t120 t88 t116 t119
    have p6679 : (f 56 → f 88 → f 119 → f 120 → False):= fun t56 t88 t119 t120 => upper 120 56 88 119 (by decide) t120 t56 t88 t119
    have p6682 : (f 88 → f 116 → f 118 → f 120 → False):= fun t88 t116 t118 t120 => upper 120 88 116 118 (by decide) t120 t88 t116 t118
    have p6695 : (f 56 → f 88 → f 116 → f 120 → False):= fun t56 t88 t116 t120 => upper 120 56 88 116 (by decide) t120 t56 t88 t116
    have p6705 : (¬f 56 → ¬f 104 → ¬f 116 → ¬f 118 → ¬f 119 → f 120 → ¬f 128 → False):= fun n56 n104 n116 n118 n119 n120 n128 => sideFive 55 39 51 53 54 63 23 (by decide +kernel) n120 n56 n104 n116 n118 n119 n128
    have p6774 : (f 90 → f 106 → f 122 → f 124 → False):= fun t90 t106 t122 t124 => upper 122 90 106 124 (by decide) t122 t90 t106 t124
    have p6775 : (f 58 → f 106 → f 122 → f 124 → False):= fun t58 t106 t122 t124 => upper 122 58 106 124 (by decide) t122 t58 t106 t124
    have p6803 : (f 59 → f 123 → f 124 → f 127 → False):= fun t59 t123 t124 t127 => upper 123 59 124 127 (by decide) t123 t59 t124 t127
    have p6809 : (f 59 → f 91 → f 123 → f 124 → False):= fun t59 t91 t123 t124 => upper 123 59 91 124 (by decide) t123 t59 t91 t124
    have p6823 : (f 91 → f 107 → f 123 → f 127 → False):= fun t91 t107 t123 t127 => upper 123 91 107 127 (by decide) t123 t91 t107 t127
    have p6838 : (f 122 → f 123 → f 124 → f 128 → False):= fun t122 t123 t124 t128 => upper 124 122 123 128 (by decide) t124 t122 t123 t128
    have p6841 : (f 92 → f 122 → f 123 → f 124 → False):= fun t92 t122 t123 t124 => upper 124 92 122 123 (by decide) t124 t92 t122 t123
    have p6842 : (f 60 → f 122 → f 123 → f 124 → False):= fun t60 t122 t123 t124 => upper 124 60 122 123 (by decide) t124 t60 t122 t123
    have p6843 : (f 116 → f 123 → f 124 → f 128 → False):= fun t116 t123 t124 t128 => upper 124 116 123 128 (by decide) t124 t116 t123 t128
    have p6848 : (f 92 → f 116 → f 123 → f 124 → False):= fun t92 t116 t123 t124 => upper 124 92 116 123 (by decide) t124 t92 t116 t123
    have p6853 : (f 116 → f 122 → f 124 → f 128 → False):= fun t116 t122 t124 t128 => upper 124 116 122 128 (by decide) t124 t116 t122 t128
    have p6856 : (f 60 → f 122 → f 124 → f 128 → False):= fun t60 t122 t124 t128 => upper 124 60 122 128 (by decide) t124 t60 t122 t128
    have p6858 : (f 92 → f 116 → f 122 → f 124 → False):= fun t92 t116 t122 t124 => upper 124 92 116 122 (by decide) t124 t92 t116 t122
    have p6875 : (¬f 60 → ¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → False):= fun n60 n92 n108 n116 n122 n123 n124 => sideFive 59 27 43 51 57 58 63 (by decide +kernel) n124 n60 n92 n108 n116 n122 n123
    have p6878 : (¬f 60 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n60 n108 n116 n122 n123 n124 n128 => sideFive 59 43 51 57 58 63 27 (by decide +kernel) n124 n60 n108 n116 n122 n123 n128
    have p6879 : (¬f 92 → ¬f 108 → ¬f 116 → ¬f 122 → ¬f 123 → f 124 → ¬f 128 → False):= fun n92 n108 n116 n122 n123 n124 n128 => sideSix 59 27 43 51 57 58 63 (by decide +kernel) n124 n92 n108 n116 n122 n123 n128
    have p6894 : (f 61 → f 93 → f 125 → f 126 → False):= fun t61 t93 t125 t126 => upper 125 61 93 126 (by decide) t125 t61 t93 t126
    have p6916 : (¬f 61 → ¬f 93 → ¬f 109 → ¬f 117 → ¬f 121 → f 125 → ¬f 126 → False):= fun n61 n93 n109 n117 n121 n125 n126 => sideFive 60 28 44 52 56 61 62 (by decide +kernel) n125 n61 n93 n109 n117 n121 n126
    have p6952 : (f 62 → f 110 → f 122 → f 126 → False):= fun t62 t110 t122 t126 => upper 126 62 110 122 (by decide) t126 t62 t110 t122
    have p7009 : (f 112 → f 126 → f 127 → f 128 → False):= fun t112 t126 t127 t128 => upper 128 112 126 127 (by decide) t128 t112 t126 t127
    have p7010 : (f 96 → f 126 → f 127 → f 128 → False):= fun t96 t126 t127 t128 => upper 128 96 126 127 (by decide) t128 t96 t126 t127
    have p7012 : (f 120 → f 124 → f 127 → f 128 → False):= fun t120 t124 t127 t128 => upper 128 120 124 127 (by decide) t128 t120 t124 t127
    have p7013 : (f 112 → f 124 → f 127 → f 128 → False):= fun t112 t124 t127 t128 => upper 128 112 124 127 (by decide) t128 t112 t124 t127
    have p7014 : (f 96 → f 124 → f 127 → f 128 → False):= fun t96 t124 t127 t128 => upper 128 96 124 127 (by decide) t128 t96 t124 t127
    have p7016 : (f 112 → f 120 → f 127 → f 128 → False):= fun t112 t120 t127 t128 => upper 128 112 120 127 (by decide) t128 t112 t120 t127
    have p7019 : (f 96 → f 112 → f 127 → f 128 → False):= fun t96 t112 t127 t128 => upper 128 96 112 127 (by decide) t128 t96 t112 t127
    have p7023 : (f 112 → f 124 → f 126 → f 128 → False):= fun t112 t124 t126 t128 => upper 128 112 124 126 (by decide) t128 t112 t124 t126
    have p7024 : (f 96 → f 124 → f 126 → f 128 → False):= fun t96 t124 t126 t128 => upper 128 96 124 126 (by decide) t128 t96 t124 t126
    have p7026 : (f 112 → f 120 → f 126 → f 128 → False):= fun t112 t120 t126 t128 => upper 128 112 120 126 (by decide) t128 t112 t120 t126
    have p7029 : (f 96 → f 112 → f 126 → f 128 → False):= fun t96 t112 t126 t128 => upper 128 96 112 126 (by decide) t128 t96 t112 t126
    have p7032 : (f 112 → f 120 → f 124 → f 128 → False):= fun t112 t120 t124 t128 => upper 128 112 120 124 (by decide) t128 t112 t120 t124
    have p7034 : (f 64 → f 120 → f 124 → f 128 → False):= fun t64 t120 t124 t128 => upper 128 64 120 124 (by decide) t128 t64 t120 t124
    have p7035 : (f 96 → f 112 → f 124 → f 128 → False):= fun t96 t112 t124 t128 => upper 128 96 112 124 (by decide) t128 t96 t112 t124
    have p7036 : (f 64 → f 112 → f 124 → f 128 → False):= fun t64 t112 t124 t128 => upper 128 64 112 124 (by decide) t128 t64 t112 t124
    have p7037 : (f 64 → f 96 → f 124 → f 128 → False):= fun t64 t96 t124 t128 => upper 128 64 96 124 (by decide) t128 t64 t96 t124
    have p7038 : (f 96 → f 112 → f 120 → f 128 → False):= fun t96 t112 t120 t128 => upper 128 96 112 120 (by decide) t128 t96 t112 t120
    have p8503 : (f 11 → f 43 → f 60 → f 75 → f 107 → f 124 → False):= triple 10 42 59 (by decide +kernel)
    have p8716 : (f 12 → f 20 → f 63 → f 76 → f 84 → f 127 → False):= triple 11 19 62 (by decide +kernel)
    have p8889 : (f 12 → f 27 → f 48 → f 76 → f 91 → f 112 → False):= triple 11 26 47 (by decide +kernel)
    have p9049 : (f 12 → f 36 → f 38 → f 76 → f 100 → f 102 → False):= triple 11 35 37 (by decide +kernel)
    have p9064 : (f 12 → f 36 → f 60 → f 76 → f 100 → f 124 → False):= triple 11 35 59 (by decide +kernel)
    have p9162 : (f 12 → f 43 → f 48 → f 76 → f 107 → f 112 → False):= triple 11 42 47 (by decide +kernel)
    have p9169 : (f 12 → f 43 → f 60 → f 76 → f 107 → f 124 → False):= triple 11 42 59 (by decide +kernel)
    have p13481 : (f 27 → f 32 → f 43 → f 91 → f 96 → f 107 → False):= triple 26 31 42 (by decide +kernel)
    have p13663 : (f 27 → f 43 → f 60 → f 91 → f 107 → f 124 → False):= triple 26 42 59 (by decide +kernel)
    have p13713 : (f 27 → f 48 → f 60 → f 91 → f 112 → f 124 → False):= triple 26 47 59 (by decide +kernel)
    have p14795 : (f 32 → f 36 → f 38 → f 96 → f 100 → f 102 → False):= triple 31 35 37 (by decide +kernel)
    have p14809 : (f 32 → f 36 → f 59 → f 96 → f 100 → f 123 → False):= triple 31 35 58 (by decide +kernel)
    have p14961 : (f 32 → f 48 → f 55 → f 96 → f 112 → f 119 → False):= triple 31 47 54 (by decide +kernel)
    have p15659 : (f 36 → f 48 → f 60 → f 100 → f 112 → f 124 → False):= triple 35 47 59 (by decide +kernel)
    have p15693 : (f 36 → f 56 → f 60 → f 100 → f 120 → f 124 → False):= triple 35 55 59 (by decide +kernel)
    have p16534 : (f 43 → f 48 → f 60 → f 107 → f 112 → f 124 → False):= triple 42 47 59 (by decide +kernel)
    have p16584 : (f 43 → f 60 → f 61 → f 107 → f 124 → f 125 → False):= triple 42 59 60 (by decide +kernel)
    have p17236 : (¬f 22 → ¬f 26 → ¬f 86 → ¬f 90 → False):= pair 21 25 (by decide +kernel)
    have p17242 : (¬f 22 → ¬f 38 → ¬f 86 → ¬f 102 → False):= pair 21 37 (by decide +kernel)
    have p17247 : (¬f 22 → ¬f 56 → ¬f 86 → ¬f 120 → False):= pair 21 55 (by decide +kernel)
    have p17294 : (¬f 32 → ¬f 96 → f 97 → False):= by
      intro lo hi hit
      change ∃ j, (z j).2.val=32 ∧ _ at hit
      obtain ⟨j,ej,_⟩:= hit
      exact clash 32 31 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 31 (by decide) lo hi)
    have p17318 : (¬f 56 → f 97 → ¬f 120 → False):= by
      intro lo hit hi
      change ∃ j, (z j).2.val=32 ∧ _ at hit
      obtain ⟨j,ej,_⟩:= hit
      exact clash 32 55 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 55 (by decide) lo hi)
    have p17322 : (¬f 62 → f 97 → ¬f 126 → False):= by
      intro lo hit hi
      change ∃ j, (z j).2.val=32 ∧ _ at hit
      obtain ⟨j,ej,_⟩:= hit
      exact clash 32 61 (by decide +kernel) ((h.2.2.2.2.2.2.2.1 _).mpr ⟨j,ej⟩) (absent 61 (by decide) lo hi)
    have p17335 : (¬f 38 → ¬f 42 → ¬f 102 → ¬f 106 → False):= pair 37 41 (by decide +kernel)
    have p17338 : (¬f 38 → ¬f 56 → ¬f 102 → ¬f 120 → False):= pair 37 55 (by decide +kernel)
    have p17340 : (¬f 38 → ¬f 62 → ¬f 102 → ¬f 126 → False):= pair 37 61 (by decide +kernel)
    have p17353 : (¬f 42 → ¬f 62 → ¬f 106 → ¬f 126 → False):= pair 41 61 (by decide +kernel)
    have p18065 : (c 1 1 → ¬c 2 1 → False):= fun u h => h (stay 1 1 (by decide) u)
    have p18066 : (2 ∉ w) → ¬c 2 1 → False:= fun u h => h (advance 1 0 (by decide) u (Nat.zero_le _))
    have p18089 : ((4 ∉ w) → c 2 1 → ¬c 3 2 → False):= fun m u h => h (advance 2 1 (by decide) m u)
    have p18109 : (c 3 2 → ¬c 4 2 → False):= fun u h => h (stay 3 2 (by decide) u)
    have p18133 : ((8 ∉ w) → c 4 2 → ¬c 5 3 → False):= fun m u h => h (advance 4 2 (by decide) m u)
    have p18153 : (c 5 3 → ¬c 6 3 → False):= fun u h => h (stay 5 3 (by decide) u)
    have p18174 : (c 6 3 → ¬c 7 3 → False):= fun u h => h (stay 6 3 (by decide) u)
    have p18177 : ((13 ∉ w) → c 6 3 → ¬c 7 4 → False):= fun m u h => h (advance 6 3 (by decide) m u)
    have p18198 : ((14 ∉ w) → c 7 3 → ¬c 8 4 → False):= fun m u h => h (advance 7 3 (by decide) m u)
    have p603659 : (¬f 4 → ¬f 5 → ¬f 9 → f 12 → ¬f 66 → ¬f 67 → ¬f 69 → ¬f 73 → f 88 → f 97 → f 112 → f 124 → False):= by
      intro h4 h5 h9 h12 h66 h67 h69 h73 h88 h97 h112 h124
      have h24 : ¬f 24:= fun tmp => p454 tmp h88
      have h71 : ¬f 71:= fun tmp => p4491 tmp h88
      have h70 : ¬f 70:= fun tmp => p4501 tmp h88
      have h68 : ¬f 68:= fun tmp => p4507 tmp h88
      have h80 : ¬f 80:= fun tmp => p4510 tmp h88
      have h104 : ¬f 104:= fun tmp => p4512 h88 tmp
      have h98 : ¬f 98:= fun tmp => p5637 h97 tmp
      have h99 : ¬f 99:= fun tmp => p5647 h97 tmp
      have h101 : ¬f 101:= fun tmp => p5653 h97 tmp
      have h105 : ¬f 105:= fun tmp => p5656 h97 tmp
      have h33 : ¬f 33:= fun tmp => p5659 tmp h97
      have h114 : ¬f 114:= fun tmp => p6366 h97 tmp
      have h115 : ¬f 115:= fun tmp => p6376 h97 tmp
      have h117 : ¬f 117:= fun tmp => p6382 h97 tmp
      have h121 : ¬f 121:= fun tmp => p6385 h97 tmp
      have h17 : ¬f 17:= fun tmp => p17195 tmp h97
      have h81 : ¬f 81:= fun tmp => p17197 tmp h97
      have h261 : (4 ∉ w):= Classical.byContradiction (fun tmp => p18085 h5 h69 tmp)
      have h265 : (8 ∉ w):= Classical.byContradiction (fun tmp => p18127 h9 h73 tmp)
      have h273 : (16 ∉ w):= Classical.byContradiction (fun tmp => p18211 h17 h81 tmp)
      have h980 : ¬c 32 10:= fun tmp => p18715 tmp
      have h970 : ¬c 31 10:= fun tmp => p18713 tmp h980
      have h960 : ¬c 30 10:= fun tmp => p18692 tmp h970
      have h950 : ¬c 29 10:= fun tmp => p18671 tmp h960
      have h940 : ¬c 28 10:= fun tmp => p18650 tmp h950
      have h930 : ¬c 27 10:= fun tmp => p18629 tmp h940
      let F:= fun n : Nat => if n < 257 then f n else if n < 651 then n-257 ∉ w else c ((n-651)/10) ((n-651)%10+1)
      have v7613:= L2 F 5 7 p13
      have v160:= L3 F 4 6 258 (fun u0 u1 u2 => p50 u0 u1 h5 h9 h17 h33 u2)
      have v790:= L3 F 5 21 37 p81
      have v8355:= L3 F 5 21 69 p82
      have v6660:= L6 F 5 12 20 36 68 260 (fun u0 u1 u2 u3 u4 u5 => p107 u0 h4 u1 u2 u3 u4 h66 u5)
      have v2735:= L3 F 7 15 23 p144
      have v551:= L3 F 7 23 39 p148
      have v821:= L3 F 7 23 71 p149
      have v2180:= L3 F 7 39 71 p151
      have v3213:= L3 F 5 13 45 p315
      have v761:= L3 F 13 29 45 p318
      have v3470:= L3 F 13 29 77 p319
      have v43:= L3 F 13 45 77 p321
      have v6670:= L6 F 4 13 28 44 76 268 (fun u0 u1 u2 u3 u4 u5 => p335 u0 h5 u1 u2 u3 u4 h70 u5)
      have v528:= L3 F 7 15 47 p359
      have v8539:= L3 F 7 15 79 p360
      have v889:= L3 F 15 31 47 p362
      have v2636:= L3 F 15 31 79 p363
      have v63:= L3 F 15 47 79 p365
      have v1419:= L2 F 13 15 p412
      have v356:= L2 F 15 33 p419
      have v352:= L2 F 13 33 p429
      have v445:= L2 F 33 81 p441
      have v196:= L5 F 12 14 32 80 272 (fun u0 u1 u2 u3 u4 => p449 h4 u0 u1 u2 h24 u3 u4)
      have v760:= L3 F 21 29 85 (fun u0 u1 u2 => p537 u0 h12 u1 u2)
      have v131:= L3 F 5 21 85 (fun u0 u1 u2 => p540 u0 u1 h12 u2)
      have v374:= L3 F 21 53 85 (fun u0 u1 u2 => p542 u0 h12 u1 u2)
      have v223:= L3 F 21 53 149 (fun u0 u1 u2 => p543 u0 h12 u1 u2)
      have v254:= L3 F 21 85 149 (fun u0 u1 u2 => p544 u0 h12 u1 u2)
      have v2609:= L4 F 5 21 53 85 p551
      have v4392:= L7 F 4 21 28 52 84 148 276 (fun u0 u1 u2 u3 u4 u5 u6 => p556 u0 h9 u1 u2 u3 u4 u5 u6)
      have v897:= L3 F 21 85 89 (fun u0 u1 u2 => p564 u0 h12 u1 u2)
      have v4391:= L2 F 259 277 p572
      have v2693:= L3 F 7 23 31 (fun u0 u1 u2 => p581 u0 u1 h12 u2)
      have v530:= L3 F 23 31 55 (fun u0 u1 u2 => p582 u0 h12 u1 u2)
      have v973:= L3 F 23 31 87 (fun u0 u1 u2 => p583 u0 h12 u1 u2)
      have v716:= L3 F 23 31 151 (fun u0 u1 u2 => p584 u0 h12 u1 u2)
      have v856:= L3 F 7 23 55 (fun u0 u1 u2 => p585 u0 u1 h12 u2)
      have v308:= L3 F 7 23 87 (fun u0 u1 u2 => p586 u0 u1 h12 u2)
      have v60:= L3 F 23 55 87 (fun u0 u1 u2 => p588 u0 h12 u1 u2)
      have v193:= L3 F 23 55 151 (fun u0 u1 u2 => p589 u0 h12 u1 u2)
      have v441:= L3 F 23 87 151 (fun u0 u1 u2 => p590 u0 h12 u1 u2)
      have v8492:= L3 F 23 87 89 (fun u0 u1 u2 => p620 u0 h12 u1 u2)
      have v695:= L3 F 23 151 153 (fun u0 u1 u2 => p621 u0 h12 u1 u2)
      have v34:= L6 F 20 32 56 88 152 280 (fun u0 u1 u2 u3 u4 u5 => p668 h4 u0 h12 u1 u2 u3 u4 u5)
      have v27:= L6 F 22 32 56 88 152 280 (fun u0 u1 u2 u3 u4 u5 => p669 h4 u0 h12 u1 u2 u3 u4 u5)
      have v603:= L6 F 20 22 32 88 152 280 (fun u0 u1 u2 u3 u4 u5 => p672 h4 u0 u1 h12 u2 u3 u4 u5)
      have v222:= L6 F 20 22 32 56 152 280 (fun u0 u1 u2 u3 u4 u5 => p673 h4 u0 u1 h12 u2 u3 u4 u5)
      have v211:= L6 F 20 22 32 56 88 280 (fun u0 u1 u2 u3 u4 u5 => p674 h4 u0 u1 h12 u2 u3 u4 u5)
      have v6663:= L2 F 273 281 p684
      have v2647:= L2 F 29 31 p690
      have v742:= L2 F 29 59 p699
      have v6279:= L2 F 29 91 p700
      have v737:= L2 F 31 59 p709
      have v2539:= L2 F 59 91 p720
      have v444:= L5 F 28 30 58 90 282 (fun u0 u1 u2 u3 u4 => p727 h5 h9 u0 u1 u2 u3 u4)
      have v763:= L2 F 29 157 p731
      have v3260:= L2 F 259 283 p738
      have v8351:= L3 F 21 29 61 p750
      have v676:= L8 F 12 20 29 32 60 92 156 284 p779
      have v6665:= L8 F 14 22 31 32 62 94 158 286 p834
      have v786:= L2 F 31 33 (fun u0 u1 => p858 h12 u0 u1)
      have v180:= L3 F 31 33 65 p862
      have v4102:= L3 F 31 33 97 p863
      have v552:= L2 F 29 33 (fun u0 u1 => p868 h12 u0 u1)
      have v169:= L3 F 29 33 65 p872
      have v4100:= L3 F 29 33 97 p873
      have v7:= L2 F 33 65 (fun u0 u1 => p878 h12 u0 u1)
      have v33:= L2 F 33 97 (fun u0 u1 => p879 h12 u0 u1)
      have v243:= L3 F 33 65 97 p884
      have v107:= L4 F 37 41 45 53 p985
      have v899:= L4 F 5 37 41 45 p986
      have v859:= L4 F 37 41 45 101 p987
      have v667:= L4 F 37 41 45 165 p988
      have v7303:= L4 F 5 37 41 53 p989
      have v838:= L4 F 37 41 53 101 p990
      have v2512:= L4 F 5 37 41 101 p992
      have v3238:= L4 F 37 45 53 165 p997
      have v501:= L7 F 4 37 44 52 100 164 292 (fun u0 u1 u2 u3 u4 u5 u6 => p1006 u0 h17 u1 u2 u3 u4 u5 u6)
      have v6667:= L2 F 259 293 p1022
      have v6671:= L2 F 269 293 p1024
      have v87:= L4 F 39 41 47 55 p1035
      have v537:= L4 F 7 39 41 47 p1036
      have v6286:= L4 F 39 41 47 103 p1037
      have v4697:= L4 F 39 41 47 167 p1038
      have v837:= L4 F 7 39 41 55 p1039
      have v420:= L4 F 39 41 55 103 p1040
      have v894:= L4 F 7 39 41 103 p1042
      have v6338:= L4 F 39 47 55 167 p1057
      have v1613:= L7 F 6 39 46 54 102 166 294 (fun u0 u1 u2 u3 u4 u5 u6 => p1065 u0 h17 u1 u2 u3 u4 u5 u6)
      have v6668:= L2 F 259 295 p1082
      have v221:= L6 F 36 41 56 104 168 296 (fun u0 u1 u2 u3 u4 u5 => p1126 h4 u0 u1 h24 u2 u3 u4 u5)
      have v104:= L6 F 38 41 56 104 168 296 (fun u0 u1 u2 u3 u4 u5 => p1127 h4 u0 u1 h24 u2 u3 u4 u5)
      have v2375:= L6 F 36 38 41 104 168 296 (fun u0 u1 u2 u3 u4 u5 => p1129 h4 u0 u1 u2 h24 u3 u4 u5)
      have v312:= L6 F 36 38 41 56 168 296 (fun u0 u1 u2 u3 u4 u5 => p1131 h4 u0 u1 u2 h24 u3 u4 u5)
      have v1612:= L6 F 36 38 41 56 104 296 (fun u0 u1 u2 u3 u4 u5 => p1132 h4 u0 u1 u2 h24 u3 u4 u5)
      have v6661:= L2 F 261 297 p1139
      have v7628:= L2 F 273 297 p1142
      have v310:= L2 F 281 297 p1144
      have v2276:= L4 F 43 45 47 107 p1151
      have v262:= L7 F 12 36 45 60 108 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1245 u0 u1 u2 h24 u3 u4 u5 u6)
      have v591:= L7 F 12 42 45 60 108 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1247 u0 u1 u2 h24 u3 u4 u5 u6)
      have v3282:= L7 F 12 36 42 45 60 172 300 (fun u0 u1 u2 u3 u4 u5 u6 => p1250 u0 u1 u2 u3 h24 u4 u5 u6)
      have v6092:= L2 F 273 301 p1261
      have v464:= L2 F 297 301 p1267
      have v3283:= L4 F 39 43 47 63 p1283
      have v7093:= L4 F 39 43 47 111 p1285
      have v7789:= L4 F 15 43 47 111 p1290
      have v297:= L7 F 14 38 47 62 110 174 302 (fun u0 u1 u2 u3 u4 u5 u6 => p1304 u0 u1 u2 h24 u3 u4 u5 u6)
      have v8034:= L7 F 38 42 47 62 110 174 302 (fun u0 u1 u2 u3 u4 u5 u6 => p1307 u0 u1 u2 h24 u3 u4 u5 u6)
      have v8540:= L4 F 47 63 111 127 p1313
      have v564:= L2 F 297 303 p1325
      have v4337:= L4 F 51 53 55 115 p1386
      have v3919:= L6 F 51 54 58 114 178 306 (fun u0 u1 u2 u3 u4 u5 => p1418 h9 h17 u0 u1 u2 u3 u4 u5)
      have v3940:= L2 F 283 307 p1441
      have v691:= L8 F 20 36 53 56 60 116 180 308 p1482
      have v813:= L8 F 20 50 53 56 60 116 180 308 p1485
      have v3291:= L2 F 297 309 p1504
      have v3289:= L2 F 301 309 p1505
      have v353:= L8 F 22 38 55 56 62 118 182 310 p1543
      have v2440:= L4 F 55 57 63 65 p1549
      have v3864:= L4 F 55 63 119 127 p1552
      have v1223:= L2 F 281 311 p1560
      have v521:= L4 F 53 55 57 65 p1568
      have v140:= L4 F 41 55 57 65 p1573
      have v256:= L3 F 55 57 65 (fun u0 u1 u2 => p1574 h12 u0 u1 u2)
      have v523:= L3 F 41 55 57 (fun u0 u1 u2 => p1577 h12 u0 u1 u2)
      have v225:= L4 F 41 53 57 65 p1583
      have v133:= L3 F 53 57 65 (fun u0 u1 u2 => p1584 h12 u0 u1 u2)
      have v828:= L3 F 41 53 57 (fun u0 u1 u2 => p1587 h12 u0 u1 u2)
      have v52:= L3 F 41 57 65 (fun u0 u1 u2 => p1593 h12 u0 u1 u2)
      have v472:= L4 F 41 57 65 185 p1595
      have v389:= L3 F 57 65 121 (fun u0 u1 u2 => p1596 h12 u0 u1 u2)
      have v208:= L3 F 57 65 185 (fun u0 u1 u2 => p1597 h12 u0 u1 u2)
      have v2304:= L3 F 59 61 123 p1638
      have v2804:= L4 F 45 59 61 65 p1689
      have v5984:= L4 F 59 61 65 125 p1691
      have v248:= L4 F 45 53 61 65 p1703
      have v19:= L4 F 53 61 65 125 p1705
      have v53:= L4 F 45 61 65 125 p1708
      have v285:= L4 F 29 61 65 125 p1710
      have v413:= L4 F 61 65 125 189 p1712
      have v674:= L4 F 45 53 61 125 p1714
      have v5372:= L4 F 53 61 125 189 p1718
      have v2886:= L4 F 29 45 61 125 p1719
      have v590:= L4 F 45 61 125 189 p1721
      have v901:= L4 F 61 65 125 129 p1730
      have v1716:= L4 F 59 63 65 127 p1750
      have v150:= L4 F 47 55 63 65 p1752
      have v31:= L4 F 55 63 65 127 p1754
      have v3395:= L4 F 55 63 65 191 p1755
      have v3202:= L4 F 31 47 63 65 p1756
      have v59:= L4 F 47 63 65 127 p1757
      have v3123:= L4 F 47 63 65 191 p1758
      have v344:= L4 F 31 63 65 127 p1759
      have v1720:= L4 F 63 65 127 191 p1761
      have v734:= L4 F 47 59 63 127 p1767
      have v440:= L4 F 47 55 63 127 p1773
      have v772:= L4 F 63 65 127 129 p1789
      have v410:= L4 F 57 61 63 65 p1807
      have v5609:= L4 F 61 63 65 193 p1811
      have v5616:= L4 F 57 63 65 193 p1815
      have v5611:= L4 F 57 61 65 193 p1825
      have v7800:= L4 F 61 65 129 193 p1831
      have v7095:= L4 F 33 57 65 129 p1835
      have v7798:= L4 F 33 65 129 193 p1841
      have v42:= L7 F 32 56 60 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1842 u0 h24 u1 u2 u3 u4 u5 u6)
      have v57:= L7 F 32 56 62 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1843 u0 h24 u1 u2 u3 u4 u5 u6)
      have v205:= L7 F 32 60 62 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1844 u0 h24 u1 u2 u3 u4 u5 u6)
      have v114:= L7 F 56 60 62 65 128 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1846 h24 u0 u1 u2 u3 u4 u5 u6)
      have v252:= L7 F 32 56 60 62 65 192 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1847 u0 h24 u1 u2 u3 u4 u5 u6)
      have v338:= L7 F 32 56 60 62 65 128 320 (fun u0 u1 u2 u3 u4 u5 u6 => p1848 u0 h24 u1 u2 u3 u4 u5 u6)
      have v885:= L2 F 273 321 p1853
      have v24:= L2 F 281 321 p1855
      have v175:= L2 F 297 321 p1859
      have v2670:= L2 F 303 321 p1861
      have v563:= L2 F 309 321 p1862
      have v6677:= L2 F 311 321 p1863
      have v38:= L4 F 69 73 77 85 p1953
      have v986:= L4 F 69 73 77 101 p1954
      have v562:= L4 F 5 69 73 77 p1955
      have v515:= L4 F 69 73 85 101 p1957
      have v412:= L4 F 5 69 73 85 p1958
      have v1003:= L4 F 5 69 77 85 p1964
      have v2848:= L4 F 69 77 85 93 p1984
      have v84:= L4 F 71 73 79 87 p2011
      have v2901:= L4 F 7 71 73 79 p2013
      have v325:= L4 F 71 73 87 103 p2015
      have v739:= L4 F 7 71 73 87 p2016
      have v143:= L7 F 68 73 80 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2110 h4 u0 u1 u2 u3 u4 u5 u6)
      have v184:= L7 F 70 73 80 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2111 h4 u0 u1 u2 u3 u4 u5 u6)
      have v4179:= L7 F 68 70 73 88 104 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2112 h4 u0 u1 u2 u3 u4 u5 u6)
      have v3910:= L7 F 68 70 73 80 104 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2113 h4 u0 u1 u2 u3 u4 u5 u6)
      have v331:= L7 F 68 70 73 80 88 200 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2114 h4 u0 u1 u2 u3 u4 u5 u6)
      have v1423:= L8 F 68 70 73 80 88 104 200 328 p2115
      have v209:= L7 F 68 70 73 80 88 104 328 (fun u0 u1 u2 u3 u4 u5 u6 => p2116 h4 u0 u1 u2 u3 u4 u5 u6)
      have v6240:= L2 F 273 329 p2126
      have v156:= L2 F 281 329 p2128
      have v148:= L2 F 297 329 p2132
      have v620:= L2 F 301 329 p2133
      have v6838:= L2 F 303 329 p2134
      have v5313:= L2 F 311 329 p2136
      have v146:= L2 F 321 329 p2138
      have v935:= L4 F 75 77 79 91 p2141
      have v6344:= L4 F 75 77 79 107 p2142
      have v3912:= L4 F 69 75 77 93 p2215
      have v201:= L8 F 12 68 77 80 92 108 204 332 p2245
      have v785:= L8 F 12 74 77 80 92 108 204 332 p2247
      have v937:= L8 F 12 68 74 77 80 92 204 332 p2249
      have v3158:= L2 F 303 333 p2269
      have v2759:= L2 F 321 333 p2273
      have v497:= L2 F 329 333 p2275
      have v513:= L8 F 14 70 79 80 94 110 206 334 p2312
      have v704:= L8 F 14 74 79 80 94 110 206 334 p2313
      have v3913:= L8 F 14 70 74 79 80 94 110 334 p2317
      have v3008:= L2 F 281 335 p2329
      have v268:= L2 F 329 335 p2341
      have v6348:= L2 F 333 335 p2342
      have v421:= L3 F 77 79 81 p2346
      have v86:= L3 F 73 79 81 p2350
      have v400:= L3 F 79 81 113 p2355
      have v81:= L3 F 73 77 81 p2360
      have v1030:= L3 F 77 81 97 p2363
      have v137:= L3 F 77 81 113 p2365
      have v466:= L3 F 73 81 97 p2369
      have v55:= L3 F 73 81 113 p2371
      have v693:= L3 F 81 97 113 p2374
      have v2469:= L5 F 83 84 90 114 338 (fun u0 u1 u2 u3 u4 => p2443 h9 h33 u0 u1 u2 u3 h105 u4)
      have v461:= L4 F 21 69 85 117 p2510
      have v872:= L8 F 20 68 85 88 92 116 212 340 p2514
      have v1942:= L8 F 68 82 85 88 92 116 212 340 p2519
      have v5190:= L2 F 321 341 p2542
      have v3872:= L4 F 87 89 119 215 p2560
      have v1944:= L4 F 71 83 87 119 p2566
      have v2813:= L4 F 23 71 87 119 p2578
      have v525:= L8 F 22 70 87 88 94 118 214 342 p2583
      have v2472:= L8 F 22 82 87 88 94 118 214 342 p2585
      have v534:= L4 F 87 95 119 127 p2592
      have v981:= L2 F 281 343 p2600
      have v6964:= L2 F 311 343 p2608
      have v294:= L4 F 73 85 87 89 p2617
      have v264:= L3 F 85 87 89 (fun u0 u1 u2 => p2619 h12 u0 u1 u2)
      have v366:= L4 F 73 87 89 97 p2621
      have v106:= L3 F 87 89 97 (fun u0 u1 u2 => p2623 h12 u0 u1 u2)
      have v129:= L3 F 73 87 89 (fun u0 u1 u2 => p2626 h12 u0 u1 u2)
      have v7432:= L3 F 85 89 97 (fun u0 u1 u2 => p2633 h12 u0 u1 u2)
      have v61:= L3 F 73 85 89 (fun u0 u1 u2 => p2636 h12 u0 u1 u2)
      have v6799:= L3 F 85 89 121 (fun u0 u1 u2 => p2638 h12 u0 u1 u2)
      have v793:= L3 F 85 89 217 (fun u0 u1 u2 => p2640 h12 u0 u1 u2)
      have v227:= L3 F 73 89 97 (fun u0 u1 u2 => p2642 h12 u0 u1 u2)
      have v587:= L3 F 89 97 121 (fun u0 u1 u2 => p2644 h12 u0 u1 u2)
      have v313:= L3 F 73 89 121 (fun u0 u1 u2 => p2647 h12 u0 u1 u2)
      have v3959:= L3 F 91 93 123 p2694
      have v522:= L3 F 75 91 123 p2713
      have v2844:= L4 F 77 85 91 93 p2757
      have v905:= L4 F 85 91 93 125 p2758
      have v424:= L4 F 77 85 93 97 p2767
      have v531:= L4 F 85 93 97 125 p2768
      have v842:= L4 F 85 93 97 221 p2770
      have v417:= L4 F 77 93 97 125 p2771
      have v792:= L4 F 77 93 97 221 p2773
      have v3313:= L4 F 93 97 125 221 p2775
      have v942:= L4 F 77 85 93 125 p2777
      have v2846:= L4 F 29 77 85 93 p2778
      have v958:= L4 F 77 85 93 221 p2779
      have v2907:= L4 F 29 85 93 125 p2780
      have v6492:= L4 F 85 93 125 221 p2781
      have v3943:= L4 F 29 77 93 125 p2783
      have v1772:= L4 F 77 93 125 221 p2784
      have v3947:= L8 F 28 76 84 90 93 96 220 348 p2791
      have v3948:= L2 F 283 349 p2803
      have v230:= L4 F 79 87 95 97 p2824
      have v164:= L4 F 87 95 97 127 p2825
      have v637:= L4 F 87 95 97 223 p2827
      have v510:= L4 F 79 95 97 127 p2828
      have v320:= L4 F 95 97 127 223 p2832
      have v576:= L4 F 79 87 95 127 p2844
      have v1494:= L4 F 31 87 95 127 p2847
      have v799:= L4 F 87 95 127 223 p2848
      have v2505:= L4 F 79 95 127 223 p2851
      have v2043:= L3 F 93 95 97 (fun u0 u1 u2 => p2891 u0 u1 u2 h112)
      have v2045:= L3 F 33 93 97 (fun u0 u1 u2 => p2911 u0 u1 u2 h112)
      have v83:= L8 F 32 80 88 92 94 97 128 352 p2928
      have v194:= L2 F 281 353 p2935
      have v970:= L2 F 297 353 p2939
      have v321:= L2 F 321 353 p2945
      have v629:= L2 F 329 353 p2947
      have v7074:= L2 F 341 353 p2950
      have v3306:= L2 F 101 103 p2957
      have v673:= L2 F 101 107 p2961
      have v3303:= L2 F 101 115 p2964
      have v6507:= L2 F 103 107 p2971
      have v4409:= L2 F 103 115 p2974
      have v910:= L2 F 107 115 p2980
      have v375:= L5 F 100 102 106 114 354 (fun u0 u1 u2 u3 u4 => p2994 h17 h33 u0 u1 u2 u3 u4)
      have v434:= L2 F 259 355 p3005
      have v3253:= L2 F 283 355 p3011
      have v5668:= L2 F 339 355 p3025
      have v4095:= L7 F 38 70 103 104 110 118 358 (fun u0 u1 u2 u3 u4 u5 u6 => p3137 u0 u1 u2 u3 u4 u5 h115 u6)
      have v336:= L4 F 73 103 105 113 p3180
      have v433:= L4 F 41 73 103 105 p3186
      have v408:= L4 F 73 101 105 113 p3190
      have v432:= L4 F 41 73 101 105 p3196
      have v265:= L4 F 73 105 113 121 p3199
      have v648:= L4 F 105 113 121 233 p3201
      have v123:= L4 F 41 73 105 113 p3202
      have v453:= L4 F 73 105 113 233 p3203
      have v553:= L4 F 41 105 113 233 p3204
      have v249:= L4 F 41 73 105 121 p3205
      have v463:= L4 F 41 73 105 233 p3208
      have v3272:= L3 F 107 109 111 p3244
      have v2302:= L3 F 75 107 123 p3269
      have v4727:= L3 F 43 107 123 p3270
      have v4958:= L4 F 107 109 113 125 p3319
      have v2658:= L4 F 45 107 109 125 p3328
      have v7150:= L4 F 45 77 107 109 p3330
      have v174:= L4 F 77 109 113 125 p3337
      have v296:= L4 F 45 109 113 125 p3338
      have v5747:= L4 F 109 113 125 237 p3339
      have v96:= L4 F 45 77 109 113 p3340
      have v683:= L4 F 77 109 113 237 p3341
      have v717:= L4 F 45 109 113 237 p3342
      have v286:= L4 F 45 77 109 125 p3349
      have v834:= L4 F 77 109 125 237 p3350
      have v7533:= L4 F 45 77 109 237 p3352
      have v755:= L4 F 109 113 125 129 p3360
      have v178:= L4 F 79 111 113 127 p3398
      have v251:= L4 F 47 111 113 127 p3399
      have v494:= L4 F 111 113 127 239 p3400
      have v236:= L4 F 47 79 111 113 p3401
      have v689:= L4 F 47 111 113 239 p3403
      have v426:= L4 F 47 79 111 127 p3420
      have v2786:= L4 F 47 111 127 239 p3422
      have v3270:= L4 F 111 113 127 129 p3431
      have v1120:= L4 F 111 113 239 241 p3432
      have v1439:= L4 F 111 113 129 241 p3472
      have v1441:= L4 F 109 113 129 241 p3482
      have v41:= L7 F 80 104 108 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3496 h24 u0 u1 u2 u3 u4 u5 u6)
      have v75:= L7 F 80 104 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3497 h24 u0 u1 u2 u3 u4 u5 u6)
      have v113:= L7 F 80 108 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3498 h24 u0 u1 u2 u3 u4 u5 u6)
      have v165:= L7 F 80 104 108 110 113 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3499 h24 u0 u1 u2 u3 u4 u5 u6)
      have v124:= L7 F 104 108 110 113 128 240 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3500 h24 u0 u1 u2 u3 u4 u5 u6)
      have v3483:= L8 F 80 104 108 110 113 128 240 368 p3501
      have v238:= L7 F 80 104 108 110 113 128 368 (fun u0 u1 u2 u3 u4 u5 u6 => p3502 h24 u0 u1 u2 u3 u4 u5 u6)
      have v6664:= L2 F 273 369 p3507
      have v97:= L2 F 281 369 p3509
      have v504:= L2 F 285 369 p3510
      have v6666:= L2 F 287 369 p3511
      have v92:= L2 F 297 369 p3513
      have v580:= L2 F 301 369 p3514
      have v8307:= L2 F 303 369 p3515
      have v3964:= L2 F 309 369 p3516
      have v2215:= L2 F 311 369 p3517
      have v39:= L2 F 321 369 p3519
      have v48:= L2 F 329 369 p3521
      have v161:= L2 F 333 369 p3522
      have v705:= L2 F 335 369 p3523
      have v7972:= L2 F 341 369 p3524
      have v823:= L2 F 343 369 p3525
      have v210:= L2 F 353 369 p3527
      have v4123:= L2 F 359 369 p3529
      have v852:= L3 F 115 117 123 p3536
      have v745:= L4 F 85 115 117 125 p3613
      have v4117:= L4 F 53 115 117 125 p3614
      have v462:= L4 F 85 117 121 125 p3623
      have v452:= L4 F 53 117 121 125 p3624
      have v3589:= L4 F 53 117 121 245 p3631
      have v340:= L4 F 85 101 117 125 p3632
      have v718:= L4 F 53 101 117 125 p3633
      have v411:= L4 F 53 85 117 125 p3635
      have v121:= L4 F 85 117 125 245 p3636
      have v1767:= L4 F 53 117 125 245 p3637
      have v4497:= L8 F 52 84 100 114 117 120 244 372 p3644
      have v4520:= L2 F 259 373 p3652
      have v345:= L4 F 87 119 121 127 p3686
      have v711:= L4 F 55 119 121 127 p3687
      have v4311:= L4 F 119 121 127 247 p3688
      have v3435:= L4 F 55 87 119 121 p3692
      have v3433:= L4 F 55 119 121 247 p3694
      have v2306:= L4 F 55 115 119 127 p3697
      have v1727:= L4 F 87 103 119 127 p3705
      have v2112:= L4 F 55 103 119 127 p3706
      have v267:= L4 F 55 87 119 127 p3708
      have v407:= L4 F 87 119 127 247 p3709
      have v239:= L4 F 55 119 127 247 p3710
      have v631:= L4 F 55 87 119 247 p3714
      have v721:= L3 F 105 117 121 (fun u0 u1 u2 => p3775 u0 u1 u2 h124)
      have v4414:= L3 F 57 105 121 (fun u0 u1 u2 => p3787 u0 u1 u2 h124)
      have v566:= L8 F 56 88 104 116 118 121 128 376 p3795
      have v978:= L2 F 281 377 p3802
      have v3484:= L2 F 369 377 p3824
      have v369:= L4 F 115 123 125 127 p3826
      have v158:= L4 F 107 123 125 127 p3827
      have v255:= L4 F 91 123 125 127 p3828
      have v181:= L4 F 59 123 125 127 p3829
      have v699:= L4 F 61 117 123 125 p3908
      have v66:= L8 F 60 92 108 116 125 128 252 380 p3936
      have v95:= L8 F 60 92 108 122 125 128 252 380 p3938
      have v977:= L8 F 60 92 116 122 125 128 252 380 p3939
      have v577:= L8 F 60 108 116 122 125 128 252 380 p3940
      have v242:= L8 F 92 108 116 122 125 128 252 380 p3941
      have v570:= L2 F 281 381 p3949
      have v101:= L2 F 321 381 p3959
      have v539:= L2 F 329 381 p3961
      have v36:= L2 F 369 381 p3971
      have v679:= L4 F 63 119 123 127 p3991
      have v1492:= L4 F 63 95 123 127 p3996
      have v127:= L8 F 62 94 110 118 127 128 254 382 p4010
      have v199:= L8 F 62 94 110 122 127 128 254 382 p4011
      have v759:= L8 F 62 94 118 122 127 128 254 382 p4012
      have v354:= L8 F 62 110 118 122 127 128 254 382 p4013
      have v984:= L8 F 94 110 118 122 127 128 254 382 p4014
      have v6662:= L2 F 273 383 p4020
      have v756:= L2 F 281 383 p4022
      have v206:= L2 F 321 383 p4032
      have v402:= L2 F 329 383 p4034
      have v1046:= L2 F 353 383 p4040
      have v125:= L2 F 369 383 p4044
      have v5128:= L2 F 381 383 p4047
      have v3247:= L4 F 121 125 127 129 p4048
      have v253:= L4 F 113 125 127 129 p4049
      have v77:= L4 F 65 125 127 129 p4051
      have v6787:= L4 F 113 121 127 129 p4053
      have v1764:= L4 F 97 121 127 129 p4054
      have v3022:= L4 F 65 121 127 129 p4055
      have v306:= L4 F 97 113 127 129 p4057
      have v40:= L4 F 65 113 127 129 p4058
      have v442:= L4 F 65 97 127 129 p4060
      have v782:= L4 F 113 121 125 129 p4063
      have v309:= L4 F 65 121 125 129 p4065
      have v387:= L4 F 97 113 125 129 p4067
      have v142:= L4 F 65 113 125 129 p4068
      have v465:= L4 F 65 97 125 129 p4070
      have v4276:= L4 F 97 113 121 129 p4073
      have v684:= L4 F 65 113 121 129 p4074
      have v3451:= L4 F 65 97 121 129 p4076
      have v349:= L4 F 65 97 113 129 p4079
      have v5587:= L8 F 96 112 120 124 126 129 256 384 p4088
      have v6669:= L2 F 259 385 p4090
      have v1692:= L4 F 149 153 157 181 p4591
      have v3979:= L4 F 149 153 157 213 p4592
      have v448:= L4 F 149 153 181 213 p4597
      have v815:= L4 F 21 149 153 213 p4599
      have v378:= L4 F 21 149 181 213 p4609
      have v7549:= L5 F 20 149 152 156 212 (fun u0 u1 u2 u3 u4 => p4614 u0 h66 h73 u1 u2 u3 u4)
      have v380:= L5 F 20 149 152 156 180 (fun u0 u1 u2 u3 u4 => p4615 u0 h66 h73 u1 u2 u3 u4)
      have v788:= L4 F 149 181 213 245 p4622
      have v1696:= L4 F 151 153 159 183 p4629
      have v3904:= L4 F 151 153 183 215 p4635
      have v4707:= L4 F 23 151 159 183 p4652
      have v6198:= L4 F 23 151 159 215 p4653
      have v979:= L4 F 23 151 183 215 p4657
      have v3149:= L5 F 22 151 152 158 214 (fun u0 u1 u2 u3 u4 => p4662 u0 h67 h73 u1 u2 u3 u4)
      have v796:= L5 F 22 151 152 158 182 (fun u0 u1 u2 u3 u4 => p4663 u0 h67 h73 u1 u2 u3 u4)
      have v7644:= L4 F 151 153 215 217 p4667
      have v260:= L3 F 149 151 153 (fun u0 u1 u2 => p4675 h12 u0 u1 u2)
      have v805:= L3 F 151 153 185 (fun u0 u1 u2 => p4684 h12 u0 u1 u2)
      have v457:= L3 F 149 153 185 (fun u0 u1 u2 => p4694 h12 u0 u1 u2)
      have v5356:= L3 F 153 185 217 (fun u0 u1 u2 => p4715 u0 u1 u2 h124)
      have v731:= L2 F 157 159 p4720
      have v532:= L2 F 157 187 p4729
      have v2652:= L2 F 157 219 p4730
      have v536:= L2 F 159 187 p4739
      have v743:= L2 F 159 219 p4740
      have v2654:= L2 F 187 219 p4750
      have v212:= L4 F 156 158 186 218 (fun u0 u1 u2 u3 => p4757 h69 h73 u0 u1 u2 u3)
      have v4828:= L3 F 149 157 189 p4770
      have v4861:= L3 F 149 157 221 p4771
      have v5088:= L3 F 157 189 221 p4776
      have v4704:= L3 F 151 159 223 p4826
      have v419:= L4 F 165 169 173 181 p4964
      have v2141:= L4 F 37 165 169 181 p4970
      have v337:= L4 F 37 165 173 181 p4976
      have v3237:= L4 F 36 165 172 180 (fun u0 u1 u2 u3 => p4985 u0 h66 h81 u1 u2 u3 h114)
      have v7560:= L4 F 36 165 168 172 (fun u0 u1 u2 u3 => p4987 u0 h66 h81 u1 u2 u3 h114)
      have v643:= L4 F 167 169 175 183 p5002
      have v713:= L4 F 39 167 175 183 p5024
      have v6337:= L4 F 38 167 174 182 (fun u0 u1 u2 u3 => p5032 u0 h67 h81 u1 u2 u3 h115)
      have v4696:= L4 F 38 167 168 174 (fun u0 u1 u2 u3 => p5035 u0 h67 h81 u1 u2 u3 h115)
      have v1616:= L4 F 41 167 169 233 p5059
      have v1255:= L6 F 40 164 166 169 184 232 (fun u0 u1 u2 u3 u4 u5 => p5082 u0 h68 u1 u2 u3 u4 u5)
      have v1961:= L3 F 45 173 237 (fun u0 u1 u2 => p5162 u0 u1 h88 u2)
      have v288:= L2 F 173 175 (fun u0 u1 => p5230 u0 u1 h88)
      have v167:= L2 F 169 175 (fun u0 u1 => p5234 u0 u1 h88)
      have v78:= L2 F 175 193 (fun u0 u1 => p5237 u0 h88 u1)
      have v28:= L2 F 175 241 (fun u0 u1 => p5240 u0 h88 u1)
      have v237:= L2 F 169 173 (fun u0 u1 => p5244 u0 u1 h88)
      have v54:= L2 F 173 193 (fun u0 u1 => p5247 u0 h88 u1)
      have v44:= L2 F 173 241 (fun u0 u1 => p5250 u0 h88 u1)
      have v82:= L2 F 169 193 (fun u0 u1 => p5253 u0 h88 u1)
      have v35:= L2 F 169 241 (fun u0 u1 => p5256 u0 h88 u1)
      have v30:= L2 F 193 241 (fun u0 u1 => p5259 h88 u0 u1)
      have v342:= L4 F 179 181 183 187 p5271
      have v3920:= L4 F 51 179 183 187 p5289
      have v2598:= L4 F 179 181 183 185 p5313
      have v4718:= L4 F 149 179 181 189 p5325
      have v299:= L7 F 52 148 164 181 184 188 244 p5354
      have v2599:= L7 F 52 148 164 178 181 188 244 p5355
      have v526:= L7 F 52 164 178 181 184 188 244 p5358
      have v3276:= L7 F 52 148 164 178 181 184 188 p5359
      have v3970:= L4 F 55 151 183 185 p5377
      have v4805:= L4 F 55 151 183 191 p5393
      have v1254:= L4 F 55 151 167 183 p5396
      have v329:= L7 F 54 150 166 183 184 190 246 p5400
      have v508:= L7 F 54 166 178 183 184 190 246 p5403
      have v4711:= L7 F 54 150 166 178 183 184 190 p5404
      have v207:= L3 F 181 183 185 (fun u0 u1 u2 => p5412 u0 u1 u2 h124)
      have v477:= L4 F 153 183 185 193 p5415
      have v172:= L3 F 183 185 193 (fun u0 u1 u2 => p5416 u0 u1 u2 h124)
      have v316:= L3 F 169 183 185 (fun u0 u1 u2 => p5419 u0 u1 u2 h124)
      have v118:= L3 F 153 183 185 (fun u0 u1 u2 => p5421 u0 u1 u2 h124)
      have v511:= L3 F 57 183 185 (fun u0 u1 u2 => p5423 u0 u1 u2 h124)
      have v404:= L3 F 181 185 193 (fun u0 u1 u2 => p5426 u0 u1 u2 h124)
      have v373:= L3 F 169 181 185 (fun u0 u1 u2 => p5429 u0 u1 u2 h124)
      have v157:= L3 F 153 181 185 (fun u0 u1 u2 => p5431 u0 u1 u2 h124)
      have v386:= L3 F 169 185 193 (fun u0 u1 u2 => p5435 u0 u1 u2 h124)
      have v471:= L3 F 153 185 193 (fun u0 u1 u2 => p5437 u0 u1 u2 h124)
      have v903:= L3 F 57 185 193 (fun u0 u1 u2 => p5439 u0 u1 u2 h124)
      have v275:= L3 F 153 169 185 (fun u0 u1 u2 => p5440 u0 u1 u2 h124)
      have v660:= L3 F 57 153 185 (fun u0 u1 u2 => p5443 u0 u1 u2 h124)
      have v5077:= L3 F 179 187 189 p5458
      have v2501:= L3 F 187 189 251 p5464
      have v784:= L4 F 181 187 189 193 p5497
      have v7245:= L4 F 187 189 193 253 p5500
      have v8179:= L4 F 173 181 187 189 p5502
      have v527:= L4 F 181 187 189 253 p5504
      have v890:= L4 F 173 181 189 193 p5512
      have v783:= L4 F 157 181 189 193 p5513
      have v6605:= L4 F 181 189 193 253 p5514
      have v5370:= L4 F 61 181 189 193 p5515
      have v619:= L4 F 173 189 193 253 p5517
      have v909:= L4 F 61 173 189 193 p5518
      have v7243:= L4 F 157 189 193 253 p5519
      have v682:= L4 F 173 181 189 253 p5523
      have v714:= L4 F 157 181 189 253 p5525
      have v658:= L4 F 61 181 189 253 p5527
      have v5076:= L7 F 60 156 172 180 186 189 252 p5533
      have v7582:= L4 F 183 187 191 193 p5540
      have v7343:= L4 F 175 183 191 193 p5545
      have v7580:= L4 F 159 183 191 193 p5546
      have v5091:= L4 F 183 191 193 255 p5547
      have v1115:= L4 F 175 183 191 255 p5566
      have v596:= L4 F 63 183 191 255 p5570
      have v6701:= L3 F 65 185 193 (fun u0 u1 u2 => p5610 u0 h88 u1 u2)
      have v6743:= L3 F 65 193 257 (fun u0 u1 u2 => p5616 u0 h88 u1 u2)
      have v301:= L6 F 64 184 188 190 193 256 (fun u0 u1 u2 u3 u4 u5 => p5621 u0 h80 u1 u2 u3 u4 u5)
      have v6682:= L4 F 73 201 217 233 p5805
      have v789:= L3 F 72 201 232 (fun u0 u1 u2 => p5811 u0 h68 h98 h99 u1 h104 u2)
      have v317:= L3 F 72 201 216 (fun u0 u1 u2 => p5812 u0 h68 h98 h99 u1 h104 u2)
      have v586:= L4 F 72 201 216 232 (fun u0 u1 u2 u3 => p5813 u0 h98 h99 u1 h104 u2 u3)
      have v298:= L3 F 201 216 232 (fun u0 u1 u2 => p5814 h68 h98 h99 u0 h104 u1 u2)
      have v2513:= L4 F 76 205 220 236 (fun u0 u1 u2 u3 => p5901 u0 h70 h98 u1 h104 u2 u3)
      have v290:= L3 F 76 205 236 (fun u0 u1 u2 => p5904 u0 h70 h98 h101 u1 h104 u2)
      have v850:= L3 F 76 205 220 (fun u0 u1 u2 => p5905 u0 h70 h98 h101 u1 h104 u2)
      have v908:= L4 F 76 205 220 236 (fun u0 u1 u2 u3 => p5906 u0 h98 h101 u1 h104 u2 u3)
      have v5674:= L3 F 205 220 236 (fun u0 u1 u2 => p5907 h70 h98 h101 u0 h104 u1 u2)
      have v6385:= L4 F 78 207 222 238 (fun u0 u1 u2 u3 => p5947 u0 h71 h99 u1 h104 u2 u3)
      have v371:= L3 F 78 207 238 (fun u0 u1 u2 => p5949 u0 h71 h99 h101 u1 h104 u2)
      have v4499:= L3 F 78 207 222 (fun u0 u1 u2 => p5950 u0 h71 h99 h101 u1 h104 u2)
      have v475:= L4 F 78 207 222 238 (fun u0 u1 u2 u3 => p5951 u0 h99 h101 u1 h104 u2 u3)
      have v3454:= L3 F 207 222 238 (fun u0 u1 u2 => p5952 h71 h99 h101 u0 h104 u1 u2)
      have v7571:= L4 F 207 223 239 255 p5955
      have v5054:= L4 F 149 213 221 245 p6075
      have v47:= L5 F 84 148 213 216 244 (fun u0 u1 u2 u3 u4 => p6084 u0 u1 h98 h105 u2 u3 u4)
      have v99:= L5 F 84 148 213 216 220 (fun u0 u1 u2 u3 u4 => p6086 u0 u1 h98 h105 u2 u3 u4)
      have v85:= L5 F 84 213 216 220 244 (fun u0 u1 u2 u3 u4 => p6087 u0 h98 h105 u1 u2 u3 u4)
      have v649:= L3 F 213 217 221 (fun u0 u1 u2 => p6089 u0 u1 u2 h112)
      have v1782:= L4 F 213 221 245 253 p6091
      have v3677:= L4 F 151 215 223 247 p6120
      have v733:= L5 F 86 150 215 222 246 (fun u0 u1 u2 u3 u4 => p6127 u0 u1 h99 h105 u2 u3 u4)
      have v105:= L5 F 86 150 215 216 246 (fun u0 u1 u2 u3 u4 => p6129 u0 u1 h99 h105 u2 u3 u4)
      have v149:= L5 F 86 150 215 216 222 (fun u0 u1 u2 u3 u4 => p6131 u0 u1 h99 h105 u2 u3 u4)
      have v152:= L5 F 86 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6132 u0 h99 h105 u1 u2 u3 u4)
      have v379:= L5 F 150 215 216 222 246 (fun u0 u1 u2 u3 u4 => p6133 u0 h99 h105 u1 u2 u3 u4)
      have v732:= L3 F 215 217 223 (fun u0 u1 u2 => p6134 u0 u1 u2 h112)
      have v2517:= L3 F 215 217 247 (fun u0 u1 u2 => p6135 u0 u1 u2 h124)
      have v7547:= L4 F 215 223 247 255 p6136
      have v62:= L3 F 213 215 217 (fun u0 u1 u2 => p6137 u0 u1 u2 h112)
      have v117:= L3 F 213 215 217 (fun u0 u1 u2 => p6139 u0 u1 u2 h124)
      have v191:= L2 F 215 217 (fun u0 u1 => p6143 u0 u1 h112 h124)
      have v5947:= L3 F 153 215 217 (fun u0 u1 u2 => p6144 u0 u1 u2 h112)
      have v989:= L3 F 153 215 217 (fun u0 u1 u2 => p6149 u0 u1 u2 h124)
      have v6372:= L3 F 201 213 217 (fun u0 u1 u2 => p6152 u0 u1 u2 h112)
      have v76:= L2 F 213 217 (fun u0 u1 => p6153 u0 u1 h112 h124)
      have v409:= L3 F 153 213 217 (fun u0 u1 u2 => p6154 u0 u1 u2 h112)
      have v608:= L3 F 201 213 217 (fun u0 u1 u2 => p6156 u0 u1 u2 h124)
      have v2522:= L4 F 153 201 213 217 p6157
      have v213:= L3 F 153 213 217 (fun u0 u1 u2 => p6159 u0 u1 u2 h124)
      have v680:= L3 F 89 213 217 (fun u0 u1 u2 => p6160 u0 u1 u2 h124)
      have v122:= L2 F 201 217 (fun u0 u1 => p6162 u0 u1 h112 h124)
      have v2496:= L3 F 153 201 217 (fun u0 u1 u2 => p6163 u0 u1 u2 h112)
      have v14:= L2 F 153 217 (fun u0 u1 => p6165 u0 u1 h112 h124)
      have v933:= L2 F 89 217 (fun u0 u1 => p6166 u0 u1 h112 h124)
      have v524:= L3 F 153 201 217 (fun u0 u1 u2 => p6168 u0 u1 u2 h124)
      have v2392:= L3 F 89 153 217 (fun u0 u1 u2 => p6171 u0 u1 u2 h124)
      have v656:= L3 F 219 221 223 p6183
      have v450:= L3 F 213 219 221 (fun u0 u1 u2 => p6225 u0 u1 u2 h112)
      have v780:= L3 F 205 219 221 (fun u0 u1 u2 => p6226 u0 u1 u2 h112)
      have v547:= L3 F 219 221 253 (fun u0 u1 u2 => p6227 u0 u1 h112 u2)
      have v22:= L3 F 205 213 221 (fun u0 u1 u2 => p6240 u0 u1 u2 h112)
      have v23:= L3 F 213 221 253 (fun u0 u1 u2 => p6241 u0 u1 h112 u2)
      have v266:= L3 F 157 213 221 (fun u0 u1 u2 => p6242 u0 u1 u2 h112)
      have v135:= L3 F 93 213 221 (fun u0 u1 u2 => p6243 u0 u1 u2 h112)
      have v141:= L3 F 205 221 253 (fun u0 u1 u2 => p6244 u0 u1 h112 u2)
      have v7373:= L3 F 157 205 221 (fun u0 u1 u2 => p6245 u0 u1 u2 h112)
      have v272:= L3 F 157 221 253 (fun u0 u1 u2 => p6247 u0 u1 h112 u2)
      have v200:= L3 F 93 221 253 (fun u0 u1 u2 => p6248 u0 u1 h112 u2)
      have v3308:= L4 F 93 205 213 221 p6252
      have v1835:= L4 F 93 213 221 253 p6254
      have v7542:= L4 F 93 205 221 253 p6257
      have v2106:= L3 F 215 219 223 (fun u0 u1 u2 => p6268 u0 u1 u2 h112)
      have v437:= L3 F 207 219 223 (fun u0 u1 u2 => p6269 u0 u1 u2 h112)
      have v3336:= L3 F 219 223 255 (fun u0 u1 u2 => p6270 u0 u1 h112 u2)
      have v187:= L3 F 207 215 223 (fun u0 u1 u2 => p6273 u0 u1 u2 h112)
      have v259:= L3 F 215 223 255 (fun u0 u1 u2 => p6274 u0 u1 h112 u2)
      have v335:= L3 F 159 215 223 (fun u0 u1 u2 => p6275 u0 u1 u2 h112)
      have v240:= L3 F 95 215 223 (fun u0 u1 u2 => p6276 u0 u1 u2 h112)
      have v244:= L3 F 207 223 255 (fun u0 u1 u2 => p6277 u0 u1 h112 u2)
      have v302:= L3 F 159 207 223 (fun u0 u1 u2 => p6278 u0 u1 u2 h112)
      have v2507:= L3 F 95 207 223 (fun u0 u1 u2 => p6279 u0 u1 u2 h112)
      have v490:= L3 F 159 223 255 (fun u0 u1 u2 => p6280 u0 u1 h112 u2)
      have v269:= L3 F 95 223 255 (fun u0 u1 u2 => p6281 u0 u1 h112 u2)
      have v4815:= L4 F 95 215 223 255 p6297
      have v770:= L3 F 217 221 223 (fun u0 u1 u2 => p6311 u0 u1 u2 h112)
      have v179:= L3 F 221 223 257 (fun u0 u1 u2 => p6313 u0 u1 h112 u2)
      have v155:= L3 F 97 221 223 (fun u0 u1 u2 => p6315 u0 u1 u2 h112)
      have v7716:= L3 F 97 221 257 (fun u0 u1 u2 => p6334 u0 u1 h112 u2)
      have v45:= L4 F 96 216 220 256 (fun u0 u1 u2 u3 => p6346 u0 h80 h104 u1 u2 h112 u3)
      have v58:= L4 F 96 216 222 256 (fun u0 u1 u2 u3 => p6347 u0 h80 h104 u1 u2 h112 u3)
      have v549:= L4 F 96 220 222 256 (fun u0 u1 u2 u3 => p6348 u0 h80 h104 u1 u2 h112 u3)
      have v3933:= L4 F 96 216 220 222 (fun u0 u1 u2 u3 => p6350 u0 h80 h104 u1 u2 u3 h112)
      have v3672:= L5 F 96 216 220 222 256 (fun u0 u1 u2 u3 u4 => p6351 u0 h104 u1 u2 u3 h112 u4)
      have v6390:= L4 F 216 220 222 256 (fun u0 u1 u2 u3 => p6352 h80 h104 u0 u1 u2 h112 u3)
      have v119:= L3 F 201 233 241 (fun u0 u1 u2 => p6516 u0 u1 u2 h124)
      have v112:= L3 F 169 233 241 (fun u0 u1 u2 => p6517 u0 u1 u2 h124)
      have v231:= L3 F 105 233 241 (fun u0 u1 u2 => p6518 u0 u1 u2 h124)
      have v939:= L3 F 169 201 233 (fun u0 u1 u2 => p6522 u0 u1 u2 h124)
      have v6300:= L3 F 105 201 233 (fun u0 u1 u2 => p6523 u0 u1 u2 h124)
      have v257:= L3 F 105 169 233 (fun u0 u1 u2 => p6524 u0 u1 u2 h124)
      have v415:= L5 F 104 168 200 233 240 (fun u0 u1 u2 u3 u4 => p6529 u0 u1 u2 h114 h115 u3 u4)
      have v605:= L4 F 205 237 241 253 p6598
      have v5027:= L4 F 173 237 241 253 p6599
      have v875:= L4 F 109 237 241 253 p6600
      have v753:= L4 F 173 205 237 241 p6601
      have v595:= L4 F 109 205 237 241 p6602
      have v2514:= L4 F 173 205 237 253 p6610
      have v936:= L4 F 109 205 237 253 p6611
      have v7545:= L4 F 109 173 237 253 p6612
      have v416:= L5 F 108 172 237 240 252 (fun u0 u1 u2 u3 u4 => p6618 u0 u1 h114 h117 u2 u3 u4)
      have v607:= L4 F 207 239 241 255 p6631
      have v6568:= L4 F 175 207 239 241 p6634
      have v2788:= L4 F 111 175 239 241 p6636
      have v7664:= L4 F 175 207 239 255 p6653
      have v938:= L4 F 111 207 239 255 p6654
      have v3164:= L5 F 110 174 206 239 254 (fun u0 u1 u2 u3 u4 => p6657 u0 u1 u2 h115 h117 u3 u4)
      have v554:= L5 F 110 174 239 240 254 (fun u0 u1 u2 u3 u4 => p6661 u0 u1 h115 h117 u2 u3 u4)
      have v555:= L3 F 237 239 241 (fun u0 u1 u2 => p6668 h88 u0 u1 u2)
      have v3058:= L3 F 233 239 241 (fun u0 u1 u2 => p6672 h88 u0 u1 u2)
      have v6466:= L3 F 113 239 241 (fun u0 u1 u2 => p6679 u0 h88 u1 u2)
      have v558:= L3 F 233 237 241 (fun u0 u1 u2 => p6682 h88 u0 u1 u2)
      have v1122:= L3 F 113 233 241 (fun u0 u1 u2 => p6695 u0 h88 u1 u2)
      have v777:= L6 F 112 232 236 238 241 256 (fun u0 u1 u2 u3 u4 u5 => p6705 u0 h104 u1 u2 u3 u4 u5)
      have v68:= L3 F 213 245 253 (fun u0 u1 u2 => p6768 u0 u1 h124 u2)
      have v138:= L3 F 181 245 253 (fun u0 u1 u2 => p6769 u0 u1 h124 u2)
      have v514:= L3 F 117 245 253 (fun u0 u1 u2 => p6770 u0 u1 h124 u2)
      have v109:= L3 F 181 213 245 (fun u0 u1 u2 => p6774 u0 u1 u2 h124)
      have v134:= L3 F 117 213 245 (fun u0 u1 u2 => p6775 u0 u1 u2 h124)
      have v115:= L3 F 215 247 255 (fun u0 u1 u2 => p6801 u0 u1 h124 u2)
      have v91:= L3 F 183 247 255 (fun u0 u1 u2 => p6802 u0 u1 h124 u2)
      have v876:= L3 F 119 247 255 (fun u0 u1 u2 => p6803 u0 u1 h124 u2)
      have v116:= L3 F 183 215 247 (fun u0 u1 u2 => p6807 u0 u1 u2 h124)
      have v258:= L3 F 119 215 247 (fun u0 u1 u2 => p6808 u0 u1 u2 h124)
      have v383:= L3 F 119 183 247 (fun u0 u1 u2 => p6809 u0 u1 u2 h124)
      have v2485:= L4 F 183 215 247 255 p6823
      have v3755:= L3 F 245 247 257 (fun u0 u1 u2 => p6838 u0 u1 h124 u2)
      have v470:= L3 F 233 245 247 (fun u0 u1 u2 => p6839 u0 u1 u2 h124)
      have v5003:= L3 F 185 245 247 (fun u0 u1 u2 => p6841 u0 u1 u2 h124)
      have v853:= L3 F 121 245 247 (fun u0 u1 u2 => p6842 u0 u1 u2 h124)
      have v696:= L3 F 233 247 257 (fun u0 u1 u2 => p6843 u0 u1 h124 u2)
      have v6204:= L3 F 185 233 247 (fun u0 u1 u2 => p6848 u0 u1 u2 h124)
      have v3982:= L3 F 233 245 257 (fun u0 u1 u2 => p6853 u0 u1 h124 u2)
      have v804:= L3 F 121 245 257 (fun u0 u1 u2 => p6856 u0 u1 h124 u2)
      have v864:= L3 F 185 233 245 (fun u0 u1 u2 => p6858 u0 u1 u2 h124)
      have v110:= L6 F 120 184 216 232 244 256 (fun u0 u1 u2 u3 u4 u5 => p6873 u0 u1 u2 u3 u4 h124 u5)
      have v80:= L6 F 120 184 216 232 246 256 (fun u0 u1 u2 u3 u4 u5 => p6874 u0 u1 u2 u3 u4 h124 u5)
      have v498:= L6 F 120 184 216 232 244 246 (fun u0 u1 u2 u3 u4 u5 => p6875 u0 u1 u2 u3 u4 u5 h124)
      have v102:= L6 F 120 184 216 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6876 u0 u1 u2 u3 u4 h124 u5)
      have v289:= L6 F 120 184 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6877 u0 u1 u2 u3 u4 h124 u5)
      have v5043:= L6 F 120 216 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6878 u0 u1 u2 u3 u4 h124 u5)
      have v983:= L6 F 184 216 232 244 246 256 (fun u0 u1 u2 u3 u4 u5 => p6879 u0 u1 u2 u3 u4 h124 u5)
      have v5671:= L4 F 123 187 251 253 p6894
      have v3379:= L5 F 122 186 218 251 252 (fun u0 u1 u2 u3 u4 => p6916 u0 u1 u2 h117 h121 u3 u4)
      have v7081:= L4 F 189 237 245 253 p6949
      have v7085:= L4 F 189 221 245 253 p6951
      have v1769:= L4 F 125 221 245 253 p6952
      have v512:= L7 F 124 188 220 236 244 253 256 p6958
      have v5670:= L7 F 124 188 236 244 250 253 256 p6962
      have v2500:= L7 F 124 220 236 244 250 253 256 p6963
      have v491:= L7 F 126 190 222 238 246 255 256 p7001
      have v3387:= L7 F 126 190 222 246 250 255 256 p7003
      have v6567:= L3 F 253 255 257 (fun u0 u1 u2 => p7009 h112 u0 u1 u2)
      have v480:= L4 F 193 253 255 257 p7010
      have v192:= L3 F 241 255 257 (fun u0 u1 u2 => p7012 u0 h124 u1 u2)
      have v245:= L2 F 255 257 (fun u0 u1 => p7013 h112 h124 u0 u1)
      have v593:= L3 F 193 255 257 (fun u0 u1 u2 => p7014 u0 h124 u1 u2)
      have v907:= L3 F 241 255 257 (fun u0 u1 u2 => p7016 h112 u0 u1 u2)
      have v6735:= L3 F 193 255 257 (fun u0 u1 u2 => p7019 u0 h112 u1 u2)
      have v376:= L3 F 241 253 257 (fun u0 u1 u2 => p7022 u0 h124 u1 u2)
      have v170:= L2 F 253 257 (fun u0 u1 => p7023 h112 h124 u0 u1)
      have v941:= L3 F 193 253 257 (fun u0 u1 u2 => p7024 u0 h124 u1 u2)
      have v438:= L3 F 241 253 257 (fun u0 u1 u2 => p7026 h112 u0 u1 u2)
      have v533:= L3 F 193 253 257 (fun u0 u1 u2 => p7029 u0 h112 u1 u2)
      have v69:= L2 F 241 257 (fun u0 u1 => p7032 h112 u0 h124 u1)
      have v900:= L3 F 129 241 257 (fun u0 u1 u2 => p7034 u0 u1 h124 u2)
      have v70:= L2 F 193 257 (fun u0 u1 => p7035 u0 h112 h124 u1)
      have v307:= L2 F 129 257 (fun u0 u1 => p7036 u0 h112 h124 u1)
      have v582:= L3 F 129 193 257 (fun u0 u1 u2 => p7037 u0 u1 h124 u2)
      have v3426:= L3 F 193 241 257 (fun u0 u1 u2 => p7038 u0 h112 u1 u2)
      have v3386:= L5 F 23 87 121 151 215 (fun u0 u1 u2 u3 u4 => p8503 u0 u1 u2 u3 u4 h124)
      have v8303:= L5 F 41 127 153 169 255 (fun u0 u1 u2 u3 u4 => p8716 h12 u0 u1 u2 u3 u4)
      have v7807:= L4 F 55 97 153 183 (fun u0 u1 u2 u3 => p8889 h12 u0 u1 u2 u3 h112)
      have v567:= L5 F 65 73 153 193 201 (fun u0 u1 u2 u3 u4 => p8981 h12 u0 u1 u2 u3 u4)
      have v3699:= L5 F 65 87 153 193 215 (fun u0 u1 u2 u3 u4 => p8987 h12 u0 u1 u2 u3 u4)
      have v630:= L4 F 65 97 153 193 (fun u0 u1 u2 u3 => p8991 h12 u0 u1 u2 u3 h112)
      have v7929:= L4 F 65 121 153 193 (fun u0 u1 u2 u3 => p8998 h12 u0 u1 u2 u3 h124)
      have v960:= L5 F 73 77 153 201 205 (fun u0 u1 u2 u3 u4 => p9049 h12 u0 u1 u2 u3 u4)
      have v7706:= L4 F 73 97 153 201 (fun u0 u1 u2 u3 => p9057 h12 u0 u1 u2 u3 h112)
      have v6791:= L4 F 73 121 153 201 (fun u0 u1 u2 u3 => p9064 h12 u0 u1 u2 u3 h124)
      have v589:= L4 F 87 97 153 215 (fun u0 u1 u2 u3 => p9162 h12 u0 u1 u2 u3 h112)
      have v3510:= L4 F 87 121 153 215 (fun u0 u1 u2 u3 => p9169 h12 u0 u1 u2 u3 h124)
      have v1004:= L4 F 97 113 153 241 (fun u0 u1 u2 u3 => p9216 h12 u0 u1 u2 h112 u3)
      have v468:= L3 F 97 121 153 (fun u0 u1 u2 => p9219 h12 u0 u1 u2 h112 h124)
      have v4802:= L6 F 55 65 87 183 193 215 p13481
      have v3384:= L5 F 55 87 121 183 215 (fun u0 u1 u2 u3 u4 => p13663 u0 u1 u2 u3 u4 h124)
      have v4512:= L4 F 55 97 121 183 (fun u0 u1 u2 u3 => p13713 u0 u1 u2 u3 h112 h124)
      have v6516:= L6 F 65 73 77 193 201 205 p14795
      have v617:= L5 F 65 73 97 193 201 (fun u0 u1 u2 u3 u4 => p14803 u0 u1 u2 u3 u4 h112)
      have v5511:= L6 F 65 73 113 193 201 241 p14807
      have v5812:= L6 F 65 73 119 193 201 247 p14809
      have v8233:= L5 F 65 97 111 193 239 (fun u0 u1 u2 u3 u4 => p14961 u0 u1 u2 u3 h112 u4)
      have v8385:= L4 F 73 97 121 201 (fun u0 u1 u2 u3 => p15659 u0 u1 u2 u3 h112 h124)
      have v5557:= L5 F 73 113 121 201 241 (fun u0 u1 u2 u3 u4 => p15693 u0 u1 u2 u3 u4 h124)
      have v847:= L4 F 87 97 121 215 (fun u0 u1 u2 u3 => p16534 u0 u1 u2 u3 h112 h124)
      have v3381:= L5 F 87 121 123 215 251 (fun u0 u1 u2 u3 u4 => p16584 u0 u1 u2 u3 h124 u4)
      have v5:= L2 F 40 168 (fun u0 u1 => p17224 u0 u1 h97)
      have v6251:= L4 F 44 52 172 180 p17236
      have v10:= L2 F 44 172 (fun u0 u1 => p17240 u0 u1 h97)
      have v7536:= L4 F 44 76 172 204 p17242
      have v7534:= L4 F 44 112 172 240 p17247
      have v11:= L2 F 46 174 (fun u0 u1 => p17255 u0 u1 h97)
      have v9:= L2 F 52 180 (fun u0 u1 => p17269 u0 u1 h97)
      have v8:= L2 F 54 182 (fun u0 u1 => p17282 u0 u1 h97)
      have v3:= L2 F 64 192 (fun u0 u1 => p17294 u0 u1 h97)
      have v50:= L2 F 72 200 (fun u0 u1 => p17306 u0 h97 u1)
      have v12:= L2 F 76 204 (fun u0 u1 => p17308 u0 h97 u1)
      have v37:= L2 F 78 206 (fun u0 u1 => p17310 u0 h97 u1)
      have v2:= L2 F 84 212 (fun u0 u1 => p17312 u0 h97 u1)
      have v13:= L2 F 86 214 (fun u0 u1 => p17314 u0 h97 u1)
      have v1:= L2 F 112 240 (fun u0 u1 => p17318 u0 h97 u1)
      have v0:= L2 F 124 252 (fun u0 u1 => p17322 u0 h97 u1)
      have v4:= L2 F 126 254 (fun u0 u1 => p17324 u0 h97 u1)
      have v7540:= L4 F 76 84 204 212 p17335
      have v7532:= L4 F 76 112 204 240 p17338
      have v3307:= L4 F 76 124 204 252 p17340
      have v2504:= L4 F 78 86 206 214 p17343
      have v7575:= L4 F 84 124 212 252 p17353
      have v932:= L2 F 4 516 (fun u0 u1 => p18043 u0 h66 u1)
      have v930:= L2 F 517 1322 p18045
      have v612:= L2 F 6 518 (fun u0 u1 => p18064 u0 h67 u1)
      have v2559:= L2 F 1323 1342 p18065
      have v6569:= L2 F 519 1342 p18066
      have v929:= L3 F 519 1323 1344 p18068
      have v2577:= L2 F 1343 1364 (fun u0 u1 => p18089 h261 u0 u1)
      have v927:= L2 F 1345 1366 (fun u0 u1 => p18091 h261 u0 u1)
      have v2578:= L2 F 1365 1384 p18109
      have v925:= L2 F 1367 1386 p18111
      have v6608:= L2 F 1385 1406 (fun u0 u1 => p18133 h265 u0 u1)
      have v923:= L2 F 1387 1408 (fun u0 u1 => p18135 h265 u0 u1)
      have v6609:= L2 F 1407 1426 p18153
      have v921:= L2 F 1409 1428 p18155
      have v478:= L3 F 28 156 540 p18169
      have v6333:= L2 F 1427 1446 p18174
      have v611:= L2 F 1429 1448 p18176
      have v949:= L3 F 541 1427 1448 p18177
      have v948:= L3 F 541 1429 1450 p18179
      have v398:= L3 F 30 158 542 p18190
      have v947:= L2 F 1449 1468 p18197
      have v6649:= L3 F 543 1447 1468 p18198
      have v6612:= L2 F 1451 1470 p18199
      have v610:= L3 F 543 1449 1470 p18200
      have v6613:= L3 F 543 1451 1472 p18202
      have v6614:= L2 F 1469 1490 (fun u0 u1 => p18221 h273 u0 u1)
      have v917:= L2 F 1471 1492 (fun u0 u1 => p18223 h273 u0 u1)
      have v6617:= L2 F 1473 1494 (fun u0 u1 => p18225 h273 u0 u1)
      have v6615:= L2 F 1491 1510 p18241
      have v915:= L2 F 1493 1512 p18243
      have v6618:= L2 F 1495 1514 p18245
      have v540:= L2 F 1511 1530 p18262
      have v601:= L2 F 1513 1532 p18264
      have v6621:= L2 F 1515 1534 p18266
      have v6624:= L2 F 1531 1550 p18283
      have v600:= L2 F 1533 1552 p18285
      have v6622:= L2 F 1535 1554 p18287
      have v6625:= L2 F 1551 1570 p18304
      have v190:= L2 F 1553 1572 p18306
      have v6627:= L2 F 1555 1574 p18308
      have v6630:= L2 F 1571 1590 p18325
      have v609:= L2 F 1573 1592 p18327
      have v6628:= L2 F 1575 1594 p18329
      have v602:= L3 F 58 186 570 p18337
      have v913:= L2 F 1593 1612 p18348
      have v6631:= L3 F 571 1591 1612 p18349
      have v729:= L2 F 1595 1614 p18350
      have v749:= L3 F 571 1593 1614 p18351
      have v914:= L2 F 1613 1632 p18369
      have v6633:= L2 F 1615 1634 p18371
      have v916:= L2 F 1633 1652 p18390
      have v6634:= L2 F 1635 1654 p18392
      have v918:= L2 F 1653 1672 p18411
      have v6635:= L2 F 1655 1674 p18413
      have v919:= L2 F 1673 1692 p18432
      have v6636:= L2 F 1675 1694 p18434
      have v920:= L2 F 1693 1712 p18453
      have v6637:= L2 F 1695 1714 p18455
      have v922:= L2 F 1713 1732 p18474
      have v6638:= L2 F 1715 1734 p18476
      have v924:= L2 F 1733 1752 p18495
      have v6639:= L2 F 1735 1754 p18497
      have v928:= L3 F 90 218 602 p18505
      have v6640:= L2 F 1755 1774 p18518
      have v926:= L3 F 603 1753 1774 p18519
      have v173:= L2 F 1775 1794 p18539
      have v479:= L2 F 100 612 (fun u0 u1 => p18547 u0 h114 u1)
      have v723:= L2 F 1795 1814 p18560
      have v618:= L3 F 613 1795 1816 p18563
      have v447:= L2 F 102 614 (fun u0 u1 => p18568 u0 h115 u1)
      have v6583:= L2 F 1817 1836 p18583
      have v3297:= L3 F 615 1815 1836 p18584
      have v944:= L3 F 615 1817 1838 p18586
      have v446:= L2 F 106 618 (fun u0 u1 => p18589 u0 h117 u1)
      have v912:= L2 F 1839 1858 p18606
      have v791:= L3 F 619 1837 1858 p18607
      have v911:= L2 F 619 1839 (fun u0 u1 => p18609 u0 u1 h930)
      have v561:= L2 F 1859 1878 p18627
      have v559:= L2 F 114 626 (fun u0 u1 => p18631 u0 h121 u1)
      have v560:= L2 F 627 1879 (fun u0 u1 => p18651 u0 u1 h950)
      have packedClaims : Replay.Claims (fun n => @decide (F n) (Classical.propDecidable _)) oldStore7 := ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨v7613,v404⟩,⟨v424,v612⟩⟩,⟨⟨v133,v605⟩,v239⟩⟩,⟨⟨⟨v552,v7547⟩,⟨v683,v479⟩⟩,⟨⟨v3910,v593⟩,v3904⟩⟩⟩,⟨⟨⟨⟨v4391,v6743⟩,⟨v3306,v6624⟩⟩,⟨⟨v5609,v383⟩,v1046⟩⟩,⟨⟨⟨v6661,v1835⟩,v2215⟩,⟨⟨v466,v617⟩,v1255⟩⟩⟩⟩,⟨⟨⟨⟨⟨v889,v6605⟩,⟨v164,v948⟩⟩,⟨⟨v2886,v555⟩,v242⟩⟩,⟨⟨⟨v6671,v933⟩,v1441⟩,⟨⟨v937,v7807⟩,v2654⟩⟩⟩,⟨⟨⟨⟨v211,v3454⟩,⟨v648,v916⟩⟩,⟨⟨v563,v5043⟩,v465⟩⟩,⟨⟨⟨v4337,v179⟩,v718⟩,⟨⟨v294,v3⟩,v299⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v2180,v5077⟩,⟨v958,v6608⟩⟩,⟨⟨v5984,v416⟩,v158⟩⟩,⟨⟨⟨v859,v409⟩,⟨v494,v912⟩⟩,⟨⟨v6838,v69⟩,v805⟩⟩⟩,⟨⟨⟨⟨v193,v290⟩,⟨v3253,v6628⟩⟩,⟨⟨v205,v3982⟩,v3022⟩⟩,⟨⟨⟨v464,v240⟩,v4123⟩,⟨⟨v3872,v5⟩,v44⟩⟩⟩⟩,⟨⟨⟨⟨⟨v760,v5076⟩,⟨v2043,v917⟩⟩,⟨⟨v59,v514⟩,v199⟩⟩,⟨⟨⟨v6338,v23⟩,v6664⟩,⟨⟨v268,v589⟩,v337⟩⟩⟩,⟨⟨⟨⟨v763,v3677⟩,⟨v4727,v922⟩⟩,⟨⟨v2848,v5670⟩,v3979⟩⟩,⟨⟨⟨v2440,v6390⟩,v4311⟩,⟨⟨v793,v4⟩,v508⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨v6660,v471⟩,⟨v792,v2577⟩⟩,⟨⟨v389,v595⟩,v566⟩⟩,⟨⟨⟨v33,v5947⟩,⟨v7533,v6583⟩⟩,⟨⟨v6240,v170⟩,v3149⟩⟩⟩,⟨⟨⟨⟨v716,v317⟩,⟨v4409,v190⟩⟩,⟨⟨v7095,v5003⟩,v253⟩⟩,⟨⟨⟨v262,v3336⟩,v705⟩,⟨⟨v461,v8385⟩,v78⟩⟩⟩⟩,⟨⟨⟨⟨⟨v356,v7243⟩,⟨v576,v6612⟩⟩,⟨⟨v150,v1122⟩,v36⟩⟩,⟨⟨⟨v4697,v450⟩,v165⟩,⟨⟨v513,v7929⟩,v5088⟩⟩⟩,⟨⟨⟨⟨v6279,v99⟩,⟨v249,v919⟩⟩,⟨⟨v562,v7081⟩,v349⟩⟩,⟨⟨⟨v813,v58⟩,v4497⟩,⟨⟨v129,v2⟩,v3970⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v43,v8179⟩,⟨v1772,v478⟩⟩,⟨⟨v285,v7664⟩,v66⟩⟩,⟨⟨⟨v2512,v680⟩,⟨v2786,v559⟩⟩,⟨⟨v6344,v582⟩,v532⟩⟩⟩,⟨⟨⟨⟨v34,v6385⟩,⟨v433,v729⟩⟩,⟨⟨v885,v80⟩,v782⟩⟩,⟨⟨⟨v297,v490⟩,v462⟩,⟨⟨v2472,v7534⟩,v342⟩⟩⟩⟩,⟨⟨⟨⟨⟨v254,v5091⟩,⟨v970,v6618⟩⟩,⟨⟨v734,v91⟩,v6662⟩⟩,⟨⟨⟨v104,v7373⟩,v92⟩,⟨⟨v400,v4802⟩,v713⟩⟩⟩,⟨⟨⟨⟨v6665,v152⟩,⟨v174,v928⟩⟩,⟨⟨v739,v6567⟩,v7549⟩⟩,⟨⟨⟨v140,v939⟩,v1727⟩,⟨⟨v3959,v2504⟩,v172⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨⟨v790,v157⟩,⟨v842,v6569⟩⟩,⟨⟨v52,v875⟩,v721⟩⟩,⟨⟨⟨v4100,v117⟩,⟨v286,v618⟩⟩,⟨⟨v1423,v6735⟩,v6198⟩⟩⟩,⟨⟨⟨⟨v530,v6682⟩,⟨v3303,v6622⟩⟩,⟨⟨v5611,v3755⟩,v5128⟩⟩,⟨⟨⟨v310,v2106⟩,v48⟩,⟨⟨v693,v5812⟩,v288⟩⟩⟩⟩,⟨⟨⟨⟨⟨v63,v619⟩,⟨v510,v947⟩⟩,⟨⟨v901,v6466⟩,v101⟩⟩,⟨⟨⟨v537,v2392⟩,v75⟩,⟨⟨v2759,v3699⟩,v4828⟩⟩⟩,⟨⟨⟨⟨v2647,v5054⟩,⟨v453,v918⟩⟩,⟨⟨v38,v5671⟩,v684⟩⟩,⟨⟨⟨v3940,v7716⟩,v121⟩,⟨⟨v366,v12⟩,v526⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v761,v784⟩,⟨v6492,v6609⟩⟩,⟨⟨v19,v6568⟩,v181⟩⟩,⟨⟨⟨v7303,v2522⟩,⟨v689,v911⟩⟩,⟨⟨v146,v70⟩,v5356⟩⟩⟩,⟨⟨⟨⟨v8492,v908⟩,⟨v4095,v913⟩⟩,⟨⟨v252,v864⟩,v40⟩⟩,⟨⟨⟨v7093,v302⟩,v745⟩,⟨⟨v2813,v10⟩,v35⟩⟩⟩⟩,⟨⟨⟨⟨⟨v374,v7343⟩,⟨v83,v6615⟩⟩,⟨⟨v344,v134⟩,v354⟩⟩,⟨⟨⟨v6668,v135⟩,v504⟩,⟨⟨v421,v1004⟩,v7560⟩⟩⟩,⟨⟨⟨⟨v8351,v105⟩,⟨v2658,v924⟩⟩,⟨⟨v2901,v491⟩,v815⟩⟩,⟨⟨⟨v1223,v112⟩,v3433⟩,⟨⟨v587,v7532⟩,v207⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨v551,v275⟩,⟨v942,v2578⟩⟩,⟨⟨v2304,v936⟩,v3484⟩⟩,⟨⟨⟨v107,v6372⟩,⟨v178,v944⟩⟩,⟨⟨v148,v438⟩,v7644⟩⟩⟩,⟨⟨⟨⟨v308,v298⟩,⟨v375,v6630⟩⟩,⟨⟨v42,v696⟩,v6787⟩⟩,⟨⟨⟨v3282,v259⟩,v823⟩,⟨⟨v1942,v847⟩,v237⟩⟩⟩⟩,⟨⟨⟨⟨⟨v445,v714⟩,⟨v799,v6613⟩⟩,⟨⟨v3395,v68⟩,v1492⟩⟩,⟨⟨⟨v420,v547⟩,v3483⟩,⟨⟨v3913,v7706⟩,v419⟩⟩⟩,⟨⟨⟨⟨v2539,v649⟩,⟨v3272,v920⟩⟩,⟨⟨v412,v1769⟩,v6669⟩⟩,⟨⟨⟨v3289,v3933⟩,v345⟩,⟨⟨v61,v1⟩,v1254⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v528,v890⟩,⟨v3948,v611⟩⟩,⟨⟨v674,v3164⟩,v977⟩⟩,⟨⟨⟨v501,v2496⟩,v1120⟩,⟨⟨v201,v3386⟩,v536⟩⟩⟩,⟨⟨⟨⟨v603,v4499⟩,⟨v432,v914⟩⟩,⟨⟨v175,v102⟩,v387⟩⟩,⟨⟨⟨v8540,v4815⟩,v3589⟩,⟨⟨v981,v9⟩,v2598⟩⟩⟩⟩,⟨⟨⟨⟨⟨v4392,v596⟩,⟨v629,v601⟩⟩,⟨⟨v772,v116⟩,v206⟩⟩,⟨⟨⟨v312,v200⟩,v8307⟩,⟨⟨v1030,v4512⟩,v4696⟩⟩⟩,⟨⟨⟨⟨v180,v732⟩,⟨v5747,v926⟩⟩,⟨⟨v184,v192⟩,v788⟩⟩,⟨⟨⟨v523,v257⟩,v267⟩,⟨⟨v2844,v932⟩,v118⟩⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨⟨⟨v160,v373⟩,⟨v531,v2559⟩⟩,⟨⟨v828,v5027⟩,v631⟩⟩,⟨⟨⟨v169,v62⟩,⟨v717,v723⟩⟩,⟨⟨v331,v907⟩,v4707⟩⟩⟩,⟨⟨⟨⟨v2693,v301⟩,⟨v673,v600⟩⟩,⟨⟨v5616,v2485⟩,v125⟩⟩,⟨⟨⟨v7628,v7542⟩,v39⟩,⟨⟨v55,v5511⟩,v1961⟩⟩⟩⟩,⟨⟨⟨⟨⟨v2636,v5370⟩,⟨v637,v398⟩⟩,⟨⟨v590,v3058⟩,v570⟩⟩,⟨⟨⟨v87,v524⟩,v41⟩,⟨⟨v3158,v567⟩,v212⟩⟩⟩,⟨⟨⟨⟨v6663,v7571⟩,⟨v123,v6634⟩⟩,⟨⟨v6677,v983⟩,v4276⟩⟩,⟨⟨⟨v3919,v155⟩,v411⟩,⟨⟨v264,v50⟩,v2599⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v3213,v2501⟩,⟨v2907,v923⟩⟩,⟨⟨v248,v607⟩,v255⟩⟩,⟨⟨⟨v667,v608⟩,⟨v236,v791⟩⟩,⟨⟨v5313,v900⟩,v457⟩⟩⟩,⟨⟨⟨⟨v441,v850⟩,⟨v5668,v602⟩⟩,⟨⟨v114,v804⟩,v306⟩⟩,⟨⟨⟨v3283,v244⟩,v852⟩,⟨⟨v1944,v6251⟩,v82⟩⟩⟩⟩,⟨⟨⟨⟨⟨v131,v7582⟩,⟨v2045,v6617⟩⟩,⟨⟨v3123,v109⟩,v759⟩⟩,⟨⟨⟨v1613,v266⟩,v97⟩,⟨⟨v6348,v3510⟩,v3237⟩⟩⟩,⟨⟨⟨⟨v3260,v733⟩,⟨v4958,v6638⟩⟩,⟨⟨v84,v2500⟩,v448⟩⟩,⟨⟨⟨v3864,v119⟩,v3435⟩,⟨⟨v227,v7540⟩,v4711⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨v2735,v903⟩,⟨v3313,v927⟩⟩,⟨⟨v208,v2514⟩,v978⟩⟩,⟨⟨⟨v243,v989⟩,⟨v755,v3297⟩⟩,⟨⟨v156,v941⟩,v796⟩⟩⟩,⟨⟨⟨⟨v856,v586⟩,⟨v910,v6627⟩⟩,⟨⟨v7798,v853⟩,v77⟩⟩,⟨⟨⟨v591,v187⟩,v7972⟩,⟨⟨v872,v5557⟩,v28⟩⟩⟩⟩,⟨⟨⟨⟨⟨v352,v682⟩,⟨v1494,v610⟩⟩,⟨⟨v31,v777⟩,v679⟩⟩,⟨⟨⟨v837,v780⟩,v124⟩,⟨⟨v704,v960⟩,v4704⟩⟩⟩,⟨⟨⟨⟨v737,v85⟩,⟨v463,v6636⟩⟩,⟨⟨v515,v7085⟩,v5587⟩⟩,⟨⟨⟨v3291,v549⟩,v4520⟩,⟨⟨v7432,v13⟩,v4805⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v6670,v527⟩,⟨v3947,v6333⟩⟩,⟨⟨v413,v938⟩,v95⟩⟩,⟨⟨⟨v3238,v122⟩,⟨v3270,v560⟩⟩,⟨⟨v3912,v3426⟩,v2652⟩⟩⟩,⟨⟨⟨⟨v27,v371⟩,⟨v408,v749⟩⟩,⟨⟨v24,v498⟩,v309⟩⟩,⟨⟨⟨v8034,v269⟩,v452⟩,⟨⟨v534,v11⟩,v3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨v2609,v1115⟩,⟨v321,v540⟩⟩,⟨⟨v440,v876⟩,v756⟩⟩,⟨⟨⟨v2375,v272⟩,v580⟩,⟨⟨v81,v3384⟩,v6337⟩⟩⟩,⟨⟨⟨⟨v786,v379⟩,⟨v296,v6640⟩⟩,⟨⟨v143,v480⟩,v380⟩⟩,⟨⟨⟨v256,v6300⟩,v2112⟩,⟨⟨v522,v7575⟩,v316⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨⟨v8355,v386⟩,⟨v417,v929⟩⟩,⟨⟨v472,v753⟩,v4414⟩⟩,⟨⟨⟨v7,v191⟩,⟨v834,v447⟩⟩,⟨⟨v209,v376⟩,v979⟩⟩⟩,⟨⟨⟨⟨v973,v789⟩,⟨v6507,v6625⟩⟩,⟨⟨v7800,v470⟩,v3247⟩⟩,⟨⟨⟨v2276,v437⟩,v161⟩,⟨⟨v2469,v8233⟩,v167⟩⟩⟩⟩,⟨⟨⟨⟨⟨v1419,v909⟩,⟨v320,v6649⟩⟩,⟨⟨v1716,v558⟩,v539⟩⟩,⟨⟨⟨v6286,v656⟩,v113⟩,⟨⟨v497,v630⟩,v4861⟩⟩⟩,⟨⟨⟨⟨v742,v47⟩,⟨v553,v6635⟩⟩,⟨⟨v986,v3379⟩,v3451⟩⟩,⟨⟨⟨v691,v45⟩,v1767⟩,⟨⟨v106,v37⟩,v3276⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v3470,v7245⟩,⟨v3943,v921⟩⟩,⟨⟨v53,v2788⟩,v699⟩⟩,⟨⟨⟨v838,v213⟩,⟨v426,v561⟩⟩,⟨⟨v935,v307⟩,v731⟩⟩⟩,⟨⟨⟨⟨v695,v5674⟩,⟨v336,v6631⟩⟩,⟨⟨v338,v110⟩,v442⟩⟩,⟨⟨⟨v7789,v2507⟩,v4117⟩,⟨⟨v525,v7536⟩,v30⟩⟩⟩⟩,⟨⟨⟨⟨⟨v223,v7580⟩,⟨v194,v915⟩⟩,⟨⟨v1720,v115⟩,v984⟩⟩,⟨⟨⟨v221,v141⟩,v6666⟩,⟨⟨v86,v468⟩,v643⟩⟩⟩,⟨⟨⟨⟨v676,v149⟩,⟨v7150,v6639⟩⟩,⟨⟨v325,v3387⟩,v378⟩⟩,⟨⟨⟨v521,v231⟩,v2306⟩,⟨⟨v313,v3307⟩,v477⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨⟨v821,v660⟩,⟨v2846,v925⟩⟩,⟨⟨v2804,v7545⟩,v369⟩⟩,⟨⟨⟨v899,v76⟩,⟨v251,v446⟩⟩,⟨⟨v620,v533⟩,v260⟩⟩⟩,⟨⟨⟨⟨v60,v2513⟩,⟨v434,v609⟩⟩,⟨⟨v57,v6204⟩,v1764⟩⟩,⟨⟨⟨v6092,v335⟩,v210⟩,⟨⟨v5190,v3381⟩,v54⟩⟩⟩⟩,⟨⟨⟨⟨⟨v196,v658⟩,⟨v2505,v6614⟩⟩,⟨⟨v3202,v138⟩,v127⟩⟩,⟨⟨⟨v894,v22⟩,v238⟩,⟨⟨v3008,v6791⟩,v2141⟩⟩⟩,⟨⟨⟨⟨v444,v1782⟩,⟨v2302,v6637⟩⟩,⟨⟨v1003,v512⟩,v1692⟩⟩,⟨⟨⟨v353,v3672⟩,v711⟩,⟨⟨v6799,v0⟩,v329⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨v8539,v783⟩,⟨v230,v949⟩⟩,⟨⟨v5372,v554⟩,v577⟩⟩,⟨⟨⟨v6667,v14⟩,v1439⟩,⟨⟨v785,v8303⟩,v743⟩⟩⟩,⟨⟨⟨⟨v222,v475⟩,⟨v265,v6633⟩⟩,⟨⟨v2670,v289⟩,v142⟩⟩,⟨⟨⟨v564,v770⟩,v340⟩,⟨⟨v6964,v8⟩,v4718⟩⟩⟩⟩,⟨⟨⟨⟨⟨v897,v6701⟩,⟨v7074,v6621⟩⟩,⟨⟨v410,v258⟩,v402⟩⟩,⟨⟨⟨v1612,v3308⟩,v3964⟩,⟨⟨v137,v6516⟩,v1616⟩⟩⟩,⟨⟨⟨⟨v4102,v2517⟩,⟨v96,v173⟩⟩,⟨⟨v4179,v245⟩,v1696⟩⟩,⟨⟨⟨v225,v415⟩,v407⟩,⟨⟨v905,v930⟩,v511⟩⟩⟩⟩⟩⟩⟩⟩⟩
      have packedSat := ReplayFast.finish_target 6 15 (ReplayFast.good4_fromStore2 (Replay.init packedClaims)) oldProg7 oldCert7
      exact LeafLink.finish (f := F) packedSat
    dsimp only
    intro m hm
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl
    · exact p603659
  dsimp only
  intro m hm
  have split : ∀ q ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325,662247732249915130834586356385012797448] : List Nat), q ∈ ([102090218006732679851279382669469133731510428610747356825124872,2349685397475281857793519670394729382488317538164083001579165124716162699967451786382108032508960118004535304,15548854365574325763698851885310453185865078665601888367882480391004207051523351431176,1803057496749367575745481244338017829200383256967360479001190537814863824904,24244236490998733803790410208548933523811846388342456328,5803157023750564986029780100651979873248407093325] : List Nat) ∨ q ∈ ([662247732249915130834586356385012797448] : List Nat) := by decide +kernel
  rcases split m hm with ha|hb
  · exact resultA m ha
  · exact resultB m hb
end C6PackedCovered
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R3.H1 := C6PackedCovered.covered
