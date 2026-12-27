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
