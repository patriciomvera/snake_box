import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^1004-1)/3)).log2 / 2
def combine (x y : Nat) := merge x y (pivot x y)
theorem sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) : Sat f (combine x y) :=
  correct a b _
theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i,a,_⟩ := h
  simp at a
end Replay
namespace Replay
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def put : Nat → Store → Nat → Nat → Store
 | 0,_,_,x => .tip x
 | n+1,.tip v,i,x => if i%2 = 0 then .fork (put n (.tip v) (i/2) x) (.tip v) else .fork (.tip v) (put n (.tip v) (i/2) x)
 | n+1,.fork a b,i,x => if i%2 = 0 then .fork (put n a (i/2) x) b else .fork a (put n b (i/2) x)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
theorem insert {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i : Nat) {x : Nat} (a : Sat f x) :
    Good f (put n s i x) := by
  induction n generalizing s i with
  | zero => intro; exact a
  | succ n ih =>
    cases s with
    | tip v =>
      have t := ih h (i/2)
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact t (k/2) | exact h 0
    | fork l r =>
      have L : Good f l := by
        intro j
        simpa [get] using h (2*j)
      have R : Good f r := by
        intro j
        have e := h (2*j+1)
        simpa [get,show (2*j+1)%2=1 by omega, show (2*j+1)/2=j by omega] using e
      intro k
      simp only [put]
      split <;> rw [get] <;> split <;> first | exact ih L (i/2) (k/2) | exact ih R (i/2) (k/2) | exact L (k/2) | exact R (k/2)
def run : Nat → Store → Nat → Nat → Store
 | 0,s,_,_ => s
 | n+1,s,i,code => run n (put 15 s i (combine (get s (code%32768)) (get s ((code/32768)%32768)))) (i+1) (code/1073741824)
theorem safe {f : Nat → Bool} (n : Nat) {s : Store} (h : Good f s) (i code : Nat) :
    Good f (run n s i code) := by
  induction n generalizing s i code with
  | zero => exact h
  | succ n ih => exact ih (insert 15 h i (sound (h _) (h _))) _ _
end Replay
namespace Replay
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
theorem finish {s : Store} {f : Nat → Bool} (h : Good f s) {i : Nat} (e : get s i = 0) : False := by
  have v := h i
  rw [e] at v
  exact refute v
end Replay
namespace Replay
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (2^(v%8192)) ||| readBits n (v/8192)
def val (a : Nat) := readBits 7128 (a/32768)
def fits (s : Store) (a : List Nat) := a.all fun n => get s (n%32768) == val n
def carry (s : Store) : List Nat → Store
 | [] => s
 | n::a => put 15 (carry s a) (n%32768) (val n)
theorem splice {f : Nat → Bool} {s : Store} (h : Good f s) {idx code n : Nat} {a : List Nat}
    (ok : fits (run n s idx code) a = true) : Good f (carry s a) := by
  have r := safe n h idx code
  unfold fits at ok
  induction a with
  | nil => exact h
  | cons b t ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨p,q⟩ := ok
    apply insert 15 (ih q)
    rw [←eq_of_beq p]
    exact r _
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
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  let w := w >>> 17
  let st := stepTok depth mask st (w &&& 131071)
  stepTok depth mask st (w >>> 17)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 131071)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 17) &&& 131071)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 17) >>> 17) &&& 131071)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 17) >>> 17) >>> 17)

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


-- Existing packedGroup decoder, adjusted from 60-bit words to 68-bit words, no change to Prog.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 295147905179352825855
    .w4 (x &&& mask) ((x >>> 68) &&& mask)
      ((x >>> 136) &&& mask) (x >>> 204)
  | d + 1, x =>
    let n := 272 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Replay.Sat f m
  | .node a b c d => Claims4 f a ∧ Claims4 f b ∧ Claims4 f c ∧ Claims4 f d

theorem init4 {s : Store4} {f : Nat → Bool} (h : Claims4 f s) : Good4 f s := by
  induction s with
  | tip m => exact fun _ => h
  | node a b c d iha ihb ihc ihd =>
    obtain ⟨ha, hb, hc, hd⟩ := h; intro i; rw [get4]
    split <;> split
    · exact iha ha _
    · exact ihb hb _
    · exact ihc hc _
    · exact ihd hd _

def fits4 (s : Store4) : List (Nat × Nat) → Bool
  | [] => true
  | (i, v) :: t => (get4 s i == mkLits 64 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 64 v)

theorem splice4 {f : Nat → Bool} {depth n : Nat} {s : Store4} (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth s a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hs
  | cons hd tl ih =>
    rcases hd with ⟨i, v⟩
    simp only [fits4, Bool.and_eq_true, beq_iff_eq] at ok
    apply put4_sound depth (ih ok.2) i
    rw [← ok.1]
    exact r i

end ReplayFast




namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2b90b9615ac56c15b457115b88781568afb1560a5b2964a5c0bb48550bbc2f90bd00e9050487604f87ec10f86400f786e10ff062e1c203fe18c064119e464218fc1ff154454e163c58d164413c04e813816300b402cc160098416b0ce812a04a01260c78122048011f000802e0204115 else 0xa9c23b08f4e5e3974e5c5ce172f5c68e463868e160730d3f07381d2074c1d80824d59052c149360c14836000cf35740ce0334d57032cd520324d51354172e5c649fc1dc075a1f847e21f8c9b331ec71027009bf1c2cba82e8c70d26c8c2526f4b995c50c0716e86782be065c2e5c671) else (if page < 3 then 0x1a586ab38c069538b86a61a48e201a94fdc387ce2a4100e293f5d73c40fcd7815ecd915d4973b5cc571d351853514d853b3598f873dc0f721410e193860ed53820e073ccce133848ece3b34e055ce8f350c0c30c0c24f430d14d8e399ce653990d8b36297455ce57305c1029d0a782b5 else 0x2770f47277cf494580e41457ce3f38ece3a44d0e3d38f11405d957605d657545d2173d5cc971e5c1cf591f687d61f347c81fd574d1c08f443ce50ae1c60f411c4cf3f41110433ce107041050963b986ec3fc46ef3b74edc42386f13b946eb3b8cfec1bb8fe83b6cee23f8506e3b84fe0)) else (if page < 6 then (if page < 5 then 0x30bd76f5db17625d5974a5cfd7204150c022fdcbfe2fe8c10304d1623038c0f30451612d4cbbe2f3d04c2ef4bce2ef12272f2d04a41252004008ff32c74ffb3fe4ff85dad7615d697555d2573e5ccd71f5c20a2228c8a2428b0a26456118b25949d43d389d32790f4d274918a278cf4b else 0x4f0c1e9500d37a4eeccfd342911533ccd104464cf7340d1113450cfa3415112343511647b0cfc341d114343cd125dcd7715db97695d6d7585d317415c8970b4284c6931a0c663214c7f42d8c80320d0b242dcc8146350b35dc97705db57635d5d74b5d0172130f8c48310d7503078c31) else (if page < 7 then 0x4f70893225d3da22587fb53987fa524148f536d48d537d48e4fcc601189c603184860b1b086c153954091af94061af54bc50146bf532540752e458353285b24f413cf531d3ce15954be4e2d4bb0eb83af0ec03b3524547651894780c443534f283560d554770d5147551d03514f153c4 else (if page < 8 then 0x35b939835cd397583cd72583160b547ccc2548952531bcc7331c8c8c3239599573cc8a543959c542550b577159a30554ee53a54ed53acb76534d4cf53494b32b18add2b1cacb2cfcb40558ca4c2a015b156c15af260098827b148027ad47f27a1482520547e248087021b88954f78894 else 0x527549c525d49f5279498526d6305994f293c54f173c7cf193d45487521948a52254843d5565c3d4d485590ceb23ab4ef158556143bc161139c564158f8deb37b0ded37ccdef3954e523945610394160e5834e4f5820d7c366d62a4f8d3e24f856244d88d48352cd6f4e68d744e65617)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x42e5661598d0bd597d0bb599168d5981084421d085426d501540d6534281505595909c5a1d6865945068415906653c906553e14f153d54ef53d14f753c14f653cd68940e902640b94d753654d5536105159e4fca3f00fc2402961c58696193e0cf9859dcf6c3de8f79528149a5264f78 else 0x5a416e7486921c57195c8486d5c5571d5cc57295c9569d1e1476d1df47751f747d91fa59d51f9464919546655a046596675679669466159f569166a59a16d645c1150452d14c45a116b45b163c55f563955f16385af116958ed6c544f90fc440910143f9123549966c59b90a7428d0bf) else (if page < 12 then 0x4d4d35557f16b85b893565b8d6ef4cd532f4cb15eb4cf96ae4ce933c57b134057c56b15b795e44bd52f34bc92ef4bc53095aad28c4a4128f5785295578d6d95ba55d949b526c499d26a49a527949f16995a5d69b49ed27f5b416eb48b523157515d548b1230574d68e48c95d85a496cb else 0x5acd6ac42a56a44229694415d68840f96833f596763db565b3cb164b3b2d63d58bce015888d7e581cd4d57cd5ea31d15da30155cd2e08ae356b9593265893f559c87354847e018b54c516294b80f494730c513ff5df97835e117855e213454d113434d3d34d4d416b45ad55fb5add6e1)) else (if page < 15 then (if page < 14 then 0x3bace0b3218b3a2ce4b322ca8b202c58b152c40b0f2c38b0c2c0c8811ad06b31ac86b11ac06ae1ab46a21a7869d1a7069b1a686991a6066d19ac66a19a4666198865f16c05a113443ea0f8c3e10cad6f44d1d3385bc92fd5bc12835bb92715bb52255ba920e5b811ea5b751875b31152 else 0x257c908241890424008ee23a88e423748d5232493922ec8b622b089f20ec83920d483420c884020c082f24d082946eccad24c43940e4438f0e383880e103830e083800f3c3760dd43690d903cd4c6825946c02570950253094425f32a424d24bc2470f2024447c91ef47b51174440eed) else (if page < 16 then 0x5e957a14a6123848d51a846991a1431d0c543110134040faa3ea0fa33e80f053c10f033a4ce913a40e8f3a28e843a00dc236fcdbc36e13334be4d3849bd1e434d91093b04e003294ca4327cc9e3274c9c3268c99325cc953358c922d78b5d2d50b4d2d28b4625c096f25b896c25a8964 else (if page < 17 then 0x39b0f9339a107139ace6a3144afe30909532990c26128ca3a26ac9aa4600c580b4cc570b408502138a3e0b3ca3825602cd255095925300c120a88271c443311c1c6e341e8c321c646f21c3c2d40b2008f00002c202382430508129045811404440b902d8083020808001f415003517a6 else 0x51a15ad51a95a95589469563958956215875591392557d47d51f1479519d4c053f142c577d51554354fa4e1d38551914634e0d3df4f493d14f2d3c94f193bd4ef13ba4ee137c4d5d3e04f353c14e553894e053634804f9447fcee93ba117c44d917439bce6e45dcd9944fd17a4511139))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x2e78c6451790fb2efc7ce1ddc98e56dd5b95a0565a595d6c159656db59616d5563d6d355d56c955cd62d5b196c4587d6bd5aed54958156d85b1d6c25af964959fd646592167e5a7964759f569c580960057015bf56f958d56d958a56d54965255578524d494565145f51bd5e851ad566 else 0x49ad07c28712892878c3a38553ed45b90f343bc97850c124b1e189a22944a2b3f393663cb83063ac07bc5094ab21ea47870eac3bb2af87a81f241d930cca0a37b85fc54f053340ed32805b0e0650c8aac49909850ee941e1ed0ba01bb4ad15000d75500901d17e8be118f4f6650d47c1) else (if page < 21 then 0x350467d18f03b4479849e5e750c943f50d81940a15551c63e1b6d38f0a48d4427e92da4bd14e40f28cea439943b51251c94e943b74dc4fa144c091d1840a0e0b2892144007553ef83b11e642b43d3151d3b30f303c489d54e843b20ed4cc8161525f1d7c9a352d094a0eb12db4e99262 else 0x203080a2020032251c94301542940b7c2820a0c0f903f00fa03ec06101886fa20906dd00f80e10904c212e0493e24f4d27349910e41ad06d4bf17a25e797995e617955e5178e286c3be436945c0be12105dfc5423514ed30a6545b338117f283ce0d3830beb0bed1d73740df82858a28)) else (if page < 24 then (if page < 23 then 0x3d489d6552837925f49fb552c38b550d43718293cc050cc5f3b90c6d4d9154c47009c41694fda2bd536546c555d4c7498125d10284bc05e25a4cb8a46b43c4506544a5508609505d00449d0de32ec53933d0039602112eb4204df20be92ad4ac4abd32f90003900cca205c816204880e else 0x54fcab436a4b8346e55534db036b2d0959718313943f2d3ad45c86154ac111a1e707b54e20ade275d2c21da8ed20c147961e74a3c1e551dc1ed878f4af8a3b1e80daa4b851a24d2479b2e9879701f102347611c70eb53ac4eb89762f9cbe854c0b9150a8dc81ee47b10ea88a24aa954d) else (if page < 25 then 0x17fc35e312cb730c04d4730591bd2a4cf2d0f0c37f4e6cddb376038d2df14e82ebcdd7187436146451900df43c54234c1b2f98be50e855cb0a30d6d184c2a34db51c60a885e30a2c2a946092d432a14364dd10364e083605074de2372c2ff0df0ddf1d602ea0ba0fe91ee918117783c2 else (if page < 26 then 0x189411d22848b53330ce70e40cb00f248f418912f717f415b30f0dde026118e1ec8e041fbc3c14cac15430a81572010911446d1da009152f08e0bae54b8705049cf2f4cb499c3c6cb1828845e03d8898244a1263376879e17592ed111c17c1f2cfcd315100130e494957f835d0d6d3b6 else 0xe289e1567538049152c8207074918e4218243d58655452d91db00bb4ef925d2628ac817701ed46b8bc00ab4794249886031e41980a68fb340392d24b3828e4e711590ed8c4747a4f45579d0f7316ca0437ec62c02885d032c915337e94401b2093b4ec52de22cc8fa0ea13140cd43a9)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x7b93f0439cb19496cab617bc5fb0a245f64c414223dc53af3acc9ce380d2a02b481660a94dce0a5d2e32740a4d1d0c60d4f4d2e01cfd2e502f8b87283543a1da47d743e8b645ea0ac9377028a0e8d2434af526e496102549695414aa014648614fb175c64507ac7c31d8475418452e4 else 0x26852ba0d8c5442ae46214c60ce1440c2a00a846331ea8a01495417e12749a83a950e91d2d2b444f10f12d9d3b71c74ad72b652161d2923436a1241494d0904a64aa91e112682b607531868a104a947750790cc114487451d04793193cb7428691b84b00c7c0aa83bf287497c057c169) else (if page < 30 then 0x4fd4aa71c7d0d506b91be23e053152d853914f91ab4d28ad4011cce923506d3089476656a0b6e1ce808d1cd88d82320d161bf94a3529023408880100f2c0434dd4cbb0844ec82f8c24e1b885c74b99242188076738bc37a18786b5422c9b11794760185c3bd0c55377331108c4358d09 else 0x2df853f25cd0164308fea561477c3c287ff0ab9228393430048e530e0ba4b700b982e74fc45bf22e08991b30b5622d0dbe1dd011b02fd3a44ea4feb2cf0e961e3505c03b8e1031e10b12d814530690e2501306363a7093356f0aa53ff8b51329929c2d890ca3ec04933ff099f241ca35)) else (if page < 33 then (if page < 32 then 0x1bc0b01c987b81ca8727239d24d344cd023444d151e8872349593f93ea4af938740454c092b81cc8c144a914ec3030f601dc873334202cb288d4dd247872e1e013582ae09052294e4815f48a423ecde60250e4236f4db939291a51b406d423a50184d68b57151d0f441ece281474b45 else 0x64418f4627586f601d87d63cd8a363bd8d6628592661c58a46289868619d8b8639d8ca61b9911633593b5fe591664c59335f2ce0e49d91d93b4485a2eb4e4c172c5731d8c0f005f41451688969350d3fc2b7cb9f2e309af38d52b946e8634232c0ca1c948a023b48ca52d48b90714407) else (if page < 34 then 0x66159886a5da1d69a99dc6551a27660194d68659e267999e467b19e16781a9267a59e36795a1c68819e86779a1565c998667e5a816545a5267c19c76911a9d6915a2d699da4d6929aab6aa9a6f6995a7a685da6c6a519fa67f19fb6a859ee65118e562d988664b97db622191b64a1894 else (if page < 35 then 0x6d6dbe16d21ab76cf1b3b6cadb8c6c61b0f6d71b656d65b816cf5b836ac9b0a6c8db856cfdb676cbdbcc6de9b586c51bc66df9aeb6d79abf6ca9b686e51abe6cb1acd6f21b5a6f69b126b29aba6d89aef6dbdb116d51aea6bb1b6466899b3669d9c4675d96666119836775a286645a5d else 0x1be86ac1b576f91bd26eb1ae96bf5b5d6c79ac16e25ba26c4dac26ad9b3a6b6dac06b69b4a6ce1b436eb5b976c5dace6b4db8b6cb5ba36de5af06b11b8a6b2db556c55ad06e21b04))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x45c0d602ec02901600b803b8047014803902cc05a032811700d8063013404602d40d40184097045c0b1045c01c045c042045c0c203d00620088050015811601940850154026002c02501500ba02b80db032007d002800003d4006029808601ec02802d00bc039c0aa024808802100bd else 0x45c117034c0490394064045c0de018001204481130330117007406e044009502c00e4014c11701c010601d406d02b404302280d701b009b022c05903a0023045c0c5033410c02dc10902ac117019c0a1028c05d03f4003043800201140990250108043c04b005c02d03e006803640b2) else (if page < 3 then 0x3a8090045c117045c020045c0da0404117045c04401bc117045c117045c0a7045c01a02a41070408014045c11701ac117045c0960128117045c03c045c117045c117045c117045c117045c04f0144117045c0eb045c04e03f80df03a40d0045c0c60044117045c02c045c0720428117 else 0x45c11701dc117045c11700e011703b411700840d8045c073045c117045c117045c117045c117045c117020411703f011702d80cf03980f0045c117045c117045c117045c117045c117045c105045c117045c06602e4117045c117045c117045c09102bc117045c117045c11700cc02e)) else (if page < 6 then (if page < 5 then 0xa80d1045c0fa045c117021c00501e000803bc079020c117045c117045c0ff017c100045c00c0338117045c04c01d0117045c1170300117045c117023c07c045c01f045c117001c117045c11702b001b045c117045c09e045c117045c0e2045c115032c117045c117045c117045c117 else 0x45c1170208117045c03a00ec0be045c08c0090117045c117045c117045c117045c0c402a0117045c117045c1170354117045c117045c013045c117045c117045c0c1045c117045c117045007e045c104000402b045c1170348117045c117045c117045c1170268117045c0a203ec117) else (if page < 7 then 0x45c00901a807a00c8117045c117045c117045c117045c117045c117045c117045c117045c1170270117045c1170290117045c048045c117045c117045c117045c117045c117045c117045c117045c0c9045c117045c117003c117045c117045c117045c117045c117045c117045c117 else (if page < 8 then 0x45c117045c117045c117045c117045c117045c11700d0041045c05e045c010030c117045c117045c117045c117045c117027c117045c117045c117045c117045c117045c117003410b045c11700f4117045c117045c11700bc03003b0117045c117045c117045c11701fc11700d4117 else 0x45c117045c117045c117045c117045c117045c117045c037045c117045c117045c117045c117038400e03e41170280117045c117045c11700c408e045c117045c117045c0e3045c117045c117045c117045c0bf045c0f6045c1170260117045c11701d8117045c117045c03e045c117)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c1170054117045c117045c0160294117045c117045c117045c117045c117045c117045c117045c117045c1170200117045c117045c117045c05c else 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117) else (if page < 12 then 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c0270100117045c117015c117045c117045c117045c117045c117045c117045c117 else 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117)) else (if page < 15 then (if page < 14 then 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117 else 0x45c117045c117045c117045c117045c117045c117045c117045c117045c11703700c7045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117016c03f045c11700100e0024c10d045c117045c117045c117045c117045c117045c117) else (if page < 16 then 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c01e else (if page < 17 then 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c071045c117045c117045c117045c117045c117045c117045c117045c089045c117045c117045c117045c117045c1170274117045c117 else 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x45c1170444117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117023411700640dd045c117045c117045c117045c117045c117045c117045c117045c117045c117 else 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c069045c117045c117045c117045c117045c117045c117045c117045c117045c11703cc117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117) else (if page < 21 then 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c11703c8117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117 else 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117)) else (if page < 24 then (if page < 23 then 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117 else 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117040c117045c117045c117045c117045c117045c117045c117045c117) else (if page < 25 then 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117 else (if page < 26 then 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117 else 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c0f1045c117045c117045c117045c117045c117045c117045c117045c117045c117 else 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117) else (if page < 30 then 0x60117045c117045c117045c117045c117045c117045c11703dc117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117 else 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117)) else (if page < 33 then (if page < 32 then 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117 else 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117) else (if page < 34 then 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117 else (if page < 35 then 0x45c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117 else 0x117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117045c117))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x2080e406e0358203f01c80de6c07601f00e006e032013005a6c0b601f00e006e032013005a6c0b603b00e006e032013005a6c0b603b00f8070037013005a6c0b603b00f806e032013005b901b80cc04f6a07501a8056d40ea03901ada80e406a015b503a80d40676a03901a80ced4166035019cb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e02600749814c06601b00a004e0220035380dc04e007a701b80bc04fb80bc04e00781030810404384082021008e1020808403384042019008e1020808403b8404201d008c101080740338408202100fe1010807c0230404201f00ce102c80840333205901c8066640b202100ccc80e40420199901080640133203900c80566404201900acc80e403201799010806402f3209700c805e5c0ae017003cb80dc02e007ae03700b801f700f806402f5403a015002d500c805400b1004801400600110070030011100480140060020008803801910048014006002000880300111e04f017803e3c09e00f003c780bc01e0079e02f007801e780bc02200f8f008803c00f7804401e007f804401e007840220050018008002400c00484022009002800c004001200492019004801648064012007,0xef20ec40e960e320dce0d6a0d060ca20c750c460c170be80bb90b8a0b5b0af70a930a2f09cb0967090308d408a508780849081b07ed07bf079107630735070706d906ab067d064e061f05f005c1059205630534050504d604a70478044a041d03ef03c1035d02f9029502660237020801da01ac017d0150012400c0005c002e0000) else (0x14c06601b00b805002681100194a06501a80b404c02581080154a06501a80b404e02581080159604f026812f5813c09a04bb604f026812e92141a484de9212fe906481a4093c40d2051024e102c81440934803401600a004902301100114806401a00b005002481180894806401600a004902301100114806401a00a004902301100114806401a00b004902301100114806401a00b00500248110011920690248027240d2049022e3812408e007ae049023801f1c09e049023cf024811c00f5c09e049023e2813408a005c502a813408b5409a045002e2812408a005c502a812408b54092045002e281340920459a049022801728134092045aa04d024811682137a084be800c0040010407c03c01c00c2800c0040010407c03c0180082800c004001040780380180082080e40620218203f0188086080fc072021fe03f01b80befc0fe04101fff02080fc03f7e04101f80bff810407e02f8203f017807efc08203f01bff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec05f0407e03b01bce424f0207902080e6700b803c00e406c0340140063c8104072019f204101c80d6080e406a019f204101c80de080e406e019,0xdbd0d590cf50c910c620c340c060bf00bda0bc40b950b670b390ad50a710a0d09a9094508e108b208830854082607f707c9079b076c073d070f06e006b106830654062605f805ca05b4059e053a04d604720444041603e803ba038b035d032e030002d202a302750247021901eb01bd018f0179014a00e600b8008a005c002e0000)) else (if page < 3 then (0x7902c8124033e40c205900cec81840b2049c20590248067c81840b2049f205902a8066c8154092019f205902a8127081640aa019f206102c8157081640aa049f205902b8127c81840b2057c205902b8127081640ae055ab85070817c0b2057ab03580ec05e02c015c0a4046ab03580ec05e02c015c08c016be057029811eaa14daa8506aa137aa84bea80d403a01700b00550290112a80d402e01600aa0520220052a80d403a01600aa0520220052a80d403a01700b00550220053a81640aa045e605702a814e040e2061028e881c40c2051e20610288047440c2051024f10308144093c40c2051026f10288134093840a204d024f1030814409fc40a204f024e1028813c093c40a204f026e1028813c09b4409e04d024d3c283c40de051027d3819c05e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076781bc0be04fbe04f023803f7817c09e047cf037813c0979e05f027812f7817c09e04bde04f025811ef813c096047a685269a141a684de9a111a603300b8050026812808800ca603300d8050026812808800ca603300d805c028013409400c,0xd1f0cf10cc30c940c660c380c0a0bdc0bae0b800b520b240af60ac80a9a0a6c0a560a2809c409600932091c090608f008da0876081207ae074a071c06ee06bf069006620633060505d705a9057b054d051f04f104c3049504670451042303bf035b02f702c8029a026c023d020e01e001b20184016e01580142012c00c800640000) else (0x3881bc0ce02fe206f033813f881bc0d602fe206f035813fc41d2071034f481c40d2049e903c81c40d3e40e2069024f90348194093c40d2065024f903881a40cbe40d2067024f1034819c093e40e2069033d842af610aad8429f610a6d84293610a0d8426f61097d842236007002000c205e02e01600a16007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041840be05d010d7c2975e06f01f80be05a02b013803dbe07f02f813ff817c0ae04fdf03f81840bffc0c205f00fef81840be04fc205f027807ff81840be04fdf030817c0affc0c205f02be102f815c09ffc0c205f02de102f816c0affa0dd03e8177740fa05d026fd02e813403bba07d02e8157e81740aa01ddd02e815409bf40ba055026ee81f40c205dfa06102e8077740c205d026e102e813403bf40c205d026ee81840ba055c205d02a8077e81840ba055c205d02a8137e81740b604dfa05d02d8157e81840ba05bc205d02d8137081740b6055,0xbe20bb40b860b580b2a0afb0acc0a9d0a6f0a410a1309e509b70989095b0945092f0919090308ed08d708c108ab0895083107cd0769070506a10673065d05f905ca059c056d053f051004e204b404850457042903fb03cd039e036f0341031202e402b502870258022a01fb01cd019f01700142011400e600b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0xfe07d03d80eef2171bc8586f2155bc8536f2149bc8506f212fbc03e010007903b01d00d0058bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f903c81a4073f207903a80e7e40f2075034f903a81a4073e40ee06901cf903b81d4073e40ee075034dd81ec07e03c01dc0e406601b7b81dc0ae037f703f81dc06fee07f03b815ff81dc0ae037f703c81dc06fe40ee05701bfb81fc0f2077fe07903b80dff81e40ee057f2077039815ff81e40ee073f503e81d40abf40ea06502af903a815406bf40f207502afd03a81cc0abe40ea07302adc42c3710aadc429f710a6dc4293710a0dc426f71097dc42237004001c40dc06c03401400617007802000e206e03601a00617007801c40dc06c03401400617007802000e206e03601400617007802000e206c0340140061e207103781a7c41de071037db81dc07e03781a80cc04e0177781bc09e02fef03f81bc09ffc0de04f017f781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04f,0xc980c6a0c540c3e0c280c120bfc0be60bd00b6c0b080aa40a4009dc09ad097e094f092108f308c508970833080407d507a607780749071b06ec06be069006620634060505d705a9057b054d051f050904f304dd04c704b1049b0485046f045903f50391032d02c902650236020701a301740145011700e800b9008b005c002e0000) else (0x9f048823c10f900a8048022410c084004548264122089a904c822410b52099044821e020810308106020810388106020810388186040e2061020c04102079020c04102079030c081e40c20418103c81c40830207903881860208103e8106040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718103f81840830207f0388106040fe071030c081fc0f20418103f81f40837f0bcdfc2e37f0b0dfc2af7f0a7dfc29b7f0a4dfc2837f097dfc2237e07f02000fe07a03b01b80bd7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfe07f03780fff81bc0be03fff03f81dc0bffc0ee05f01fff03b81bc07ffc0ee06f02fff81fc0f605ffe07b02f80fffc0fe07b037ff03d81bc0bf7d0bcdf42e37d0b0df42ab7d0a6df42937d0a0df425f7c04001f40f407403601700797c07e02000fa07a03601700797c07e02000fa07403601700797b0a5de81f407e03d81c80d405a01d7d81fc0f603b,0xbb40b850b2f0b000ad10aa20a720a420a1209e309b309830954092508f608c6089708680839080a07db07ac077d074e071f06f006c106ab0695067f06690653063d0627061105fb05e50581051d04b90455042603f803c9039b036d033f031002e202b30285026f02590243022d0217020101eb01d50171010d00a90093002f0000)) else (if page < 7 then (0xb7057829c10f520a7043809edc1520a7013db82a414e087af054829c04f820a104c8087841820a104cd08264122021e10508264123820a104c82470414209d04cd08274132091c1050827c1334209f04c8247601700a004c8258128088b8050026412c0940440063601700a004c8258128018d805c026412c0940440063601700a004c8258110018d805c028013209404400636414209900cdc8284132019d905c8284133b20a104c82276413209500cec826412a089a104c8254033b20a104c825684132095044d0826412e019d9050826412f4209904b82268413209704aeb02d813c097049021802dae0b704c825e6412e08700beb826412e087b704c825c10fae09f04c825e7c132097043da826412a015d505a826412b6a09904a8216d413a09904ad8028012208e0460220021a00a004882381180880086802c012208e0460220021a00b005002441180880086882c4142091d1050824411fa209104782374419e091047e702b813c08f045021801d9e08f043803f3c15e08f043e7824411e00faf048823c01f9e0af048823e7c12208f007e7827c12208faf04f824411f2208f043803f3c12208f043d7824411e087,0xd940d650d360d070cd80ca90c7a0c4b0c1c0bed0bbe0b8f0b600b310b020aac0a560a0009aa095408fe08cf08a008710842081307e407b507860757072806f906ca069b0645061605e705b80589055a052b04fc04cd049e046f041903c3036d031702e802b9028a025b020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x32418a085022f2832418a085d5064831408baa0c90628217941aa0c9062e6832418a045e5066832418baa0cd0648316000c105f02f01700b00506082f81780b805802800810106082c41430106082fc143800bf05d02d815c09e01f7f030017e0ba05b02b807dfc0c005f82e816c09e01f7f82fc15e03fff05f82dc07ffe0bf05b82bffc17e0bb05be082fc13e03fff06082fc13ffe0c105f82bf0417e0af04fe082fc16e09fff06082fc177820bf05d82bee416a09901cfc82e416a099b905a82a4133820b905a8266e416e0b504cfb02f81700b7053025806dee0b7059825edc1660a704bdf82dc166097f405e02e016a0b20520252f01700b50590290128034f405e02e016a0b205200d3d01780b50590290128034f405e02e016a0a404a00d2e416a0a501ade82d4166035b905a82cc14be40ba05b02cc1440920197982d4166033f305d82d4167e60b705a82ceec16e0b5059f702c015e0aa053023805ddc0be05802bc15408e0177782bc14e02fef057829c11f7e0af05380befc15e0a7047d782ac11e02fef05782ac11f7e0af055823ebc1560a7047dc02c01520a60520220051cc0b605702a014e0a20137302d815c0a7051021804d6e0a7043809f9c16e0a7043d7829c10e027,0xe5a0e2b0dfc0dcd0d9e0d6f0d400d110ce20c8b0c350c050bd50b7f0b290ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f08700841081207e3078d075e072f070006aa065405fe05a80552052304f404c5046f0440041103e203b3035d030702d802a9027a024b021c01ed01be018f013900e3008d005e002f0000) else (0xf10688334123c20d106682474419a0c9048f8834419e091e1068833c123a20cf06482474419e0cd048e8833c19a0c9ff077837c19fdc0de068033c1940c60276f034019e0ca063023809ddc0d0067832818c08e0277703781a00cf063023809ddc0de067832818c08e02777833c11e04fef067831c11fbe0cf063823fbc19e0cb047ef833c19608fcf065831c11fde0d1067813fbc1be0d1067e8833c18e04fd1067831c11fde0d1067832fb01b80d0066832811804cec06e034019a0c404601334419a0c5026f6834419a0c5dd068833418b9a0cb06281374419a0cb062ed833419604beb06d8334197b60cf066832f601a00c90630310110048e8068032418c0c40440123a01b00c90630310110048e806c03401920c60440123a01b00d00648310110048e90688324093d20c90628127641920c5024f483641920c5d10648314093d20d10648317641a20c9062e4831c18a049d9064831c18bcc0ce064031c18408602367831c10e047e706b833c18fce0c9063821f5c1920c7043e7832418e087e7067832418fc80d4066032018a0c20426a03301900c50610210089c80d4066031418408402266831410a045e5066831410baa0cd06281175419a0c5042f2835419a0c5,0xe300e010dd20da30d740d450d160ce70cb80c890c330bdd0b870b310adb0aac0a7d0a4e0a1f09f009c1099209630934090508d60880082a07fb07cc079d076e073f071006e106b2065c060605b0055a050404d504a604770448041903ea03bb038c035d030702d802a9027a024b021c01ed0197014100eb00bc008d005e002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x6f835c19e05fff06f835c19ffe0df06d833f7c1b60d702fef836c1ae0cfe106f833c0bffe0e106f833ffc1c20df06bf0837c1ae0cfe006e83681a80cc04e0173f01c00dd06d033013805cfc06e83681a80cc04e0173f41ba0cd02efe837419a09dfd06e835413bfa0dd06a8337f41c20dd02efe83841ba09dfd070837419bc20dd06a8177f41c20dd06afe83741b60d5dd06d835419bf40de06e036c1a40ca02d7c03801b20d606a03200b1f20d904c8167e41b20c904cf08364132059f90708364133c20d90648267e41b20d504cec8354192099e106c8354133f20d906b8267641ae0c904cf083641ae099d906b8354133c20df06c835fd81bc0d806b834818c056de06c035c1a40c604b015bd81bc0d806b831812c056f706b831c12fee0d7069825f5c1a60c704bef835c1a6097df06c835c0afbe0d906b834fd01b80d806a8348128054f406c03541a40c404a0153d01b80d50690310128054dd06c83540abba0d906a8317741aa0d3062ec83541a60c5f206d03581a60c2049014b6c1aa0d3029ed835c1aa0d3f0070034419c0cc0640143c41a2091028f08344122051f10708344123e20d10648247841a20c9048e88334122051,0xdbb0d8c0d5d0d2e0cff0cd00ca10c720c430c140bbe0b680b120ae30ab40a850a560a2709f809c9099a096b093c090d08b708610832080307d407a507760747071806e906ba068b065c062d05fe05a8055204fc04cd049e046f0440041103e2038c033602e002b102820253022401ce019f0170011a00eb00bc008d005e002f0000) else (0x7c83dc1e60d7ff07c83dc1e7ea0d505a81d7f41ea0b503afe83d41aa0b5fd07a839416bf20f505a81d7e41ea0d505afc83d41ca0b5fd07c83d416bfa0f507982d7e41ea0f305ac001e20ee07603a01a00b08003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41d80e806802c00e10107883440e3e20e906881c6020f107481c6020f10778347c41de0e9038f7833c15e06fff07782bc0dffe0ef06781bffc1de0cf057f7839c19e06fff077839c19fde0eb06782bffc1de0eb067f883bc19e06ff1077833c15ffe0f107782bffc1e20ef067f883bc1d60cfff07883bc1d7f40ee07603ac1940aa0357c03c01d20e607203200d1e00e907303901900a80347c03a41cc0e406402a00d1f20e905481a7e41d20c9034fc83c41d2069f907883a4193f20e907282a7e41d20e5064f883a41ca0a9f10748394193f20f10748397a41ce0c9034fc83a41ce0c9f907883a41cfec0ee074039c18c0a60337083781b80d806802800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c03401400608083841a2061e106e8344143c20dd06c8347841be0dd068ff03801be0da06b02780bdfc0e006f835819c09e02f7f837c1ae05f,0xe3b0e0c0ddd0dae0d7f0d500d210cf20cc30c940c650c360c070bb00b590b030aac0a550a2509f609c6099609670938090908da08ab087c084d081e07ef07c0079107620733070406d5067f062905d3057d054e051f04f004c1049204630434040503d603a70378034902f3029d024601ef019801680139010a00db0085002f0000)) else (if page < 12 then (0x10107f83c41030107f83e41030107f83e41830107f83e41c30107f83e41e30107f83f41030107f83f41e30107f83f41f30007f83e81ec0ee06f01fa000ff07d03b81bc0be03f7f83e81ec0ee06f02f80fdfe0f706f82fffc1ee0ef03fff83dc1de0dfff07d82fc0fffe0fb06f81fffc1f60df05fff83ec1ee07fff07d83dc17ffe0fb07b837ffc1f60f7077c001fa0fa07a03b01b80bc8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f2020fd07681f6020fd07a8377ec1d60bb03dff83ec1b607bfd07d836c0f7fa0fb07982effc1fa0fb03dff83f41f60bbff07e83ec1d7fe0fd07d83ce000f907b03d01d00d805c4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f10107c83640f30107c83a40f30107c83a41b3f20f50748366020f907a8367e41ee0e903cc041f20f703cfc83dc1ea0e98083e41ee0f5ff07b82dc0effe0f706b81dffc1ee0d705bff83dc1ce0b7f907b82dc0eff20f706b81dfe41ee0d705bfc83dc1ce0d7ff07c83dc0effe0f907b82dffc1f20f706bff83e41ee0e7,0xe250df50dc50d950d650d350d050cd50ca50c4e0bf70ba10b720b430b140ae50ab60a870a580a2909fa09cb0974091d08c6086f081907c2079207620733070406d506a606770648061905ea0593053c04e5048f043803e103b103810351032202f202c3029302640234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1e107077c1bddf02f7741b9dd02e7641b1d902c75c1add702b7541a9d502a74c1a5d102873c19dcf027734199cd02672c195c9064724091c706371c08dc5062714089c10606fc17dbf01f6e4171b901c6dc16db701b6d4069b30596bc15daf0176a4051a705369c04da10506840419900c65c12d9700b6541299100863c11d8f0076241110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006e036c1b40d906b83501a60d0066032c1940c806383110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60d906b83501a60d0066032c1940c806383110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06b83501a60d0066032c1940c806383110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031d0107f03f01f00e00600202020fe07e03c01c00c00404041fc0f807803801800808083c41c20818083e41820818083e41c20818083e41e20e18083f41e20e18083f41f20c18083f41f20e18083f41f20f1,0x107d10671051103b1025100f0ff90fe30fcd0fb70fa10f8b0f750f5f0f490f330f1d0f070ef10edb0ec50eaf0e990e830e6d0e570e410e2b0e150dff0de90dd30dbd0da70d910d7b0d650d4f0d390d230d0d0cf70ce10ccb0cb50c9f0c890c730c5d0a65086d0675047d0285022e01d701800150012000f000c00090006000300000))) else (if page < 15 then (if page < 14 then (0x1f20f106681e40e204df906683240f204d024fe83c417e07d03880fff41f20b503e81e406bfa0f705a81f40ee035fd07882d40fa07101afc838416a07903080d7f41aa0b503e815406bf60cd05a81ec09a035f106682d40e204d01afc832416a07902480d7c41920b5038812406bfa0c105a81f4082035f906082d40f204101ae9830416a05302080d7f416a0a703e80d404ffa0f904c81f40f2019fd07882640fa07100cfc83c41320790388067f41c209903e8184033f20e104c81e40c2019f107082640e206100cf483841320690308067e419a09903c8134033fa0c904c81f4092019f906482640f204900cfb83241320770248067d419209903a8124033e20c904c81c4092019e106482640c204900cef832413205f0248067e416a09903c80d4033e20b504c81c406a019e905a82640d203500cf082d413206101a80675416a09902a80d4033920b504c812406a019c105a826408203500cfe838412e07d030805ff416a09703e80d402ff60c104881ec082011c104c8244082019008da826412203500c8046cc1320910198064023c2099047818403200f804201008203fe07efe83f3fa07cfd83ebf607afc83e3f2078fb83dbee076fa83d3ea074f883c3e2070f783bbde06ef483a3d2068,0xe790e300de70d9e0d550d0c0cc30c7a0c310be80b9f0b560b0d0ac40a7b0a3209e909a00957090e08c5087c083307ea07a10758070f06c6067d063405eb05a20559051004c7047e043503ec03a3035a031102c8027f023601ed01a4018d01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x1800ae02000bbf815007e0147e02a00f8028f805401e0051e00a803800a3801500600146b02a00ac028d405401500519c0a802700a33015004c0146402a0090028c305400a2a0086028c005401000516c0a801b00a2b815002e0147e01f0047e0070011eb0158047a8054011e6013004786023c0020008ed806c023a805180a2a0050023f004981c300126040a804980a3f812007e0087e02400f8010f804801e0021e00900380043801200600086a02400a8010ce04801380219809002600432012004800861824002120043008600240080010a804800a002120023008498240021fc08b03f7e01f0017e008b0387801c0017ac056005ea01500179804c005e1802f00116040c0020002ea0116028a8014002e4011601090008002ffc1fa0f103f81f40e3fe0f907881fc0f2071fd07c83c40fa079038fe83e41c207d03c8187f41d20e103e81a40c3fa0f906681f40f204d,0xa950a660a370a0809d909aa097b094c091d08ee08bf0890086e084c081d07ee07bf079d077b075907370715070006de06bc069a067806560634061205e305b405850556052704f804c9049a046b0449042703f803c903a7038503630341031f02fd02db02b9029702820260023e021c01fa01d801b6016d012400db009200490000)) else (if page < 16 then (0x6ee36dec4358ff03f00fc07cfe07c01f80f1f80f803e01e3f81e007e0387e03c00f8070f807801e00e1f80e003e0183e01c00780307803800e0060fc06b01f00ade00d6038015bf01a807c02a7c03500f0054f006a01c00a9c00d40300153f019c07c0277c03380f004ef006701c009dfc0cc03f0133f019807c0267c03300f004cf006601c0099c00cc0300133581980560266a03300a804cfc06401f0091f00c803c0123c01900700247003200c0048fe06181fbf018607cfc03e010fe0186078f006181c3c00e0043e006181833018604cc80618123f818007e0207e03000f8040f806001e0081e00c00380103801800600206b03000ac040d406001500819c0c002701033018004c020640300090040c3060010300086040fe05b01f806df80b603e00dbc016c07001b6a02d80a8036cc05b013006d800b602000dbf015c07c0177c02b80f002ef005701c005dc00ae03000bb5015c0540176602b809802e,0xb030aeb0ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b063c060d05de05af0580055e053c051a04f804d604b404920470044e041f03f003c1039203630334030502d602a7027802560234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 17 then (0xf605b025fb02d814ed814c097ec0be05bbe05b025dd02d812fe810407b0407a035fa03d01dfb01d80afd80ec067ec07e03be2031008f102080c7880c405f0406202fed036de80f768037680f7d006ed012fa025da031c401be80c7680aeb006fa02bab015f602f015ea025002d6023940477c07e01fbe01f007fe02100fdd01080776c0b77603b9f00fce8077b00fc680366807401b3401a0059a011006f402200d8803400be00b8e027003c7007801e7004801ee009003f802400f1402a0059402a0058a009002ca009002d4012005d00480161c00f0a005e046ef,0x6dc06bb069a067906580637061605f505d405b3059205710550052f050e04ed04cc04b704a2048e047a046704530440042c0419040603f203df03cc03b703970377036403510330030f02ef02ce02b902a4028f027a026702520231021001ef01d001b101a0017f015e013e011f010100e000c0009f007f00600042002d00180000) else (0x528237b41636208dbd058d88296ac11b7a0abb1055f582bc157760af055f282d414b6a0a5042da82a414bbe09f047df827c11f3e097047ee827411bba09d04aee828413bb40ba04f027012408adb05ded827eec13f3e09dcd04682167411a085cd04882367412208d9104682171c14e087c704b821e9c12e087c7047821e9c11e08797047821f1c112087a7044821e5c1120878f044821f14112085c2051024811408604261821e4c10f16087c3042c982162c10b0e085f6077039f5039814fd81d40e7f40da04de206d026fd03881b7881b40cbc40da06bf606b025ef035812fd81bc0d7bc0ce047de069033f581af9c0cfca065,0x7a3078e07790764074f073a0725071006fb06d906b7069506730651062f060d05eb05c905a70585053c0527051204fd04e804c604a404820460043e041c03fa03d803b6039403720350032e030c02ea02c8027f026a02550240022b0216020101ec01cb01aa0189016801470126010500e400c300a200810060003f002a00150000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x17e07f02000fe07a030815c07c037b883f810007f03b01b80bc03efd06682f01600aa0520232000e106d83601a00a00306b02d813c09704902180ae037b8838010006102f01600a0020a003000fe07d02080f8060020ee06d02f81600af053027813809201779834c167ee0f3059fb83cc1a7fa0ed066f6839419bfa0ed072f883b419bfa0f1076f683ac19bfa0ed075f5832c157de0ed075fb839c14fee0ef073f4839c14fd20e7063fb83a41cfde0e9073f4839418bea0e9072f683a41cbe40ea07303901840a2eb061f983afac1cfe60e5eb072fd836c197f60db069ed834c197be0db065ef836c1a7f60dd06dee836c197ba0db069ef83741b7a60c3c7061fe82f416b820bd05ade82ec16bf60bb055fd82ec167760b3055df82ec167e20b1048e082c4123e20b1054d882a4123620af048e082c415fd80bc05802a814808ced046f682f6f411bda0a5,0xa5909e80984092e08d70874081007ac072f070d06eb06c906a7068506630641061f05fd05db05b90597057505530531050f04ed04cb04a904870465041c040703f203dd03c803b30391036f034d032b030902e702c502a30281026c02570235021301f101cf01ad018b016901470125010300e100bf009d0054003f002a00150000) else (0x1f20f607a03c41b00b803c5f01f808003e81e80e805cfe07e83d01e00e006682f013c09c04902280fe07c03b01c40d006102c014009e030fd07d827813809204501efc01c008003e81c40dc06102f01600aa0500185f01f808003e81e80d805501e5801c008003e81840bc05502801273c19a0af0500244118088fa07903b81d80e607203281840aa05101aa000e106f036019a0a00304001fe0e106c033c19a0a003077031c17c0af04380ba000ff07e83d01d80dc05e02781380920454001f20f607503981b00c205c02d4144078f007002000fe07103601840b005002780c0041e00e004001c40d806102e01600ae05002780c005ff60b60598288124032b083c010007103701b00a0030f906e03601aa0cd06482d4132054cd06482d4148099046022010b6007002000c205c02b81540a004fa703380dc06102b814009e04600776037019a0ca06482300996007002000fa06102b81540a0020cf066832c17409e04e0248115e80bc05c02d413208501a5801c008003e81840aa0500248083c01c008003f81c40d806102e013c060020d006783081600a2050024812208a0440043b41400910470220021e80b805a825011a034b0038010006102a814009a0490105c41c008003081700b005001053419006802c01400920440045f01f808003f81f40d805f02e00fc0796107e03c010007f03e81c40d805c02800fc078030e806c035c19e0c90620220091f20d706102e016a0a2050026412408a0440063e41ea0ea073030816a0a2aa03500be05c02c015c0aa0470220053fc1f20de06c035c1a40c602b4001fe0fa07b033c17c07eb082400a00300100044018008b0038010006102f01540a004d024fe83ec1d609e04e02481150007e83dc1e80f305c02d40f80348003fc1f20e806c035c170078ee05f02bc14c08e01768028012208e04400436815e0ab04f027012408ab003800fa07103081780a004d0104001820bc05c028008003f01bdf01f808003e81e809a01df405c02d416409401a61028813209204882281134806401a00ae0550280134092046c906102881320920450227d81bc0d806b833c1840b5051028413209504902280adb00d706102e016a0a2050026412408a0440063f81f008003f81e40ec06e03401780b003e01c5801c008003081540a004d0100067c01c00d1066032015e0910478143fc1fa0fb04f027012408ab0038010006102f01540a0020,0x1b811b2b1ad419c8197218db1877180617b0172616cf166b16221597150c147513d11388132412b4125111e0116f111910a810450fef0f7e0ef40e6a0e210dd80d670d030c9f0c210b7c0b190a820a2c09ae094b08f40890081f07c9075806f406ab0662060c059b053704e00497044103d0037a02c90232019b012a00ba00640000)) else (if page < 21 then (0x16106401a00b005002481180896007002000c205c0280124082019b0038010006102e014009202000cf883241400910460220021fe0f907883a01a00cf0385c01e008003881b00d00490180047581a27f01f00f007083701b00d00600280100060ff07083701b00d00500183e41e20e106e036014009103050018008002080f807803000cf8032010007103601a00b005002180c3fc1ee0ea072035c1840a2b0038010007d03081540a002000cfe838414009d04a0230039c20d505e028013a085a681b007803001500900194c06601700a004d0250113e018008003c81d80e805802080f80780380187f83f41f40f907602f016a07cfd07d03d01d80e105e01f3fc1f20c105f02f01600a004ce482ac1400910470042f80fc03e81e40d805c02a8106000fd070836019a0c90500183fc1c20df05d027012408aea05d02b81560a20457f83f41e20e805802bc0e18c0b7053026411c088043e8033c15e09104602200219a0c905a8290132088042f7835019e06f02a7e83d01d00e506202900c9d00b505802a41320880146c02d414009904b02200317007801e40e206c0280124082030a0030010004101c00c004000df906482d41600a90520220051fa0e106f03601a00a003070030010006102e01600a004101e00e0060020f406c030c128054c3058028011c08c0440042800c0040010407c0380105301fa0e106e833018606c0280124019860be05802a811c071037813ff41f20c105f02f01700b00505801c0080030816c0b00500278136c00e004001840b805b02c014009fdc0de061823809d9c0ae04b823c11408602780bf1814c096047022010fe20e104c82441180880087883841400910460220021fa0f906082e01600a00207f83e41ee09e04b824810c016ff07c83d01e20e805c02dc0f1c00cc06002000e206102e016009a04402080e0060020f007002000fe07103601840b805802b814006002ff406082e016a0b20520253a81660ae055828811402af106783081600a2050024812208a0440042000fd07d03e41d80bc05a81f35c1920a604c82381100878003fc1f20e706c0324170078,0x183917d5176416f3169d164715d615be153414de147b1417139a134412d3127d123411dd118610ef108c10360fd30f8a0f260ec20e6c0e230dcd0d770d210ccb0c8f0c390be30b8d0b1c0ab80a5509ff0968092c08d6087f0801079e073b06ca0659061d05ba0571051b04c5046f040c03a902f8025401fe01a8011e00ba00640000) else (0x49c0e406a03301900840228a81c80d406603201080450903901a80cc064021008a1208c026007002000d0050012fe0ba03d00f807803b01900aac20ba03d00f807803b01900aa100d804401e00c005402400a0030010005b881b007803001500900194104f017807c02000f805801d4d04e017007802000e80500196104e017007802000e805001911043011804c016007002000f49043011804c016007002000f2f043011804c016007002000f37043011804c016007002000f610420110048014006002000b710420110048014006002000b748b4e0a204f008803d740b4e0a20115a62be82700395501140840050012aa022810c00a003552045002b3118e417403ac7060f05b00db08174c150028c1c5d105400a3451984184042d1065f061010b7783800c1bb8d8a0da02d6db06d016bb583f00f9b68d67ac8d17980c73978c6f8e0c238d8c1f838ba7e00e003f81c40d806102e01600a004f01867832415e0a00488220021c20dc06b833c19a0a004c81837016a0a004e82641192e05701b806e03001780a801d780b805a829012807d03c81d6000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807303901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c45501a807d03a01600aa04d0248052980cc03e816c0a004f02681139604f026fe03300fa07903601540a004d0220104019fa0d5050027412808cbe03f00fa079036015409a041f006601f40db7007801f40f20710280124082030e9066032018a0c20420134093c80cc06403141840840268126f00f804001f40f206802a81240712e05701fc0dc04101800bc05400e8003fc1e20ec068033c160070e806b83541920c4044021c091f20e806783341920c2051026412408a02478033010007d0340184086030b803c010007d03881a00a0030,0x152b14d4147d142613c2135e12fa1270121911b5115110ed108910250fc10f5d0ef90e950e490e170de50da60d670d420d100cde0cac0c7a0c480c160bf10bbf0b9a0b750b5d0b450b2d0b150afd0ae50acd0a4309ed098a094108dd087a068f061e05ba0597050d04c40460043103c0035d02fa0289021801b4015100c700640000))) else (if page < 24 then (if page < 23 then (0x1ef07802b809f9c0bb057023c11408602780bffc1fa0fb07303901840a2e806c03401920a0048822010e0480087702bc1540a6048823805d40060018408203e01e00e0061fe0f907b83a81c80c20514001e20e806802c014009104401c0021f20f207503a41920c20517d83681820bf057827012408ad705c028013209404400637817c0a004f8264122087ab03580ec05e02c015c08c037003ff038010007f03b01b80c205e02e01600a003efd07a03601aa0c404a01840ba04d8003fc1f40ee06f03001740b605702780fc03ec40520250118088042ff83c81e20ef07203081450007f83c41d80e705802a40e17e07f02000fe07602f013c08202ff004c825c0e003700bf4c0ae055d980dc06bea0e504a0230110085f006702b812e08f0387a03b01d00e50620293fc1f40ee07503901bc0d706102f814407eff05802bc1540a604700baf816e0b005782a811c0870177f83601ae0d206302580adfe0fd07a03b01b80bc03e6b832414009904a022010e018ef83fc1aff00e004001e40e806102e01600ae05002780e006fe00d605b025c11e0860387683401400910440043f41f60f107483241840a204f027012408afb05702ac14408af207883a81d20c9061028b6016e0a004c8250110018fd07d83981c80c2059828813c09c049022a000fd076035418a0bc03e01578018008103f81e7a01ae0d006783241320880245f81fc08003f81e40dc05e02080dfb018a0bc05802a810bfc0d6030817c09f4409004302100215406a01d00b805802a802400b0007e83e81d80d505e01f2000fd07a03b01c00d406602f013807c02e7403541a00c906302200916105701b807c03001780a801dfe0fd078835417809e04e024811407cff07e83d01e20bc04f027012408a03e7a02f016e0b504a0234069820bc05b82d415e0a00207c82f016a0a904a01f40ea055f805401c40d20498003fc1f20c105e02dc140040bb81c80d406603201080456f03901a80cc064021008a9607203501980c80420114e40e406a0330190084022,0x1735170516a2164c15cf1579151514bf144113eb1388133212dc126b11d4116410cc1083102d0fc90f580f0f0eec0ec90e800e370dee0d640d0e0cab0c550bff0b9c0b790ad50a7f0a3609ac0970091a08c4083a07d6079a073706c6067d0641060505a1054a04bf046904050388030b02b5025f01fc01c0015c010500ae00570000) else (0x1fa0fb07783981c80c205d828bf41f20b504c8214069b00d406803301920c2047822010e0550268123f81f008003f81e40dc06802f016007c03801bff83f41e20cf04881c3e41e40f107503a41840a2c405a8264122088042f8834019e0be057824411002e0087f03d81800b805b82b814c09e04b00f806df40be05e02ec16e0b5057eb83541700b704c8250110018ec06282f01760b00578217d01b80db06c035c1aa09402a6b833c14c096048822010ffe0fa07603ac1940af0357c83601aa0b504c8258110018ff07e83e41e80ec05e027813809204501f2000fd07a03b01c00dd06a033017809c03e0187801980c003c81840aa05002681100820380105801c008003f81e40c20570268083b01780b505802a8122085fd07982e016e0b505200d31e04f017ff83f41ea0f1077830816a0a203e50018008003681040700300107503381980cb061022809e04da703380dc05e027813408c00ee006002000c205e02c013408203e01c008298140066030010005c028013408804101c0082980cc02e014009a044018d001800ae054020008203c01c0083fc1e20ec0740340160070b0038010006102f016009a020fe06002000fe079037017808203801b8083fc1fa0f107783981c80c205a82880f95c0a802080c7e01c008003f81e40d006102b8134070020d706a03401980c9061026411008702a81340910007e83e81e60ec05a81f3fc1fa0f1068030816a0b0051027813809204501f00e1fc0f8070030010379060020008203e01c0083f815c04101f80df8018008003081780b805802080f8070020a603300d805c0280134018009002ed83601ae0d5067831812c056ff07e83c41a00cf05801c3fc1fa0f106802c015e070d0058024411608800867832414c096048822010f8c0b70578258122088043f702f816e0af048821c05d4107c035010007903a017c0b805802b8154088038bc05501f00d404001e40e805f02e01600ae05502200e3c81cc0e406102bc1560a2bc03e010007903401840ae03801beb83541a60ba04f027012408ae806c033c192091044021c0916007002000f206102b814009e020b0038010007903081540a004d0106783241840b0051028012409104502200217e07f02a010007902f015c09e04101780a2000ff07e83d01aa0ba04f027012408a03e7f83f41f60f107783901840a2,0x1ac11a5e1a15197e18e7189e184817ff178f170516af164c15f61593153d14e7148413fa136212cb125a120411ae118b111b10b710540ff00f660ece0e770e060db00d4c0cc20c450c160b8c0af50a9e09ed09b1095a091e0894082307c0076a071406cb0675061f05c905240472041c03ab034802e502740203017900ee00630000)) else (if page < 25 then (0x1700a004c824c110018c004e01c00900180085f01f20f505a82000fa06c02e00f3fc1760b805b82d414c09601b53819c06702f015c0a004f017803af015407c035010007903a01a00be05c02c015c0aa044f806002d81500398003fc1f20f707903c41d00e406102c0144070bc05c02d413208503e81d40aa034a6838010006102e015c0aa050027f883341400910440043a01b00cd06483081440a00490244114048008714192085e806a83341920990488220091d00d5067832414409904902441140880247c83c41d00e105002441100700087c835c17c0b805b8298132036f406a82f01700b505902901337e07f02000fe06e02f015c082037d506803341920c2052028813209204782301140880247c83601aa0b50500264110018d806803081700b005102801320920488228030010f107781fc0dfe20ef06701fc0dfe20e806c03341920c2051024812208a0440120021e20e106102881320920488230114010f106a833419208c03e81840bb8e418405a02100eafa0f8070035010007903a01840b805802b81540a004401c5e02c015407c03801a808003c81d00c205c02c015c0aa05002200e34016009704882301100870086cc1e60b5e006602000fa06102f013c09a044010003354148099046022010a045d806a82d415209904b02200314c06601f40c204f0268110019aa0c905a8244110085ff07883b01c20d005802bc0e14c06601b00b804f0268110019b00b705a826412808804380638019808003601840b8058027813408802000658419806c02e014009a0440067e83e41e20ef07603981c80ce06102f016a0ae05101f00dd0007e83b01aa0cd05e02d40f90007f83681820bc05802701320920450103681820bf057827012408acd06482d4132088042fb03781ae0c605c8284132056fd07602d41600aa0460217601a00b505002641220880438060021fe0ec075833c19a0aa04f027012408ae806a834019a0c904c8220091d00d706803241320880438122f20ae03700f807a030017803ba01b00cd06483081600a204902441140880240043541a00cd06483181320880247c030010007903a01a00b004101e00e0060020fe06002b810007f03b017809e041017808001d40097030015c080037010407c030017808001dfa0ec068033418808c03081740ab6007002000c205c02c013c041fa0f407883bc1ca0ce05e02b813c09c04902280f806ef906c02d41400990440214031a00bd0500244110010,0x1c151bcc1b831b121aaf1a3e198c195018b8184817d7178e16f716d4167115e71577151414b11440138f132c12881259121d117910fc1099105a0f9b0ec20e5f0e3c0db20d5c0cf90c950c4c0be90b850b220a8b0a2709690905087a082407db0778072206a5062805c5056204fe045a03f7036002c9023101c1015d00ac00490000) else (if page < 26 then (0x1ae0c906102e016e0a2050026412408a00c44012005002480c005e011006001efc0fe05402000ec07102f00f805e028c105f82a007e02880030417c0b80500103e01e00b904001e40e807103601a00b0050020c001fa0f406e028012208e04401f0021820be05a82c014009902070833c15e0a00488230021d20c905401c40d2028d706483081700b505102801320920450063f41f20f4076037018207cf906c030413209604882200315502900c804501a00b0050027813409200a0047e03e010007d03c81d80e806c03401700b003cf907883401920c404c8220091100480140092030010004400be20ef05701f80df6007001f40f206102c014009a020a403200d005702a814009e04d024e00284122041010f083341600a004882200210007f83d81dc0db05f01faaa044012008a02800c005e0200088028011c0c0fa07b0330190077550220090045014009e0300100044014008cc05a705d028813c04101f80dc045700b0054829011e0870144001fa0fa07603801980bb03e0186000f1076039c1a00b0038554045002800c004f907903a81d20c2054828aaa02a414e08a017809c0157e07f01fc0f406e030813c082037f207883a81d20c2054828bfc1c20be050027c12c08e00f6802c012208c04400bc01e007b0038010007d030815c0aa050027ff83f41ec0ee06f02f80fd4006001e40c204101e00dc06002fee06f033c19a0c6047013af80fc04001f40d806102a80d6e00f003e81c40d006102800c36018a0b8050026410a018b803c010007103701a00a1760b705802bc14c08e01770303901a80cc064ff07c83c41d00d806b82e00f1aa0cd06483181320910440123801980c003c81840aa05002681240820380107c03801a80c805c028013209404401600310007e83d01d80db05e01f2000c105e02e016009903080840231004801400400110070022c00e003e81840bc0580280083e41b80d506202d4132054a6034418a06102a814009a03df905c02d416209403e81d40ab7c07e03e41700b5058825010007d03601700aa03cb605982b81560a2049022806402acc60c29c03801200300109c04c82000e004800c00433c18c0b70578264110087,0x18f1186717f61778173c16f2165b15dd1587153114e8145e140813a5130b1274121111ad11711100108f10530ffd0fa60f190ecd0e400dcd0d770d060caf0c700c1a0bc10b500afa0a970a3409c3096d08fc08a6084207de0788073106db069c063905d6053f04b5045e03ed0396033202dc027802150170010000e800ac00560000) else (0xf0068033c15e08c04401c0021fe0f007781c00de02fff07d03b01d60ca057e683241840b5051026412408a042c001fa0f907b035417009903c4001fe0fd07c83981b80c205e02880f9bb8afe0c205101080454003f81f408203801b80c00414006001f40f2041018008003355019809004501b00b80550268124060020008802ae015e0a9052022010e028ff07d03b01d60db06782abf41e40ed0730308145fa0fa07283841780b503e50018007d03c81040700300106c02e0132096044015402a005cf064830816e0a6051026412408e045021ffc1f20e807083601700b703c7f83b81760b0057823805d760b805b82d414809401a6c02d415209904b022010a018aa808a0248044014009f0067032018e0a704301c35816c097049023c0ae037a603c019807d030814009a0440067c030010007f03c81d00b004101b8082dc16a0af05482200512e05701b80da03e01800bc04de00a905381fc0e004101fc4012004d02480c00400110047e03300fa07903601540a004d0248104019e80dc06c035419a0b50428153d81e00de06c031812c07002b7e83e81e80dc05881f3f41f40f406e02940f9c00cc03e81e40d806102e01600a004d02200800199a0c906102d41440990490228110086f007481e40e0069cf06682bc12208c0440042820fc04001f40f406c02e00f38183c00e17007802000fe071034018409ff40ee075832817b0007083701b00cf0500182fc0fe04001fc0ec071030813c07df00f004001e40ec07103601a00b005001c00c3a01b00d706a83401920c2051026412408a0246c03541700b5050026412c018b881b007803501800a8022005f906e03541840b805a828814009904902280a8018ff06082d41600a004c81038181e40e407103501a7a01ae0d006683241840a204c8248114048fd06e833417409e049022aa00b403a01400780395fc150028cf06682c0140091044021e000fd07603841aa0b503e5f01f80a804001d00d805c01e00a3c41d20a803480a33c1840b005102801240910478228110010ff07e83b81c20cf05b827813809204501faa012208f01780a001fa00c205782881400920488228110010,0x18a0183d17f417ab173b16d71659160d15a91545149e144813f213a9135312ef128c1202119f114910f3109010440fee0f980f270eaa0e610dfd0da70d430cb90c560bf30baa0b610abd0a400a0409ae094a092508c10885082e07bd0726068f062c05c8052404ce048203f803a20359033402de0287021601da015000c6007d0000))))) else (if page < 31 then (if page < 29 then (if page < 28 then (0xaa808a0248064014009d006683041400910470223f41f20e10668324140060be03f00fa071030815406bfa0f907403601820b503c7c83541780b805a8214069aa0c905b82d41320880438063841ae0c205c02d41440a004c824811408800c6a03300fa07903881600aa050026811002800cd805c02801320940438063f81f20a104381fbec1b40b304f027012408ac9058024411c08c04401c40c2051e706482bc12c091044021fb01be0db068033c19a08c0267f03c01cc0de068033c19a0c605702380e204e017f603a41b80cd06482300980498003f41f20ec07503981c80bc05d821c0f9f20f405d82dc16a09401a6602400d805c02801340880300100044018008a603300fa07102a814009a0440066c033c19a0c9062022010e048a603300b8050026811005600c8003f41f40f907602d40f97007802000e206c028013c05fee0ba05b02cc144092019500180079038810406a0300107c835c16e09904a0220031fa0fb07c83a415209e04e021ff41f20ec070837016a07ca0030010004101b80d40600208003f41e80d506682f00f9410420134092035012006400b7807c02000f206802b8124070037b803c00f20710268124082030e106f833c17409c049022a800c003e81840820380180082c00f907002000f206903081700a0020fd07c83841aa0d00500182f81700b7059023c10e036ed4703f405e02dc16a0a404a00d3601aa0cd064831812208802478033018008003e81840a004d02201040700300100032bc140099048823010e0108003e41e80d806b82dc132078ff07e83e41d80e6072030816a0a203e7c83d81e80e806c03040f1f20f607403601aa0c105a81e3fc1f20d806b833c18c09602b7e83e41e80e806c030416a078f907903bc1d20cb06483081450007e83e41d80bf05e02d413c09c04902280f94806401a00b0050024811000ffe0fd07603701aa0b503e01d75419a0bc05a828013be00d805c028012c08803800626c0b603c815c07c03801b809803355011401900880280136007002000c205b02c0140041c00c003e81840b0055028010407003001070030010006102e015c0a004101e00e0060020d505c02801320960440063f41f40f406a833417807c,0x194418f818a2184c17f5179f174916e6164f15b81562152614d01460140a13a7130312a0121511bf112810b710540ff00f990f350edf0e7b0e250dc20d6c0d080cb10c4d0bdc0b780b220abe0a4009ea0994097c092608c3081207bc075806db0685062205bf055c04f9046103fd039a035102ee027d023101cd014300ac00560000) else (0x2e00f003881a00a004f02680c005f0007f83f41d80e606e03081780b505101f3e41b00d006102d41440a004c824812208a00c0042a80d403e81e40b00550268124029fa0f906102d4144099049022810c034d706a82e016e0b504c82200310007f83f41dc0de05f027813809204501faf80fc03e81e40aa04d020ff83f41c20de06c0354140060e0614c06601c80d8066032014009e04d0220032980cc03601ac0a004f026811001940060020008203701780800337d07002000fa06102a8140092020a003000fa07102080f8070030fd07c83a01c20d805c02d40f17105702400dc05001f00c005e0110070022820f004001c40d806802480c00237007801fc0f207103601a006002ffd07083341880910460132000ff070836019e0c90500182e20c004001040780370180083fc1fa0f407603341780ba04f024811407ce0607203881b40cdfe0fd070833c19a0a00307b02f81700b7057826410e036cf06482dc15e099044021fc01800ae04001c40dc05002080f805e0260107c83541780b50520264069f20d505a82c8132034fd07a81e40eb40060020008203c01b80c00410007f83f41f20f407303901b00c205c02d414407c03c7c83dc1ea0d806a03301920c606102201080550268122000f9074035416a09903c4001fe0f907a032416e0b503c7e83740c205d8083f41f00f407803b01c00dc06002f010007cfd07d03d01b80bc05c02d412807c01a78038010007103401840b005502680c0041fe0f907a03a01b00b803c7e835416a0a904c80d3c018008003881a00c204d02080f00700300107083541700b50500264110018b803c00f207103601840920410184001fa0f107603a41aa0c906102f014409e04e024811407ca003000fa06102080f8060020a403200d006102a81340920088003e41820b50580280081f20e106082d4122061008d0018008003c810406a0300107c030010007903401600aa04101a80c0041f00c004001fc0f206802c010406e020e006002000c205c02c014008203c01c00c0033ec0be05b82d414c09601b5c01e008003881a00c204d0184001fa0f90788324122070ff07e83e41e40e6072030816a0a203e5f82dc08203fb883300d805c028013408800ccd06482c01400910440042e00f003f81c40d806102780c3b816e0af047023405d10030812408203000880380180088803401600a004602200a00300100044018008,0x1b621af11a6619c2195118d4187117e6178f172c1692162115bd154c14e8148513fa1389131812c2125e11fa1170113110db107810220f8b0f350eec0ebd0e590da70cf60c9f0c3b0c0c0b740af70a6d0a1709ce093708d4086307a4074006dc0685062f05cb054104c4042d03d70373031c029f0270020c01b60152010900980000)) else (if page < 30 then (0xd805c02dc14009f04c8250111f80f807203501700b705a82c414809904281e4069e00c005702000fe071028010405e0260107083701b00d004f826411e060f004802000e20680268080022008afe0f006102880e1e20b505482641100690147e03500fa07902c015409a0440208053f41e60b805b82d4148094fc06a02000fa07a03a01700b00550220052fa0d403a01700b00550220053c010c0840384041f00f00708300103ee0f305c02d4128034b805b029013c09c044021008203f01b00a00097107e01f40f206c02e0154083e20dc068031015008c02600a2fc0fe05402000fa07602d013c08203e01780a00399406a02d013809604201d007803800af006002000fa07903881a00a004101c00c0041fe0fa05d82dc16a0b1ff07982dc16a0a604c825806de00c004001fc0e2068028010407002f01053019807d03881540a004d0060017c018008003f81f40e206802080c005e020ee06f033418c0a804701380513208902400a2020f807802040835005a02080f405001eaf855304957e2aa824af605a01d007803800ae406a03301900b404201d008803c01c0057203501980c8042011002800c004afc55304902400211404a00d003801800a80135419a0b504c822010b5fc18009e0205001800b403a0108078038018008002abf8330099f80f806e82000fa07903601a00aa04902080e2980cc036014008800ba603300d8050026811004201df907b03d41ae0be05c02dc16a09904400d80310007e83e41aa0cd05e01f3fc1fa0f906a82e016e09903c7c835c1700b70500264110018b083c018008003881a00a004101c00c00410007c83d01d00b804c81840b2049f907883241840a205002641240910450220090010f906a82d41400990440063e41aa0bc05a829013207900cc001fa0f407602f00f806102ed001800790308104078037017eb835417009904a022010e018e006002000fa06102c014009a04101c00c0041ae0d505a828013e0990440063c41920a004e8244110010cf06682c012208c044004001faa0cd05a82a4110085ff06082f01700b00500102000fd07d03d017807c0308177e41e20e106e0264122060ff07c839c1b00b805482040e2041,0x191418b1180d1783172016b01671161b159e154814be145a142b13e113981301129d123a11951118108110380fd50f4b0eda0e500ded0dbe0d810d380d130cee0ca40c1b0bac0b6d0b160acd0a9b0a1e09f90962091808b4081d07c607630700067506040560050a04a7044303df037c02e50282022c01c90180012a00c600700000) else (0xafe0b6051027006d5408003f41d80e006a033017809c03e01e40b805802a81100295c08604200bbfc1c20c305b8264114086042015a000ff07e83c41c20dc06802f01600a003e01c00c10007e83e81d80d406602f00c205d02aff83e81d80eb0678334155e00e006a830016a0a904c821810807903881a00c20500268104060020ce043021009dbb8b4e0c2051016808404101f80bc0454c07e83841ba0cc036014009a0440067b82dc0f2077e606b03381900c706101269c0ce03881780ae050027812405e00ef804302100f1fc08604201fbc01800ae04001fc0e206802080c005e0200077f82ec1700b705a82c414c09601b78030015c08003881b80d004101f00c005e0200076002b810006e036810407c030017808001db00b80500264126088d505c02dc16a0a804c82200ac02800c5f01f80a803c815409a0410147f83b816e0b0054024410e02e0145401ec0b403f0140078039fc0f8073035817c0b805b82bc13208703b00daa00fe06102f810407a028fc07c03d41e40d4068032418c08803a01238018008003e81840bc05802a810407c030010440120050018008002200c003f0033018007903081540a004d02080e0040005f2075039018c0c205b828813208e044021f9c18c0b704c8238110087ff07e83d01d80bc03081740abf60b605a82cc14409201ae6021810804cf807002000fe07903401840b005702680d4041b00d505c02dc16a09904502201080790308167f010a07c021001b901a80cc064031418404d024ff83f41ec0ee06f02dc0be04101fff837c0c205ff606102f81700b7051022810c08401b7602f01600a4045d841e009004001c40d00500180080022008fd07a83501900c506102d4108055024e602481140840260013e018008003e81e40d005502080c0040019ec06e034019e0cd05d02781380920460228099e20c905a82a4132028d982dc16bf80f806a02e016e0b5058826411008503c80d2e016a0b204a01e40ea055e0054829c10806001b600218108040fc04302100f96c08604200db8010c0840306a0218108054ae04b824011e08a04300bc023fa0bc05c02d413208503c81d40abf00c004001fc0f207402c015c08203c01c00c005f0107e838415007e01478033c1920c005b82c41500a604c822010e030,0x1a0819c918fd18ce185e17b9173b16e5160015d1155114d314a4144e13d013a1137212db126b11c7113d10f4107710130fa30f4d0eb60e600dd60d3f0cdb0c440bba0b640b010aab0a7c09e5094e091208af083f08100793075706cc064f0606057c04e5049c047903e2038c0343031402e502b60287025801f5018500e100970000))) else (if page < 33 then (if page < 32 then (0x1e00c804001c40d006102a8124060014008802000be00c804001c40dc0680308154092011002f803801920c005b82a013208804382000fe06802a814006002801078038010007f03881a00c2055028013c041e00c005b82a014e08704001fc0a00280107b03c01800be05c02a013208704001fc0a00360140083f81ec0d806b8318150096030817c0ac0288003fc1fa0f907a03b41cc0d806102e0144078f007002040fa041f007002040f2070020fe03c01c008103e0107f81e00e00408107f01f20e005c02d416209404001f40d806102a814009203c0107f03c01a80c005702000e2054028010404c020ff07e83e41ec0e805c02d40f1f20e806a82f01700b705a829c14809904a0223f41f40f407303701b00d506102f01660a204a01f00a96106a02d40b805802a8110072035f906a02dc13209404401840b2054024d802900e006a032010007d03401840b0050024811007402000f0013fc1fa0f907b03601700b504c82140fbfe0fd07c83981c80c205c02dc16a0a405102500f9f20f006002d415c09904282000fe07c03881a00a004101800bc0410007c83d81b00b805a81d4073fa0f907303841840b805b82d41480a204f025012408a03e4001f20f607403541700b504cea82e016e09904a022010c0840308164092039a483c010007103701a00a1f20e006002000f206903081700a004101e00c00418008003f81f40e2068028010406002f0104001f20d805c02dc16a08604202040e2041a0030010004101f00c004000da683c00e206e03601a00a0030e106682d413a099f907882d415209904400a3c018008003f81c40d805002080f006002f0107f03c01800ae043021010007d03401400820300107a03081780b805a829014408a0430213f41aa0b805a82140690007603841aa0b505401f00517007802a00fa07902801240820300144001f00f107603401900c505802a00f2070024dfc1ac07602f01600ae04600b5c01e00a803c813409204101800a33815007f03881bc051e20e506803341920c605a8220091c00cc05402000f207102a80a0040011002c001f00f107603401600a803c81a4093f00f006c03401920b7054029c11008703c81c4091b00d0064831811007903881a40910007883841b80c905c02801320960438126000fd07883901b80d006102f01600a203e01c2800c005402000fe05a02080f00600280100072a00fe05a02080fc05001ce106f833c1500560146b02181080568003f41e20e106a82e016a0a904c8218109f00a905382100f0036aa04001fa0fa07603841a80bc03c815409a04900a4001fa0f1070836019a0a00307d03b81d80eb07003741a80cc05502700d405ce406e83501a20c806283080aa049b082700c204d0208074029800a90538210080036,0x1f7d1ed91e4f1d771ced1c631bb21b281a901a541a0b19c2198618bb182417c1172a16791608158b14b21435139112b9125511971133109c10450fa10f170e8c0e280dc40d880d320c9b0bf70b7a0b310acd0a4f09b7095308e208990829079f0721067d060d058204ea045203fc03b3038402f902b0020b01a7011000a000490000) else (0x8003fc1fa0f1070833416a09904902280f80608003e41e80d805c01e00e2069024fc838419a0b5054026410a05401454016808203f01b80a003c01ca403341900c504281600a00490230023f01800a803c815409a03801800a0041fe0f907a036017007803881a4093e20e106a82d415007c01455016a09904a81f40e805802a81340934d08003e41d00d805c02d410007d03c01b00b803cff07c83a01b00b805a82a013c09c03e00a2000ff07e83e41e80e907303601920b805a821c0f8078a803f81f40f602800f0073fc1f20f107482d415007c0147c838419a0b505401f0051c20c205c02d41500a2050026412408a0440158050018d505c02a0132094044021c0ac02800c7f03c010007f03d01d80e206e036014007c03086042010fe41cc0e407083201700b5052026410a07e03e01e0090037fd07c82d413208503e8066000ff07e83dc1e80e106e03601780a003e0183f41f20e607082e016c0b5052026410a07c03c00dfe41d40e607203081780bb05c02d41480a204a7802b812008003881b00a004f01b80bc0220088003fc1c20d8066827c132060fd07c83b01d20e105a82a413c09c04381f3fc1fa0f907b83981c80b504381f2e20cc03601700a004d024803000bc80d4066032016a0a404c82301100850268127f41f20d805a828013208804281e7fc1fa0f1070833c1600708003fc1fa0f207883b81d80e907303901c20ce06603081780aa054828810a07c0278137c01800ae04001c40dc06c028010407c03801800bc04dcc0c005b02b814e08602000df901a80cc0640314184049e106102e016a0a2050026411007902c81240313605b01fc0f204101b809802dfa0f807803001700b504c821410007903881a00c205502801040700300107e02180f8006f0057024010007103701b00a003e01800bc02200e00450419006802c0140092044003e0026412e04001b805f3416a0ae054822010c05401752019006802c015c0a004f0248113841aa0b805a82801320960447d83d01780bb05c02d4148034bf03f810007f03d01e40bc03e01bfc03c010007f03c81c40d0058028013c070037f807802000fe07903881a00b005001c00dc05fac0d403c8164093fe0fd07a03981c80e106102c414407c8003c41dc0ec07082440e171070030013208003081700a004101e00c0040019f907a03c41b00b805b82a00c205902480a3e41b80d505a82640a80490228017e41e00e0066830016e0b5054026410007d03401400900300140083e41700b2054025808203f01b00bc051f20e106c033c19a0a805001f80c0028f905b82a013209404401640aa0490147a02ec1700b705a82901290007c83d01b00b805b82a010207102080a3f41e80e006683201780a8052025011008504001600ae05502801240500200047c83c01d20c905a82a013208804282000c203501800a0040011,0x207c1fe41f731f031ea01e221da51d351cdf1c611bbc1b321a801a2a19c7197118c0184317ac178a16cc167615de153a14a3140c13a8131e12ae123d11a6113610e00fc60f150eb20e5c0dc50d610c6f0c400b8f0b2b0ae20a7f0a0e09ab094808d7084007a9076d06f0069905f4056a04fa042203a5032802ab025501ca00cb0000)) else (if page < 34 then (0x5001c00cc06002a0100061028013c07003701800a004000ce006602000d806102d814009e04d0100033fc1fa0f407883981c80c205e02880f9fe0ea072036019e0c9054026410e0560147c03c01cc0d8068032418c0a804401e40e2048f807803b01c00c906002f015009904382000f806102a814009e03801b80c0050020e0066030015007903081540a0038014008000bfe0e106c034019a0b505402640f8028aa80b504c8244114088026812408a00aaa80c405a826412208a0440028009aa0b8054026412808804381840b20490147c03c01d80e006002f015007c02a814009203801800a00417007c83d01e00e006483101800b805a82a013207d02e01500a00300140082e016007c838019a0b5054026410007d02801200600280105001fc0fd07c83dc1b80d506983081800b805a8288132092044021c10007c03b010407c0370180082c00f907803a41c00c906002e016a0a804c822010e08003e01500a004d01b80c0050020f907003341800b805a82a013208003e01e00a004801b80c0050020fd07c83d01e20d806482e00f16007c838019a0b5054026410007c02a81400900280105801f20f4078038019a0bc054026410e08003e01540a004d02400c0050020f907803801b00d706302a012c08003881b00c205f02e015809e0300140083f41b00cd06482d415009902a00a3541700a804c825011008703c81840b2028bc03e01920c0054026410e074030817c0b00370140082800c005402000b403801b80c0050020de06482a013208703c81dc06e028aa05201a80c802f81700b005702a814009204400a0023c01c00d8064831811008003c81c40d806102e01540a004d02400c004000cb0038010006903081700a00490228083e41780b805a82901440990450218108054a403e41e00d506402d413207d03801a00c205d02c01500a004900400176813c09c0490228077c00c003e81e40c205502801040700300105c01e008003e81c40d00610180046000ff07d03b81ba0db06002e816c0ae03f010006f0007f83e81dc0dd06d82f80fdfe0c005f82e816c0ae04f010006ffc0f006002000d006102b8140080037017fc83c01d00e0066832418c0c2051026412409004502200a0048fd06a83341700b605a82a414409904901f006f7807c02000f2074034016006ffe0fd075833c19a0aaff07e83e01ea0e606a033c19a0c205a82a8145e40e607203341960c2051012fa01bc0dd06783341920c6047022009c048b8838010006102e015c0aa050027f8838016a0a904c82040900410144001fe0fd07c83a41980b805a82a413208503e01e009a049ff07e83e41ee0e907302d415208703e5801f20e907002e016a0b0052028813208604202000fe07c02a8140092020b003fc1f20e607203801700b5051026410c08404001f00f00500248082c00ff07e83d01c00bc04302101000550280124041f20d505c02d414009904b0222c20f006002000e2068028010406e0300107a03241800bc05c02d816a0a404c82000ec04902080f806e0260100067e01c00810388106920f006002000f2071028012408203e01c00c2920f006002000e2068028010406e0300107e83e01e00e006a83341800b504001f2380e407103781980c805a02100e805c02200f007001e00a0037e83e01e00ec070030017808003e01e40e206803081540a004101c00c00410007f83c01b00b805a82a40f80780384001f20f406482d415209903c7c83841700b5054026410a081038810406e028,0x27a726e8265e25e1255724c023b4231d22a0222021ad212320651f721eb31d721c581b801b1d1a6b197818861816178c16da165c15ec153a144813ca1340125a1211118711161071100d0f9d0f130e480db10d4d0d040c6d0c0a0b800b0f0a9f09e009630870078a06e5068205f7051204d6043e03b30336026b017900fb00970000) else (if page < 35 then (0xc005a82a41320900440200051fa0d505c02d41640a404a7c03801900c505c026412808804281840b00550208086900c804401a00b00500248110084028011006002000a0025241e00c004001e40e2050024810407c03001070030010007d03081540a004902080f8060020f906a82f016a0a404c81540337e07f02000fe06e030815c082037f806a02000f207403401700b005502200e0029fe0f1073039016a0a204801f00ea010c906002d41520990440200051f00f006002000f2071034015c0aa05002080dc05f800b5054826411008002400a3fc1f20f4074833c19a0c205b82d41520a204f02701320920450214069f80d406002d40fa07103081600aa04402080d4041f80d405a81f40e206102c015408803901adc414806c032016808403c01a00c005e028011007803800c0050018009980b0051028012208803881840a2010d505c02dc16a099044021810805600c6602a414e08402600db801980c004001b00c205c02c014009e04d02201040780380107f03c01cc0e006b034019e0cd06302c415c09e04701c40bc04e02600bff419a0b5050027413201cfd07d03d019a0b505982c013c09104281f2c20cc02e014009a044018fc82d41600a904c82200e00480146683241600910470220021f00e905481c40d36c0b505482640f805401b00d2d415209904801c009002800870830016a0a904c820005155019c0c8054829c13c08f04502180d0050027812408801900b002800fe00c8060026410007d03881a00a004902201040334d07802000e206c028013c05fa80b6057015008203fc804301a00a0049023011004c016007002000ffa0f907083541840b5054828813207c00cdc41f20ec07083301900b504381f00e206802a814009a04900c8033e41e00ec07483841a20c206002d415c0a9053828814009c04381f00e1f00e905a82a41320880348124051cc0c305b02b81520a7051021ac0140091045822002140060026410004101e00c0032009a4032011006802c01540a0049023010805002200c0040014006a0030010004101e00e006e02fb505482641200790348124050010f005a826412a07d03c81c40aa04d0248104061f20e106682d412007c0087a02e016e0b5054825c12808801a00a38416a0a904c82440900360140043401900b805482901400910440120050010f006002000fa071028013c08203801b80bf841800b8054829013204802000a0021c20cd05482641220880085c028c1320280086002d4132028008ff03c41b00d006002a014008003e81e40c004d01c00dc06002800f0073fc1fc0f807b83d01e00ee07603a81d00e707303941c80e206b83401980ca06383101780a004d81fe0f806002d815008003881a80d205501f00e006002800f007002c007f0066030015008003f81700a004f01c00dc06002800f0032800f0066030015008003f814009e04401c00dc06002800f0032e20e006002a010005802800e006e0300140083fc1e20d506682d415007c01453019807d02a814009a0490067883601a80d0066032418c0c20440210090044,0x22ec22892233218220c3202b1f941f311ec01e291dac1d491ca51c421b5d1ab91a2f194918cc184f1806173b165616001576151f14af1459141d13ba1357130112191175111110c810310fa70ece0de90d790d160ccd0c5c0b900b2c0abc0a2509cf095208e2085807ce075106fb06bf0683059e038002c201f6015e00fb00970000) else (0x7c83c019a0c005c02d415c0a9052026412208c044021010007c03081240820280100043c01700a9052024411808804201840a204901400430016a0a904c822010006002080a3e81ec0f40798348165fe0f9074837819e0c205b82d41660a9053828813c09c04902280fdfe0f907b03d41d20e6072034019e0cd06102d414409e04e024811407e0267e83d019a0b505782a4132092048822010a07c01900a0021c00b004882381100710300144092010f806002d415209904402000513607a02e016c0b504a01d808203b01c80dc04c016e006402000fa06803081540a0049022008000fac0c205b028813c09c04b824811408601b6703300c2051024f8833c15e0910460220021c00c804001a00c205c02c0140092044010001f8019008804001a00c205c02c014009204402100a004402000c0040014004a4830010004101f00f0060020fc06002b810007d03a017008203e017809804000ee006402000d006102a8134092044010001ff01800ae04001f40f205c02a810407c02f013008001d7009904b02501220880308104043e00c004001f40e2068030814008203c01b80c0041f80e003e81e40c20550268124082020fd07603ac1a00cd05d02ac13c092046022809970078021810807d0340184092041f107603341780b0057829c148091044004298140066030010005c028013408804101b80c004000ca603300b8050026811007a00cf205d02d81660a204900ec06fe00c2051027012408a038016807402200f0073c01980610288127c015c041018fe83c41aa0b5054826412208804281f0050010b083200d00580280124088007e606102d815c0a9053828813c09c049022810c036f807003501980ca064031811008003c81d00d006102a81340920420140088030014008002ae016a0af05482201080360147883341600910470220021e00cc04001c40d006102a814009a0490180033f01520a704201f006d0007e83d01d80e006a03301780a004e024411c08803e015409a010,0x16d715be151a14aa14611389129711d9115c10f910540fbd0f330ef70ea10e0a0d180cb40c100b860ad50a6509c1094408ad083c07b20700069c063905a20566053704a0043c03980272020f01b9012200d90000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2281 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (7145+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7145 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7145 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7145 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7145 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7145 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7145 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7145 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7145 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7145 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7145 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7145 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7145 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7145 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7145 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7145 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7145 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7145 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7145 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7145 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7145 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7145 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7145 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7145 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7145 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7145 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7145 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7145 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7145 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7145 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7145 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7145 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7145 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7145 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<7145 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<7145 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 41, refAt (2240+i.val)<7145 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2281) : refAt i<7145 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
    · by_cases he0_4 : i<256
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases he7_8 : i<512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases he9_13 : i<832
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases he13_15 : i<960
        · by_cases he13_14 : i<896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases he16_17 : i<1088
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases he25_26 : i<1664
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases he27_31 : i<1984
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases he31_33 : i<2112
        · by_cases he31_32 : i<2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases he33_34 : i<2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7145, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2281) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7145, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2281
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x119501e3836bc195602290119838941c8609cb08ac844ec0326032d026181d6e14fa035c8232c239c078e11c107dd8201c000e11cd08bf8243c147a116b08b38450c2222046501b8801341d36075a8403c219423260d6b077441d6e18fe090f0896846540a5e111302d18416c1dd20f39045783c2c112e0e1303aa81c6402d600bb00c5808ac045a00dd007f81696100e117882d1c46540a5e090f01c5833241182032701ad8240c105208c902d28168c0902072703ea846140fc9072784e282f7419e5048184e281f440fe6118103f04119622ce11cd08e083eec000e119508bf8243c147a052f08a180f1c11ce046506b5846241dd20f390788821941c260923084a808a413820dc3072483c2a08cb000708e6845fc121e0a3d08e08149c0a5e0fbb047380f1c0716095308b58459c2286111108898464c0e4e08ab0454822b406f2037d046081194090209070481820a41192083f01968130c1c920363061d821c406ca075b0042838b40fa9083f88c984654107e0da303ea8460c0fca00bb009e420fe2326119507f2805ac1c660781077d81f5a0e4f119308ca80f1c11ce0ee9079c83c441ef6089707098248c046609c10785843141ee20e2f084d821c41f7207268232c47041f76119308b384734000e119508bf8243c147a052f047380f1c0716116b08a184444222608ab0454822b419920379046080c9c0646036501b481234090204650261830ec0eb607d508c181e2c1c26083d8114839a20eb7017902b88130c065a08ad08c9846540a4e052f04a980f1c11ce092306e3838bc22fa075b0438802141fbe081d871c828c208cb119308ca814bc08ca07d508c181f94212a09c08232c231406fa03790456846540a4e052f04a98248c1b8e075b089d81e0c1fca0e4b02f8835d414820207071c813b4125a0929023241d6e06fa119308ca805ac1c66115903c084254012e0efb04c08392c1bd60f2d0105841240be205ee8240c46540fa207f3039083bd40f260a9102b683b0c15ae0825005f804f40fc2032d0261838bc18760b630438801fc02f20a30809ec062c138201d900ee84672000f11cd08bf8243c147a11c1029783eec11ce03c701c5845ac22ce114308888444c1196013d01b8801340092112d019380c8418fe0e9b06648120408e6092504018229c06560bf30601826d423520409022481114099a08e105548249c000e0d4b059d846ec10ca0cab044a8354404560a6903ad81c7e0e3e11788003c21cc11c2119305a780c5c19560895040e808ac14d200dd06ca845e4000e083d041f82be415e1092784708229c121e03c7047383324147a111304938352c157e11bb06a881fa2124f0c89018b81e2c002e07dc8492c22bc1e160ee907b78250c124e092500b582194075a097b03df84684031a0895011982abc03a20cb507b083cb4145f0f9104d7c12f4135d097b8491825ea13ab0f6f077483dec225e0207000b83a8c194e0f910392c08bc080b00cf04ea40eb61ede038d052582df41ef5013d88bf8232c239a090f051e847040a5e0fbb047380f1c0716116b08b38450c222211130392821cc080a08a5045182284114e0bf3074481024075a0d4b009e824ac10ca0cab0114808cc1c8609cb03c8424ae0e420ef503f083b0c237a0ad4809ec04bc0276013d02cdc35fc0fb103ad85f9810241d12032b04508200c0a5e119301d6804ec195602290115808cc1c4a09cb089d840a41fb6009f004983f62075b0bf3020483a24065608a704508228c114a08cb02978254c121e03c7047381c841dea078703f083b0c02d6018d056a832fc235a11bd01c3804bc027a07d90190832dc06ca036905178166c200e08d9021d82c34120a08f30226824bc12560f2902c28306c22ca0cc101d68472a1e53018d03c38464c0c2607f506a383d1c23560ee380d8836960fce0b9f825e83692161b08e70803823640f0e0721077a83b0c197e0b0d01dc846bc1a8e07f5027d847220b370787039083bd41d860cbf02938254c0ae6059b08d78351c238e07f48517c228c114a056d04b48307c200e11a30525410160e4a087308e6845fc121e0a3d08e0814bc1f76116701e38239c080a0d6b08c483ba423420865072b41016222208e701e38459c22fe11c107dd84734119611cf0392821cc121e0a3d029780e2c22d6114308898464c1b5e0cab0114808cc1b6e0e2507218272c1dc60fb707bd83c3c1e160585005180cb40986057107e5828bc192601c907958066c173e0c910239810141ede113f00d7837241f210ee388888239c078e116708bf847041f7611cd08e78243c147a052f08c9832ac0466038b08b58450c19920379046080c9c2276036501b48130c1dc60be1053e844fc1dff019b0808436be23260873077481ee40e42072303a583bd40f0e0379046083b0c0f260ad707218025c03b200f308ba81f8409860be100bc829f4000610c28392c473422fe090f051e847040a5e0fbb047380f1c0716116b08b38450c2222111307948228406560bf30744810242132072506a582afc0fca07f3081881e5402d60865084683652157f032b045280f1c11ce092305fe815b40772006508e241c9611ce03c7048780cac21320bf3020483a24114e08a10451822941196052702978254c2326109d064482afc0f7a075f039281f940f16103106d782b4c02d60d95040083b14045601db007980864194e0d8900e482164040e018f005981f741eda0473056c80da406410c8981958228c114a08cb049182ff40ada0969060f80ee4108a0b3500328374422a20c8902d280d941dfd109d84538200c114608a503f981c841dea07e105fe825a41d86016b04388368c198607f506ca8351c2361109984518232c025e013b009e81f640fe6032306bf80c241246056d04b48307c07720b3508a843ca622fe08cb08e68243c147a11c1029783eec22ce1143088880f1c222608e708e7847441ad61189078883ba41246056d04b4821941e5210c5084a8427421320f6088e8c444411ce03c708b3845fc23820fbb08e68232c23a1) (ReplayFast.packedGroup 3 0x719845783c2c0eaa071900b58440c0176082508bc41c7603260a7d04398266c1c8609cb00e48057c1e1e115b0785402f622fe090f051e847040a5e11cd00038239c078e0fbb04038119415060a9504398459c232a038b08b58450c222211130455822a4100a08ad06b58332406f208c1041f80dc4009a00430024846a4136a0327074d80d6c065e0829026680564195602290115808b404620233049381f2c0e3a075903c1844ec0f22019306a783994020201d1005f802f400fe087708af4249e031a110304f981d5c0e360f2303e6844a4018609b080acc46540fa2072103ae81f840fce0193005d8440c03ba01570086826a4029a01590894420fe10e6))
def a0 : List (Nat × Nat) := [(3,0xcd06002d41520990440200082028), (94,0x1800b505482641100870420200082028), (158,0x3801980c004001840aa050026812408804101b80c004000c), (172,0xf007003581a80cc064022010007d03801a00c2058024810805001800a0040018006), (470,0xea06702ac14e0a2047822810c084), (514,0x14e06701b80c2057028013c09200e), (562,0x1800b5054826411008404001f0082028), (576,0x4001e80f007003501980bc050027012208e04401f00e0010), (717,0x78034015e08c04401c009c010), (721,0x1f20f007483801a80cc05c02a41480a004c824411008704001f00c204901800a0030010), (722,0xa4032011006802c014009204402100a00440180080034014009), (908,0x14c0a403501980c8051024811408804302100fa068030814009a04902100a0030010), (910,0xb005001c00c005c02d4132088043021010007d03881840a004d0248104060020), (911,0xa4035819008803401600ac05002481100840280110060020004), (914,0x17106701b80c2057028013c09200e), (915,0x4001fa0f407003501980bc050027012208e04401f00c2010), (941,0x2c00e006c02e013209604a022010006102e0140092041), (1027,0xf005c02a41480880420104062028), (1038,0xfd070037418008003081600a004101e00e0060020), (1054,0xb8830010004101b80bc040019), (1170,0x7c83c01c00d4067033416a0b00538290144099049023c11808a04302101000680308140092041), (1171,0xb0055029814807003581a80cc064024811408804202000fa06803081600aa050024810805001800a0040018006), (1173,0x1e00e006a03201840a2049022810c08003e81c00d00610280124088020), (1213,0x3f419a0b505802a814808c), (1239,0x7f83e41bc0d70690318132056), (1258,0x1f20f007303381860b805702a414e0a2050026411e08804302101000680308140092018), (1303,0xff07c83781a40c604c8218108056), (1487,0x4001f20f406b82dc132078), (1604,0x3f41f20e906682e016a0b00570290144099048822010a07c), (1746,0x10007c83d01e00b704c81e00e0056), (1905,0x4001f20f407802dc13207f03c01c00c205f), (1919,0x3e41aa0b504c81f40c205d02a012408a005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x116b08888444c0f5a092305fe815b407720065003781e7c207200c10261801dc0f1a103b038c80ea412de00bd01b880262017b032704c280c82013307a703a481c540e2e036501b483ad411b20ec3026a82b54235a04a0803bc130c065608e701e3815b4124603b905fe8254c200e03bd07778355c06c60cc1035c80d9406d209a7046c813541fbd006f85fe80cac11ce03c702b68248c077200650487828f4222611c506444015e2286000703d38459c23820fbb03d4804ec22fe090f051e814bc11ce03c701c58254c22d61111088983e041e260d6b066480de41182077f04318015c1956022b0116808cc00de032704148232c0f3e1103084b81e8a00df07a703a481c540e2e037101b28272c1d6a07a307618130c15ae0be10001805e401ba0eff00e44015e0f52086303d3804ec0e92071703cd8149c0a5e03c703d68015c0f3e0e130548808ac0466006f01b8827141b4610b503d2812f4136a0363001a80cb41c4607a28037c15b40f4e09c103d180cb409860b63053d82f8200af07ad03d481e9c0e92079b048780f1c11960969085880c9c06460da303d180dc408e607af07fc81e82000f117f0487828f423820527029783eec11ce03c701c5845ac22ce114308888444c239a000708ca802f4114a08a3040182284114e032b046382fcc207204c302b8830f40e360465043982a5400ae08650655844fc150602290115808b404660299062b8355c0ebe00b3005883ab41396036501b4801bc0eae078f08bc839d402ca07cc8037c2a541d5a0ad307628064c1a9e099b052e8209c10760877056c801bc0ea211bb056e82ac4159e0c490418821a411b202890039c135417cd006f847380ef4223e117d003680a1a00af000708e083eec22fe11cd005e8229c22d611670487828f40a4e0bf3081c81c6c08ca0a950439818c4118e08e7061e819440986032b04508200c114608a508ca8199c0cc2052f01e380e2c12a6114308888444c0c7207b703e881c840eba0ef500c983b0c0cee0ad508d681e040c5e0c5706ab846cc0eaa036501b48059402ee064503c98015c16ae063501c3818ac00e6075f042782184178a063b00ee80424052601cd003b80a1c051208790151801fc00de0a2b0576802620547069f034a81f9c0cde066b045081c84114608a5045383bd41d860ad502b881a3c0cea0629029781a040d16065b0310819fc0d46064903138193c0c820df504828247c11b20be7027c8123c125e092d033e819a40d36065d01cb8160c05460d7b0349812cc0d420cc106a98035c18820d7f0228815340caa0453031281a1c0cc6061c81cbc184c0fea05b100da815fc0fb20cc10155c151c1a5500738261814bc232a08e7061e81f44032608a103908228c114a08a7077a83b0c15aa078106ab81e4c16ae00570317846b415a60ec5033b81d74152a087303188199c0cc201d9005c8042c051e01cd06a782974104e0877056c801dc050e0289044780aa40d4207f50039801fc00d20079004cc0264012211968039c1f9c0b060693034f818ac12a608a103908228c114a08a7077a83b0c15aa0793002b80e1c0c6a06950337819140f6e0d2f040081ffc157a0abb0564819ac0eba08e7061e819440ae2068f0261819d406560629029781a040d16065b033f81a8c078e064903138193c0c820df507238241411e6091f046c8332c17ce04f902478192c125e092d033e819a40d36065d0039818ec17c604b306608354c01ae0c4106bf811440a9a0115032a818940d0e0663030b40aa60eba01bb013f8465a00e7039b01cb814dc19820ee501d3816c400e606130155817aa00ef0793026180cac078e08e705fe845f400fe0065003b801e40dee02a907eb81fd20f03017908c7829f20eab075d039081edc23660e75038ec05940fcd071b81b8801341d35046588bf802f4118e08e70453845ac22ce090f051e847040a4e000705f9840e4187a0571026180cac114208a30452847341f761195029780f1c0716095308a18444422260465043281d541a96071d03ea81c6c1d62078f049182ff422fa0ec306e18019415aa022900798277c1b2a021900bc805ac10be0c5707ef8242406ca0369026a826720e3b086502b88130c118e032b04538228c114a090f01e38239c1c260229011981d7c1382079508a38248c22fa08710032802c413be008507ef8315c09aa04e3038e41d5608ca0865005e80cac114e08a104518229422ce11cd08e083eec000e119508bf8243c147a052702978239c078e038b04a9844442226075503ea81c6c1d620781076183f4c197e07d707ea80e1a0eab04650432845fc017a08c704738229c22d611670487828f423820527000382fcc20720c3d08e683eec232a052f01e384444112e0e130114808ac045a0ead03af81d5402f20a6906ca803741e66112b043882ff20eab08c70473830f40986032b045382284100608a304528243c147a052f01e380e2c12a61113062b8355c06ca036903aa846320ebf0e4306e181d6610ba0df483aac0f1c11ce03bd073a845f40f7a075f03f48059422f1046588bf802f4118e08e70453845ac22ce090f051e847040a4e000705f9840e4187a0571026180cac114208a30452847341f761195029780f1c0716095308a184444222607d103f981c841dea092305fe845f41d860065056a846b408ca119306a581e4c13be007f07ef838e4178a01dd00858072414560177004d81fd40be210848232c22840e4208a304528229c1dea0ec3056a81fcc17fa08e701e380cac22fa006504388248c118e0c3d02b88130c121e046503c98277c00ae0e4307ef80e1c03b20e39026a8138c14fa0c57038ec0d9411b20719847680e941ace0c1e8232c22840e4208a304528229c1dea0ec3056a81fcc17fa0871019580f1c11ce0fd501de81fd41aae0d4700bc840b414d500bd88b38473423820fbb00038465422fe090f051e814bc22d61143088880f1c222608e7040381194150600bd08d083ba41e7202290115808b404660193053e81c7406e2112d063f83a6c0e31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd9500ed80a4413e60cb504fa806e40f4a05c302c1817aa072f018d00b58200c139611bd08d98076c052e10570072827d4050e0889044d8222c0547023d075e4026602d6022b01198037422f2003504e5401de22fe005705f98231c065608a108a18001c0f4e116708e083eec0f52013b03a481c5c0f36090f051e8149c0a5e08e701e380e2c12a6) (ReplayFast.packedGroup 1 0x38d8190827c4071a039501cc80c1c088a044703d0825ec1d6a0aa90484834b41d86091f03d782b5411b2))))
def a1 : List (Nat × Nat) := [(3,0x6002d41520990440200082028), (43,0x6002d41520990440210100028), (55,0xfd07c833416a0a904c824812208804281f0050010), (57,0x7e83d01b60d806b8354128054), (59,0x6002d415209904402000f8028), (76,0x5c41c00c804c822010007d03401840aa05002481100840280110040014004), (94,0x7803801980c805802bc14009104602200a0010), (337,0x1f40ea07203501980aa042011002800c004), (340,0x1e00c2051027012408a03f81f40f6070030817c0b401c), (341,0x1f40eb067832817a0af), (454,0x17007c83c01c00cd06403141800b505802bc14e0a40500264124091047823011408804302000fa07103601a00c205802a814009204402000f002000a), (459,0x7c83801900b504c822010a08003e81bc0d806803081540a00490220108078028011008002000a), (908,0x3f41cc0c205d82d41660b00578288118085), (909,0xf906a82d41320910440184082021), (910,0x1e00d603801840b2049), (940,0x3e41aa0b805a821407a034), (943,0xa003e41aa0c005c02d410a08002080dc060020), (960,0x70032010006803081700a00490220104032007)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe0f06d180ba400a202d5031e81e1c0c4a064503c9818d40c5a06570349835dc1c72069b06208241c12d209c5034a842140c6206a1004b819b40fc2040f033b8473c06460661002f812f4099a034901ab8192c0ca60667024681154089e045706be819c40fce06730314818bc0cfa065d033181a1404d70b55030d403c611ce03c708888444c00ae001707dd8201c000e024d0487828f40a5e0a3501c58254c098e060b01b7844541eae00f1017380b4c04d608ad03d881efc0f820fc30491815b4225e05b1013c80bbc20a9027983df815b4124607b3044b804dc0f82112d026e809e4120e0829047a8374417be0a2902ec8176c0bae030701168287c144e021c813cc13740f82112d051680c84072a039901838141c1ce5026b888880f1c22260057000380934121e0a3d000b83eec06de00f10169844b4098e0f57088a8239c100e052f051a80e2c12a608af06b58332406f208c101938267c138a102501ad820a4119204770244809ac0f9207d503f281e2c0fba1135073f409ae06de052706e28368c2096050703cb8234c16d20bab01f2403c611ce090f01c583ba40f720d6b066480c9c133e09c50464844ca002f111101e38444c00ae000701268243c11ce0017017080b6c05be0f6303f681fc41992036f0077c121c133d0017888880f1c22260057000380934121e0a3d047380e2c12a60017017480bbc05ea02d503dd83d8c1f1a07f703f881fe41ad60cc901bc8248c230e052304b081e2416f60bbb073e82c74012e0bb3080b838e401de0cba800bc4444078e1113002b8001c049a090f051e8239c07160953000b82ebc1e2a07b503f683c340fde05f5017380b3c1ad60cc901bc8248c0fd6078508c38148c12c2009703e782dec17760e7d058e82ecc0fbe0cbb00cf803be110a005f0193823d411920f86802fc0d9406d204ed046b824a416c1001781e38444c00ae024d0487828f411ce038b04a980dbc222a112d004683c741de60a1902438148c0c1e09070481820a42236099f066483d8c1e720f11017380b3c1f1e056107b083c2c17760399029e833741eee0f7b089783dbc10c20f7901bd804a4002e0cd900778043400be084b051440236049a03c708898015c222a036f0487828f411ce038b04a983b24100e008d017380b4c229207bb07b181fdc0fa607f906b58332411820923044b81e24064e099f04e2840941052047702448120c1cfa07e303ed81f1c09be00bb010383efc1865008d876480934121e03c708898015c06de112d088a828f411ce038b04a981fc41dd207d103f981ee40e42074b077a834d4011a02cf06b58332406f2037d04608231412460ec303fa81e1c064e099f04e281e4c204a08c902448120c1cfa009703f0814d40f8a05090283805c401760d6506c78260c1bfe082f065c803740bb600f106c6834fa049b03c708898015c0e56070f039481ccc0e62070d045782b4c1d760d73008e83eec0e7e02df017780b9c05e602d303a182b140e8a056d026383a040b62109f07184047601ae0737039881ccc0e5603c7088981ca40e1e070d056983aec1ae60057047381d04011a02e9016d80b9c059e02ed056281d0c228a073f03a28248c12c21125048882d6c1a1a0e7d051e80e2c0e7604dd029180de41182017107bf845b417760b7b02b08142c0a12050701b1817bc065e024d07c5803ee04f2026a806bc1cc40e66072b01e38444c0e52070f038682b4c1d760d73002b8035c0e820fbb039f80b7c05de112105624035e0e52070f017480b6c05ce02cf017682b140e86073f0034c41fc0e890057817d80be405ee0b208003c450c222203c708898459c22d6117f0487847041f76000703cd81c5c0e9207a703d4804ec00ae08c701c6801a406e203270190801de1a0e048c8034c45fc00ae0bf308b38001c071a079f00608450c0f4e007700c98231c114211c107dd81ea402760749038a81c5c121e0a3d02978239c078e038b04a9845ac2222039b03c6840ec017a0365075a83b0c15aa006900bc846d200d3114308b3845ac22fe090f051e847040a5e000701c681e7c0f4e005705f98030411420715038b81d2422220fbb03d4804ec118e08e701e380e2c12a6039b03c6840ec017a0365075a83b0c15aa11ad033580da406ee06350322818c42226079b003b8149c20720387034f815c40d1e04c3033a81944032606770330822540656062904018199c0ea60799034081a2c0cb60621033f81a8c0c9206270327818e40c5e0d5708d9840ac02ca0177031580cf40cde0695007d8213410c60bc5031d808b403ba010901498329c13360287014480a7400d206a103d78236414260501059f8170c0aa20be7024781a4c0966069b0343817ac125a0669006b80f84072a065d032a810740c960625008e8198c038b0619030d8045616a60640807dc1d241142078d081580cf40f3e07a7006081c540e2e0eb5076182b54235a079b081c815c40986019303d4822540656013b03cc80864044e022d011980a641a9e0a5d04cd8215c104e0877014380a241136088f00348236417ce048f027c824bc125a027f03d78284c096600d7020e8045401f601c501428070e0386082b0141409fe111e0877044a8272404fe01bb076d40a860542083b0434801e61d8202828034c15c40986032b046b8247c11da105102e2813ac139a03b905928128400da0069048b82564094e04ab003c816c4054205eb030940e6e2286000703d3801dc071a079f00c981e6c22d6116708bf8243c147a11c102938015c17e6103907dd81ea4112a013b029780f1c1a96077f0431808640466099b00e48057c02f20e7503d240e1e0ae204c3046380cac1142090f01e38239c17fa105708be81b840de20c5706ab80d9406d206b101de80cf4070e071901cbc01cc11b1038d88e083eec000e07a9003b8225422fe005705f98231c1142080308a181e9c22ce013b03a481d4c0e2a071703cc8243c147a052f047380f1c0716116b088883a24081207a300b58026419560ca704268218c0efe039701b880e34064d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x104904a08241c12d209c503c28470c0b62032301b28025c0692048d082880f9c1359005f800b84444078e1113002b8001c1f7600f107f5815b40d1e0fe902fe81a941246067f034e80934121e0a3d029781a0411ce0a35032d81a2c0a4e038b04a9818840c9206270327818e4229a0ee903dc81fac1ad60cc901bc80df4118208c50824835d416f6) (ReplayFast.packedGroup 0 0x13cc2dec1c1e0da306b58332406f2))))
def a2 : List (Nat × Nat) := [(3,0x30016a0a904c8220100028), (11,0x7c030016a0a904c8210082028), (43,0xa90510264112010), (47,0xc005a82a413208403e01c0082028), (52,0x2000fd078838419a0b504c824812008a03f01f00c0010), (59,0x7803801a20cc06403081600a2050024812208f04502200a0010), (60,0x1f407e03d81c80d405a01d007803800a), (70,0x7c03c01c20b5054826410808103e0104050010), (107,0xcd05a82a41320900408104050010), (119,0x3c41c20a00488238110010), (120,0xe106002d415209904201f0082028), (125,0xaa83e00f207603a01a00b0038), (138,0x6d4366037), (142,0x1f00b505482641200870408104050010), (225,0xbd05781f40de03f01ec0e406a02f81680ac04e), (226,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06b83501a60d0066032c1940c80638310037), (294,0xb505482641200840408104050010), (309,0x10007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e807383981ca0e407183881c00df06e036c1b20d706a034c1a00cc06583281900c706200ae055), (316,0x2000ff07e83e41e80f007303901c00c806103001780b805a82c01520a70520288132091044021c0fc07c03c01c40c004902080dc050010), (319,0xf0070032810007f03e81ec0e206102f8170096042018008003800a), (336,0xfa03d81c80d405f02d00fc03800a), (459,0x7e83d01b00d706a82e813c09c04a0248114054)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe500018033c20c102d980038070416161111039680dbc11960da703b081d3c0ed2074703898264c08fa0325018181dbc040e01310653809f40ef208bb081281dc402e202ff045e81d94098a0c1d0878802240efa02690050840740d9602d680e0c001c0ef607650432844440e5a036f03bc81d3c0ed2074703898264c0ed604c502418307416f2099f059c8340401120ced018180c140ec2076f010380b6407860763004b83d6c009a003900e081db4002e012d07d88407c1e0501c183bd81de409b610f1028a81df403820bf8816cc001c0e9e1111039681da40e8e071304c980dbc0ed60483026282de40ef2099f045f843dc129e030303b7834040ec20207018280bfc117a08bb067681d94183a008903bd82194204a0771000b805d409b610f103be802841ebe004d028a8070413120247016bc2fbc0ec5028388888001c0e5a036f03a3834441d860713038882b5c0e9e0769045781de41326076503bb83134090e091506358241c1052099f06808271c0eda08bb017f80c140ec2076f00a1821cc11320283005f804a4004602d7025f84094147603cb01e1837fc02fe0763089380af401e6010b006e8038c02060d0900878044417820b2703be40b5e0eda00bf044c81de40ee2019d011c82a6c02e2110303038055c021a0fa1058f8037200470007088881cb406de074f03b481d1c0e260993063581db4122a048704e381dbc0252089903b2821cc1a020bb903b083134105204c5051d81b3c011206c506a181dc4204a03c303b18025c224e010b061981364034a051505378443c0d86003f001182bba05070007088881cb406de074f03b481d1c0e26099303bb831ac0eda089903b2821cc122a048704e381dbc1a02076104578267c117608bf06268232410520d11076181c4415ae076b06418005c098a00890812810e4078600cd03b18025c224e02bd0085830e4186604d900d28062414de0edd010ec091c0ef90143839681ddc122a071303b481d3c0e8e099301b78121c138e076f068081d84115e099f017f822ec18d6076d06268232412060907068883b0c0e220ad703bc81dec20e2060703b88158416e20cc50064808441a12001700b8809e40a620f99026282cdc043a04df051d8295c0796001f00a1409e612920c04810ec05c40c0e04c5059b83e6c06b60d61052b8137c011201438364845ba002f077103b681da40ed604c505fd4001e222208e701e38444c00ae0007000b81d240e5e090f051e80e2c04f20fbb051a814bc0f52079d00a180cac17e6002b03d380b9405ba02d1017881eb40f5e006f085081e7a0057072f0463822840f3a090f03a481c540e2e079b002b8131c06de1115065480c9c0642036303cf8341c091208e10015803040f420eb507618450415a90143800b84444078e1113002b809e41f7607a903978243c147a052702978239c146a038b04a981e6c000e0f810789835ac19920379046081dfc043a07a7017280b7405a202f100a181eb40f5e092302b682dec1b4610490483825a412ba09c502d880c8c06ca0349024684144216e09ac810ec1ea410c6079d03978243c078e04c701b784454204a035b01938267c138a079f03d1820a408ee0489044b81e84040e021d01168440c22690279888880f1c22260057000b81cbc121e0a3d047380e2c12a6079b000381eac04f208c705f98252c01ae0baf03d380b6405d602e503d681ea41246096108c8839f417760f1d03d1815841f0a079c813cc005c0f56111101e38444c00ae072f0487828f411ce038b04a981e6c000e0f810789835ac19920379013c82ebc0f4e0b2b016c80bac05ca07ad03d48248c12c20e7d02918461c1c720bbb087d82dec0aee0cc7085d813b411b608df0193409e6002e03c708888444c00ae08e706b581dfc0e5e090f01c582304199207ab051e8254c000e036f088a8445c204a032704cf81e7c226207a304148121c08ee04890241802ec0f520ee703d0814d405ae0863044b8081c129207ad010e833cc045a0f6a800bc4444078e1113002b8001c11ce001704528017c121e0a3d013c83eec146a028307f783fa41fd605fd003780a1405de02e703e1842840f9d028587dd83fa40bfa0fef07f5828f4078e114d03f581f4405d210a08141c017c121e08e701e38444c00ae0a35051e82fcc129608c701958229c114208a304528131c0c16036f088a832a406c6032701908238400560d07024480a0c05be02e7016980a1420720571089b816c4142607fa8142c243c11ce03c708898015c146a0a3d01c58254c17e6094b082c844720507002b0487828f40a5e08e7051a83eec078e038b08a681c841dea07d103ec82d3c1d8600c101bb80c3c15aa0dff0068844e204f3111101e38444c00ae0007000b8017c121e0a3d05f98252c118e00d705d7809e405c202db03f6409e600be08c701e38444c00ae090f051e82fcc129600d70848803c4214605ff078e8239c071609530453809e405d207f704918258417761191073e815841f0a07e2813cc3c74078e1113002b8243c147a08e701c58254c17e6094b045381fbc1246096105dd846441cfa056107c281f7a01e30fed03f84035e078e1113002b8243c147a08e701c58254c06de0a1901908120c0a6a113108a481f1200bf03c708898015c01ae0737002f81d041f76073f016f80bbc05e602d303a181cf40e8a056d02638420c1c6210a1039a4017e01ae0737045380f1c22260057047380ba405b602e7016780bb40e7a074308a281cfc0e8a092304b0824441e3a0b5b082083434147a0739029182eec21f6104502b5823d4207d0017888880f1c2226005700038239c049a090f051e80e2c002e0fbb051a814bc00be02df07f7845341dd207b9039081c8c0e960ef5026380dbc222a0cc9046083b0c06b6032704cf81f44204a0ad706ff820a4091207e1005f8440c02e609bc802fc4444078e1113002b8001c049a090f051e8005c0a4e08e7051a83eec07160953007883fa41fd605fd0491815b400be02ef017380b4c1e2a07b50786809e40f85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x76503888131409060c1d04cf834041bfe008900bf81b14117608bd018180bfc0ec200e70134829bc0ede0111008781b2c0efa0b27005080b5a05b30283000381d1c0e9e07690389822bc03820b0b088881cb406de0d11076181c4415ae077904c98232c08fa0da7019281d8411760303081281dbc0ee201310103805c401860ca7011580b6401ba) (ReplayFast.packedGroup 0 0x1cf077903a3834441d86074f03b481c4c1326))))
def a3 : List (Nat × Nat) := [(3,0xc005a82a4132028), (11,0x3841a80d006602a013208f044021c090028), (17,0x3c41c20c906002d413c09904b02000fa079024811005000e), (21,0x3e41c20c806283001700a9053828813209404281a0080010), (47,0xb505482641200850408104050010), (107,0x1f00e407082d41520990488230050010), (115,0x5f82f014807c03841b80c906002e016a0a8050026412208704001a00a004b0248110050010), (120,0x1f00f007002040e0041), (161,0x7c038416a0a804c821010007c0380104050010), (224,0x7c03c01c20c005a826410e08003e01c4090028), (270,0x1fc0a803c81dc06e028), (316,0x1fa0f107783a41ca0ce05e02b813c09c04902280f806e), (321,0xf8070830016a09904202000e0028), (322,0xf9070033016a0b0054826411008504081c0082028), (364,0x7c03c01c20cd06002e016a09904202000f8028)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x713038882b5c0eda00bf03ba804d4104a1111039680da406ca037100bb81d9405d202f703b880cb40aee037701e580d4c145601d900e483624177e0bd900cb806540376077305f380de621820d1281bbc0cb4000e076503ba80ba40e8e0d11076181c4c0e220ad703a781da4115e111103968264c138600870420828ac03b20dbf05ec8417a05ef02e900c582e24229e02f681a2c1cb4014200a705f881d82064b09230196815dc162102f7817480bda05f7000703a381d3c0ed2071304578104c1a220ec3038882b5c0eda082503b281de4004607750174844440e5a099306398022419020df303b082ee40ee200a1017bc062c171201d900ee8466c0165024788888001c0e5a036901b280dc40ef60777048a81d9405d20747038981da40e9e08bb0180822f406060305018e8091a05db008305de40b3e22220007039680da406ca037103bd81ddc122a0765017481d3c0ed2074703898264c230e047f045d80c04117a030301828091e0ec2076f05d8808460efa01b506068091c22220007039680d9406e2076301e18084205070bd102b0408460ec20765017481df4036a00a106068083e1ed20bee8073c001c0ef60923088881cb40eee091503b281de400460775017481d1c1a220ec3038981c4415ae074f03b4822bc1326076b02428083c18d60a7905c38267c0eda08c903b7822fc05fe0c83009580224009a017d07a181dc409820b1906848039a041f1111000381cb40eee076b024281dec12c20923048a81d940ef2002303ba80ba40e8e0d11076181c4c0e220ad703a781da4115e099301b880d9406d20c8301aa80d2c068a03570044805f40422076d014183424171a0433060b810c40ac60bc103b7822fc082e07730591803340efa012b019182f64048a020f07a1823fc03b201dd013d80b1c04da02b703b882f1c0af609f908be8065c1fbd028383b681cb40eee076b024281dec1246091503b281de40eea02e903a3834441d860713038882b5c0e9e076904578039c064608ff014181dbc02560f4303b8815dc162a09c303be821c41e6e0e1900da81dcc0ec60bbf020a82e6c03b20bc28141c1db40eee076b024281d940ef20775017481d1c1a220ec3038981c4415ae074f03b4822bc08260bf7021c81df4019a0e1905db844040ec6077302bb82e94200e08d88073c1db4104a077703b5812140ef6091503b281de40eea02e903a381c4c0ed2074f045f80c04060603050219810e41772076f029082cdc019a00e70095838e414620859061740846000e002303ba81de422220765017481cb406d20c8300be8022406ae034b01aa80d9406e2077703b5812140ef60923048a81d1c1a220ec3038981c4415ae074f03b4822bc13261187060984354117e0301018180c141a120521059b8007c08720dab03b081dbc07ea00e7071c808440ec60c0700ec839a201cf076103bd81ddc0ed2074f07cc8039c0be6020d03be408461c720d1508b78070607420f168073c1d941772076103bb81dec12c2077903b481d3c1f3205cd02f9839140efa026706078028418290023800381d1c0e9e07690389822bc0ef2111103968264c0eca036f001180b6c05ce02cf017681dec0eee077d049182584189a0487048a830d417820bf702b0833141192099f03b081dbc04220bbb017f809e200471111000381cb406de0747068883b0c0e260711056b81d3c0ed208af03bc8264c0eca028304328070410e6089500738121c122a0c6b04cf83404138e076d045d80bfc060a076103b7804b4040e02f70585802fc044200230114808ac05ae03cb01e180be6224e0762817bc001c0e8e0769088881cb406de074f03898264c090e0d0103b082454138e076f0103831ac0eda012d04cf822ec117e0765043281dac002e0b19081283424079603c3011081d8c05b3022908934039e050601c1044a8001c0eca086503a3834441d860713038882b5c0e9e0769045781de405b20b0b017b81db4026e0825005f83ea40452022b0116809f4059211030081803fc0ee2087500d38069401ce03cb01e183b641cca0763041b841e201cf0007016c82c2c2222072d01b781d3c0ed2074703898264c0eca0e2b0073844fa05ef0283000381d1c0e9e07690389822bc038202d9058581d9410ca1111039680dbc1a220ec3038882b5c0ef209930465811f4064a08bb018181dbc02620faf0115809f405f203cb01e180bdc0ec502f983bc81d1c0e26076903a7840940ee2017105468030c01120df101ad81dcc098a1026816cc2254000e07650439821942222072d01b781de40e9e076903a381c4c1326076b02628120c16f20c1d04cf8340419da0089045f822ec117a030303b0843dc0ede094f01038087c04520e6508938028c1c2a076280e0c001c0eca02830432844440e5a036f03a3834441d860713038882b5c0e9e076904578264c0ef601c106268121c122a0c6b08388181c1052099f06808271c0eda0771000b81d840ede0137044b802fc161602070110808ac045a00ff026f8062c0a26050f025a8131419b2077280e0c001c0eca02830432844440e5a036f03a3834441d860713038882b5c0e9e0769045781de4132601c1058580b64079603c303b180bdc0eda0137044b82094017e0fa90114808b404fa0103007f836f410ea07730867812e4066e0eab051d800fc1d8e0d130048829aa05ef000703b2821942222072d01b781d3c0ed2074703898264c1196047d06d380c940ec20303018281dbc02620207017ac329c05e70225011482a9c05e30847089340b660506000703a381d3c0ed207130457807041616077b03b2821942222072d01b7834441d860711056b81de4132602d903b6804dc112e0825005f83ea40456022d013e80b24020600ff026f8039c05ae099f023b81dbc021e07710715837fc05d7017f006e4043e017e0747038981da40e9e010e816bc1d1c1a220ec3038981c4415ae00bf01b781d3c0ed208af04c9822ec0606102503b781dc4021f0171066c803740ee6000306f84039e22220007039680dbc01cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe7506d680e840ee608eb046c80914019e0a8f026a805740922049c8010c07740eda082503ba81d94031602f7008280254014a00f50689800841f050247800381d1c0e9e07690389822bc0eea02470167844440e5a036901b281dec0eee091504c981d941762032303be823d406a6037b804d80284014e076305a381d8206a7000703a3834441d86) (ReplayFast.packedGroup 1 0x1c5c02940306038780ca8344a06fb000703b8815dc065a002303ba806d40eda077900bb8248c0e9e1111039681da40e8e071304c981d9407960c7300448021c132a))))
def a4 : List (Nat × Nat) := [(16,0x5841c00cc06002a013807f03c81540a004f02200a0040005), (17,0x3e01c20c005a8264108028), (115,0xf806002d413208403e01c0090028), (135,0x2900e106402e016a0a8050026411007903401540a004f0268124050005), (224,0x5d82e016e0b504a01e40ea055), (263,0x7f03001700b7057029813c09603c81dc07c036), (264,0x1fc0c005a82b81500a6050826412c08003c818409e04101780a004000e), (291,0x7003401800b5050826410807c03c81c0092028), (321,0x10007f83f41ea0f107603401840b505802880f8070), (359,0x3341800b5050826410e07c03c81c00c2028), (363,0xa403841900b805a82a013209104782100f20680280134092028), (364,0xb8830010004101e00e006e02f), (373,0x14806401e40d00500248110032008), (374,0x1fc0c004001fc0f206e02f010406e020), (376,0xa0030010004101c00dc05e02b), (377,0x5c41800ae04001b808203801b80c005e00e), (378,0x1e00c005702000e206e034014008203801b80c005e00e), (379,0xe006603000f206102a814009a04402080f804000c), (380,0x2800c005b02a010004101e00e005e028), (381,0x1f00cf06603241800b504c82100fe05002200e4050020), (402,0x3f41aa0b705a826411a034), (418,0x1e20d006782a011007f02080fc050010), (425,0x1fa0e0066030016a0a104c823410807f03c812407c028), (443,0x7a03801aa0c005c02d413208d04201fc0f204d02480f8050020), (444,0x1b40a804f027012408a02d00a003c01c), (445,0xb005502a011c08703f810407e028), (446,0x15607e83e01980c806002d413c09c04c82100fe0540278124072028), (451,0x5401840ba05a02680e805001e), (453,0xa803f81840ba04d02080fc074028)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76703bd8248c12c200e700bb8091c18d6076d0412804d4017e03e5023c812140ede011102f9800840ee2032d02bb82c74168605bb071c8138c1706082f019880bfc064e009500268012423520e8f01e580f0c0ee6076301258033c035e0b3d00e88076403b601dd00f180394020a037700ae807bc03d200f5007b80244113a0ebe804ac0ba4180e0c2f00ec8077410a20bc7070e80c9418e50021800381ddc0ef600e7012381de40e8e074f03b481c4c115e0023068883b0c0e220ad7088881cb413260c6b03b682094017e03e50088817cc0eea013500bb8258412460765004a8013400420577058e82d0c0b7604e3024d82e0c06f70331051d40086000e002303ba81d940e9e1111039681da40e8e071304c981de4115e077b03bb8258401ce01770123831ac0eda0135068883b0c0e220ad7005f8209407ca011102f980254009a018b02428248c122a02e90010802ac06360b43058d8237c06520da7064d81d840786009703b140c6e0eee077b02f9825840ef2076903a78391417a20565068480b0604ce116f013a8202401b9002183368001c0046077503b281d3c2222072d03b481d1c0e26099303bc822bc0ef6077704b08039c02ee0247063581db4026a0d11076181c4415ae00bf041280f94022205f3004a801340c5e018b033b82454090a047903b7800840d42065b0332819440cce06610319819cc1246069d034480ba40d46067f034b818840c4e064f031c8192c0582068f05a18174c163608df02dc816ec0b7a08d101948369c064e069903148326c0c7a0761059a822fc117608bd01e580f0c17a60909032b818b41476063703238191407ce03af047580eac099e0641087d82e040c7e0b3f05338220c0a2e06870349832cc1a1204a3025281a040cd2066f030f40b06000e002303ba81d940e9e1111039681da40e8e071304c981de4115e077b03bb8258401ce01770123831ac0eda0135068883b0c0e220ad7005f8209407ca011102f980254009a018b023c81dbc090a0915017481d340ece0e4502ba82f440aca0d090298824fc12a20bcd08c580cbc10120c9b071180f2c030700f3008680dda012b018b049180ba417b60b8901e5831cc011201e100c140086000e077b04918008c0eea074703a781da40e2608af088881cb40eca002100268010c0092009503b8815dc163a0b4302f1817840b7604e305b482e0a012b0007001181dd4036a0747068883b0c0e260711056b81db4017e0135041281de402ee077b049181d9405d2074f03b4822bc2222072d04c98062c135201d900ee80784020a0bc5007f803d410b20d13004a82dd407960c7300c1c0cd41b060361019480cbc1ef901118003844440e5a047903b7812140e9e076903a381c4c13260c6b03b681dec122a076503bc8008c0eea02e9045781df4036a002100268010c0092011103b88096c064e08f501bd8001c0ed2076703a781d340e8e0713038882b4c1d8a0765001181dd42222072d048a81dec13260c6b0242811e40ede077d0010801240ef208af017481db4036a004d0021804440ee2025b01938232415b20adb056582acc156e0ac7053981ff40aee0d11076182b5c017e01350412805dc12c20923018d8235406620e8f06c181dcc079603c301228033c0ec602c100ec8076c03ba01e3013d80b1c01ca037700ae809b412fe0c5b00f7807a403060197044e8222c1d7e02cb81408173205830773006781df40ef2024503ba806d40eda013500bb81dec0eca02e90511807441d8e0d1305618065c100205cd014080ad4057a02bf016080b14059600b500728057404da085100f7807a4113a0e6c818dc4444000e072d046481dec0ee20577001181dd408f2076f03be806d4090a0747068883b0c0e260711056b81db4017e01350412825841246076503bc80ba40e9a076703b481d3c15ba0acd055a82ae415920abb055e80c6c03b201dd00f180b1c06fa037700c18065c1d8e0ac102e581734016a055702e082ee410c21021070281d8a06ef0bc5007f8216416e9031b83ff82004000e077b03b8815dc065a002303ba81df4036a0747068883b0c0e260711056b81db4017e0135041281de402ee092303b280ba40ed20a2300e883b1c1582019702e681704126e04a1024e812dc151e0773044080914019e02b5015e80afc058202c501658039402ba037d0136807a4016a089d0651821441cd5025b83be81dbc0e9e076903a381c4c132608bb018080c1414760761025b80834078d011180038008c0eea077d00da81d1c1a220ec3038981c4415ae076d005f804d4104a077900bb81d9405d2074f03b4822bc2222072d04c98062c135201d900ed8077403c202c7008282f1401fe00f5042c8344c012a0b7501e5831cc066a0d8301b080cbc0292025f012d80394022202b08010c001c0046077500da81d1c1a220ec3038981c4415ae076d005f804d40ef2017703b280ba40e9e07690457844440e5a01cb00ec800840ee2032d02bb80ddc05fe031b054c80e2a06ef000703a381d3c0ed207130457844440e5a099303b280c9c11ea037b000381d940eea02e9051580f2c06ed002180ee81db4104a077503b28062c05ee0021008280254014a082d0207c03d41a2503e5800381dd40eee1111039681d3c0ed2074703898264c18d6076d009a805dc0ef6091503b280ba4133e0d0101908271c117602ff018281d84177208c903b782ec40efa01b5005080834071a004d051d80e6c0ee204b701e3c1dcc019e0b8501d3c0b0c1795039b809a8062c135201d500ee80e661ba6005c81c6c072c03aa01d906054091e01ce000703bb81dec12c20923001181dd40e8e0d11076181c4c0e220ad703a781da4115e0779088881cb40eca037101b280da4059e076d0412804d4017e0247023c812140ede038b03be82c540be60b1304c181dc41eea05cf05e882f6c05ee04ed0639838342171038b800381d1c1a220ec3038981c4415ae076d005f8008c0eea013503bc805dc0eca02e900da8072c03b201dd00f18008406fa0a2b05e3802540715) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x24784b18248c130605f30270808460aee05d480aec30440ed50105843980ba40472018d00b683c84180e0c0f063e809ec07960c730041804bc22ea026f07068039e0b2e03c0804ac001c0ec21111039680dc40eca02e901084008622220007039681ddc122a076503bc8008c0eea02e903a3834441d860713038882b5c0e9e076904578264c0e9a) (ReplayFast.packedGroup 0 0x1bec3a4c1be607730067829fc1715))))
def a5 : List (Nat × Nat) := [(16,0x7c030016a09904201f00e0028), (74,0xfe06002d415c0a6050826412c079030813c05000e), (115,0x7f82f81700b705302580ee036), (130,0xff07c03801800b5054029813809904b01f40f207003401840aa04f02080c0040010), (136,0x7f03e01e20d106002d414009904201f0092028), (174,0xd5068033418c0a804c8220090028), (193,0xa4833018006102e014009a04402080f807000c), (264,0x8003f41f40ec06e03541780b5), (291,0x1fe0fd078835419a0b504f027012408a), (301,0x1fc0d506702d41500a004c824411e08704001e40bc04d0248104050018), (352,0x3e01a80c804001e40e806802e01600aa0500248110070005), (357,0xfd07a03b01b80bc03f81f00f603b), (397,0x7f83e01ea0d406402d41600a804001f00e005c02c01540a004902200e0050005), (443,0x14c0a0033018006102e014009a04402080f807000c), (445,0x6c02d414009f04c822010e018), (446,0x1c00d505c02dc16a0a804c825011008704001e40d006102c014009e04902200a0040018), (453,0x3f41f00cc064030016a09e04e026410807f0278124050020), (454,0x3801800ae04001b80c205e02c014008203e01800bc04000e), (460,0x29812e06602b80dc05c028013408803e01800bc01c00c), (461,0x70033015c08003701840bc055026812408803e01800bc01c00c), (467,0xbf83380dc05e027813408c00e), (519,0x54013c09a04b01d00a003c01c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x657031e81d8416fe063703118081c018e065f023281a8409220ced012f809740d060c170219810dc0d1a0691033881dcc069203f500d782d540c520651033d80e340146064d06d882a8c07420d15033c412460ec2020703ba804cc0eca0865065383d6c04660093004f8301c1b12048f80c78344a08cb01b5022bc02840719045583b281de40eea02e90639843d40ec503e7800381dac0046077503bc805b40042013303b28219405d2074703a781da40e2608af088881cb41326077d07fc806d413c60ced00e582164182e01d90059802c41c8600a1005380f2c18e6025d03b080cd41bca0f4c817dc001c0ef60923088881cb406d2036501b881d940042086503bc8008c0eea02e903a3834441d860713038882b5c05f60b0b00bb804ec07ce076d044b820941f5200bf0719808a4045a077106e5803fc065a057700cb8115413060d3b06d6831cc220e0762822ac1dec1246076503bc81dd405d2077d0308838640b9607630480836b207cf0007001181dd4004202fb009d81de402ee0b0b03a381d3c0ed207130457844440e5a076f018181dec1246036901b280dc40eca08650174834441d860711056b8264c1196108b04b4811cc06460a4503b88421c0ec200c30719831cc07ce077d04c183b5c08a70d15078f40f9e066a000703ba804ec02ee1111039680c0c0eca0865017481d3c0ed2074703898264c1ff600a107fb845dc1436041b007240bee000e074703a781da40e2608af088881cb40ede030301b881d940042086503bc8008c0eea02e9068883b0c0e220ad704c981dac08ea041301f381db4112e0139017d811440ee204c1058c843dc08720ced04a58254c127e0e1306af843e404fa0c7305c881d8a08a3082500c580324185a0b88817dc001c0e8e074f03b481c4c115e076f03b58104c2222072d023a80c0c06ca037100108008c0eea077904c981df405f60771026082c6421ee094d04a98119c08d20a030227c06f4083b0933028240bee00420007001181dd40eda013903a3834441d860713038882b5c0ef210f3006480bea07cf000703b7844440e5a076b023a81d1c0e9e07690389822bc0606077b049180da406ca037103b28008410ca0779001181dd405d2099304658422c12d2114b052281dc40ec2016d01458260c07ce0c7303b18025c145601d9013981074039e0f3d07228099c04da0ced012580d2a083b000703b281de400460775017481dbc2222072d03a781da40e8e071304c981dac08ea08cb052281d84012e0a2b013981dec12d208af020980c0c12460021079684344219a0579013482d0c19da10a681f3c23c412d20923078080e0c1dae10ab072a40a2e000e002303ba81de402da076f088881cb40e9e076903a381c4c1326076b023a8232c148a0761045780c0c2296036501b881d9400420865017481df4040600c70145831cc0ec60bbd070c806c419da034b860b81dca05170413078080e0c1f3e0de1025d806f422a900c7844b804e413ba0b888010c001c0eca0779001181dd405d20747068883b0c0e260711056b81d3c0ed208af088881cb413260777048a8008410e600c7063581db4104a089900c980d2c009a0043002480f840ede012b01f2805dc017e0c3900ee8042c02ae010d01498288c03a20d1300d7806d40ee6077d019b828ec096e04bb03b8839e404720a9b08378202405160c9b006e821a407960d09005a82924177103e583bb81cb40ed60e8d063e40f86122a0a0681a5c001c0eea0777088881cb40e9e076903a381c4c13260c6b03b68064c0eca0873048a80ba4075e076b0242829e4170e0d01046481dbc17720c83009580224020b017d05184031e000e07650010821cc0eee0779001181dd405d20747068883b0c0e260711056b81d3c0ed208af088881cb41326037101b48031c0eda0825044c8064c075e076b06418121406aa034b01ab8022402fa010503be80f9402560c2f0603828c4019a01d905dc8218408720a2b029f80f8413d103e5839681ddc090a091503ba81dbc06060bf7029e8104c064604670481823fc1e5a0aa500e780f1e052e0d0a8082c001c0046077503bc844440eca02e9039680da40e8e0d11076181c4c0e220ad7001080dc4018e076d01d78320c02fa008900c982264104a010503b7804ac185e01b50603843f410220ba901d5c3e0c1f2901058003804140ee21111039681ddc0ef20747068883b0c0e260711056b8008c0eea002101b88031c0eda03af03b581214122a074f03b4822bc13260765018180d1406460903047f80eaa020b0007001181dd40ef2111103b280ba40e5a036903a3834441d860713038882b5c00420371006381db4075e0c8300be8064c11320825006480414185e076e81d7c064c1132082500bb804d4017e0d3881d5c0cb422220007039680da406e2077703b281de405d2074f03b481d1c0e26099303b58320c18c603550044805f41a120aa505d68099a020b1111000381d940e9e072d03b481d1c0e26099303bb811e4068a0d11076181c4415ae00c703b68209406d203710010821cc0ef2002303ba80ba4115e023900b6803241a9a02f703b1804d40ed60c8302098393406ae008905dc810cc1a120c0e8063c4444000e072d01b480d9406e207650010821cc0eee091503bc8008c0eea02e903a3834441d860713038882b5c0e9e076904578264c1196118704b1811fc117e08bb0180822f40606030505dc81dbc012a0bc10684804140ee2015d00bb804bc075600bf006383b7c033604d305188236407960c730041831e20757000703a381d3c0ed207130457844440e5a099303bb82454230e030303b78008c0eea047f045f81d940ef2002101b880da4117608bd018082ee4060a009504b182f041a12010503b880574025e017701968232c10e602e9068883b0c0e220ad701be828c401620c4b00ec809cc01e60b8b00e5809a401ba077307968165400060c21074940df6000e002303ba804bc0ef20177019681d9405d2074703a781da40e2608af088881cb4132603cb06398022406f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf3e812ec001c0eca07790043819040112062f00418190c0e8e074f03b481c4c115e00230010821942222072d01b881dec124602fb03ba804cc12d202e9084581dc40ed60455019a818b407860649078d80da406ca047b01f38260c0d36065900b6819cc0cda0667034e81a2c0c6206a3033f81a5c1326062103138193c0c7208bf0180822f4060a) (ReplayFast.packedGroup 0 0x20bc24341dae0bd503b08345411b2020705a18031c0aea044d021e82514082e))))
def a6 : List (Nat × Nat) := [(16,0x3e01800b504c82100e0028), (99,0x3c01c008003c81c40dc06102a8134060020), (130,0xe006002000f206102e014008203c01c00c0040019), (302,0xf807803341800b5050826411e08403e0120072028), (325,0xfe07c03c019a0c005a828413208402a8138090028), (381,0x1f00f006002d414209904201f009c028), (421,0x1d00d006482a01320880438158090028), (446,0xf806a830016a09904201a009e04902200e4050020), (469,0x58415009c03f81840b404d02080fc050014), (471,0xe006601f40f20610268124040005), (483,0x16107e02a01000740360170078028), (496,0x1e20cf06102881400920488228110010), (498,0xc0054028011007002400a0030010), (499,0xfe07c03c01a00c005a82641080550278120050020), (523,0x3fc1fa0fa07803b01c00d006683241840bc05c02dc16a0b1054029014409e04e0264124091047023011408804382000f807903881840aa04f01a00c0050020), (526,0x3f81c00df06b032c13c05e), (551,0x7f03801be0d606582780fe061), (552,0x38019808003c81b00c20550280134040005), (553,0x7e83b01a00cf06682e813c09c049023011404c), (554,0x1f00f007603801920c005e02d815009904381f00aa05002780c0050020), (555,0x3801800ae04001fc0dc06102f01600a004101800bc04000e), (562,0x3801800ae04001fc0dc06102c014009e04101800bc04000e), (583,0x5401840ba05a02a80e805001e), (584,0x1e00e006002b815008003881a00b005502780a004000e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd11076181c4c0e220ad703a781da4115e111103968264c06e2015501a9821cc112a03db03b7804cc012a076d04128064c075e045103b581dc4090a04c102528358c1b0a010b03b9830e4097f0415025ac03340871009580038008c0eea002101ed81dbc02660353044a844440e5a0155048a80dc40eca086503bc80ba40e8e074f03b481c4c115e099308c3811fc117e030103b08081c012a077100ae82c2c02ee02210114808cc1c4a0d89060380a2e013e028a804ac001c07b6076f001081d1c0e9e07690389822bc2222072d04c980554122a1187018081d84040e0779001181dd4117608bd018280254117e047f04b1804cc06a6089501b881d9410ca02e900c6805b41b0e0c0706398020c04660297076a8088414a20b0b0684817cc0ed6056707d282d7207b7002101a98225422220007039680554122a037103b2821940ef2002303ba80ba40e8e0d11076181c4c0e220ad703a781da4115e09930181811e4230e032303b6820a40272019301d7811440ed6077102608129408260d63021c8042c019a00fe81a9c055422220007039680da406ca0371001081d940ef2002303ba80ba40e8e0d11076181c4c0e220ad703bd8248c06a6076f009980f6c0eda08970412843f408a20771058a81df4040201b5025a80e2c0ed504b5800381df40eca0021043281de400460775017481d1c0e9e07690389822bc2222072d04c981304094a0bbd03b180f0c1e6a01cb024ec0764145600b10052c02941d8d03db800381de40046002100aa80d4c0ede077b04b08248c2222072d048a80da406ca037103b281dd405d2074703a781da40e2608af04c98461c08fe08bb0180822f4060a00950882817cc1626098303b88391417a205cf00b68159c1c720d1506038342404f610af01378099c0ec60f6901e580f6c07810353800381dec12c20923088881cb4122a036901b280dc40eca0775017481d1c1a220ec3038981c4415ae074f03b4822bc13260303023c8461c0646076d044b804e408a20771058a81df4068a035303b58318c04bb055907134055622220007039680dc40eca0021043281de400460775017481d1c1a220ec3038981c4415ae074f03b4822bc1326025d04398225402aa0133021881dc40946076b024e81db4104a0193025283b641b520d8506768033409670a8703b94129618e6008906f94128e000e1111039681d1c0e9e07690389822bc00460021021881dc40eea0133044a81d9410ca077901748264c16160e29076c808cc07960c73004482e2c1ea9049d83ba804cc0e9e076903a381c4c1326076b0632811ec18220ced020a808640ee6043d811982e2a086307750099822540eca086503bc80ba4031a016d06c38301c18e6023300ec8373c04360e2503b08082408430e0d05cc405560042025d044a84444000e072d01b881d9410ca0779001181dd405d20747068883b0c0e260711056b81d3c0ed208af04c981dbc02aa076d0412804e4075e045103b581dc408ea041306318130419da04390709803340707022d06a740556000e076f001080974112a1111039680dc40eca086503bc8008c0eea02e903a781da40e8e071304c98232c08e60a4503b08055402ee013b0714808a404660e25017dc324c1b1201c9041d80a2e012601cf80cc8344a02ab1111000381cb40ede047303a381d3c0ed20713045780c0c132608cb0191823dc11e208f903b28097410e603710010821940ef2002303ba80ba40ed60413064f81dc40472018d00b680a2c05f60d6306078076404e6015506768073c1a2e043703b980fd4172902fb820980f2c18e6008706af83e7c0706034901db80ec4074610ab07a44097622220007039680dc40042076503bc8008c0eea02e903a3834441d860713038882b5c05f60133012e81db4112e0825087e811440ee2043101bec2c2c02ee00bf01be810820863000703bc81d1c0e9e07690389822bc00460021088881cb406e202fb012e834441d860711056b81db4104a077503b280ba402660897022881dc407ba077d01b480d9410ca076b0260810c418e60763087f808a403b20dcf010d82e2c0ec2020903b980c04121a0d5b019b81054171e0b448218c001c0e8e0d11076181c4c0e220ad703ba81d9405d21111039680dc40eda0133044b811440ee2076b026081dec06d2036503a781da4115e082501ee81df413060577087e82194132603c3079a837cc011204210676810c4063e049106e7810f40435049183ba81d94045202330515802c4177e044b841d83b1a0863077503b6804cc112e045103b881dac0982082503bd81d3c0ed2074703898264c182e043103b98033417160c2f01198065c1b9e021b069e810f604120f508210c1dd40266076504328384c1d42022905df802c4036e0ec681eec0cb4000e076d044b81dd402660765043280ba40e9e1111039681da40e8e071304c98278c1c0e10d3011480f2c078610ff03b140976000e002303ba8008405f6013303bd8248c2222072d01b480d9406e20765043281de405d20747068883b0c0e260711056b81d3c0ed208af04c98422c12d2077100b680974161610e9006183fe41c660e1b01e5831cc0106077d019a8260c09360421021e811cc02360b9b01bf80f740782059102c983d9a02370775009981d84092202070653808ac046600e5008d82602087b096904658248c06460ed7068a82d0c1e4a044a8210c0da406ca098304b48232c12460993023d8452c11ee0ed705ea8345411b20b4302268112c0aea043d021083d020937030101828124204bb0007001181d940ef20775017481dec2116077104b48008405f601330491844440e5a0371043281d1c0e9e07690389822bc1326076b023d8115404ba108706768305c0ee60b8b011980764145600b107068216404360dcf01048105e17320760812ec001c0e8e074f03b481c4c115e002303b28008410ca1111039680dc40ef60923017d81dd40266096903bc80ba42116077103b5811540786036901b2811ec07ce098304658264c010e025d08a5823dc082d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x335045f822f405fe0305024d833b41a2e043703b980fcc035e0b8b01c68077c012e00a3009083b541eba03c1068a81644215209d280aac1dec12460765043281de40eea02e9039680c0c133e09c502398050408ea076d03b58225c104a0fa9005f808b401fe019700c581dc40aee0e37067940256000e07650010821940ef2002303ba80ba40e8e) (ReplayFast.packedGroup 1 0x1a9c05540ede08cb06d381d84040e00c700b6825a40266092303b5811ec1c12045504cf80f9c0786))))
def a7 : List (Nat × Nat) := [(74,0x3e01800b50508264108028), (82,0x2a00fe05a02080fc07a028), (141,0x7803801900c005702a010007103401600aa04f0248110050020), (170,0x3e01e00e0067830016a0a8050022010e07c03880a0020005), (231,0x5401f40c205d02d00e805001e), (302,0x3f41e20ec07483541920c205e028813c09c04902280f8071), (325,0xa803e81840ba05a02080fc05e028), (381,0x16007002a010007d03081600a004101f80bc050020), (425,0x3f41f00f007003341840c005a82a01440a004c824812208a044021c10808003e01e40e206102a81200820300140080020005), (446,0x7c03c01c00d506002d415009904202000f2071030816809e04d02480a0040005), (449,0x17107803300fa061028013408800c), (494,0x3c01c00d5066030016a09904381fc0f207102780a004000c), (523,0x7702f816e0a8048821c05c028), (528,0x7702dc15e091043810407e02e), (536,0xf807803801800a8048821c0fa07102a813c050020), (542,0x17107002000f206102b814009e020), (549,0x2a00be05a02080fc07a028), (584,0xb883801800a804001680b004d01c00c0050020), (589,0x3c01c00c0054024411e08704001c40d005802a813c050020), (590,0x5841800a804001fc0b404101c00c0050020), (593,0x3e01e00c005a826410807d0278124050020), (594,0x7c03541920c005a82a013208804381e4082039), (601,0x1d00d506483101500880438158090028), (602,0xd8068032418c088026812008a005), (607,0x1b00d70680324110087026812008a005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99303ba80dbc08ee099f00108231c19de076103b281ddc10ca0779017382fcc0ed604c506bc830dc07fe076d03b88225c0046051505198067c0ef60a51043980a3c012a00ab00ba800c41de100ab88888001c0e5a074f03b481d1c0e26099305f980cac0eca0ca9059880f2c05f10095800381dec2222072d03a781da40e8e071304c98008417e6077903b2841d41ade03cb06544008e0ed60777043281de405ce04f30277813d408be077d03b9843dc086600a10101809140a3a097d072e40086000e077903a3834441d86074f088881cb40ed2071304c981d940e2208af056b8008c0eea02e9001082194012a00ab048a831ac07c2076d08ae81dbc104a011100c98059c16160177005f810dc087d01678003802542222072d03a781da40e8e071304c9802ac18d6076d001181dd40222019303b2821cc0042089701f081dbc122a115d043281de405d20d11076181c4415ae08af03b58121407ba032d02608129402ce0e17060e40446000e0747068883b0c0e260711056b802542222072d03a781da4132600ab063581db4104a03e103b7824540042002303ba845740eca086503bc80ba4115e077b04918258407e60b0b00bb802fc086e043f071c8062c0ee2057705a181df4022201b504cf80c8404b602ff0464801340715043f844b830cc045a01dd00868088403a20119808c80392086f072d03a781da40e8e071304c9831ac0eda089701f081dbc122a077508ae812140d8e0d01060e81d84098204bb010381dc40ee602210218c062c214903f3800381dec12461111039681d3c0ed2074703898264c18d6076d044b80f840ede091503ba845740eca0865017481dac090a0a7904cf83404119202ff018281d84040e03dd019681304162a0167060e81df4009a046481eec1dac0eda082503ba81da40ee20bb500c5803240ee601c78636830ca01570095000381d9400420865001181dd40e8e0d11076181c4c0e220ad703a781da4115e0779088881cb4132600ab00aa81dbc026601c703b68209407ba076b0549802fc07cf022d061c40f76000e076503a7844440e5a076903a381c4c132607790457834441d860711056b8008c00420865004a81dd40156015503b7804cc112a01c700a881dc4065a076d00c9821cc05d204c102528059c155e0a3103be8013418620a3b03b18230411761119052981d8407b7090d05a44071e000e002303ba800842222076503a781cb40ed2074703898264c0ef208af068883b0c0e220ad7004a802ac02aa076f00998225410e6086501748232c1b4e076106e7808a404620cb103b180f0c066a01c700bb8128c009a11a906c180cbc0ee2037d811c809b6031a022f806180522038f000703a381d3c0ed207130457844440e5a009504658369c0ec20765001181dd40156087303bc8008410ca0993068883b0c0e220ad700aa81dbc0266089501748373c04520cb103b180f0c0466076b023d83824133e08f7062c81dc408620cb50026833fc0ee50155844a821940e5a030304cf811cc0282047503b681dac104a0193082382a4a01570095000381d940042086503bc8008c0eea02e903a3834441d860713038882b5c0e9e07690457844440e5a099303bd8248c02aa076f0099802ac0eda08970412805440ee2057701178013404da0fa9005f808b418660e3900e380df4091a0b3904cf82d0c04b5037d82bb80cb409820c1d021382d8a04db000703b28008c0eea022f0021801340e9e1111039681da40e8e071304c981de4115e0d11076181c4415ae002104328025402aa076f0099802ac0eda089700a881dc4065a082503bd80ba40ed604c102528059c1be60b41051d81d8c0ee608c10461822ec049609c505298349403e60435006680d4c0452022d013e844241866026d03be838e41b25035386e78086c0ec20243810482dda045f000703b281d3c2222072d03b481d1c0e26099303bc822bc1a220ec3038882b5c0046002104328025402aa076f03ba804cc0156076d044b805440ee208250174843f4045e037d03b5408be000e077903a381d3c0ed2071304578008c00420765088881cb413260d11076181c4415ae0865004a805540ede07750099802ac0eda089700a881dc4104a03dd03be80ba421fa077b02bb80cb4124604a500b3812441b9e021b03b0808241b4e030107028241c0ec60b43087f806461c72017d80ec8301a02cf017d00b382d040ee5015183b6820940eea02e90228803240316004d007f808b403ba0fa904eb81dac0ee6014b819b8034e09760a3a8055c001c004607750010844440e9e072d03b481d1c0e2609930457834441d860711056b8025402aa076f009981dec0eca086503bc80ba41196108b06d381dc40ec2016d010380d4c00860049005581dac161600c30653808940452022b011980394019e00d303b980cdc02420ec7068983a540126084303b18018400ba038501828286a024301810510402ae000e0747038981c4415a60ec503b28008c0eea03530024802540ef61153056c8010c009a111103a781cb40ed209930457834441d860ad70010805540ede08cb06d381d84040e077901748422c0ee2016d04b4804cc10ca0c8703a681d9c08f60e0904cf83074117602ff0182812ec15ba07730566806bc156a0ab9056482aec157a07ff040080484109608590448802ac02960d19011a8090c1e0a0a5b03be8025c0126098303b183b5c15a1014b81038329c045e027d063b809a404860e528055c11ec02da096904658219405d203cb0055846a400ba032f01128075402a20ca700e88346404be0c0900a280fd40295012180d78081c02660dcf04f0808bc0322018100c58048413a6043f056040d4e000e002303ba81de40eca02e903bd8422c0ee2016d03a381d3c0ed207130457844440e5a009504658369c13260d11076181c4415ae002100aa81dbc06a60b0b00618126c0236047b04cf40d4e000e0779001181dd40eca02e90010821940ef6108b03b8844440e9e072d03b481d1c0e2609930457834441d860711056b8025406a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd1107618200c19860eb702048136c15560e5103b881dcc2036077d0122803540142020300b38087c1096005d0138809bc04d203cb07834059e044a022b002d8205c01bd011183ba81ddc10ca02e703a381c4c0ed2074f0262835e41466076d0279813bc09ea0fa903be81dcc059200a1004ac091419f5002388888001c0e5a074f03b481d1c0e26) (ReplayFast.packedGroup 1 0x5d60eda0137006083ea404560d950264805a41f260a3280b3c1ddc1616076103ba821940ef202e7038881c4c0e8e))))
def a8 : List (Nat × Nat) := [(16,0x1f00c005a8264108028), (17,0xf8078033c1800b504c8180090028), (74,0xbf03f815008003f81e40e205e02b80f805e028), (85,0xa003601800b5050026410a08001e00bc050018), (105,0x6b832416a0a004c8258110018), (136,0x7e83c01a00cf06482d41500a004c82140f2060024810405e028), (140,0x2900c803781a00be058028013c092044), (144,0x16007002000c205b02c01540a004f), (165,0x6b832416a0a004c822010e018), (168,0x1e00e006602d41500a004c822010e07903601540a004f02080c0050005), (170,0x1e00cf054028011008703e81e40e206102080a0020005), (179,0x7e83e01e00cf066832018a0bc05a82b81500a004c822010a060024810405000e), (186,0x7e83c01c20d006783301900c5054028013207903881a00c004902080c0050007), (190,0xa0838010006102e016009e020), (200,0x14107e83801ba080030816009e020), (227,0xe006602000d806102e015c0aa050027813408800c), (279,0x15406a01d00b805802a8124028005), (289,0xaf055029812208e03881bc09e02e), (310,0x2a80d403e81d00c205802a8124028005), (425,0x2e00f005502a014c09104702000e206c028013c060028), (446,0x2a80d403e81e40c205802a8124028005), (493,0x3fc15e0aa053024411c02e), (494,0x3801a80d006602a013208804382000d80500278120050005), (499,0xb883300fa061027813408800c), (505,0xf1070030016a0a004c821c0f80790388120050005), (536,0x17107002000c205702a814009e04d), (543,0x70033019008003881a00c205c02c014009e04d024811006000c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47503b08267c0026000500638086c008600490112808b4046600ff052e8074410920877002e8051601260d128002c001c0ef20777012d8079403d60747001081c4c0ed2074f03b5835e40eda089703b280b9c10ca000100c7844440e5a099300b482ab40ec20c3703b8805b40316013900f9812ec0ee60a0d03be82fcc0852041f0388834441d8608030661811d4133e001305c3823c411fa092301ff8092c07fa08e90195822840e9a07670105807ec028a00430024809cc05f202590783808ec046a03c3057e82bec0ec60eb900028014c004a0097003a8075c02a60ae304d88074205f3076d03b88062c0ef2016d03b280a6c01fe0a5d042b80be403a201d900f082dd4029e0093043d8344a05f3077903b8805b40eca087706898024c172e0b74814dc05b404fb01dd013b8055c18890273849180f2c18e6008708d483bbc076e03bd01dd80efc0a2e0cb305bd8251408b6053680a2c079403d6013901258062c02da0897043280b9c141e0b8900438097c03ba01e100a48053c01fe01450413809c615fa0eb8812dc001c0ed601f3025d81dcc2222072d03a781da40e8e071304c9805a4155a076104918063c00420d7903b680004186e077100c581de402da0777009c82fcc07fe0765043280b9c1c2611690118808cc04fa076300e880f0c1e0e0c7480f9c4444000e072d03a781da40e8e071304c9805a40ed6047504cf80c24155a076103b281de40002002106bc82fcc07fe076d061b81dc40eee013900c78092c02da02e700d08089c03e60b288125c0224009a0bda8113c1dcc065608a103a382cc41476097703b140686000e076d00c581ddc0272089703b2821941c260e330114808b4009a00ab807f8215c0155018f800381ddc0e8e0021038981da40e9e076b06bc81db4112e111103968264c186e077100b4800040eca086503bc80b9c118e04c50241834040642076100c7821cc03420269054b841d4051e004d005540686031e1111000381cb40e9e076903a381c4c1326016903b58120c133e01a101848131400020777001080cac11420779036c805c416620a3b00f981acc1652033c80c7c001c0ed601a1038881c4c0e8e0d1107618008410060cc3088881cb40e9e076904c9805a40906099f068081d84002608c7019082ce4098a0d7903b680004186e077100c581ddc02720bf301fe80ffc0eca0779017380cac0ef6018f07ce805c20343000703a381da42222072d00b481d3c0e2609930241834040ec2099f0262800841af2076d0000830dc0ee2018b03bb804e4112e0bf301ff81d9410ca07790173822840ede0dcf050e808a4045a0a3b007f80224009a0a3680c7c1dec0ec2077703b68225c10ca0747038980c240822045902308063c043602250116803fc1092082705538017414c6076300508067e1a0a077c80c7c1dec11e2076903a78080c03f6077d080c82dec0ad609ee80b8c001c0e8e0769088881cb402d2074f03898264c09060d0103b08131400420d7903b680004186e077100c581ddc0272089705f980ffc0eca086503bc80b9c1c2602290116803fc10ae0e95005581d8c0112004d01e1840ca02d30001000381d940eee0865038881c4c0e8e0d1107618008410060cc3088881cb40e9e076904c982fcc0ef2016903b582c2c02ee013b00b881db402ff00c107d4805d604560d9480b8c0004000e077700b481dac0276077900bb82c2c2222072d01b880dbc0eca0865017381c440e260747068883b0c00420803066181d3c0ed2099305f983adc0812077106ca846f4045601db013a845dc0ef60ca700e4826041b12092304b48063c107602ad08748344c0efa03cb06398024c1e5a0f0703b0809bc0aa20f690797405a622220007039680dc406de000103b281ddc10ca0779017381d3c0ed2074703898264c00420bf301958200c0e9a076706bc830dc07fe076d03b88225c0272016d00638062c17120bdb07198077403c203cb063980224010e025f00f58079401fe0a5d00a48053c104e088d075c82bf4028a077300b3c0cec01c304bb01ae40006000e076503bb821940ef202e7038881c4c0e8e0d1107618008410060cc3088881cb40e9e076904c982fcc0656077501b7800040ede002303b582c2c026200d1008881db4112e00c107d48089c0452022b01168365401c204c900b8805fc02d21037040a8205c0ee20b3103b980f2c0ec6103503be813c41cde077b054f8358c1cca0eab041b802441d65011183bb81dac0262072d01b781c440e260747068883b0c10060cc303a781da413260bf3075b83354081207710486805c40ec20d95005ac081c1f91002383b781cb40eea036f038881c4c0e8e0d1107618200c198608a103a781da4132604c50241835e4186e099f068081db40ee20015018b8235411a20ef904728067c146604e88000c4444000e072d03ba80dbc0eca0777043281de405ce0711038981d1c1a220ec300108200c1986074f03b48264c17e608c70677811dc0ec20c0104cf8004c00460b0b008881dec10e60167000081db4026e00c107d4844fc0452022b0055813241b29000180b38001c0eee076503a7844440e5a076903a381c4c1326002105f981dd406de08c70677811dc18020711068883b0c10060cc304cf81d8400260023008881dec112a087305858271c10ca0779017380cac1d6e0409020381dc402e2023900ba812e40ee600d501258061c0342025b013482a3404ea0273006f802d400020837004983aca04d303cb06398021c1e31025b843280b9c11d20c0f070d80f2c1dfa0c728125c1de40ef60771011c805c410e608e905288338c0536024b054681d8c07960087077e405d614e20eaf01e58022406b10167800381ddc0eca074f088881cb40ed2074703898264c00420bf303ba80dbc118e0cef023b830040e220d1107618200c1986099f03b08004c0046011103bd8225410ca07790173813141af20c37053881db40ee2019f077083ea202230777058581d840eea0865038881c4c0e8e0d1107618200c1986077900888059c02e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb748009c001c0e8e071303b481d3c1af2076d088881cb413260c3703b88062c0eee0139044b82fcc07fe07650432827841b9e07730114808b4097600aa8002c063c000e0747001081c4c0ed2074f03b5835e40eda0001088881cb413260c3703b88062c0ef2016d03bb804e4112e0bf301ff805a40eca0865017381c441a220ec304018330c155a) (ReplayFast.packedGroup 1 0xf2c2974191e00f500898344c03a2009100ec82dd202a707650114808b404660c8f0511802ae20f2))))
def a9 : List (Nat × Nat) := [(0,0x3e01e00c005a82640c0028), (2,0xfd07c03c019e0c005a8264090028), (9,0x3c01c00c906002d414009904282000c205802780bc050018), (17,0xce06482d41500990428180050010), (85,0x14006002a00c205a02080f007003701800a003c01c), (90,0xa483c0100071034014009e02f), (112,0x6b832417009904b0250110018), (136,0x1e00e1066832016a0a804c8214100079034013c050010), (162,0x54016808203f01780a003c01c), (169,0x5c41c00d1062830015008003081600aa050027813407003701800a003c01c), (179,0x6b83241700b704c8250110018), (180,0x3e01e00c005a8284132028), (184,0x1fa0f807803841920c005a82640d0028), (186,0xb883200d00580280124088007), (191,0x1e00c806282a00f206802c014009a04902080c0050007), (199,0x7c03c01c20c005a8264090028), (207,0x7e83b81c20cf05b82a013c09c04902280fc028), (208,0xf007003601980c005a828013208504001a00c205802a811005e028), (242,0xa603801a20cc062830015008003781840b805802a814009e04d022010407003701800a003c01c), (249,0xf8078036019e0c005a8264090028), (275,0x3601ac0b5054028013c0990440214050018), (293,0x3801980c003c81840aa0500268110082019), (308,0xfc07c03501800b505882a013208804281e4082039), (312,0x4a01c80d4066032010806802200e006002a004), (318,0x5341f00e006a02000f207403081700b005702a8140088038), (333,0x29a0f8070035010007903a01840b805702a8140088038)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb00f2c23b411b20833026a80794109a085108ab8064c032a0b4303be806d41f2a0bc880f2c1d940ef207750174805dc026a092300fd807941a120a4903be806d4093a0bbe80fdc1dd40eca0747038981d841772001100f981df41d220b1480f9c083408c901e582bb8248c0eea013503bc805dc0eca02e903a381c4c1b2a01e500ed81df419b60b1480f5c248c11d2032b01e5831cc010e0fb306d6815d41e610169848a8121414f2042d019180d940ac6001501c880c5a02a71111000381cb40e9e076903a381c4c1326002105f980014013e076d00608231c00020c4d03ba804d40ef2017703b280ba40656080303a681c440ece03e108db80dc41772015303bd821cc03260899066d846941462029703b880224050e03f9012f846ca02a7072d04638245408f20323018881d94236e0bb903b081db401820775009a81de402ee02e9038881c4c0e8e0d1107618200c198608e903a78248c12c20ba3060f81df4108a034500b4806840ee2057700f2834240ac60c53029d801741412015280f2c1de40eca0d95070c803cc0ec60e1d06d640686026a02e904e080bdc03b20fc080b4c1d840eea0135048a830dc085a077102b18270418a60b16804fc001c0ef2111103a781c4c0e5a0021046381da40e8e0001062681dd4000a017703b280ba4122a0711068883b0c10060cc304c982fcc11d208a1052183adc230e09630635811fc0812077101b880d941f5a009f00978005402d2031700d081dec0c2a11bd068482f020343077500978258c0be6097b03be80e44036a056304c083424231d016980028001c2222074f038981cb4004208c703b481d1c00020c4d03ba8027c025e0993063580dc41d6e077105f98102408fe0963048a8461c11d20a4303b281de405d20711068883b0c10060cc30231805a40ac6077b0684846f2013f0007088881cb4004208e9046381c440e260747068883b0c10060cc3000081d3c0ed20c4d00028264c1486091508c382fcc08120eb703b8831ac06e2096303bc811fc1f5a009f01b480d94080e077500bb81d9405d2032b03b7846dc1772016903bd8185410e60239029e82f041a120531070d8303c12a203cb06398356411b20de300bfc10ec08d90169800381d942222074f039681da40e8e071304c980084118e000108db82ee40ec209150745823a40e220d1107618200c19860c4d00028290c230e0bf3020483adc0ee20c6b01b88258c0ef2047f07d68027c06d2036503ba80ba40656092305d1825ec0efa084501a28114c1232014506848158c08ba0c530226801740b8e0153805b838740765014588888001c0e5a000103a781da40e8e071304c9831ac06e20021075b81dc40ef208c7062681dd4000a017703b280ba411d2032b070d83864076e00f981e181d8a013f047f04b181d940ef20775017482454026a11ad04e08342403aa0bc102b181df40c2a0c5304bd821140722076105dc8340c15150005800381d940ef2111103a781c4c0e5a0021046381da40e8e0001062681dd405d2091504c982fcc11d2032b03b5812141af20c37053c80ffc0eda077101b880d9406d2016d00c58001410ca0897009c8283c171203cb06398021c03b201dd014b8356414ba00ff046c8215c104e083300598004c0ec211b703b7803e41f2a077d07a9814fc12c20eef02f98260c0ace0d7b05994004e013e01448002c001c0e8e0021038981da40e9e076b06bc81db42222072d046380004189a077504c9830dc0ee2018b03bc805b414f2036901b882454090a032305f980ffc0eca02e9063e80d540112024b009581dbc236e031103b082ee420ea092304b082e8c1e0e0c1f03be82114068a0ba9051583d2c016e0a5b01528017200030007038881c4c0e8e0d1107618008410060cc3088881cb40e9e076904c982fcc118e077903b281ddc05ce08650000805a4000a0b0b00bb804ec0026015300b881db41d6e040903b883654045601db07d7808640ef6085f0491805fc079603c308748423c0ec60043002480244012e0d1303b080484031f09f103b7405fe10ca02e70195845ec1936008908194054e22220007039681d3c0ed2074703898264c17e60d79061b80ffc0856042703b88068402230d0103b04004e0002000703bb800140276077900bb82c2c0eca02e7038881c4c0e8e0d1107618008410060cc3088881cb40e9e076904c982fcc0026017103b68044402a6076e80b8c1ddc10ca017e80a9c4444000e072d03a781da40e8e071304c9805a408ee099f018480084118e0cef03b08004c000207770002804ec0ef20177058581d9410ca02e70388834441d860803066182fcc1f7a040906ca808ac01e60faf010c8329c0ef6085901058080c1d2a077d068281d8a00270001000381ddc000a013b03bc805dc1616016903b280b9c2222072d03a781da40e8e071304c98008417e60d79061b810ac0d8a017103b681dc41952077b044b808e419e9000580b480004000e076503bb821940ef202e7088881cb40e9e076903a381c4c1326002105f980cac0ed60d79061b80ffc0eda0771044b804e402da018f0125807ac000a076f000981d841a020423065482cc407960763085f8010c00920153010d8079403ba010b0511841e41cc90005800381de40e9e1111039681da40e8e071304c9800840ed60c3703b8807ac0472018f06bc81db40002018b00b681ddc0272089705f980ffc02d20765017382e1c03e60005025d809a4152e0c4703b9407ae000e076503bc800040e8e0021038981da40e9e076b06bc844440e5a099305f980ffc0eda0c3703b881ddc0272018f0125818bc0cfe018b033b805b40ce60667044b819b40cc20c67032c805a40c660865017381a2c065606290388834441d86080306618231c0c42069d03bd800140cca076f054e82abc0d42077d0009818ec0ec20d01048681094084603270341832a416620a3b018780f2c0ec6062305ed8009c0086004900a98384c0436020900fc81a1c03ca01dd0084809dc02160a23083c8443203cb076d00c5807940ec9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1fb800a81dd40eca071303a781d8417720b3500fd807cc11a608e3047281df4149605f3029c817b2044b00070002844440e9e0713039680084118e076903a380004189a0775004f81db4026a077903b28264c17e608a10388834441d86080306618054c0ede0961048a8307c02d201eb064e81dc40aee09230060805dc05d208e9019580d9406d2) (ReplayFast.packedGroup 0 0x1e5847480cac193a077102bb80894064e0a9900fd80c1c03c9))))
def a10 : List (Nat × Nat) := [(0,0x1f00f006002d4132028), (2,0x1f00c005a8264090028), (9,0x2a00b404101f80bc05001c), (79,0x3e019a0c005a82640e0028), (124,0x1720b5054026406c028), (136,0x6803081500a2050024812208a04400b8050010), (162,0x3e019a0c005e02d416409903f81a0060028), (169,0x3e019e0c005a82640e0028), (180,0xf107603381920c5055826412208c045022010c0700278124020007), (184,0xf0064031415007903401600a004d0248104050007), (191,0x7703781b60d0067833418c04e), (199,0xcd05782a0140091046022009c028), (208,0xe006603000f206102a813409204402080f8060020), (242,0x7e83e01e20ec07003301900c005e02d41600ab0540264124091046022811008504001e40e006102c014009e04d02481100820380140080020007), (245,0x7e83e01980c806283081800b5054026410a0790268124082039), (249,0x1c00c005702000fe06102c014009e04101800bc04000e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13b043281c440e260747068883b0c1986074f039681da41326074d03b38030403260d9503c0846cc045601db008680dc4044201d1063580f8414ba00ab808981dba013f0747038981da40e9e0d79009381db201230007088881d3c0e26072d00108231c0ed207470000831340eea00050013804ec1616077900bb81d9405d209150388834441d86080306618264c17e608e9049182584183e009f004881db41d6e11870635811fc0812040703b880dc406ca036906ca8076c130201c9071c8113412b600ab08db8467c0722038f01c981dbc12e20b8b00da806e41272077305a581df201571111000381cb4004208c7000082584122a0c1f004881db408fe074f038981da40e8e0c4d03ba81d940ef202e904c9831ac06e200050013804ec02ee009f0388834441d860803066182c2c17e6040906ca8076c03920e3902268256c1d6e077108de8211412460865059a828240b9e0145003d40246013e1111000381cb4004208c7000082584122a0c1f049181d3c0e26076903a3831340eea00050013804ec16160765043281de402ee02e90388834441d86080306618264c17e608e9019580304112e0d9501158076c04ea00f30110802ac06e2004d00218012418d603e1019380c8403d6076f02ae8099c040e02010511815e40ec2077d07638344c11da030705ba802440ec603c3064d82a94015b0a9905c1402ae000e111103a781c4c0e5a0021046381da40e8e0001062681dd4000a0027009d8027c0e220d1107618200c1986077900bb82c2c13260bf300608365401e601db03b28219405d211ad06c48372c0ee20fb301e580f0c219e0762804fc000412c209230003844440e9e0713039680084118e076903a3831340eea00050013804ec16160765043281de402ee02e9048a8264c17e6048506bc830dc14f203ff021681db40ee20371044b8062c034201c9064e808cc04f603cb011083c1c042a026f02b380a9c00f705f303be4009e000e0779088881d3c0e26072d00108231c0ed207470000831340eea000500bb81d9405d20711068883b0c10060cc304c982fcc0656009f03b6804d40182015303b78034401ee077b04398064c1132012700138213c178a0c2f00ee80424021a029301b880134008600490057802b4144601d100728038c050e02890689806bc102a0817012c821ac0ee6007b007c82daa004f1111000381d940ef20021000080014013e076d007b8049c0ef6089903a781c4c0e5a08c703b481d1c189a077500c9821cc0e220d1107618200c1986015303b78034413260bf30060804d405d201e500268010c0092016900138076403ba029705ba801d6153e0f4f01444009e000e111103a781c4c0e5a0021046381da40e8e0001062681dd40eca077900028027c0eda099305f9803040e220d1107618200c1986015303b78034401ee077b009380794009a016900248010c06e200ab03b88226403260873009a805dc05d2032b0511807441a2601af03b982dac096e03c3051d81d8c004e009105ba802e401e6028f00728038c050e0817012c801d202d30007005581dc42222076503bc8008400020005004f81db401ee012703bd822640e9e071303968231c0ed20747062681dd4032608730388834441d86080306618054c0ede00d104c982fcc0182013500bb80ba4065603cb063982fac0ee601af00b48074203f7077b03ba806d420ce01d100f4c0a5c051101e5844c8064c10e6013500bb80ba419b60a3100b4c076c052e00e5012f80a1a01571111000381d940ef20021000080014013e076d007b8049c0ef6089904398054c0ede074f038981cb4118e076903a3831340eea013500bb80ba413260bf301958469422f60d4307388010c009203cb01e18213c052e028f03b1804840155012783bd81d3c0e26072d046381da40e8e0c4d03ba8264c186e0a7903b880dc4234900f780028001c0e22071303a3834441d86002104018330c02a6076f0068844440e5a074f03b48264c17e6009f03b680304118e0001062681dd4026a077900bb81d9405d2091501958228412460961060f805a403ca0371002680c9c03f603070477823b4179a00f70056807a40ee20577054c8236409aa01ef011381254024e0773041981dbc01a2077500bb81d1c0e26077d00da8140c048a04d104fc80ad4057e02c5011ac038c044b081500ad407be096e0be680f4c1dd40eda013500c582f1403ba010d04d480394036a0d09052481df201ef1111000381cb4004208c7000082584122a0c1f00fd823b40e9e076903a381c4c132601e501b880c9c060e0711068883b0c10060cc300a981dbc002a0765062681dd40092004303bc82fcc000a009f03b68228402d201eb0491803440182032b056983b140e9a0767011281dc40aee0a99056c8236415ba0833026a82b341d8e0ab5055c82b2415760abd03ff8200401ee012782f98279a01ef076f03ba804d402ee0765017481d1c0e26077d00da83e5416ea01d9015e803cc024e01d100728048c032601ef00f4803dc0b9a0ca304fc809040569022580fd84444000e072d00108231c0002091503a781da40e8e071304c98079406e2032103b281de417e60005004f81db411420711068883b0c10060cc300a981dbc12c20c1f00b4807ac124600c1062681dd4026a0177017480cac22f603c303b1808940efa05f305248342412960d95081c809d4151a0b2c8112c04d4036a009b04d48076403ba0c8f05ba407ee000e0711038981d1c1a220ec300108200c1986015303b7844440e5a0001048a81d3c0ed2099304638079406e20327000a831340eea0765002681de417e60005004f81db411420961060f805a403d60845049180cac0ec20bb9059a82874062e11a9051d8234c07860a4b03b1824ec00a60097081c8018c0aee0499005b8173410e60b7480f2c001c0ed2076503bc800842222072d03a781d1c0e26099305f980014013e076d04508231c0e220d1107618200c1986000100a981dbc12c20915060f805a403d609230060831340eea013500bb80ba403c9) (ReplayFast.packedGroup 2 0xb04cb03a781cb40ed2074703898264c0eea060301b78120c149e0e7b04cf836cc0d820017073b40006000e0747068883b0c0e9e1111039681da40e26099303b281c440ef2002104018231c17e60cc30000831340eea02e90002805dc004e0b0b009d802440ef6009f005781db41d6e0c6b020481dc406e211bc8057c22540eea))
def a11 : List (Nat × Nat) := [(0,0xf806002d4132028), (2,0x3f41f20c905a82a01320790300120050010), (58,0x2f814c07e033015008003e81b00b8050027813408803f01e00a003c01c), (61,0x2020fd07882a00fc028), (85,0x19c0a8037817c096028), (86,0x10007f83f41e80d505d028013c094049023011407c), (244,0xb083f010007d03d01b00b803c), (247,0x7a03701b60d706a8264128054), (253,0x1f80e005402000fe06c02e01600a004f01e00a003c01c), (274,0x15606b01d80bc05802b8118012007), (282,0x1560a4035819007602f01600ae0500248118088007)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56d01e481d1c1a220ec3038881c4c100a0cc30412843f4024e01a18718817c402df0a0108344054e209205b08093c001c01f2076f088881cb40002076b005781d9406de0775017780da406ca0371005c81db4112e03c90265815b4000a10dd04328248c0e8e071303be82724040201b50703838e403160195011480b240ee20f950196802cc0566087104fc838d201f30007088881cb40002076b0057802e40eda036f03ba804e40eca02ef01b280dc4112e03c90265815b4000a10dd043281d1c1a220ec303a781da40e2609930388811d401f2087300c980424115e032b046382ff420ae0a4501ae81d840d620fb903be8284c1fad0109823a804e4112e0805020982e3419860439029682094019a0e0b0709403e6000e076b088881cb408ea00010057802e40eda036f03ba804e40eca02ef01b480d9406e2089701e48132c0ada0005086e821941246074f03b481d1c0e260993007c822bc118e0bfd0522821c40ec20fb903be817c417be0a0107f8403e6000e076b088881cb408ea00010057802e40eda036f03ba804e40eca02ef01b88225c079204cb02b68001421ba086503a3834441d86074f03b481c4c132607110402822840606041305c68330c0872052d029282094019a0e130205808b4046600ff00c5843840ec60ea5052383fdc0ef900b9800080f24000e076b0265815b4000a10dd088881cb4015e074f03b481d1c0e26099303b28308c08f610d50457802e405de01090093831a4133e0e7b029680c0c009a016f007c4049e22220007000081dac0996072d023d802e4021200af03b280bbc21aa03c902b68001421ba086501b88054c10e6089500c68049c026609c903be838c40be20e3b0296805a6234e07628093c001c0e8e074f03b481c4c2222072d04c981dac184608af0002800040996056d01e481dbc024e030305c6817c42296052502d8823c4215a0b7280a9c4444000e072d01b480d9406e2000103b58132c08f600b90084802bc0eca02ef086a825a40792056d00028437410ca092303a781da40e8e071304c982f7c0efa0127009983fe4036a10df086d814b40ec602c702d78304c0b1e090d05ac81d82024f000703be8049c2222072d01b480d9406e2000103b58132c08f600b90084802bc0eca02ef03a381d3c0ed2071304c98308c115e0969046580f240ada0005086e821941246076f01818114c08260b8d05228452c11ae052d028d81d8411ee0de1010180284037a0505019b82f9400aa038901d080ed410e200b30114802dc028b0d49010f4015600aa038503b14049e22220007039680dc40002076b0265811ec01720109005781d9405de074703a781da40e2609930611822bc21aa03c902b68001421ba0865044b8062c024e087300a2805461392077d0718817c41c76052d03b18395c1c25014583b581cb408f608cb03b2821940ede0303020982e341baa0a4502968110c0ec2046b023483b3c08de077c8093c001c2222072d000081dac015e00b9009c8225c06d2036501b88132c08f6010903b280bbc0e8e074f03b481c4c13260c2304578435412d203c902b68001421ba086504918436421be0bdf011981d8c0efa033507fb8381c173a076e8084c1cb40e8e071303b481d3c06de1063036c839ea017307750043c0dbc1bf5000580008001c0ed604cb03a7844440e5a076903a381c4c1326008703b6800140a520c4e8002c4444000e0001000281dac0996008703b68435402da074703a781da40e26072d04c98308c115e047b001081d9405d200af005c831a4133e0e7b029680c0c009a00f9824d81dba0173000703a381d3c0ed20713088881cb41326076b004381db4184608af00008132c21aa0005001081d9405d200af043280f2406e2036501b4802e40ede0133007c842fc01060265080781d8a01f31111000380004000a072d03b5802bc0e9e076903a381c4c132603c9026581d9405d2008703b68308c115e037101b280da40172076f00998435402da09690010821940ada0923086d82f7c03b2077d07fc8278c04ca0bce805cc1dac0e5a076d023d825a4119607650057821940ada092303a381c4c0ed2074f01818114c171a0dd505228452c0a5a094b028d8169c0b3e0761047b802440df20ecf01da81df4165e091704d64024612460a0504d383772010f1111000381d3c0ed2071303a381cb40002076b000280084015e04cb02b68248c07920d1107618264c0e220087045782b5c012200b90383818040a52091504b08121407e6056702da82814193205cb067080d9406d20955046c838e409da03f705ff4021e000e1111039680004015e013903a781da40e26074700108132c1326076505f982ff41af20c3701ff8021c0d820771060180dc417b500b98003844440e5a000103b5802bc000a0139044b81d3c0ed2071303a3800840eca08650265834441d8609930388822bc15ae0091005c80dc4009a071b073d81dc408ea015103b7402e60122000703a3834441d860713038882b5c0e9e07690457844440e5a000103b5802bc000a0139044b800840eca02e90265815b4124603c904c9811440ee2032d005c8315c06c606c1074c822ec138608f70193402e6000203c9000384444000a074703a781da40e2608af039681dac015e0139001081d9405d208970048834441d860711056b811440ee2032d04c98434c104a08650265815b41246036501b4802e40ede09e303be817c4130600f700e4830bc046600cd07098439c0a5a106a807bc064c1d0900b981b480d94104a0139044b80ba410ca04cb02b68248c13260475020982e340872052d04a58146c019a0e130114808b41b960d4f007f839241c8e0e390597834ea015f0777004fc18041c210091800381d1c1a220ec3038981c4415ae082503a781da4115e11110396800040ed60005001081d9405d204cb02b68248c132607010368825a408f610d5073d8062c06e2036501b480b3c17be0865037f8225c0272077d00638432404020027820981dba004304cb01b78120c0dae0e7a8002c00140ed5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15184398064c02a101278003803e40ede11110396800040ed600af03b280dbc0eea02ef01b8802e40eda089701e48132c0ada0005086e821940e9e076903a381c4c13260127045782fcc186e03fd03b88062c1392077d02f8828041c8101278003803e40ede11110396800040ed600af005c81db406de0775009c81d9405de0371044b800140996) (ReplayFast.packedGroup 1 0xf983b5802bc0172076d044b80f240996056d0002843740eca086501b780dc40eea02ef007c81dbc024e))))
def a12 : List (Nat × Nat) := [(2,0x3f41800b504c81e4090028), (16,0xf907083241840b5051026412409104501e40c2010), (19,0x1920c7054021c09c028), (42,0x1500a704380bc050027), (67,0x7e83e41c20cd0648264122060), (72,0x2000fd07c83b01cc0e405d82d413c09c049022810e07c), (79,0x1fa0f90788324122070), (87,0x3f41f20c905402440e0028), (92,0x3f419a0c005a8264090028), (123,0x8003f41f40f405e01840ba04d), (124,0x1fa0f906002d41500a104c8244090028), (132,0x15501f20f006c033c1980c9048822811008704001c40c205c026812006000a), (162,0xb804b81e00ae04001c40dc06801f00c005e026), (168,0x3f41f20f407803801b00c906002e016a0a804001f40f0071036018409e04d02080c0050020), (169,0x10007f83f41f20f407303901b00b805a821c0f8078), (180,0x3c01800b605402000fa07103401840a004101e00c0050020), (183,0x10007f83f41f20f407483601920b805a821c0f8078), (208,0x3fc1fa0f907a03601920b805a821c0f8078)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76101868094c04b7047505224094e22220007039681d84121a00b903b280bbc000a013b0432806840002056d049180f240e9e076903a381c4c13260829047a823fc118e0e0501ce80e7c115e0763004e823040702013d01298424c17c20770812cc02e4000e07650177800140276086500d0800040792074f088881cb40ed2074703898264c0452023304e081dc4065a0c370457843ac03920d8905df806541e960f96811dc1ddc112e013b03a781cb40ed2074703898264c1196047b086a8062c138209c9011981dbc04360a4500e3c080c0ec100ed805c8001c0eca07770177800140276086500d0800040ada0747068883b0c0e9e1111039681da40e2609930388803b4085e042d028d8149417e608af056b8071c0eda08cb04b48435418120da300b581df403920ffb084a81d8a038f0777009d82094017e08970709808b4046609c103b884354038d023988888001c0e5a036901b280dc40172076503bb80bbc000a013b043280684000203c903a781da40e8e071304c981b340dd601f105fe822bc0472106b03be808ec0eda08cb086a83fe41ff6076f03b18020c1da6047b0120c29140ec1023b80bb81ddc03e202ef0432836ec1c66023303b882f64065a105e811cc1d1c0e9e0769038981bac17fa08af01b480d9406e2042d028d814940b4e023903b68232c12d20ddf00488345204730747068883b0c0e260711037582ff415ae017703bb807c405de013b0432815b40dfa0825005f8225c1b760e33011681dc4038f00ff019682d8a034300b90002800040792000703a3834441d86074f088881cb40ed2071304c981d940e2204c701b7806e4034202e1036c81c1418060e7b073182b5c08fa04870381805cc0ed901a1839680dbc098e074f03b481d1c0e260993009380684090e06d5073d406860e9e072d03b481d1c0e26099301b78049c05de08650831806e40c0604c702b680f240342074f039681da40e8e071304c980dbc024e013b04328418c0eda01b903018131c079206f3036b807c41b760bfd073d808ac08ee01c703b7406e606de04c7024181b141cf500b980028000422220007039681d940e8e071303b481d3c0eea00b900dc808e405be012903bb408e60e5a036f03018131c0ada092301e481d3c0ed2074703898264c024e02e70169840141cc605b103be81d8c03ea094f06ba841940afa10810299813741ace08af06b282f7c0bb6082f019880bfc197101b988888001c0e9e0769038981d1c0e5a0001000281dd4017206030263815b407920d1107618264c0eca0711007c806e41cc605b104a7804a40eee01f502998252c17e60ad700b98089e0eda021584658396a02e7000703b281ddc10ca1111039680dbc000204c701e481d3c0ed2074703898264c026e0825005f82a04227e022d073d838ac08fa0ed103b8404a60eea04c701e4806e41cc6074f03b481c4c0e8e072d005c80dbc0c060d1107618264c0e220a6d06268121c1f1203e106848135c10520e7b03b681dbc0ee20dff00b9804a4220601eb80868339201f3072d03ba80dbc0c0604c702b68248c0792074f03b481d1c0e2609930093803e414da0c4d02438258409ba08ff04cf839ec14660a57035f81b6c11ca09a701da8398c0b62096d05fa403e60e9e072d03b481d1c0e26099303ba80dbc024e08650831802e40c0604c702b680f2401f201a18731816c4129e01a0807cc1dd420c6076d03a781cb40ed2074703898264c06de0127009b8219401720603026380f2401f201f106dd81dbc0456104300e3c1cb406de0747068883b0c0e9e076903898264c0e220ad7016b8043c138a0fb103b84049e0e5a0777063081464024d01b9839680dbc098e03c903a3834441d86074f03b481c4c13260711037c81b7c17fa0e7b081b80d641c560ad7023e8121c0912032f03b88030c0eda07770412837ba034301f503b6804dc112e092303a3834441d86074f03b481c4c13260711010c814cc045a094704a58172c1f620bf3026f81dc415ae00bb00a8c209401fd012783018248c0e5a0747038981da40e9e077702438258407c21065028f83404202e077d0629830aa01f3036f03018131c0ada092301e48264c08ee09c7069482ce41cf60a33047b8137414ae06c10811836e20173036f03018131c0ada092301e48264c09060b3904cf839ec1466050f036681adc0d9e08e5026e8398c0b6209a5052b8269c16dd00058000815b407921111000381cb40eca076b0265802bc10ca0005086e802e40eda0897007c8049c05de013900dc80324042a01a100a881dba0193076d026580f240e8e0d11076181d3c0e5a076903898264c0e22004d038d8300c1cf609b503b882b5c08ea077300c580324104a01c703b74068603720007088881cb40002076b0057802e40eda0005007c8049c027207650177821940996074f03b481d1c0e26099300d0822bc17fa0c3700f58300a03430007010a81dbc037211110396800040ed600af005c81db4000a00f90093804e40eca02ef044b8132c0ada03c903a3834441d86071103898201419860825087e8089c0342077c8113c001c042a076f00dc844440e5a000103b5802bc0172076d0002803e4024e013903b280bbc112e03c90265815b421ba086503a381c4c0ed2074f04e48381c13c60e3900c58065404520771068e83e5400760a2a810ac06e4000e11110396800040ed600af005c81db4000a00f90093804e40eca02ef04328132c0e9e076903a381c4c1326047504cf839ec060608af05fe830dc03d70871004281dc4016201e580ec8261a03730007088881cb40002076b005781d94000a00b9007c8049c05de03c90265815b421ba086503a781da40e8e071304c98120c1cc60b3904cf834041cf6052d028d814940ec2004d035381b641ebe0da303be4049e0ed604cb01e481d3c0e5a076903a381c4c1326077503018120c1cc6050f02888267c1a020e7b06d98146c09ba08e503b08005c1a0608af018b80cac11d21057027783f3c06c6105308dd403e6000e11110396803e40001) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x74703a781da40e26111103968264c0eda0c230457811ec12d208cb01b480d9406e2076503bb80bbc0276086500d083fe41ff6076f03b18114c148a1095041881d841ebe098100e4836241072048e806cc02e4000e076503bb80bbc000a013b0432806840e9e1111039681da40e8e071304c98225c0476025907098086c1c0e00d901028080c0ede) (ReplayFast.packedGroup 1 0x12cc1da40e8e071304c98291406060761077d8080c01420055010d8357c1406085903b181dcc01660253815e845c2047700b90002805ac000e))))
def a13 : List (Nat × Nat) := [(2,0x1fa0c005a8264090028), (92,0x1fa0c005a82640c0028), (100,0x7c83801980c905a82a014009904001b00c205002080a0042010), (108,0x7e83dc1e00d8064830016a09903f8134050020), (118,0x3f41e00e906c03241800b504c81f0050020), (124,0x7e83e416a0a804c82000f80600248104050010), (147,0x3f41f20e105a82a014008803e01c0050010), (148,0x3f41f20f105a82a013207d0300124050010), (168,0xa603300d805c0280134088005), (185,0xf007083201800b504c82000fa0680268124050005), (208,0x1fa0e106002d4132028), (220,0xf907083241840b505102641240910450184092010), (227,0x15c0a803f81c40de028), (242,0x14107002000c20550280134040019), (245,0x2aa053419008a03401600a004f0268124014008), (266,0x1fa0e1066831012204c), (275,0x3f41c20c40540244098028), (284,0x3f41e00d8064830016a0a104c81f00f2028), (285,0x7e83c01920c005a828413207f0340154098028), (288,0xd006782a012208c04400b8050010), (297,0x14107f02000fe06e030815c082037), (300,0x5c01fc0f0068033c1920c00540288132091046021c10007f03881840a004101800a0040010), (301,0x33c1920af0488230110010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3690000815b417be077d009e8216401da0765066b81ddc05de0865009d806840e9e076904c980f24063e031d023981dbc036a02a500e5827e403b205cd00598390c088a0d15005081d8c17e60761045780ad606fe0ca48153c001c0e8e000303b6825a42222072d01b281c4c124603690000815b417be077d009e8216401da08cb03b28335c034200b9000281d3c0ed2099301e4836041d6e032d04fc822bc21d602a503b7811cc0606045301918246c11ee03b88152c1df40eca0777017782194027601b501008072c046601d901638329c1c8602b700fa81d8c04b3058f02d7404f62222000703968000c0eda08cb03b28335c01720777017782194000a013b00d081d3c0ed2074703898264c0456076f0239829140ec20fb9010183d2c0436022901198072c1302013c8001c4444000e072d01b481d9419ae0365005c81ddc05de08650002804ec0002056d00d08248c0792074703898225c000604bd0261805ec0ee6077100c5827041c6601d900f8807d404820969012c81df417be0fe304398161404f70e4303b1409662222000703968232c0eca00b903bb80bbc10ca0005009d806840e9e076903a381c4c1326022b05068096204830005000381dc40176089703b2802e405de013b0000815b40342092303a3834441d8603c9038881c4c04aa0195004ec273415ad0003800381ddc112e0765088881cb419ae00b9017782194000a013b0000815b40e9e076903a381c4c132603c900418000c10e600d903be8027404560fb900b4c232c04b100d983b2821cc0eee02ef0432804ec0be20e3102d8807d40b0a01688060c395c0ec5009d800381d9400060873005c8064c2222072d066b8020c0eee089701b480d9405de08650002804ec0002056d00d08248c0e9e076903a381c4c132603c903b381d340e22077d011583ee40ede0761004e8243408ea01030401823a4139a0bf3082b80cac0182035d01dc8065400ca00d900fa832ac23660229012f403660b5e05ab01df825b40b920be901d44000e000e0765088881cb419ae008303bb8225c06d20365005c80bbc10ca0005009d800040ada01a1049181d3c0ed2074703898264c079200d901208000c03ea0e3102d781df40456010303b78231c11d209cd05f980cac013a0871006080ee4063e031d07dc8065412da006503b0809dc1382027300b2805e40ee60dc902c481c6407510277800381d940eee0865043883ee40ec2074f088881cb40ed2074703898264c000203c9011980764043600b306e18154c014e076307f082682032b07650177804ec10ca077100c58270402d60fdd05074040e112e00b9000381d9405de0005009d821940342000102b68248c07920747068883b0c0e9e1111039681da40e2609930388822bc15ae0825005f809540ee2032d0875809cc03b201dd0081803fc10ea019505b183e54151e00b30475809d610e20e488139c1dc40e8e071300e483624177e0e3900ca806c40376026f83b9809a61a2601ef086040956017e082500c5830b41381022b805c8001c0eca07770177800140276086500d08278c1c0e016b0114804f604be0770804ec001c0efa0777044b844440e5a0371005c81d9405de0005009d821940002074f03b481d1c0e260993004e8231c17fa0a45043883ee40ec1009d800381df40eee0897088881cb406e200b903b280bbc000a013b0432806840e8e0d11076181c440e260ad70412802fc013a021b0114808b404660103007f8270410ea019503b883e5404be00b307a582efa013b0005000381d1c1a220ec3038981c4415ae00bf0412844440e5a074f03b4822bc0606077d01b280dc4017207650177804ec10ca01a10000815b4124603c904c9808140406076104868291411ea08ff070280e740ec6009d01f1804f4122e0c5d03b84000e22220007000080014017201a103b281ddc10ca02ef0120803b401b2072d01b8804ec0ada03c903a3834441d86074f03b481c4c132607110709808a40456023304e081dc4065a025f00e4836241c720b6302488128401820d95006e82b54198600030450830c41d260a9103b181dcc0b5e0e31003e8095421c5025f8196802e4000e0765017782194000a000101e481d3c2222072d03b481d1c0e26099300b2805e421d60773073a822bc0ebe07628120c1ddc112e072d01b480d9406e2013b02b68248c0792074f03b481d1c0e2609930465825a417be077d0120808cc04360e070101809660ede0d3303b04090612460747038981da40e9e09c103b880cb41d6e04e106c081284115e093708758236403920d8905df820c4032a023980dd8344a01db1111000381cb406d2036501b8802e40eca0777017780014027601a10000815b41246074f03b481d1c0e26099300f8805dc0106076d04b482f7c0efa00ed02ce808e408e6076f011dc06d412ea0d2c811cc001c2222072d01b88020c0eda09690465802e4000a017703bb807c406d2036503b280bbc0276086500d0800040ada074f03b481d1c0e260993011c808a404660dcb00e5806d403620f4b00de81dbc0ee60e4304c68114c1bb60762811cc1ddc0e5a0ca706968080c0482076e8076c25a40e5a08cb03bb837040b960771071c83fe40392076f0119811cc148a00db80e38329a010700b90002805dc000e077700f881d9405de013b0432806841246000101e481d3c2222072d03b481d1c0e26099306dd838cc0452023303b88372c1b12032d06fa81244115e00830044830c40ec500d988888001c0e5a0371005c81d940eee02ef0002804ec10ca01a10000815b40792074f03b481d1c0e260993011c803b40b5e0e3103be803640eda08cb0611811ec21aa08af011d8036c04be076f0522809640ec202290119802841302026787a5802ca04bf00b90002805ac000e0747068883b0c0e260711056b8030c0e9e0769045781d940eee02ef009d821940342111103968264c13c601b5042a8216410b6098100ec82b841c86032f03b18007e003e0c30812cc001c0efa076503bb80bbc10ca074f0888809640e59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x71304c980f2401da0bdf03be804f410b202a703b8805ac056e02bf03b7806d4054a01cb04fc807640b9a00b3072183454014e00a103b182fb40ec102bf839681db41196096903b281d1c0e260a45022981d84106200a100598076403960d8900e4806ec091d02b7805c80014000e02a703b8805ac0e8e000303b6825a42222072d01b281c4c1246) (ReplayFast.packedGroup 1 0x76c000c0eda0969088881cb406d20765066b80d9401720777017782194000a013b0000815b40342092303a781da40e8e))))
def a14 : List (Nat × Nat) := [(1,0x7e83c01800b5050826409a028), (15,0x1b00b705a8264128088043815402a005), (65,0x1fa0f006c030016a09903c8134050020), (78,0xaa80f405e02e016a09904500d0014004), (96,0x2e20c005b02a010004101e00c0050020), (108,0x3fc1fa0f907a03c01b00c005c02a00fa0780308124050020), (109,0x2e00f005702a010007f03881a00a0028), (118,0x1fa0f006c030016a0a805082640f8028), (129,0x3f41b00cc064030016a09e04e026410807f0388134050020), (158,0xfd078030016a0a104c81fc0d8028), (180,0x6682a012208802700b8050010), (202,0x1c00d4066030016a0a8038818409a04902200d4050020), (277,0x1fa0f006002d413207f036013c050020), (284,0x5401fc0c205f02d00e805001c), (285,0x3c01c008003f81c40d006102c014009e020), (288,0x1fa0d4066030016a0990388134050020), (298,0x38019808003601840aa0500268124040005), (300,0x7c83d01d00d805c02dc0f0077), (303,0x2800fd06a830016a0990388164050020), (307,0xa0030015008003f81840be04101f00c0050020), (308,0x7a03701ae0d5054027813809904a024811405a02a00a003c01c), (311,0x7a03701aa0a804f027013209404902280b405602a00a003c01c), (313,0x2c00fd07a038015009e04e026412808003f81840b00540280134050020), (314,0x7c83541780b5052026408203d), (315,0x5841e00e806a833c1800bc05a829013209404702000fe06c02800d4050020), (317,0x2800c005b02a010004101e00c0050020), (346,0x2ec16e0b0057823810e02e), (351,0xfd070034019e0c0054027813808804001fc0c205802a814009803c01800a0040010)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71105a18296417be044502dc82fcc115e0805017f844a4064e01f100fa807b411ee00ed07f14004601720005000381d3c2222072d03b481d1c0e260993000081d940102071b03b8805ac079200030026826d40ee60777017781df40362005d03b780044040200cf01ad8300c115e0335019c81d8c049e0fab08b840176000e000101e481d3c2222072d03b481d1c0e260993000181d94017200810026826d40ee601b1002481c4415a60ec508a982b6411960969000281c6c0ee2016b002181ddc05de0865009d815b403420923068883b0c190e074d0239827c4133e09c703b080c24060608f701018028415ba08af056a827dc159a09cd019582ad410e211a901dc800a4067a006501d08345408a60ad102e6826a40dde0843057a40046000e000101e481d3c2222072d03b481d1c0e260993000181d94017200810026826d40ee6077d00d8825a4000a071b03b8805ac0086004903bb80bbc10ca013b02b6806841246076f0100827dc0106076100508004413c20e07071c80604059205cd068980166050202b28008c1df40eca0761005081ddc0362016b0177804ec10ca020104fb815b412460747068883b0c0e9a071103898212c10b2008500e8804841c720d1302e581734106205a9014080acc059202bb015e82bdc1a5a005d003082dd400ce01e70008801c401160ad503b18023c00b1008583bb8224c1122084b03be81d840142020100d880bbc10ca0747068883b0c0ece074d038881c4c046601d50163834b400ba006108b8833ec056601e7000881d8c113e0ad5057f80166070a00588041c001c0eee000101e481d3c2222072d03b481d1c0e260993000181d94017200810026826d40ee6077d00d881c6c0ee2000500b580bbc0342013b043281dbc040209f700678012422a608cb02b68248c121a0da70193822bc060e030f047480cac023e03b900ef80b0c22a2012104fc83e540565008180018001c0eca00b903bb80bbc10ca0005009d800040ada01a103a7844440e5a076903a381c4c132603c9004281db404820e9b0261805e4010600d903be83a941c62076300fa80204220e0e12806cc001c0eee008503b68225c0482000303b2802e405de08650002804ec1246074f088881cb40ed2074703898264c0002022b03b7803641a0209c703b0823dc04ea0fb8806cc001c0eee008503b68225c0456076f000080904098603c9000181d3c2222072d03b481d1c0e260993019680d8c01720005074d805e40eca02ef0432804ec0ada01a1023a80364138201cb07a5806c41f72077303b080ccc066e090d0139822bc119a00bc806cc001c0eee008503b68225c0456076f088881cb406320475012080cb400060765005c80bbc10ca0005009d800040ada01a1049181d3c0ed2074703898264c07920233010c8086c03ea020303b082434017a08ff013b8270a010b0003000381d9401720777017782194000a013b0000815b40342074f088881cb40ed2074703898264c0792008503be8046c054e00d9054981b7c04660c5704e581dc2054f011b0003802140efa0765005c81ddc05de08650002804ec0342000101e4812f40986017b03b981dc413a20d8708ba808cc00fa0a93065581d8c03ea02a582c283f8a02370007004281df42222072d0465825a40006000102b68248c0e9e076903a381c4c132603c905a18296409ca098301528046c133e0321047080bfc11ee0363019583ed202371111000381cb408f6011a8152c0684000e0765005c81ddc05de0005009d800040ada09690491802140efa0b430273817c41852077100b58072403be04e503a381c4c14b20983000181d3c2222072d03b48264c097a04cb03b98046c1a02099f03b080c240616076f00d783d92027b0207008f4046e017200050003825a412460001004281df40be20c2903b8805ac14b205b902b682d0c09ca074703898260c2222072d04658000c0eca07770177806841a220ec303a781da4132603c90388811cc088a076f05f9822bc15ae0da7017f8030c0236032700f8807d403da08f702d9803b6147e0b728042c000c034200b900028001c0e9e1111039681da40e8e071304c9800040792013d00428059402f200a784c581dca010b1111000380004000a00b900d08000c027a072d046581d940eee02ef0432804ec0e9e076903a381c4c132600850239827c4133e076101888080c01420f5901c683d2c1f71008580018001c0eca00b903bb80bbc10ca0005009d800040ada01a1049181d3c2222072d03b481d1c0e26099301e481dbc01da01b504f181dcc0396085904c580764016200b3072180214014e0763062f827341fee08ae809ec1cb41196076503bb80bbc10ca013b03a781da40e8e071304c9812f402f6077300d8803b408e609f104cf81d8406220203022b403b60eca07770177804ec036201cb00ef8076410ca072d03b78080413c600cf042c8047c016600a103b082434061e03268001c001c0eca00b903bb80bbc10ca0005009d800040ada01a1049180f240e8e1111039681c4c06ca0cd701b48000c0eda09690076812f40986017b03b981dc4027a077d02f882f7c112a09d106c3845d40466007d010c828e40ec601f500d4c16140b65013d80038000401da04bd03b9800140172017b088881cb40006076d046581d9419ae0777017782194027601a103a781da40e8e071304c9804f40362085900e580764016600a103b0834cc000e0765088881cb419ae07770432802e405de013d042c80684000a013b0076805ec000204bd03b9806c4039601d90059802840ec20e4303b18029c03be04c303b88132c06920343000181db40ada074f03b481d1c0e26099301e481dbc040200cf008f806a4115e0b9907fa82e6c12aa0f6680d4c248c0e8e0d11076181c440e26080304748400c10260cc28076c001c0006076d04b4844440e5a036903b28335c06ca00b903bb80bbc10ca0005009d800040ada01a1049180f240e8e0713007682254027a077d02f88260c01b205d500bb82a4c035209be8076c001c01d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d700f1808cc019e01af0465805ac10ca0d11076181c44112a0a9306558373c03ea076107f18369c0b0a0587056a8018616ce0762802ec0684000e000101e481d3c2222072d03b481d1c0e260993000181d94017200810026826d40ee6056d049181c6c0ee20969000883cf40eee02ef0002804ec13ae01db00678012422a608cb00b581d9c0e9a) (ReplayFast.packedGroup 0 0xcf))))
def a15 : List (Nat × Nat) := [(1,0x3f41e00c005a8284132028), (8,0x7f03f41e00cd06002d4132028), (44,0x17e07f03ec10007f037017807c03b), (46,0x3f41e00d106683201800b504c81f009e028), (48,0x5581ac0b605401d80bc05802b8118050007), (51,0x7f83f41f20f0070035819a0b805a82a0140099049024411408003e81c40c205c02b81540a004f0248104050010), (64,0x3f41e00c005a8264050020), (83,0x1b00c205c02d41500a2050026412408a0440158050018), (158,0x14e06701c40bc050027811805e00e), (212,0x8003fc1f20f407402e016e078), (338,0x7f83f41f20e805c02dc16a078)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7d03b88133402ca017700de806d417c2077306bb81dbc095a0479008bc15040177030d0233401ae000e0765005c80b541246000102b68000c12c20601004181db401b200850002804d42222072d066b82454034203c903b481d3c0176076f023c8157c0ac20cc5028f814ec128a006b04e0807240ee2016500bb81dcc0afe0d768035c000c00021111000381cb4122a09610042818040176076f023c8157c0a3e0cc503b281d3c0ed2074703898264c068a0369066b80d940ada092300ec801ac12e608af064c8024411b100bb800381d94017202d50491800040ada000304b0818040106076d006c80014026a111103968335c034201b5005d8073201b30e3900c98172a017f084f05e2830fc1d2d00bb80ec802e4036a000703b280b540106076d088881cb406d20cd701b2800040006060104b0815b403420005049181d1c1a220ec301e481c440e26076903a7801ac15ae00bf0412830fc0b960c9902e98065c11b204ed04d38246c0b7e04c3072382fd41c3a05aa8035c0764000e0765005c80b540106076d088881cb406d20cd701b28000c122a09610000815b41246074f03b481d1c0e26099301e4823a4139a0bf3019582c9407720871048c802cc016208d90035820cc0755008580038020c0eda1111039680da40eca0cd701b28000400060601048a815b41246074f03b481d1c0e26099301e480904065a04c3004281df4162606f5036e81c1c139a09c305f0838f4115e055b062140216000200050001818040106000703b2844440e5a0cd703b680904010a00b9017782194026a091504b0815b41246074f03b481d1c0e260993005d81dbc08f200d90191846dc06060761045783f1417e60b250081c2cd40ba500d980008020c000e0765088881cb419ae076d01208130c065a036901b28000c0ada000501e48231c138606e90081402ee000200050001818040106000703b2844440e5a0cd703b680904010a0897005c80bbc10ca013500d0806d4040202210114808cc04be01ca8042c07c403ee0e3c8041c4444000e072d01b481d9419ae036500008000c0c02091504b0815b4034200b900028248c0e9e076903a381c4c132603c9023f8461c0106008503be82c4c048e09830170821cc0ee205d5079e834540176055f02b082e8417ee051f05dc81d840ede0b5d0681804bc074a03170518845d41176007d0806402ee000e07650439802e405c200030000815b403420005049180f240e8e071303b481d3c02760865037a828c422ea09cd037d801f4115e076301d0836c2010b008308888001c0e9e072d03b481d1c0e260993000182454230e047f03b28335c0002060104b080684017200050491802140abe056106628147c18a600bb03b7804bc002900bb84c982454230e08cb01e4846dc0606053b0457823a417e6032b0592841441495001583b280b540e8e0d11076181c440e26076f00da80044039601df008f8034415aa030105dc80052010b000703b2802e405aa0083088881d3c0e5a076903a381c4c13260003048a8461c08fe0369066b80d940002056d00d080014124603c9009d8219400c203030457827341d6e0871037680afc0ee10083805c80014000e074f088881cb40ed2074703898264c000203c900b5802060ee20eb70196843ac115d0061838981c440e8e0d11076181dbc0022020100da81d9410ca013b016a8072c03be011f006882b5406020015823281d8200230305000a82b52000701a1005c80014000e0747068883b0c0e9e1111039681da40e260993000080f240eca071103bb804ec10ca02ef000180204009a071b04da81dc40ee6016b000881db4112e018b005d8032400ba077d00388018406120d070181823ec11ee08af056a82fcc0656104508d48252c00520a130041401860172000703b28020400860049000080f240e9e1111039681da40e8e071304c98000c009a09b503b9800140342071b03b8805ac0022076d00c5802ec0eee013b043280bbc112e00c9002e81df400c201ab0689820c400e2056d0491834441d86071104e28021410e600d90193823dc121a07610421803b415ae09cd05f980cac208a06f901dc824f41296006507f1804460b0a03a88076c02ec112e082506eb8055c021a0a5f04058203c219500d982f881dc40eda00bb00c581ddc112e02ef0432804ec0ada092303a3834441d86072d038881c4c0ed2074f0414823d411fe08c704648375c115e0ad70206808b402aa021900fa83f8c169a058105b982dec1ad204ed02ea401860eee076d044b81dcc05de0865009d81d1c1a220ec3038881c4c03a2023300ee8078c04320a39007f807d4104a0fe30661816140b0e00d500304023e031601af04eb827dc03ba0117052e40216000e074f088881cb40ed2074703898264c000609c50000802e40342000503bb804ec0eca0865017780f240102004d04da81dcc0e36077100b5800440eda018b005d8225c0192005d03be817c40ada0923068883b0c0e220b43052c82c6c0b6e05bb046482374064e11a9047b80ec40772006501d481614066a08af056a82fcc208a094b0041c3f8c03e201708038c1ddc0eda089703a381cb40e26076903a781dbc091a09e10088401760eee076d044b81cb403620a0d00e881d8403ba090d007f820a401790011800080f24000e074f088881cb40ed2074703898264c00060765005c80204009a09b50024815b41246096908a9800440be2005d02398267c138e03090181823dc13060bdf045781754139a032b068a846a4200e0067835880cf200bb00b90000815b41246000703a7844440e5a076903a381c4c13260765004081c6c0ee20969000883cf40006004908a980f24009a09b503b981ddc05de0005009d806840ede01af00678275c03be006705ef801c408f6005c8038c1dbc0e8e072d038981da40e9e0d0104cf81d840616013c8033c0684000e000101e481d3c2222072d03b481d1c0e260993000181d94017200810026826d40ee6056d049181c6c0ee20969000883cf40eee02ef0002804ec00cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11b8491815b412c2060103b680364026a0747068883b0c0eca071103898301c185e01d900ed820941c860cc303b1836540b0a0d0907e383f8a00d70923005c800040ada000304b081804000e008303b6803640e260711088881cb40e9e076903a38264c1a220ec30002843bc026a0765066b80684079202d5003582ee4178a01dd04e080724039a) (ReplayFast.packedGroup 1 0xd7006b03be82c4c17ee02e10439822640ede015706178213c0235015782668059402ee077300aac160c13fd))))
def a16 : List (Nat × Nat) := [(1,0x1fa0f006002d4132028), (8,0x155012208f045013c01e00a), (10,0x1c00ce06002a012208f03f81b80c20580280124050020), (46,0x1e00e006603201500a004402000fe06102e01600ae05002200c0050010), (48,0xe0067030015009104781fc0e206102c0124050020), (51,0x1fa0d605b02d413c09704902180fa035), (53,0x7e83e41e80f107003301900c005e02e016a0a805082781380990490244114070030817009a0490220104050020), (56,0xf007003381980c8054028011008003081700b005702800c0050010), (64,0x3341840b805a82a0144099049022811006102c8150092028), (65,0x3f419a0c005a8284132028), (66,0x3f41800b505082640e2028), (71,0x78038019e0cc04001f40e206102c015c0aa0500278134088030), (93,0x7703781a00cf06302bc12204e), (95,0x14c08003f41e80ec070033017808003081780a004f0268110062020), (108,0x8003f41e80ec05e01840ba04d), (118,0xd406603200fa07102f81700b005702a814009a04901e00c0054005), (129,0x2000fd07a03b01780ae055828811407c), (136,0xff07c83dc1e40ba0598288124032), (139,0x7883781a00cf06302bc12204e), (141,0x1fe0fd07c83c41c00cc06403001700b505402000d806102c013c09204401e00c0050020), (170,0x7f83e41e80f106c035c170078), (171,0x3fc1f20f407882e01500990308164092028)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7708044c1dec03260777009c81d9410ca087303be8184c01120cab029683f1c0b55008b88888001c0e5a036f000181dec000a076d00c981ddc0272089503b28219410e60747068883b0c0e9e076903898264c0e2200010877804cc1956008b005cc15c40171013383bd81db403260139044a81d9410ca08730114808b4046602990059803fc14ba099b01448209c10fe083b07a74022e000e1111039680dbc010a077d038981c440e9e076903a38264c1a220ec3000281db421de000303bd8064c0eee0139044a81d9410ca0873000080f240ece074d00f8807d403da01e707188130c06ae017b03b88065403920a3108ba808cc03ba0297003e8086c14ba028701448022c111a089b058040216000e000303bd800140eda019303bb804e4112a07650432821cc0112021b00428184c055e029f0698825ca010b000703bb8000c0ef6000503b6804e40eca08650044832ac03ea0895051c8064c10e600010042838f401730c7b073381dc201130193009c8225410ca08730114808cc053200b304dd8266a010b0007000181dec000a076d00c981ddc0272089503b28219410e6000101e4807c403ea0e3d074f81dc4039209b908ba40016000e077703a7844440e5a076903a381c4c132600890002804cc0276014103b781dac133e0303069b4001601121111000381cb41196000303bd81ddc112a07650432821cc0e9e076903a381c4c13260001000281dac08f604cb0634838241a02099f0676823dc0ec20c590540802e41f720771011480a640042077d00c68390c18f605f9071d81d8a000b008900038000c0ef60777044a81d9410ca087303a3834441d86074f088881cb40ed2071304c980004079207110002811f4037204c7066a830041a020e7b047b81d840dae06bb072483ee40ee2077d00c68021418f602990147832ac1c8601f506ae81d8a010b03c907188273403ea0ad70017c030c227d0005804484444000e072d04658000c0ef60777044a81d9410ca087303a781da40e8e071304c9800040792076703a6800140efa00850035808cc03b201e3014b8086c19560a3906db8390c050e0c7b01448221c03da0763044d801b40102088b02c2812f40986017b058082c1c0ee6077100458095c069e002f07f380c8408e6076f00d0c033c01eb01af00ad402262222000703968232c0eee000303bd81d3c0ed2074703898264c000203c903b280d9406de0369000281df401120133009d805040ede076b05428291409960c2302928146c0ec208af01818375408260de701f880fd411fa08f90478823dc0ee20c1b04d98251421f2016308b180ec4076a033f01d18286c0183005501c44022622220007039680dbc0006077b03bb822540eca086503a781da40e8e071304c9800040112076b023d8132c184608af005c814b4171a0c17060c8304c0ee6077104868058c031a076104f081dba0173000703b281ddc10ca000303bd821cc00020a8108078030201270fc70296838c2011300070888800040006077b039680dbc000a077d03bb822540eca0865043980f240ece074d0042801ac046601d9014b8086c19560a3906db8390c050e0c7b01448221c03da089b00368020411160b0101ab8022a010b000703b281ddc10ca000303bd821cc0e9e1111039681da40e8e071304c9800040792018d00c2806640ee20eb702b88130c115e00810114802cc1c86001303b181d840b0a03df072740206112a08650655828e420e5006b80038000c0ef6074f088881cb40ed2074703898264c000203c904e5802040391000583968232c0eee089503b28219410e6074f03b481d1c0e260993000281dbc08e60a4503b083ee41d9e0051809d81dac0a5a0a848002c1ddc112a07650432821cc1c0e09c901148061403320f968001c001c0e8e0d11076181d3c2222072d03b481c4c1326000101e481d940e2209230002802e40342056d000182584122a06010035831ac07c2076d03b7846e421de00d9004280144009a0049002181c6c136a077103b98033c035e09d701198076403b601dd00ef80b1c178a0a5d0041803d41a260831004481df403aa00af04c8834241492056503b0833740a720093008f8292c16ea001105eb80994064e040d07f1823fc169a057d06384075603420007088881d3c0ed2071303a381cb413260003003580f840ede0923005c800040ada09610300831ac0eda00d903b2802140e360771002880014237203c90026826d40ee609d700ef8077403b601af006781c441a220ec3087782454112e00c9061982644105202170193806060022011e8044c033c0c02091504b0815b40eca0f9505ba80224030200af04c88342404ca0fe300e5c179c0ac9018184b08248c0e160709052c841940bba0fe28044c06bc019e0601048a82584011200af04c88342404ca05b302b28094402e30c53015840226112e0201069380884048a025100fb816ca010b00010001818042222000703968245412c200b9049180f240eca008503be8022405de02e901708296420ca0fe3008dc175c0ac9008980038000407920005005c815b40006008503be8055c124609610300844440e5a074f03b481d1c0e2609930035831ac0eda00d90388834441d8610ef01f0846e40ede01a103b281d9c0e9a0c0700ec8076c03ba01e105e282f1c01060e4303b18161402e200af008d8226420ca0a1107e683f1c0112026303b880374163e117880b8c001c010a077d0001844440e5a074f03b481d1c0e2609930035831ac0eda000101e4809041d3606db075240216124600b90000815b40006096103008001c2222072d03a781da40e8e071304c9801ac18d6076d006c81c441a220ec30002843bc07c211b903b7806840eca02d500da8073403b201dd005f82974178e00f50041802cc1f2a082d041382bac18720033074d82c6a01070859042b830ca00d7000100018180412c2056d00d0802e4000a0923000381d1c1a220ec303a7844440e5a076903898264c07920765038880d9419ae0369004181db4010a00af08778036400d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21b0655802240ae20c7b03b880a5c051e09d104cd8299401660e4303b980ab40ec6058b03be80f7c1d51008983bd8064c0eee013903b28219410e600930044404ce000e000303bd81db403260139044a81d9410ca087303a7844440e5a076903a381c4c1326000101e4808a404660299080a804cc1c86099b00e480a1c0ec6015f00a381dcc1cea) (ReplayFast.packedGroup 1 0x45c1db403260777009c822540eca0865043981d3c2222072d03b481d1c0e260993000080f2406de008b03b58132c0266))))
def a17 : List (Nat × Nat) := [(1,0xfd06002d4132028), (2,0xf0066830016a0990400184050020), (23,0x1e00c8060026410007d03881a00aa0500248104032005), (40,0x1f20cf06683081500a204c824811407103481840a2028), (53,0x16007003341800b504c82000c205c0280124050020), (64,0x17007f83e41e80f006c02e00fa0710308140092041), (65,0x53019805c027813408803d), (66,0x3c01c00c005a826410007f0308124050020), (68,0x7e03e41e80f007003601920c005c02a01000690308134050020), (69,0xfc07803301800b5054028413208003e8184050020), (92,0x3e41ea0e005a82a010007d03601840b805002480f0050020), (96,0xe605b02b81500a7051021c05e028), (122,0x15606b01d80c205802b813c08c016), (141,0x10007f83ec1ee0f107603a0160070), (153,0x5c41c00cc06002d41320800388184050020), (184,0x17e07f03c41de08003f81d80bc03e), (192,0x2aa053819c09104782280dc05e028013c08c00a), (208,0x15606b01d80c205802b813c092016), (229,0x10007f83dc1e20ec07402c00fe070)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b03be817dc012e006d04e5807240ee2057100ab4025e000e111103a781cb40ed2074703898264c0006000501b7800540e220d11076181db421de006b03be81dec0326089903b2821cc000203c903b381d340986035700bd8132c0ee201c90518845d404aa11a5014b801f423660089863d81d8c1a120a108035c1dec0eda0193044c81d9410e6072d003581dbc08f2034504b9807640216028f00e6803fc051201bb04138419a00db077b00c9822640eca087300ec80a5c0329006b83b68064c0eca087300da830fc039a082700ec8077401660021854f83e52002b1111000381cb406de0005048a8000c0ef60747068883b0c0e9e076903898264c0eca071100008232c08fe118704b1801840042006b05dc846dc060208af056a823a413b20bf3075b810240ee2016b08de834241782056303be8314c0029006b88888001c0002000500308008412c6074f039681da40e8e071304c982454230e047f01b780d940eca000303bd821cc1a220ec301e481c4400d6077d02fb82f040ac20cc5028f814f40a72053f03b7826cc16e6076100088055c062e08bd045f822ec00da01d904e58324c0ee20f2d00d78130c010304af03b9401b60eca00b307218028c078207628035c4444000e00010002801840e9e072d03b481d1c0e260993048a8461c0006077b01e4801ac13960771075b80cb4115e10eb018180c04002a076f010681d8200d71111000380004000a006104b181d3c0e5a076903a381c4c1326091508c3811fc11960765000181dec10e60d11076181c4403b201db00ef802cc1c860345005081d8c0ede076100da80044060208af056a823a413b20bf3075b80cac081200d103b88402401ca011f0684831440ac500618396824540e9e076903a381c4c1326076b001dc14a4006704cb060940086000e076504328001412c6111103a781cb40ed2074703898264c122a1187023f8232c06d2036f01b28000c0ef6000101e4800840326018d00cd8061403320edf03b8811340806032d02b88130c094209350457843ac11b20303018280c041062076f03b08344c0026020700db80e320043000500008001c2222072d01b7800840efa05f7000181dec112a0765043280da406ca087301e481d1c0e26006b00ec80a5c1b6e00b3072180a1c18f607630131801b40b0a03df0508827fc0aaa034906698008e1bb608d88010c4444000e074f039681da40e8e071304c980014122a1187023f8232c0006077b000080f240042019300c68066c1dbe0771020180cb4115e10eb01818018200430007000181dec112a07650432844440e9e072d03b481d1c0e260993000282454230e047f0439800040792006b00ec80a5c01660e43063d80d140ec6006102668404a000b000703b28000c0ef6087303a7844440e5a076903a381c4c1326000101e481ddc10ca0895000281dd406de04c7001181224133e0e7b001081db4026e012d03b581dbc1a0e03030457830dc17e6032b01ff81dc4191a019d068580a3c052a00b10019800ec0291002188888001c0e5a000503ba80dbc0e9e076903a381c4c1326002302448267c1a020761068180004098e076503bb821940006077b01e4833541f7a008103b58308c18d208af067680c0c117a08bb076781dbc0efa012502fc83d6c13da00970010829320103077503b281ddc10ca0131007581dbc1d9e100a8011c0004000e000503ba8131c2222072d01b78000c0ef60777044a81d9410ca087303a781da40e8e071304c980f240102008903b58120c1a02099f03b083ee40efa05f9072c8008c115e008f800b8022e117610248044c001c0102076d0000800140eea04c7088881cb406de0777000181dec0e8e0d11076181d3c0ed2071304c980f240eca0711087780224034e01a500c4806740ee20d1d02b88022c0efa05f905378120c227e01f1083e4022e0eee089503b28219410e60747039681c4c0ed2074f07dc83e540ec209730680808a408ee0fa7010d402260ef60777044a81d9410ca0873004481df40bf2008b011480a641c86014700584022e0bf20777044a81d9410ca08730540828e403ea00b88044c1db40eee089503b28219410e60747039681c4c0ed2074f07dc81d841a02047703b780804011e021a8040c0004000e000503ba8131c2222072d01b78000c0ef60777044a81d9410ca087303a781da40e8e071304c980f2408fa0cd507de83404133e076107dc8340c0efa05f904f58413412f2076f018b823641b9e08bd045d808a41c86002187ae81d8a000b0007000181dec0eee089503b28219410e6074f088881cb40ed2074703898264c000203c9000281db4027201930045802040ed604cb00448008409060d01073d81d841f72077d02fc80754195606d3005cc35740b560763063d80a3c1c85008980008001c0102076b02658022c0006077b000281db403260777009c822540eca0865043981d3c2222072d03b481d1c0e26099301e4804cc1956008902b8831ec0ee2029704e882994010b09b503b94020601160007000181dec000a076d00c981ddc0272089503b28219410e60747068883b0c0e9e1111039681da40e260993000080f240e2210ef00428131c0172077d02fc8075419560a390040807d418f60d5d0147809ea03ab077b044a81d9410ca0873011480a64032b0db707218051e050e076302c283f420173076d00c981ddc0272089503b28219410e60747039681c4c0ed2074f07dc81d841a02047703b78381c011f02290116802cc01fe0a9f041383e52010b0007038981c442222072d03a781da40e8e0993068883b0c000a076d08778022c0006077b00c981ddc0272089503b28219410e6000101e4804cc010a021b0655828e40efa088700fa807b4011e00b907184023e0efa077b03b68064c0eee0139044a81d9410ca087303a781cb40ed2074703898264c0ece074d025e8130c02f604cb03b981dc40392007108ba80774052e008f02a7803fc14ba028701448209c10fe088f044d8004c01270b0501094022e000e000303bd800140115) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x77b000a81db403260899088881cb406de000503b2821cc0e8e0d11076181d3c0ed2071304c9800040792071108778025c17720bc500ee80a4c139601c900e6831ec0ee20157019681df421d601b5045781dbc014308c708db4025e000e07130388844440e5a074f03b481d1c13260d110761800540eda10ef000181dec0326036f0002800040792) (ReplayFast.packedGroup 1 0xb1800181dec032603c9003581df40bee006d00e48073402be077306508348c02da07708051c032c07f60770804bc001c0006))))
def a18 : List (Nat × Nat) := [(2,0x3c01800b504c8200050020), (10,0x19a0c005a82841320800308140050020), (16,0x14c06602a00fe07d028013c09a04402080fc05001c), (17,0x3e41e80da05b82d413c09c04a0248114034), (25,0x1f20e806683241840b005102641240910450220090010), (29,0x1f20f106683241840b005102641240910450220090010), (48,0x7c83c419a0a804c8120050010), (53,0x7e03c41c00cc06002a011008003f81840a004401800a0040010), (54,0xb084001fe0fc07c83601800b805a82a010006102680c0050020), (64,0x7b03781b00c605402580ac028), (66,0x1f20c205c02d41500a2050026412408a0440158050018), (68,0xbe03fc1f20f105c02d415008003e81e00d806902e00f006c028), (69,0xe106a82e016a0a004c823c110087), (71,0xe106803301700b5054028013208f044021c090028), (73,0x3b80fc07203781a80cc064027010805c022), (75,0x1800b505082641000610280124050020), (80,0x3c419e0af048822010a010), (81,0x1920c5054013408a028), (88,0x3e41e20e807003601a00cc06483081800b505402881320920450220100061028013409004401800a0040010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76104cf800040162003903b28011400620cd5000181dec0eee08950432821cc0792006b045780c0c1176076f08128373c01670229011880a6414d6014d0144821f40025006b81e483adc065600618645832341dd5004388888001c0e5a0015000280dc4000203c903b281d1c0e26076903a78013400c20915002181dac0093048502658315200870007088881cb4002a000501b881d3c0ed2074703898264c00c20c6b03b680f840ede012b000181dec1132000103b281c6c0ee203c90026826d40ee6016300c68010c00920873068883b0c0e22006b00448033c019201fb04eb81df403ae01d900ed80774052e05f700728038c178a00ff054f831ec05120a510684820941a260a110434816cc19860ad703b182dd40b0e0815040b80cac237d0061800381d94002a00050026844440e5a0371000181dec0e8e071303b481d3c00020777044a801840eda0139005981dac099600c90241839ea0167000703bb801840eda0139000181dec112a0765043281d3c2222072d03b481d1c0e260993000080054000a071b03b880634009a03710439834441d8603c9038880224016604c700dc839ec06b20c0302868448c15ae01730412807d420da0d4e8059c001c0e260711088881cb40e9e076903a38264c1a220ec3000081d94002a0005038d81dc401120777003081db40272000303bd8225410ca03c901b880134136a077300b180634009208730064801c401660319068380c3406060c01047d823dc0ec208af01958411419160c8d05a880a3c052a029300a78273414ba087b005b402ce2222000703b2800040006077b03bb82254002a0005039680dc400c2076d009c803240e26071103a781da40e8e0993068883b0c0e3607710044821940792004d04da81dcc02c6018d00218012410e600b304f9806ac1a2600b9056b8209401da0d4f043680316052609f4805cc001c0e260711088881cb40e9e076903a38264c1a220ec3000081d94002a0005038d81dc40112006103b68000c0ef60777044a82194079203710026826d40ee6016300c68012410e608c7047480cac208a032705a8823e4121a0c8b04e681d84051e00b788b08004c1cc900b381e480774052e00ff041482094064e0ad7003ec0cac19150061800381d94002a00050026844440e5a037103a381c4c0ed2074f0000801f40162006103b5402c6098e047d073d401f608f604cb073d40186000e07130388844440e5a074f03b481d1c13260d110761800040eca0015000281c6c0ee2008903bb804ec1196000303bd8225410ca03c901b880134136a077300b1806340086004904398018400fa1111000381cb41196000303bd81ddc112a0765043281d3c0ed2074703898264c00020015000281c6c0ee203c901b880134136a077300b18063408e6044903b782fcc13c208af004bc369c0ec1008980618031421d90061800381ddc0276111103968232c0006077b044a81d9410ca074f03b481d1c0e260993000080054000a071b03b880f2406e2004d04da81dcc02c6018d00218012410e60d11076181c4400c2007d86808267c064207610681827840ede0303045782b54065600d5064580a5c051a029104f98038c0356081700098344c00db0843003140186000e0777009d844440e5a08cb000181dec112a0765043281d3c0ed2074703898264c00020015000281c6c0ee203c901b880134136a077300b18063410e60d11076181d9c0e9a0711023981dbc13c201af00678275c0ec209f701198076c03be029706d3807f403f20cab007180a1c051208af056a807b41026089b05f98048c16060441043f803f2002b0007000181dec0e9e1111039681da40e8e071304c98000407920765016d80b3405c202df017181df40eea077701b78121c098e0c61059c814440a32101702f2814e413c9000580038000c0ef6074f088881cb40ed2074703898264c000203c9000282454002a0775074180dbc090e060902638285c19aa005b84cf825e4118e08c903b6822bc034e08bb0812813a2002b0005000381d3c2222072d03b481d1c0e26099300008005400b60e9d03b54016e000e0005088881cb40e9e076903a381c4c13260015063581db407c2076f00958000c0ef60193044c834441d8607110000843bc00d6005b0427830bc02d601790030401ae132610ef0635824540792048702638285c03720c550414805e41bfe06d5007f83184021a052b006e4016e000e07130388844440e5a074f03b481d1c13260d11076180014002a0c6b03b6843bc07c2076f00958000c0ef60193000080f240eca006b03be817dc00b6006d04e5829f400c30e9b03b84016e000e111103a781cb40ed2074703898264c000600050388834441d860015063581db421de03e103b7804ac00d6077d03bd8064c11320765043980004079204bd0261805ec0996077303b88301c22ae00cf08ba8469403b6029704c8801f40111001580028001c0006077b03a7844440e5a076903a381c4c13260765000080dbc06d2001502458016c0eda01390095804d4190a076f03b580d5c0a520a7705948318c171a077d03b981dc4115e034500d88058c118e0f4708db82ee200b71111000381cb4000a0015024582454000209630030804ec025e076f002d81df40bee0a88802dc001c0006077b03a7844440e5a076903a381c4c13260005048a8461c002a00010030804bc0ede0303045783adc0ee2018d05f981024119608e904ec81c441a220ec3056a846dc0ec2076505dc83a2c01d2013b04b18122c06de087301e480d1412e60f47005b803cc051e01b103b9812f4012e0c7b01448294413fe029d02c58016c00a60762804bc212c1eb2006302a18205c1036056302958037a002b1111000381cb406d2036f00028000c0ef6074f03b481d1c0e26099303b280004002a076d00c98025c0ed6048502948132c19c200a3005882194178a0c8500ee82994039201cd03b88057c1a4607728058c001c0eda076b03a7844440e5a076903a381c4c1326000500008121419c200a30265814a40161) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39059c8267c01160089005c801ac016e08af00988032e0606076e805cc1dd40e8e071300d18061c033a0ef9028a811341a26093308604022e22220007039680054000a037103a781da40e8e071304c98010c0eea047d04cf800040792107b03b88022c115d00b7800381d1c0ed21111039680054000a037103a781c4c1326004303ba811f41a02) (ReplayFast.packedGroup 0 0x1ae0e9e076903898264c0e2208cb0058811f419aa0fbd0018800fc008a))))
def a19 : List (Nat × Nat) := [(2,0x1800b504c8200050020), (10,0xc005a8264102028), (33,0xc005a82640c2028), (36,0x1f20f106483081700b005102801320920488228030010), (45,0x4001f80e106e83601a00cc06102e016a0a80510280132092048823411408803e8180050010), (48,0x7e03e41a80b805a82c412808003e81b00b805802a8110078014), (53,0x55407e03e41e00e106c03341800b5054028013209204882000fa071036018009204101e00a0042010), (54,0x9702b807c03b01800bc04c00e), (62,0x2f80fc07c82e016a0b104c821410007d03601700aa03c), (68,0xaa80b504c824411408802a812408a00a), (69,0x19a0c005a82640a8028), (75,0xa8050026412208c04380b8050010), (89,0xb883f01a80c005402000fa06c02e01600aa04402080f006002f0140070032014), (92,0xec06c034019a0a8050027013208f04601f40c005d02a80a003c01c), (98,0xa683f010007d03d01b00aa03c), (101,0x150091047821c09c028)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77b02b68181400b608af056b80064039201cd00af81dcc066e0415003081dbc09fe04af0258816240afe0d67067482c6c0ba6049704d382dbc0869001984118074c03ba0ba7000c4016e0ada0777002181db4112e000101b681cb41046000d03b58132c1d96037303ba804fc10ce037503a3834441d860711038980f141242080304e68330c20020f4506cd8088c03a60db5010c4010e001a076b026583b2c0002037303ba81ddc06da072d009f8219c06ea0747068883b0c0e22071303b481d3c184608af056b8207c00860895002d84394039201cd01118057c00360773019b810542166006103b7811c409fe031502578119c08d6057f06cc401860ee60775086b81dda00b70777044a83b2c0ed6037303ba80db40e5a013f043380dd40e8e071303b481d3c046601d3085e8086c0036052d085982a140ede000f04e4808240ec2077d0022c0f5413d10043800080db40e5a0713038881d1c1a220ec3000683b2c0ed60c23056b8207c0996037303ba81ddc027e086701b580dd406ce076903a780f141242077b02b68181412d210d506e08172c0ba60bdf086d83454134e05bf03be8074c03c20b6f000c8366c0b6a0a8504068202402da024903b78052404c209fa8006c000406e6077503bb80db40e5a013f043380dd40e8e0d11076181c440e260d55000681db41046003f844b835141dee0dd900e98431a001b0713038881d1c1a220ec3000080db40e5a0d5501b981dd40eee013f043380dac06ea036703b481d3c078a0003044a800d4068e098f01a880d040072077102b8800fc001a02fd056b822cc11720cdf01118074c217a021b00e6807c403ea0e3103be82724040a01bd0766400360e26071103bb81d1c1a220ec3039681dd410ce013f0001800e40ee20571044a835540ed2074f04908200c11d208cf06a08330c141604d3046c82464122e090904af8259c20a2000d00e48073402ca017703b9816241b4205b104a8817ec1fe5000d83bb81cb410ce0747068883b0c0e22071301198074c04360ccd0668832540ede076100068152c0739003f800080f140e26071103bb81d1c1a220ec301b680dcc06ea072d03ba80d9c10ce013f0001800d4068e0351001c81dc40ae20d55048580fac0ec20cd101118074c217a01c900fa83a7a0073089506aa804fc10ce092104e58074c052e0f27066f8006403e201f5056b8215c1bee08e9063d837e407610035838981c440e8e0d11076181cb41aaa0775000a81dc402d609cb00e98076c19be0019064a8330c15ae0829040c800c611d209d90195800b620ee0b5e800ac1dd40e5a0747068883b0c0e22071303b481d3c000203c5075b80cb4115e0ad708758337c000f01d300e44000e0e26071103a3834441d86072d06aa81dd41242077b02b68181412d20ce906e08174c1a2a0771048e805ac039201d306688337c00320761056b820a412160c1e8000c4444000e000103a781da40e26072d03a380f241326000303bd80054000a0371002181dd4098e002d0741831ac090e0609002d8285a005b000100038010c0eea04c7088881cb4002a000501b881d940006077b043981d3c0ed2074703898264c0eee0895001681dac09060e7b0018800e4006a076d0022822bc17e603ff061b81dc4033a003e8022c00d422220007039680054000a037103a781da40e8e071304c98010c0eea002d03b58120c133e000101e48023a007f03c9046380cac186e00610190400d6002a0005000381d1c0ed2071300008010c0eea04c7088881cb406e2074f001681dac09060e7b001c81d94008a003f00188264c1a02076104cf82ce40006077b03bb8225410ca08730465833541f7a008b0611831a411ee00b90457833b418b20303045f81dbc0872020701fa802cc043d002d800381ddc0002004303ba8131c2222072d000a8001406e2000303bd81d1c1a220ec303a781da40e26099301e481d940e22006b03b6804dc21de0035041a80674034e018903b883474204a032d02b8800fc0072002d02508344c1062009b06008267c1df20515045d824c4115e00b18530823620137076503bb82194098e0873023b8120c0ede113f00f8807d40b5e0e31025581df40ee60f9501288033c037e0a6b001bc058402b50035800381c4c0e221111039681d3c0ed2074704c9834441d86006b03b6843bc0eee0137000181dec112a076504328000400860775026380054000a037101e4802c40ee20e2b081280cb40ae20037001a830041a02099f03b0822ec115e0ad50474830dc1bea0e9901dc844fc0d7a05af071880efc0efa0763004d8080c00a6103c801ac0054000a000703a7844440e5a076903a381c4c1326004303ba80dc4000203c9005881dc41c56003903b2800fc006e0571081281c441a220ec3003581db421de0777009b82194098e000303bd811dc0906003503b7844fc115e0ad700f8807d4066a0825071881d8c2216077c8058c001c0eee006b03b6804dc0006077b044a80004008607750263844440e5a0015000280dc40eca087303a3834441d86074f03b481c4c13260711005883404133e0e7b03b0800c4007200b7045782b5c0606082503b7844f41da100b7860080f24118e08e9019580c8419160c8d014a845cc154100b180358001c0eee0001002181dd4098e1111039680054000a037103a3834441d86074f03b481c4c13260711005882b5c18060039001a402c6000e111103968010c0eea047703b78120c0e26071103a781da40e8e0993068883b0c00d6076d087781ddc026e000303bd822540eca086500008131c002a087301e48209402e60a9b0768807d4045a0293010d831ec04020075871881df2006b0007088881cb400860775023b81dbc09060713038881d3c0ed2074704c9834441d86076d0877804dc0006077b044a81d9410ca0001026380054000a037104398200c18060cc3001a800fc008a00d10071803cc021a0291003a829aa00d70007000181dec0eee089500008010c0eea04c7088881cb4002a000501b881d9410e60747068883b0c00d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x237011e8422200d7077703b68225c0e5a082303b581dd4027e086703a3834441d86071103898200c19860f4501118074c020e10bd010d80724039a0101007f814b402be011301ff81dcc136e076e802dc1ddc0086076d044b800340ed604cb07658000406e6077501b681cb4027e086701b580dd406ce0747068883b0c0e22071303b481d3c1242) (ReplayFast.packedGroup 0 0x22e110e0203014e80c541b3609f504fe8265c10de))))
def a20 : List (Nat × Nat) := [(0,0x6002d4132028), (1,0x7c838019a0c105a82a013c09004001f00b805002480c0050020), (3,0x88838010006102e01600a0020), (6,0x1f20f005a82a01420990400170092028), (10,0x3801aa0cd05a82a013209004402000b805002480c0050020), (12,0x58419809003601700a004d0180080022005), (22,0x1480668320148094046022010a058028012408c008), (24,0xa4033416a099046022010a058028012408c008), (26,0x38019a0b5054026412008804001f40b805002480c0050020), (27,0xa083580ec05e02c015c08c016), (28,0x55407c83c01c00d806082e016a094048022810007d03881840b8055024808002200a), (31,0x78038019809004001c40c205c02801340920300100044018008), (33,0x1f20f006682d41500a104c82000b8028), (34,0x3fc1dc0c706082bc10e02e), (45,0x1f20f005a82a014209904001f00b8028), (48,0x7c83c01c00d806302a012c080036017c0b805602780c0050020), (53,0x3e41e00e006c0330150090044021410007d02e0120050020), (58,0xf907a03a01b00b805401f80f0028), (69,0xbe03e41e80e806c033c1820b504382000fe07d03c01c40de06c034817c0b805a02a813408402200f003c014006), (88,0x1c20da06a82f01740a004f0248114085)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c3046c820cc087604fb0689811ac10860471006840076000203c503a781c4c0e8e07690006800f40eee0867009f8003c00d600350025826d40ee60895074d81dc402d6004f00208011c019e090b03b0828340efa05fb067b80f3c07ae09210584823dc11e208fd0388834441d8600cd056b8030c103e08af06aa8132c016e076f000e827cc036601ab0689821bc108600d101b0822ec11860caf02a481514041600dd84d98086c1a3e03b08068c21bc0ec60771038981c440e8e0d11076182b5c0186081f00b5835540eee0867044a82b4c1d8a076703a681da40e9e000101e2824840652032f056c83ffc15e60add00f8807b403ce01f5042082b34156a0ab9056482aec157a07ff04008333c01a2056d02b983bb201a305b301da825b42331001d809f8219c112a023300e98076c217a021b000e8038c03e201e700fa8082c062a041b0657813ec0bd205df046c816cc1ee6032904d980d84118205168067c05ac0eee0895000080f1412420d1b01f681df419f20a0d0833806c40ec209f3058780b1c12fe07628066c0034007a07770433804fc001e006b001a8012c1d36077100b580004078a074f038981d1c0ed209b503b98013c0e220d11076183554112a092104018228411d20d7901958233c16be0cc301b08102401aa002900268038c1216076100058283415ce077d0029817ec161207628035c1ddc007a013f04338003c112a000d03a3834441d860711038981da40e9e000104898264c1196006b03b58132c08f60d7906fe822bc15ae03030180822ec103e076f03b08339c1b9e004b06c5802e604460e008035c1d3c0e26076903a38264c00020913001e8387c0eee013f04338003c112a000d01e280184115e0d0f03b7801ac0efa09c905578012c02ca00848035c1d3c0e26076903a38264c00020913070f81ddc027e0867000680f1412420e87052a81ab407aa0e9b04da81d840ee2077300b58278200c3074f038981da40e8e099300008244c1c3e0d11076181c44078a09210401823a417e60d79075b80cac1986040903b8801340ee609b5025e81aac0d5a036304e680edc07da033b02b48245c0d5203a88026c05ac0e26071103a3834441d860d5500008035401c601db04e5827cc009e01b1068d81df2007b0777000782254001a0747038981da40e9e000103968244c132608cb066a83824064e032103b580c640282076f0030801ac115e0da7045d81d8410c600b7067380134007a0d1b055781df2016f07770431812f4099a09e103b9401ae0e26071103a3834441d86031903b7800440eee014103a781da413260001048980034078a092104018228417e60eb701958330c088e0771006882f5c00d6077304da812f4009a036301f682384071e03168035c1dbc0eee089500068000412420cb500d7808cc03be011f06e7808040ec2077d01c78295200c3074f038981da40e8e072d04c9800041226000d046580c84064e031903b781ddc02820e0903b583354001e08950035822bc1b4e08bb045f81d8410c60dcf011980724039a04cd00b28018200d7074f038981da40e8e072d04c9800041226000d046580c84064e031903b781ddc02820e0903b583354112a0d11076181c44078a092104018228411d20bf3075b80cac19860409022381dc401a20bd704e5805ac046601db014b8373c01c6076106ff82054060e038f04da80d6406c20a2501f780cf41bf205a106d64003e001a0747068883b0c0eee0711038981da40e9e000101e28248420c6077b03ba815b40c0a0ea704b481dc419d205d3000781cb410ce013f003581dac1d9604cb06bc822bc15ae081f005b80d6c00960d8b04d58436a016f04e504b48230c066210b3068a8269c0a4a051b06ee401ae20c6077503bb80034001e072d009f8219c0ef6000102b6825a419d204e50490818140ba60ea703b881d1c1a220ec3038881c4c0ed2074f01e2805ac00d6004f064b8012c19ee08f704858365c07b203d101eb81d840ec6077d01018026c15ae00b303b9812f419d60ffd00f8807d41bed00b380d88093c16c9009b82b680f1406560bfd079d8282a00d7106303ba81dec0c0a0921075381dc402d60713038881d1c1a220ec3039683554000601c900e9833440ec203d3048582892001f077b0000815b412d20ce90272824840c0a05d3064c8418c0eea0747068883b0c0e22071303b481d3c078a091304c98232c1c4203ef043282db41b2e0761059a80f4411c603d705eb81d8c1bfa032703be82b5c08e6047b03578080c103e076f03b58003c197a0d55015c8380a001b0747068883b0c0eee0711038981da40e9e000101e28248406ce036d01b980dd406d6072d03ba8219c001a060d016e80bbc05a202e503bd81df40ada098305ef8174410be08fd04b28257412d20e39061382dcc0eda04d502d881dc409960d6d03b5400360002037303ba80dac06ce0747038980f141242000d003581db40326018b00cb81dec0ee2056d0302833a40ba2032d02618240409420a0b0047c24dc1bd1006b80068000406e6077503bb80db40e5a013f043380dd40e8e0d11076181c440e26076903a780f1400b6089500c68066c0ee20c910196815c4098609db02008100c0942076b045782b5c19be0223085e8086c03e201f502d7816ac1c62096b01f480fac0efa0e070101808140ede0761018982684073a095705c94016e0ef6004382b6825a400370e390674400360002037303ba81ddc06da072d009f8219c06ea0747068883b0c0e22071303b481d3c001a076b07658132c0086076d04118225c00b6006b045782b5c003201c900e68057c0ee60337020a8006c0ee20be106c583bdc1bb2052d0045c03340869001b800080dcc0eea077701b681cb4027e037504338010c0eda0897038981c440e8e0d110761800341d96076b02658016c00d60ad7000c807340ed2074f04578072402be0773019b8105400c2076f06ce81df4037601ad027f812bc100a082303b381d341f460a65076882f84045a01070149838fc217a021b000d814b40115) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47002081ddc027e0867044a81da40e9e01b300d5832bc1a26054902a28082c10de0843006e4007600d60777001e804fc10ce000f044a800340e8e071303b481d3c000203c50490800d4009e004100238012c1d3609b503b881dcc02d600cd04578033c11ee090b03b0828340efa05fb0584833dc07ae03cf000e8278406b2035b03b780ca41176) (ReplayFast.packedGroup 0 0xd182ef816cc0a2e0f7304d9403360ede))))
def a21 : List (Nat × Nat) := [(6,0x3e41e00b50540284132028), (7,0x1f20f006682d415009904001f00b8028), (13,0x7e83e41e80ec06081f00c205d), (14,0xf9078038019a0b505402641100800308170092028), (30,0x3e41e00cd05a82a01320800308170050010), (33,0x7e83e419a0c105a81f00c205d), (38,0x1c00c805a82c01500a004c82000fa06102b81540a004902200a0022007), (45,0xf9066830416a0a803e01840ba028), (48,0x3e419a0b5054028013209104282000fa0610280124050011), (53,0x3e41e00cd05a82a013209104001840b8028), (69,0xe806c032418c088026812008a005), (71,0x3ec1a60b304f027012408a), (77,0x3f41f60f906082d816a0a40510264124085), (89,0x7f038010007f03701840b805802b814007c037), (91,0x1f20f0070036415009904001b00c205c028013c05e028), (92,0xb883401600a004602200a00300100044018008), (102,0x3fc1f20f006683181780b805a82a014809404702000fa06102f815c09c02f0140084022005), (103,0x78038016a0b0054028013208003e81840b805702a814009204001800a003c01c), (104,0x8003fc1f20f607703b01d00df067833418c0c205f82e016a0aa05302880f0066)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4b000680d7c009e0d5503bb804fc10ce089503a781d841e12000b001481dcc067604a7025481d8c0752104f048b81dbc195e0cf70105817ec0436077d00548398200530165001440106000203c5005b80cac007a004b00068003c00d608a1038881c4c0e8e0d1107618200c1986002501af8011c0082004f0467823a40eee013f0433822540ed2074f0490805ac00a60c97050a8346c07da00cf03be81dcc155e1067019d81dbc01aa076100758039405320df90637827f201cb03cd0433805ac112a013f0557842f4043601f100f3807d4040a00e502b98166413fa029704f9813fc13660419065780e540a2d00eb84af803a611de09088072c0cac11d203c504908273414160da100328373201ab0867044a8080c04360223014c833f400c7085701444014e02d6000101e2802dc0656003d002580034001e006b045081c440e260747068883b0c10060cc3001280d7c009e076903a780074131e0d5503bb804fc10ce089504908242c0ec20f090005800a40ee6033b03b18413c0ede005303be8080c0152102e8029c04fc112a090b08278002c0656086701e2824840bf604fd02c1826641fae005302b78018c0b5a01f1053a8088c05320cfd042b8322a00c7086700fa829d40a660e6102a581064195d0053843382254139a05b10656807c405320a748014c1d8400160713038881d1c1a220ec306aa81ddc027e0867006a800a4141a077d02fd82c2419ee0763067c8014c00c50025802380104009e0713038881d1c1a220ec306aa81ddc027e0867044a80034000203c50490812f4098604cd03b981dc4019e00d5048581d8400160a0d03be817ec16120cf703b1833e400a600250031c2b9400c60ae90071c212419f900b7800e801ac0eee003d009f8219c001e000d03a3834441d860711038981da40e9e000101e2822bc15ae08b5005b8337c03a609cb00e481dc4099a01790690402de0ed2071303a781d1c115e003d000680004078a004b005b81dc4019b032d0061c130c1bd900b7801e8012c008e0041002781c4c0e220747068883b0c15ae081f000e81da40e9e08af045a822e41166098f06aa81ddc027e0867000782254001a000101e28248402d600c3005b80d7c065a0329019783ffc03e201f506fb803341a3603ed006781df419f2077305578419c0ede0eed011f836840b1a105d0101808140ec20caf006fc13dc184900cd86fb81c4c0e220747068883b0c15ae0777044a8242c0ec200cd03b9803440efa106701018086c05320adf006ec214c051100d182fd8268a019b090b03b0823c411fa077703a381c4c0ed2074f04f0828340ede077d02fd838c419ee05ad02b780f5c18360b72805bc05ac007a004700208013c003a0769038981d3c0e8e08af045b822e411660711068883b0c15ae0777009f8219c001e0895000680004078a0921025e80d340ee600cf047e823c411ee090b03b0802dc141a076f03be817ec19ee00cd04f9827dc046601ff0105842f4195e01f100fa817a401a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x77d035a81b940dc6035f024980cec0956076306cf801fc03ea0e5f06b8400260002004103b08242c0e22071303a3834441d860803066180cac1aaa0777009f8219c112a000d01e2824841396003900e980a5c097a0c9507a281dcc001208570410831ec019e09cd0373832b200830713038881d1c1a220ec306aa81ddc027e0867044a8000419a2022300e9842f4043609cb00f8807d404060771071e800a60bf6077c8005c0074016e08b1001e800340e8e0713000080f141242004f002081dc419220d9102698002c12160025861280fb20017000101e2802dc1242004103b8837d4065608e902b88282c00ca000f001e801ac11420711038981d1c1a220ec304018330c004a001d04588127c12de) (ReplayFast.packedGroup 2 0x730ced000ec32ac046601d104eb806cc0356076f0689811c41062000b84e7811aa0013006b03bb800f410ce000f044a800340e8e071303b480004078a0921000e802dc11d2032b04588002c008207610485800240ee20c9106c8815c409860df5024f8134c1416096f06128295419e2))))
def a22 : List (Nat × Nat) := [(4,0x7c83c01c00cd05a82a01320800308170092028), (5,0x6f034019e0cd06302e813c09c049023811404e), (14,0xf007003341920c60540278138092047022810007d03881a00c205c02c015c0aa05001800a003c01c), (18,0x3681820bc05c02c015e0a004e0248114040), (20,0x2020f906082a00fc028), (28,0xf0074838019a0c906302a013c09c049023811408003e81c40c205c02c015c0aa05001800a003c01c), (32,0x3e41e00e005a82a013209004001f40c204901780a0040011), (49,0xbe03f010007d03d01b00b800d), (97,0x7c83541700a004c825010e018), (102,0x7c83541700b5050026410e018), (104,0x7f83e41d00d806b8304170078), (110,0xbe03f010007d03d01b00b8025), (111,0xdf06b833c1820bf057827012408a), (113,0x110048014009203001780ac022007), (116,0x3b01d60bc05802bc14808c), (117,0x3ac19a0bc05802bc14808c)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s23 := by
  have h1 := step0 h
  have h2 := step1 h1
  have h3 := step2 h2
  have h4 := step3 h3
  have h5 := step4 h4
  have h6 := step5 h5
  have h7 := step6 h6
  have h8 := step7 h7
  have h9 := step8 h8
  have h10 := step9 h9
  have h11 := step10 h10
  have h12 := step11 h11
  have h13 := step12 h12
  have h14 := step13 h13
  have h15 := step14 h14
  have h16 := step15 h15
  have h17 := step16 h16
  have h18 := step17 h17
  have h19 := step18 h18
  have h20 := step19 h19
  have h21 := step20 h20
  have h22 := step21 h21
  have h23 := step22 h22
  exact h23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2281 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2281 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2281 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2281 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 23, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2281 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<279) : outRef i%2≠0 ∧ outRef i/2<2281 ∧ newAt (outRef i/2)=i := by
  by_cases he0_2 : i<128
  · by_cases he0_1 : i<64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · have h := routePg1 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
  · by_cases he2_3 : i<192
    · have h := routePg2 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
    · by_cases he3_4 : i<256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<279 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<279 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<279 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<279 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<279 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<279 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<279 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<279 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<279 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<279 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<279 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<279 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<279 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<279 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<279 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<279 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<279 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<279 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<279 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<279 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<279 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<279 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<279 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<279 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<279 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<279 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<279 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<279 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<279 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<279 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<279 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<279 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<279 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<279 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<279 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 41, newAt (2240+i.val)<279 → wantedMask (newAt (2240+i.val))=get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2281) : newAt i<279 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_18 : i<1152
  · by_cases he0_9 : i<576
    · by_cases he0_4 : i<256
      · by_cases he0_2 : i<128
        · by_cases he0_1 : i<64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases he2_3 : i<192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases he4_6 : i<384
        · by_cases he4_5 : i<320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases he6_7 : i<448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases he7_8 : i<512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases he9_13 : i<832
      · by_cases he9_11 : i<704
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases he11_12 : i<768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases he13_15 : i<960
        · by_cases he13_14 : i<896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases he16_17 : i<1088
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
  · by_cases he18_27 : i<1728
    · by_cases he18_22 : i<1408
      · by_cases he18_20 : i<1280
        · by_cases he18_19 : i<1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases he22_24 : i<1536
        · by_cases he22_23 : i<1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases he25_26 : i<1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases he27_31 : i<1984
      · by_cases he27_29 : i<1856
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases he31_33 : i<2112
        · by_cases he31_32 : i<2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases he33_34 : i<2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
