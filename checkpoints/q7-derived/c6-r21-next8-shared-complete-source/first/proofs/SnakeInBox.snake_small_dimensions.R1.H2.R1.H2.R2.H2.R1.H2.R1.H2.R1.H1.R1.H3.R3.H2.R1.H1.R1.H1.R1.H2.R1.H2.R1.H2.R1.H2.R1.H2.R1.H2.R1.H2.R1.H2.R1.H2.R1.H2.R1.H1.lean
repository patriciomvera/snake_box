import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xcdc886050414021d887504f844210f83de0f743fb0f5c3fd0f60201190863f07f41fe163459104e8138163813516300b702d40b402cc15c0574160098416b11141f807dc2c307c41f00c641f307c82c007bc32603643200c783170c581220484120047c00307f01f501fc07e044c112 else 0x354cd8836100ec052c14a361c1493618d830520d813600d5b03440cf03380cd032cd5635480c93544d505cb97195c0875227f07e41fa09b32ea0ba31c349b22e646722e5c6711964ae45c0456b15b086215d457115b88832208878296ca5f2978a582958a555bfc2ec0bb48550bd033b) else (if page < 3 then 0x5ced70614d453614ec560157cd603e24f883e1cf86142850814104e713984f913e04f713684ff13f84e513d973a5c14f420c0c3040c3034f0d343460d143445d157395cc17040a7029e0ad42a7398423d398ce60397ce5d39717385c0ce310730d3f07381d2074c1dd0760208386c205 else 0x44d0e3d38f11405d817545d2173d5c1c7cd1f20ef73d110471c58f3941c90423cdd0ae1c610433b986ec3fc46ef3b74edc3fb06ee3fa0edb3f88fe13b68fe017386961aace2e1a986923880fdd1a94fdc387c6aa1a50e2a4100fd83878fd75d7d73c35e058015e457b16b0f8e5d49747)) else (if page < 6 then (if page < 5 then 0x41811644589163417d2292f18bba2f3cbbd2f14bca2f38bbc2f10bcb2f2574f2a38b1e3fccfff2c752152cd4ffb2cccff93fe176b5d8575a5d557495cf97335c7d7082888a322890a2c2898f73455118b46249dd2790f4d274918a278cf4b45049df3d251763914e41457ce3f38ece3a else 0x4ded37a4eeccfd3428cf33440cf7340ccfa341511234351ec341cd0f34491f15dd17715d917585d0570b31acc6931a0c6642c90b342d518c5dc17685d5d74b5d0170a30f8c4d3120c4330c4c3041d128630bd07745e12025dbd76c5d897565d2973f5c817092fd8c043008bf72ff8bfa) else (if page < 7 then 0x56c4988279d47f55b547e2480937504541021b486e22608934f6c8974f688961f787fc52414dc5380704539d3f31804627180c612182d4091af940652f14051afd4ba501058316d45b24f413cf531d4c64f3856552f938b52ed3ea146830f0d6147b0d4d3ca4f213c54f1020b502d403 else (if page < 8 then 0x5904e7058fd63e4ff8deb37b0ded37ccdef3958e553949610582560835f4d9c366d3e5367d3e458a93e34f893e1589160a3520d493528d4b35bd39a35d1399585cd6e4e60d734e5d60f35c960c582cc7331c8c71542959b2f68bdd2f60bde2f64bdb52ccac62b74acb5308a4c2a00a7f else 0x53e14f153d54ef53d14f753c14f6409902740b904e535d4da53654d5536167c3efcfca3f00fc740250083e08f833e5d6783da4f7f5280f7c52656363df549c5941631527965d526163359316303ca4f153c5cf213c7cf19521164e5184ea93ac8ead3bc96183bc561358496113964e74)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x45b158058f157955f563958e16bc55e957f58ed63a5b1512f54810fc441910143f95274481529549966f59b152a54a16a55ab551242e5661598d0c154590bb544566442f95135a356605a7d6624211085426d098594d0a0541509a595909c540968759496545a15068419906253c9065 else 0x49a527c49e927e5b4527b5b496d05bad220488568f48c15d35a3923257616925b2d5d65a416e7570d21c57195c8486d5c5571d5cc57295c9477d1dd47d51f656ad1fa47e11f95b3919246551995681197466d5a3466119c569166a59996c859a1170454114e452d16645a116b55ed16a) else (if page < 12 then 0x57a8c7457695cd2b8d5ae564c99624fd56721cd5211f8062d531458a52e054c52314730c513ff07a977b5e113434d3d3505ad16b55add6b65ae16b95bbd3354cc95eb5ab95ef4d015f15ac56de57912f54bcd2f24bc56a85bc52814a3529257815e35a8d6d95ba55d949b526c499d26a else 0x142c4fd13cc4f213bc4ec12d44b112c04af12a83f80fdc3f60fd43f40fcc3f20fb03eb0f8c3e10cb13475bcd3385bc92fd5bc16ee49c56ed5ba920e5b816dd45496b3443d6ac5a9108a5a510575a2103e5a0cfd659d8f8459acf6d596cf2c3b2d63d396d62f380562235f960735355f3)) else (if page < 15 then (if page < 14 then 0x97cca9093424924bc247514483e47b51eb400cff63924e4738e4e3838dce23382cd6a2f20bb62ed4b3a2cc8b312c5cb132c44b102bc4af02ba0a7c29e0a7729d0a6d29b0a6b26b48911ac86b01a8869d1a686991a4068f1a3866e19b466c1994664198865a1950653168059c1664513 else 0x25ac96a25a0964258c960257c908241890424008ea23908dd23548c924e48bb22d889f4b3524f20e91bf20e510720d883420ccebb37f88312100ccd20c082b24d08294add23e46ed0d93ae0dfd52b0d3d32b49314ad425948f425846c02574350256094c2523a8825137f024f5158d3c) else (if page < 16 then 0x43210c743150c4404d012404100c3eb0faa3ea0fa33e80f9c3c14f043c0cefe3be0ef63a4ce913a40e8f3a28e843a00e77370cdc236fcdbc36e0db536c4dac36952f949bcd374790d364424d3434ccd3234b8e0034acca53290c9e3270c9a3264c973254cd6324897125c096f25b896c else (if page < 17 then 0x39b107139ace6a34b0d2a2c00c511b98afe308895329904a3128918031602d3315c2d021402cc21389580b34954212494d2530851030c0c120b082a20a033130c871900002c202382500920243090814204a4125045c083020815003500c503017a65e957a14a6123848d51a846991a1 else 0x4e4955f555d55553394cd51e550850b14585155515543545053f944f52a94a54e1d3855191383515d45451353df4f493d14f2d3c94f193bd4ef13ba4ee13864df13574f813d84f353c14e553904e253814d8ca733e591ff3ba4ee845f0ee7255ce6f39b91772238d99481117a44e4838))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x43ecc52079477710951d514015b756e95b95a056e859696c159656db59616d556456d755c957558b95745b256c658816bb552560658156045b096be5ae9646580960158015ff57015be56d95b55259578524d5955251576517d46f57a146b56b546a56a556256494695625588561d564 else 0x43bc97850905892944fc955103ff3ab027847d0ab254dd0052af87a847a0d8c0ae023c54f016c4c542ba50c8aac07101dc15e8985499541e2b45400179d3160ac124936c140240745f517e8ba114f463d31a8b94463d4355604ede3168a2a1f04b9d31b0c5d24d4adb319c323510cafd) else (if page < 21 then 0x24e11d147201d035111fd44154b224d89fa45792da2b812854bd09254370cea13510e650ed1e756949154ba8eb44bed47024a8e3e24746100ad8a0e1ab092310c075505b8ff03ef87990ad08893c490e416993a1161535c4b6d262075944249ad07c4a24ca32024c3a3c6940142a90f3 else 0x5e917a25e7979b5e697995e617965e557945e497905e392703e001a91cf83253aa10da43acec24e88bc20be10ec3f8cf00484115d36e8f1d22100ad1508a030acd0300a6517f283c9183834e0c2fac4df136cacd37e0987442c92728a10db1278ac20f9179d27c84d343f51e243fc650)) else (if page < 24 then (if page < 23 then 0x55090042ec5393280153b4204df24ac51834000e40495046f3a30811202ca4629108442118e580a442df0a0410003e40fc019005f016405e017405b018c06501840621bf46fb1be88241c186df1b786dd00f80e1090512944ac99524f893d3470d1d349cd263cad10d443906b41b4fd5 else 0x4b51374306473b507516d300cde2377c7580ba82e21778ab436a481f54195534db11724a9c61532252b01e711de180136717912c21e751dc1e3d2be36a8c630bacba640447972e94b9137207b91ec52aa55291b6552d3cc37193645530ad326e4edf3f6898140a12f0413457041fc84a) else (if page < 25 then 0x381136f3780e9b472892e0550c3d188cc2a055c9114768bb2009088554bc70521a85013c6ca211780f6244a12631e792ed5e3c17c3f34c544004c391c8456a57f85ff312d25e54d500d45cd54f472cab32ebc61d4644d4f4794c1b374d5cb35b461317c0c592fd536d48442a24d645e3 else (if page < 26 then 0x4974670262898b4428bee08641ed2630bc01374794249819810553703ecc8874b484ba37dc17345655391be11e93d1545d43dca04086cdfb47486291740dfa216c6c824ed3684b788b323e8fc823d85d5029806d240c8f417e062412007bb05bcc3c3778d6c02602d548ccfe4191818e else 0x59473f02b92e539f5325098cdd237581334c902022e1c1513afca0d50e81c65ea10ed015d2434af4df0409414610ec0a9175cdd44678fee07ad2d81f0c6f74fbc6114b913804b2137d207082205d91a046f090f50bc420170472d076c92c506c2f304b092b55452d94c8c76c02ec0af)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x36a0422490457447311c442412991e112682b6074018685342aa92bf21c81c24da52df4b4c1a8389c7411e4d25028692c00aa8eaf057c05605a50e7123c5fb13f06f406bc28917d93102738e0349853e7075016640902a54a592dd37385f24b8cdf4113c9d017b87434be93d34b804bc else 0x4ae8193468c17f3138c4505c8c4a06584e1467c5c32120c3550a05440f98db3280914d0684ce1440c58106fcba7494863314709fd125c4a11ef8a01495441d05f90ee26a016243e0bed12804400ae50e90b2512a1d2d25144c479a43c44960a20fb91c748612b5cad9485874a075d2c1) else (if page < 30 then 0x1d984be258862607ec73a1dcc73606d133654b4182236048323206fe03714a3529022f08a8228089c2260888006004001f007801c006c0140088001088c033089015303988014dd4cbb3a6020f3c34df625dc0043b202984394be30cb924a0abd31f17c476718786b5422c5e54b9d24c else (if page < 31 then 0x141c1b8514c04c287c0d7087c03d18d876524cd0334c00ca64a70e9423390ca06f4fb038b44933ff00a402a805225848b105b415811ac0f33b2830e07d915b002071f05e01ae46f906c0140271104c21d37a91ab0b6c4852310ad406e46cd235007240846ce09fc8da010003f33fccfe else 0x3e7c167151cffd43d002a25cce9f3f94195176ce893a9c1bc38290e020f44021b4477c3a80f0a0630c930fa0ec005c4075121c03c1224097120831b284c3e701a802c36912394c383f1481841b13e820d505842c227051e046411b02fc7643f98feb3a588f50610ec63c9c0db10790b1))) else (if page < 34 then (if page < 33 then 0x12ece970fa44eb1234042537491e30d80ac107091401e04064a684414334dc12424fcc34ecd954d6c041001c72e3714ab8118847324148a513d0e4811b812f04b809e39088d7035427a155c31c236c8bc01c40a001b027922f4eea118c8d1474c40a239440023782e41db417516dd018 else 0x9946cb348818115dc0f203c420c11e426d0a594b5238808b11ec46805484ac127c09f01bd0d31b1cd1524a486f313c7234958437105047c11f444d4c08266059017b4ae073211f81971db847430510c34c0c435138047006c04e853b07d956f4ad510fc4211cccd89342025b138c484) else (if page < 35 then 0x18393f4373402830d09694674bc7443045327d04502ee0491114445210148c54064e2101e80672e1443101a090e27f92bc10f491a0220fcf2e3c8af1d34b8d4338bd31e410de4b2d2b94b2445846e846c14541bb04c040911b4464024c26a3b648d601a440c433c5144fb953210211af else (if page < 36 then 0x61445f09f027509d003127fc85a015071a3e90bad1514ba4502895d069ce4c066410515a45462e245cb04203d92ee40262728bb307044990f70235043440e22a00e31dac18f1e440303eec74c10b842d10bcaf41ce44592720cab03c004d378417704ac10715fc0f50884efd3fbcc9b else 0x17aa1198bd40c8845d12600e211d802738384b42f5c4b222c0bd24f5847f06d51d904e51c54340bd5118019001c008601d903c019806e09f4f0b0a6d1e006941b6))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1a80ce034c0bb0588167009400000c4077052c02b03280ec032c05d04f417604b019003900170614170033401b0184018038c02d03c0174006809d03640d605000ad042809904dc083037408b021005f01340a2029809b0244040029416505f4120002813a027805a02800a105840a4 else 0x1480dc02e80320044051027011903c40f7064c13c03440760078189008402f066806701bc03a039815e0668179066809f00c015c01e400b02240aa04fc19a00f4093009019a018019a03a414902f819a01c418303501630604003048c10b02bc01c00d8199010804c005001503c8039) else (if page < 3 then 0x3ec07e03f00d5015c0740558045004c19a03d414c0668029066819a036c0ea0234177036014e0250106023815f01fc035056007a01f0006007c0f805a0150041015705b410201c805e01b0023010417801ec1960494062029c182042011c015801000a81540348069036800503cc04e else 0x66817e066819a066819a066819a066819a066818e052803f06680e006680cf02d819a066819a054c0c00154095066819a066819a012419a0668148066819a0478152066819a031c092066819a066819a066812d066819a066819a06680df04ac11003e808f04a005306681970128019)) else (if page < 6 then (if page < 5 then 0x1b811b00f818406680080668068066819a02c019a066819a06000c40668101013c127056419a06680b304240c5020010c066819a040c04b049019a066813b066819a041c19a030819a066819a066809a00a019a066817b066819a066819a065419a066811d012019a01e019a035c19a else 0x6680bc066819a066819a066819a066819a0668131066818f066819a06680a906680c6057419a066819a066819a048819a00cc0a8016c100066819a06680ac066819a00d019a066819a019408205e803805bc037003c0ff066819a00b005c028c19a066819a05900220668151066819a) else (if page < 7 then 0x668126059803b02d008c066804303d80d006680e8003819a066811a0668009066819a066812f0668112044419a066819a066819a066819a066819a0668064050419a032019a043419a06680f4066819a051019a066819a066819a066819a03f817c066810f053419a01b40e7066812e else (if page < 8 then 0x8019a066819a04d419a066819a066819a0668016066819a066819a066802706500b106340460668050066819a066819a066818c03b819a066819a020419a06680ab066815a066819a066819a024014f045c06603f4063066819a05d419a0668116066819a066819a016419a066819a else 0x66819a066819a066819a066819a066819a066817305a4054066816a0668171066819a066819a050c0ed066807302f419a066819a0668118066819a000819a06680eb022819a066819a066819a066819a066819a066819a00f0088051819a066819a047c06b02580c306680f90668186)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x6680e5066819a066819a037819a066819a066819a06680ef02e019a021419a06680ae026019a066819a066819a066819a025c19a066819a066819a009819a066819a066819a066819a06680070668145066819a066802e066819a066819a066819a066819a0668004066819a066819a else 0x66819a0668138066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a06680b9011c19a066819a044c114066819a066819a066819a066819a0668070066819a066819a066819a) else (if page < 12 then 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a else 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a)) else (if page < 15 then (if page < 14 then 0x66819a066819a066819a066819a066819a041419a066819a066819a066819a066819a066819a066817f0668198066819a066819a066819a066814202dc19a066819a066819a066818a066819a04e418b06680b504c815504c019a05c819a066819a066819a066819a021c086066819a else 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a033019a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a0668115048419a066819a066819a) else (if page < 16 then 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a06680c9066819a066819a066819a066819a066819a066819a066819a066819a066818801f419a066819a066819a066819a066819a066819a066819a066819a066819a else (if page < 17 then 0x6680e2066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a0668001066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a else 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a058019a066819a066819a066819a066819a066819a066819a0668129))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x66819a056c19a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a else 0x66819a066819a066819a066812a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a01d419a066819a066819a066801d) else (if page < 21 then 0x66819a066819a066819a066819a066819a066819a06680e1066819a0668136066819a066819a066819a066819a0668044066819a066819a066819a066819a066819a066819a066819a066819a066819a066816b0668192066819a066819a066819a066819a066819a066819a066819a else 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066800c066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a0668058)) else (if page < 24 then (if page < 23 then 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a0668133066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a003419a066819a066819a066819a0668134066819a05b819a066819a066819a066819a066819a else 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a043819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a) else (if page < 25 then 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a064419a066819a066819a066819a066819a066819a066819a066819a066819a02c819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a else (if page < 26 then 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a06680c1066819a066819a066819a else 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a02fc19a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a else 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a) else (if page < 30 then 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a else (if page < 31 then 0x66819a066819a066819a066819a066819a066819a066819a066819a004819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a04f819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a else 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a051c19a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a))) else (if page < 34 then (if page < 33 then 0x66819a066819a066819a066819a066819a066819a066819a066819a0668187066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a else 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a) else (if page < 35 then 0x66819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a else (if page < 36 then 0x66816c066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a else 0x19a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a066819a))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x6f01780ac01f4e06701b809e9c06e027003e701b809c00f4e037017809f380dc05e027dc05e027003d08104042011c20410108047080840320118202100c80460808403a0118403a019008c1010807c0230807c0320119902c80640133205901080666407202100ccc806402a0099900c805c0133202100c805e6412e01900bcb80dc02e007ae03700b801eb80dc032017dc032017003ee01f00c805ea80d402a0059500e805400b5403a015002d500c805400b1002800c004001100700300111004800c0040011007003001110048014006001100700300111004801400600200088038019100480140060020008803001122051010804644042011004d1010804401344042011006d100880340130804401a009a2021008803e8804401e0098402200f004c20110078036200f00680264411e011007c3811c04e017007801e00a0034780bc02200f9e02f008803e7807c02200fbc03e011007c7804401e0079e011007801ef008803c00ff008803c00f0804401200500180048018009120490088026480640220099201100480172011004801648044012007c8044012007,0xcfb0ccd0c9e0c6f0c410c120be40bb70b880b5a0b2c0afe0ad00aa30a750a480a1909ea09bb098c095d092e08ff08d008a208740847081a07ec07bd078f076106fd0699063505d1056d053e050f04e104b304850458042a03fc03cf03a20376034702e302b402860258022b01fc01ce01a10175011100e200b40086005a002c0000) else (0xd20510248117240d2049023e9028812408f4606301980ac04e023810800d8e049023801f3812408e007c702b812408f5c092047003e702b812408f8e04f024811e7812408e007ce04f024811eb813c092047c9062812408b8a05502280171409a045002d5026811400b8a0490228016a812408a005ca05502481171409a049022cd024811400b9409a049022d5026812408b4109bd0425f41088d0018004101f00f007003001050018008002080f80780380184081040720218102080fc043fc07e037017df810407e037fe04101f80de080fc06e01f8203f01b80be080fc076037f203901b8067c81040720378203901b8067901b80d40330407203701acdc2233603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d807c03801b809802d3605b01d807c037019009802d6e03901b809fb80e406e027e406e033013da81d406a033b301d80dc067cc076037019d980dc06a033e603701a80cfb01b80d40672f088cb80dc03e01800bc0540260074b815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01f00c005e0260075781bc05e00f,0xdd40da60d770d490ce50cb60c880c590c2b0bfd0bce0ba00b720b440b150ae60ab70a890a5a0a2c09fe09cf09a109730945092f09190903089f083b080c07dd07af07800752072406f606c8069a066c063e061105e305cd0569050504a1043d03d903750346031802eb02bc028d025f0230020201d501bf015b00f70093002f0000)) else (if page < 3 then (0x1550a0d542235406a01700b005502901100295406a01d00b005502901100295406a01d00b805802a8110029d40ba05500add02c815402b740aa053022f302d81540a7a605702a814f9815c0aa053b605702a814f440e2051008e881840a2011e2061028804788144092011c20510248047440a204d008f10288134023840a204d008d10268124023c40a204f008e1028813c0234409e049008d102781340234f0a0d3c223fc0de05f027d3819c05e028013c09404600753819c06e028013c09404600753819c06e02f014009e04a0076781bc09e00fde05f027803f7813c08e00fbe04f023803e7812c08e00fa685269a141a684de9a111a601b00b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800ccd06581340974a06501a80b404e02581080159605b027812f2c0b604d025eb02d8134097ac09e04d025db0278134097490a0d24223e40d2059024d200d0058028012408c04400452019006802c0140092046022520190058028012408c044004520190068028012408c04400452019006802c012408c04400452019006802c014009204600452019006802c01400920440046902c81240139206902881274812408a009,0xe650e4f0e390dd50d710d0d0cdf0cb10c830c550c260bf80bca0b9b0b6c0b3e0b100ae20ab30a850a570a2909fb09cd099f0971095b0945091708b3084f07eb07bc078e07600732070406ee06d806c206ac064805e40580051c04ed0489045a042b03fd03cf03a1038b0375034702e3027f021b01b7015300ef008b005d002e0000) else (0x3c81c40d2065f20690338127881a40ce049f2071034819ec2155b08536c2149b08506c2111b0038010006102f01600a0020b0038010006102e01600a0020af03780fc06002f81680ac04edf03f817c09fbe07f02f815ff817c0ae01ffe05f02b813f7c0fe05f02dff02f816c0af7c0b6057027ef81fc0c205ffe06102f807ff81840be057dd03e817409bf40ba04d00eee81f40ba055fa05d02a8077740ba055026fd02e815409bba06102e8157081740aa01dfa06102e8157081740aa04ddd02e816c0abf40ba05b02add02d815409b840ba05b02ad601b007803001640ac05400c7902c8124033e40c205900cf90308164093e40b205500cd902a8124033e40b2055024ec81840b2055c205902a8067c81840b2055c205902a8127c81640ae019b20570248067c81640ae049f206102c815fc81640ae055b205702a8127081640ae055ab8556ae141ab03580ec05e02c015c0a4046ab03580ec05e02c015c0a4016ab03580ec05802b814808c016ab03580ec05e02c015c08c016be057029805fb817c0ae053aa8536aa149,0xc620c340c060bd80baa0b940b7e0b680b520b3c0ad80a740a1009e109b209840956092708f908cb089c086e0840081107e307b407860757072906fa06cc069e06700641061305e505b70553052504f704c9049b046d043f041003e203b403860358032a02fc02ce02a002720244022e021801b4015000ec0088005a002c00160000))) else (if page < 6 then (if page < 5 then (0x3e40f206902cfc82040f2069f903c81d40d3f207903b81a7c81dc0d2059f907b81e40efee07703380dfb819c0ae037f703f81dc06ffc0ee05701bff03b819c06ffc0ee07301bfb81e40ee037f207702b80dfc81dc0ce037fe07903b80dfc81dc0e6037ba852ee80f403c01d40e406402a00d3e81d40aa035fa0750328157d40f207502af903a815406bea07d03c81d7e81e40ea035fa07903a8157e81d40e6035fa0750398157c81d40e6055b88586e2155b8853ee214db88526e2141b884dee212fb88446e008003881b80d806802800c2e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40d806802800c3881bc0d2051e206f03681a7c41de071037c081fc0e206ffe06f03380bfbc0e206f017f781c40de04fe206f02780bfbc0fe071037ff03881bc05ffc0e206f027ff03881bc0cfc40de06b017f103781ac09ffc0e206f035f481e40d2049e903881a4093d207903881a7c81c40d2049f20690328127881a40ca049,0xbe60bb70b880b590b2a0afc0acd0a9e0a700a410a1309e509b70988095a092c08fe08d008ba0856082807fa07cb079d076e0740071206e406b606880672065c06460630061a060405ee05d805c2055e04fa0496043203ce03a003720343031402e602b70288025a022b01fd01cf01a101730145011700e800b9008a005c002e0000) else (0xc904c822410b520990448216a4132089043c04102061020c04102071020c081c40c20418082040f20418103c8184083020790388106040fa061020c081f40e20418103e81c40c30207d03c8106040fa079038c081fc0e20418103f81e40830207f03e8106040fe07d038dfc2fb7f0b8dfc2ab7f0a6dfc2837f088df81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f7f03b81bc0bffc0f606f02fff03d81dc0bffc0f6077037df42e37d0abdf429b7d0a4df42837d088df010007d03d01d00d805c01e5f01f808003e81e80e806c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e7d81fc0f603bfb03e81ec077f40f606b02dfd81fc0fa07bfe07d03d80eff81f40f605bfe07d03d81aff81f40f6073bc85c6f2161bc8556f214dbc8526f2141bc84bef2111bc02000f207603a01a00b0038bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038,0xcac0c7d0c4e0c1f0bef0bbf0b900b600b310b020ad30aa40a750a460a1709e809b9098a095b0945092f0919090308ed08d70873080f07ab0747071906eb06bd068f06790663064d06370621060b05a7054304df047b044c041d03ef03c0039203640336030802f202dc02c602b0029a0284026e025801f40190012c00c800640000)) else (if page < 7 then (0xf305d82d4167dc0be05802bc15408e01757829c11e02fbf057829c11fde0af055829ebc1560a7047dc02c01520a60520220051d00b805802a414c0a40147482c4152089e9054829c113cc0b6054029c1440860137302d815c0a7051021804dce0a9053809ea414e087013f382a414e087b7054829c04f6e0a9053821ebc1520a7013f0030014209e04e0240041c20a104c808784142099048f0828413a099e1050827c133bc0be050027c12c08e00f708364142099d805c028013209604a0222e014009904b0250110018d805c028013209604a00636017009904b0250110018d805c02801320960440063601700a004c8250110018d90508264113b209904a806764132095044ec8284132095a104c82541134209904b80676413209704acc825c12a089d605b027812e092043005b5c13209700bcc825c10e017d704c825c10f6e09904b821f5c13e09904bdb827c1320979f04c825c10f6a09904a80575416a09904ada826412a085b504e826412ba00b0050024411c08c044688284122011ae04f024011e08a043003b3c15e08f007e782bc13e08fcf047821c01f9e0af047821f3c13e08f043e7824411e087af048823c10f52099044802724152099044d48264122089,0xe300e010dab0d7c0d4d0d1e0cef0c990c430c140be50b8f0b390b0a0adb0aac0a7d0a4e0a1f09c9099a096b093c090d08b70888083207dc0786073006da06840655062605f705c80599056a053b050c04b604870458042903fa03cb039c036d033e030f02e002b1025b022c01d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x1d60db066832f3c19a0cb025f5833c19a0cbdb0678334197d00d8068032418c0c40446c03401920c60620220091d00d006483181880880247403601920c60620220091d00d8068032418c0880247403601a00c90620220091d20d90648127a41a20c9024f4832418a049e906c832418bd20c90638317641920c7062f303581900c7061021808dae0c7043811f3c18e087023f3833c18e087d7067831c08fae0cf063821f9c1ae0cf063f3832418e087d7064831c10f9e0c9063821f9c19e0c9063e883341920c5d4066032018a0c20420113901980c80628308108044e406a032018a0c20420113901a80cc0628308108044cd062821408bca0cd06282175419a0c5022ea833418a085e506a833418b920c50428117941920c5042ea832418a045d5064831410bca0d50648317341920c5022f283341920c5d5066832418bfc0c005f82e816c0ae01f7f030017e0ba05b027807dfc0c005f82d815c09e01f7f82fc15e09fff05f82ec15fee0b704b80dfdc16e0a701bdb829c12e037f705b82cc06f6e0b304b80dedc1660a701bfa02f01700b50590290129780b805a82c814809401a7a02f01700b50590290069e80bc05c02d414809401a7a82d4166095f205d02d81660a204900cbcc16a0b3019dd82d4166033,0xea50e760e470e180de90d930d3d0ce70c910c3b0be50bb60b870b580b290afa0acb0a750a460a1709e809b9098a095b092c08fd08ce089f0870081a07c4076e071806e906ba068b065c062d05fe05cf05a005710542051304e404b5045f040903b303840355032602f702c80299026a023b01e5018f013900e300b4005e002f0000) else (0x7c83841b2099e106c8324133f20d906a8267641aa0c904cf083641aa099f906c835c133b20d70648267841b20d704cef03601ae0d206302580adec0d806b834818c09602b7b03781b00d706302580adae0c704b815fdc1ae0c704bfb837c1ae097f706b834c12fae0d3063825f7c1ae0d304bfb837c1ae0d3dc06c03541a40c404a0153d01b80d806a8348128054f406c03541a40c404a0153d01b80d806a8310128054f506a83140abba0d50628157c81b40d40698308124052f206d03581a60c2049014b5c1aa0d3029f9835c1aa0d3f007003441980c80480143c41c20d1028f883841a2091e106883240a3c20d10648247c41c20d1064f0834419a051e10688334123e20e10688337841a20cd064f0834419e091f1070834419fa20cf0648247841a20cf064f0834419e0cdd10678334193dc0de068033c1940c60276f034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777037819e0ca063023809d9e0cb063823f841ba0d1066f603701a00cd0650310119d80d0066832818808c0267603701a00cd0650230099d80dc068033418808c0266e833418a04ded06e833418ba20cd0628137b419a0cb062ee83341960c5d1066832c18bd40da066032c18408a02575833c19604b,0xef30ec40e950e660e370e080dd90daa0d7b0d250ccf0c790c4a0c1b0bec0bbd0b8e0b5f0b300ada0a840a2e09d809a9097a092408ce089f0870081a07eb07bc078d075e072f070006d106a206730644061505e605b705880559050304ad0457040103ab0355032602f702a1024b01f5019f01700141011200e300b40085002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x1f20f107481a7e41e20e9054fc83c41d20c9e90728324153f20e907282a7e41d20e5064f883a41ca0c9f907883a41cbd20e706482a7e41d20e7054fc83a41ce0c9f1074839c193f20f1074839fd01d80e807283101480648003841bc0dc06c0340141c20de06e03601a00a00304001c20de06e03601400608003841bc0d806802800c10007083701b00d00500182020e10688287841b20d1030c041c20dd050f083741a20a18083841ba0d1e106e83641a301070837c143c20df06e8286020e106f8376020ff070837ffc1be0cf04fef835c19e05fff06f835c19ffe0df06d833ffc1c20df02fff83841be09fe106f833c0bfc20df067827ffc1c20df067f0837c1ae05fe106f835c13ffe0e106f835f841be0d7067ff83841be0dbe106f836c19fc00dd06d035019809c02e7e03741b40d406602700b9fa0dd0668177741aa0cd02efe83741aa0cdfd07083740bbfa0e106e8277841ba0cd02efe83841ba0cde106e83540bbc20dd06a8277f41c20dd06af083741aa0cde106e836c19bc20dd06d8357e81bc0dc06d834819405af906c82640b3b20c904c8167e41b20c904cf08364132059,0xd290cfa0ccb0c9c0c6d0c3e0c0f0be00bb10b820b530b240af50ac60a700a1909c3096c091508be088e085f082f080007d007a107710742071206e206b306840655062605f705c80599056a053b050c04dd04ae047f0450042103cb03750346031702e802b9028a025b022c01fd01ce019f01700141011200bc008d005e002f0000) else (0x10007c83d01d00d805c01e2020f907481e7e41ea0e903cc041f20f503cc041f20f5074fc83dc1d20798083e41ee0e9f907b83d41d30107c83dc1ebf00f707903981ac0b603b7f03dc1e40e606b02d80edfe0f7073835fe41ee0d703bfc83dc1ae0b7f907b839c1affe0f907b81dffc1f20f705bff83e41ee0d7ff07c83dc1cff20f707982dfe41ee0f306bff83e41ee0f3f5072835416bfa0f505a81d7f41ea0d505afe83d41ca0b5f907a82d40ebf20f506a82d7e41ea0e505afe83e41ea0b5fd07a83cc16bf20f507982d6000f107703b01a00b00384001e20ec0740340160070f107482c40e3e20e906881c7c41d20d1058c041e20e9038f883b41d2071f107783a40e30107883bc1d3de0cf05781bffc1de0af037ff83bc19e06fff077833c15fde0eb06781bffc1de0eb037ff83bc1d60aff1077833c0dffe0f107781bffc1e20ef057ff83c41de0cff1077839c19ffe0f1077839fc41de0eb067fd03b81d80eb06502a80d5f00f007483981c80c80347c03c01d20e607202a00d1e00e907303901900a8034748324152069f907482a40d3f20e906481a7e41d20c9054f883a4192069,0xd290cd20ca20c730c430c130be40bb40b850b550aff0aa90a7a0a4b0a1c09ed09be098f09600931090208d308a408750846081707e807b9078a075b072c06fd06ce0677062005f105c2059305630534050504d504a604770448041903ea03bb038c035d032e02ff02d002a10272024301ed0197014100eb00bc008d005e002f0000)) else (if page < 12 then (0x6fc17dbf01f6e4171b705b6d4069b30596bc15daf0176a4051a705369c04da10506840419900c65c12d9700b6541299500a6441218f04763c01d890446240110007f83f81fa0fc07d83e81f00f707a03c01dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60d906b83501a60d0066032c1940c806383110107f03e01e00e00600202020f10708206020f90708206020f90788386020fd0788386020fd07c8386020ff0788386020ff07c8386020ff07e8386020ff07e83e6000ff07d03d81dc0de03f4001fe0fa07b03b817c07eff07b837c17ffe0f7077837ffc1f60ef05fff83ec1ee07fff07d83dc17ffe0fb07b837ffc1f60f7077c001fa0fa07a03b01b80bc8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cfd07d83b41bb0107f83f41f7fc0fb07903a81b40ba03d7f83ec17607bff07d83ac0f7fa0fb07582effc1fa0fb05dff83f41f60dbff07e83ec1d7fe0fd07d83ce000f907b03d01d00d805c4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f60740360170078,0xf4b0f350f1f0f090ef30edd0ec70eb10e9b0e850e6f0e590e430e2d0e170e010deb0dd50dbf0da90d930d7d0d670d510b590961090a08da08aa087a084a081a07ea07ba078a075a070306ac067d064e061f05f005c105920563050c04b5045e040703b00381035102fb02cc029d026e023f021001e101b2015b010400ad00570000) else (0x3c41aa0910388154023fa0cd04881f409a011f906482440f2049008f883241220710248047841920910308124023aa0c90488154092011c905b8244092037008fe82d412207d01a8047e416a09103c80d4023920b5048812406a011b705a824406e035008fc826412207900c8047dc13209103b8064023ea09904881d4032011f104c82440e2019008f7826412206f00c8047841320910308064023be099048817c032011c904c8244092019008e2826412204500c8046d413209101a80640236609904880cc032011f904c823c0f2019007c02080ff83fbfe07efe83f3fa07cfd83ebf20f8fc81e3ee0f6fa83d3ea074f883c3de0eef481a3c20e0f08183be0deee8373ba05cec8363b2058eb835bae056ea8353aa054e9834ba6052e88343a2050e7833b9e04ee68133960cae5812b920c8e481238e0c6e3811b8a0c4e28113820c0,0xa1609cd0984093b08f208a90860081707ce0785073c06f306aa0661061805cf0586053d04f404ab0462041903d003870370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000))) else (if page < 15 then (if page < 14 then (0x18600bc004581030008000bae017002ea0116028a8014002e8c11716023fd07c83c40fa079038fe83dc1e207d03b81c7f41f20d503e81e40abf20f106a81e40e2055f907883240f2071024fc83bc1920790378127e41c20c903c8184093f20df06481e40be049f906e83240f205d024f8835419207102a8127e419a0c903c8134093f20f106281e40e2045f907882dc0f207101bf8833416e07102680dfe41920b703c812406ffa0f905a81f40f2035fd07882d40fa07101afc83c416a07903880d7f419a0b503e813406bf20cb05a81e4096035d306582d40a604b01afc832416a07902480d7f416e0b503e80dc06bf20b705a81e406e035cd05b82d409a03701afe83e416607d03c80cfe41e20b303c81c4067f60d705981ec0ae033fb06982cc0f6053019fc832416607902480cf5c1920b302b8124067a60c9059814c092033d305a82bc0a6035017fc83c414e079038809fe41e209903c81c4033f20e104c81e40c2019f906682640f204d00cfc83241320790248067c41920990388124033c20c904c8184092019cd064826409a04900cfc831c1320790238067e418a09903c8114033fa0b504c81f406a019f905a82640f203500cfb82d413207701a80674c16a09902980d40339e0b504c813c06a019c905a826409203500cdb82d413203701a80674c16609902980cc033920b304c8124066019f905a825c0f203500bfc82cc12e079019805f7c14e09702f809c02ff20f104881e40e2011,0x10e110cc10aa1088106610441022100d0ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0xd6057015805da80ae02a00bb3815c04e0176602b809802ec8057012005d5c0430176002b808002efe05401f8051f80a803e00a3e01500780147802a00e0028d60540158051a80a802a00a33815004e0146602a0098028c80540120051860a801454010c051800a802000a2b815002e0147e028c0f9f00a303c7c01e0047e00a30387801c0047c00a3030700180047a8054011e70138047980a302664028c09190048011e1808f00146040c0020008eb805c023a805180a2a0050023fc04981f3e0126078f004981c380126060cc049813320126048c3049c9810f00126040a804980a3f011607cfc03e002fe0116078f803c002fc0116070f0038002f80116060e0030002f500a800bce027002f3011604ccc026002f20116048c8024002f0c11716043,0x91c08ed08be088f08600831080f07e007b107820753072406f506c6069706680639061705f505c60597057505530531050f04ed04cb04a9048704650443042103ff03ea03c803a6038403620340031e02fc02da02b802960274025f024a0228020601e401c201a0017e015c013a011800f600d400b20090006e004c002a00150000)) else (if page < 16 then (0x3f81c007e0307e03800f8060f807001e00c1e00e00380183f01ac07c02b7c03580f0056f006b01c00adc00d6030015bf81a807e02a7e03500f8054f806a01e00a9e00d40380153801a806002a6b03500ac054fc06701f009df00ce03c013bc019c0700277003380c004ed6067015809da80ce02a013bf819807e0267e03300f804cf806601e0099e00cc0380133801980600266b03300ac04cd406601500999c0cc0270133f819007e0247e03200f8048f806401e0091e00c80380123801900600246b03200ac048d406401500919c0c802701233019004c0247e030c0f9f00c303c7c01e0087e00c30387801c0087c00c3030700180087ac056021ea01500879c04e021e4030c09190048021ff03000fc040fc06001f0081e00c00380103581800560206a03000a8040ce0600138081980c0026010320180048020618300081800430207f02b80fc02efc05701f005df00ae03c00bbc015c0700177002b80c002e,0xb0a0adb0aac0a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07eb07bc078d075e072f070006d106a206730644061505e605b705880559052a04fb04cc049d046e043f041d03fb03d903b7039503730351032f030d02eb02c902a702780249021a01eb01bc018d015e012f010d00eb00bc008d005e002f0000) else (if page < 17 then (0x7b02d812fd817c0b77c0b604bba05b025cb021c7021fd01e80d7e810407b0407a01d8203d01ac101e80efd80ec057ec076033e2031008c10188047b40db7a03dda00dda03df401bb404b28037d012ed015d600df405758097580bc057d80bc0574a025ca025002ea025002e6023ac0473808ef807c01f7603b9f00fcd0088037a011006c401a0059600bac017e00bd005c7013801e3803c00f3803c00f1c0120078a009002ca009002c3801e1400b0c00b18017811bbf771b6f621ac7f81f807e03e7f03e00fc078fc07c01f00f1fc0f003f01c3f01e007c0387c03c00f0070,0x6fb06da06b9069806770663064f062e060d05ec05cb05aa0589056805470526051104fc04e804d404c104ad049a048704730460044d043a041903f903e403c303a30390037d036a03490334031f02fe02df02c002ac02990288027702560235021501f401d301b3019e018901750162014a0132011a00eb00bc008d005e002f0000) else (0x16a0a5042da82a414b660a3a7051ef827c12f7e09f04bcf825c11fbe0a104fed02e813c09c049022b6c1177608bdb04fdd827e7c1177609d9d045d9824e541279a08d042ce823410b9a091046c8823410b9608bab045c7822f1c14e087c704b821e9c12e087c7047821e9c11e08797047821f1c112087a7044821e5c1120878f044821f1411a085c5044821708144092045021810986087a3043c9821e2c10f86085a3042c982162c10b0e085e6053019fb039814fd81d40e7f40da04de206d026fd03881b7681ac09bec0d602bf606b025ef035812fd81bc0d79c08e027de067023f981cfac0d7ca065ce023,0x761073f071d070806f306d106af068d066b0622060d05f805e305ce05b905a4058f057a05650543052104ff04dd04c804b3049e047c045a0438041603f403d203b0038e036c034a0328030602bd02a80293027e02690254023f022a0215020001df01be019d017c015b013a011900f800d700b6009500740053003e002900140000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x100070836c1b00d00500183e41700a302080f6900c803c81a00ae05002781240114006001fc0fa04101f00c004110048013c09a02f0100046000f1074038419a0b003867027812008f045021809e011f306982cfec1e60b3f707982cfdc1e60d3fb07b83cff41da0cdfd0768397c41da0cdfd07883b7b41d60cdfd07683afec1d60abfb07783af9c18e0a7f7073829fdc1ce0c7ef073829fdc1de0e7f7074839fb41ca0c5ed0748397c81d40e60720308145e60c3eb061f3830fcc1cbd60e5e7072ed834c197a60c3cb061e3830f14187fa0bd05ade82ec16bf60bb059df82ec167e20b1048f882c4153620a9048f882c415f620af048d882bc153d80bc05802a814808ced046f682f6f411bda0b1b1046de82c6c414bda0abab046d882afac15e0abbb05782af9416a0a5,0x95508fe08c2085107ed0796073f06dc06ba0698067606540632061005ee05cc05aa0588056605440522050004de04bc049a047804560434041203c903b4039f038a03750360034b0329031402ff02ea02d502b30291026f024d022b020901e701c501a3018101380123010e00f900e400cf00ba00a50090007b0066004400220000) else (0x10007f83841b00cf06682800c1dc0c705f02bc10e02e8003fc1fa0f9070833416a09e04e0248115a60c705b027812e09200b7d82d81660a204900cbd01b80d806a833419209402a7903981c80cf066832c1840a2f00570240100071036014009e0300178098040011ec06e033c19a0c40460132200cf048023c10e050018008002200cf781fc0e3e80bc05c02d413208501a7c83d41cc0cf066832c1840b50517740fa055f405c02d412808d01a5801c008003081540a004d0248082000f107703a01a0070e106b834019e0ca047013808f4c064831410a06c02e01540a004d00652819a06a02d013809a04b021002be41ea0ea073030816a0a2b082400a003001000440180088003fc1d60de06782f813c09c04902280fd4c072832418a06c02e014009a00cfd07d83ac13c09c049022a000fd07b83d01e60b805a81f0069ac0c803b01780b0057028012408c04400b0022220c803401600a00490230022920d603b01780b0057023005bb817c0af053023805d0007f83e41e80d806b82e00f1b40af05582781380920457a02e016a0b204a00d3081440990490244114089d805c028013e099044021c0310007f83c41d60de05f027813809204501fa980e806c032418c08803601700aa05002681200190007c83c81e20ea07303601840b805a82880f1e00e8070036019c0c906302401100500246483081440990490228113ec0de06c035c19e0c205a828814209904a8248114056d806b82e0140099048821c031b00d706102e016a0a2050026412408a0440063fc1800bf02000fc06f7906a01d00b805802a81100296007002000c20550280134040019b883f810007f03d01d80dc03ebc03e010007903a01cc0b003801bc001fe0fa06f02f815e07e037ff83f41f609e04e0248115f40be05e02ec1640aae406a033018a0c2042015409b7e07f02000fe076038817809e03eb803c010007f03881ac0a0030b0038010006102f01540a0020bf03f810007f03d01780ae03e01bdf81fc0e106f833c10007f03b01b807d7e07f037c10007f03b01b809e03ee805c02c0146028fd07c82f01700a301a5c41fc08003f81e80dc05e01f7702c015e0aa053023809e011007fe83841ba0ba04f02481157c07e02000fa06c02e0154078035,0x19bd195919101885182f17e617831720167c162615a81585152f14bf149c145313e21398133512b7124611f0118c11011090103a0fc90f320ece0e6a0e210dbd0d670d1e0cc80c650bda0b350a9d0a1309bd090c08a9081207c9076506f40690061f05bb0565051c04b9044803e40380030f0291022001e4019b013700c700710000)) else (if page < 21 then (0x3a01700b705782a41480288003e41e20cd06482c00e1fe0f107603a01c20b005781c2aa0c802c01400920460220022980cc02e014009a04a02274307901ca000ff07c83841b80d70500183f41f20bc05c02d4146094f907882e0146028f806002000f207603a016008203e01e00e0061700a905302200f2071034ff83f41f40f907602f016a07cfd07982f016e0b505480d3f41e80eb07082f00f807bfd07d03d01d80e105e01f3a01700a905302200510007f83841b80d705002640c17c07e01f40f206c02e01540834c06601b00b804d02481100230007e83841b00cd06482800c1fe0e106f82e81380920457c83c41dc0e8070833c0e10007883b81d80e80708334161d00c205c02bc1520a204902281100288003f41f40e106682f00f9d80e106d834019e0cd0460132000fd07d03d01b807cde05f028013e09604776839c1700a904400a3c016a0b004c82200f20700348127a016a0b00548264110028d805a82801320960440062980cc03601840b605002781340197007801e40e206c0280124082030d606401e40b2019f906482d41520a604400a3801a20c004001840b805802080f0070020008f0030010006102e01600a004101e00e00600208803841a20c9018008002200c00468030c0fa05d02afa036018609402a50018008002080f8070020a603f41c20dd066030c0d805002480330c1520a701b809fb81bc0c3047013a000de06c03401860a00304b822810803700be3029812c08e044021ffc1f20f704f025c12408600b66027012008d0450212000fd07d03e41d80bc05a81f2000ff07c839c1b00c905c01e2900c8034015c0a00490220023841ba0d505d027812408af907b03d01e20d805c01e2f80fc04001f40f407402e7e83ec13c09c04902280f7f20e1066830016a07c02043c0e406a0330190084022be03f010007d03d01b00aa03cee075834019e0cd063023809d840a9051026412408a044c001fe0e106c033414006002fc001c20de06c0334140060,0x16ba1664160d15aa154614ef14ca1466141013d4133d12e71284122e11d81182113910d51071100d0fa90f530efd0e990e1c0dc50d620d180ccf0c860c160bc00b6a0af90a880a4c09f6095f08c80857081b07df0788070a06ce0692063b05ff05b60553050a04a6044203de0388033202db0285022f01d80174011100bb00570000) else (0x1bb0d8bb68d67ac8d17a28cc7988c77980c73978c6f8e8c278e0c238d8c1f848baf840bab838ba7dac1f0078de06d03601ae0d4063030812c09202b014b001200800368140082038010004401140060010407c03701a80c0041a80ce057015002200fec06e033418608c0267083701ae0cf0668280132060e106e035c1aa0cf06682800c1b80d006181335c19e0a604b0238110087bf03f810007f03d01b80bc0379702b80dc03701800bc05400ee106e03601ae0cf06682800c17c07e02000fe07d03a016c0abfc0f007483841ae0cd06302b811c0700275e02e016a0a404a01f40f2075b805802a414808703c81c40d3fe0ef06401c40de048ff077038419e0cd063023809d900a9053812006e027a403200d005802a8140092011002d501a807d03a01600aa04d0248053e01e008003c81d00e206c03401600a003801853019807d03601540a004d0248033fc1ec0e106c035c18c09602b7e03300fa07903601540a004d0220104019e00cc03e81b6e00f003e81e40e20500248104061d00b80548234110028e9066032018a0c20420134093c80cc06403141840840268126f00f804001f40f206802a81240714c06601f40d805502681240234c06601b00b80550268124023f20f405e02d415209401a7c83a019e0cd06483081440990490228091dc0ed057829811c02eff07c83841b80d8068033c0c1f20c905a82c01520880145c01e008003e81c40d00500187f83c41c20dc06b8280132060b803c010007103601a0092030008fa02f016a0a904c825006940060020008203c01c0064023ac0d13f00c004001fc0f207402c010407c03c01c00dc0614c06601b00a0043008ff83841b80d806802800c10007883a01a00bd0387f83e41c20de06c0340140060a0030010004101f00f0060019,0x14791461144914311419140113e913d113b913a11389137113591341131c1292121511b11168111f10bc1059102a0fd40f700f0c0ea90e450dbb0d580cf50cac0c490c000b8f0b1e0a870a1609b3092908fa0889084007dd077a070906a5064105eb0561051804b5045f03fb0398032702d1026d025501b10167011100c700640000))) else (if page < 24 then (if page < 23 then (0x7903c41d40e906483081450007e83b01aa0c505e01f00ab7e07f02000fe0790370178082037ec06282f01600aa042d00180080036810407c0380187e83d41d40e6072030816a0a28003f41e80ec07003501980bc04e01f00b9d00d5068032418c0880247f83f41e80f105e027813809204501f3f81de0e506702b80ddf20bc05a82a412807d03a8157e01500710348126000f907403841aa0b805a81e2980d406602a00fa06c02480a00239c0cc05701c40de04ca381c80d406603201080451703901a80cc064021008afa0f203d01d80e807302900ca820f203d01d80e807302900ca820e403a01b00d00650220092e20e403a01b00d00650220092aa0da03d01780b805b029012a8206c01e00c005402400650413c05e01f008003e01600750413805c01e008003a0140065f410c046013005801c008003c4410c046013005801c008003d2410c046013005801c008003df41080440120050018008002d341080440120050018008002c441080440120050018008002d241080440120050018008002d041080440120050018008002cbc1080440120050018008002de41080440120050018008002dfc1080440120050018008002d841080440120050018008002dc41080440120050018008002dd62d5828813c02200f5d42d4828813c02200f5d22d3828813c02200f5d02d38288045748b5209e00f5aa2c082700396a0afe09c00e5a62be82700395501140840050012aa022810c00a003552045002b8183a81cc0e403501980c9d08e060e607201980c9848baa0ae0176102e982a0051838ba20a801468a32f83201840480216610640308090042d14661061010b44197c184042d160ce02770237683800c1bbc1c0060ddc6c506d016b6d83680b5acc1a8054,0x141713c1135d12ec12a3123f11dc115110fb107e10350fd20f960f320ec10e780e210dca0d660d020c9e0c3a0bd60b7f0b1b0ab70a5309ef098b092708c3085f07fb0797073306cf066b060705a30557050b04bf048d045b042903f703c503860347032202c9027d024b021901e7019b015c012a00f800d300a1007c004a00250000) else (0x4001fa0ec06a83341780b503e66832416a09904402171b83681840ba02d0108075fc0ef06002000fe07602f010407002f0107f83b01d60cf06682a813c09c049022bfc1d80eb067833415409e04e024811406abc03f41f00f505a82000f207602c00e3a01aa0d006683241320880246a834019a0c90630264110048f806002000f2074034016008203c01c00c0041fc0c005702000fe07602f013c08202f010003b0015c080037010407c03801800bc04c0200077c836016a0a004c822010a018fd07c82d413208501a6c03501a00cc064830811e088043815409a048ba057d05102781380228003fc1c20dc06c034014009ff907903c41d40e9061028b1016a099048822010bfe0fa07603ac1940af0357f83f41f20f707a03081780a204f027012408a03e7c83601aa0b504c82581100188003fc1f40f607582bc0fc03fff07e83e41e80ec05e027813809204501f3801980c003c81840aa05002681100820380107e83e41e20e806802c00e1b00b804c824c110018d5064829013208c04402175c1920b804c825011008700c7f83f41ea0f1077830816a0a203e5302800cc06002000b805002681100820380107f83c41d80e806802c00e1fc0c004001fc0f206e02f01040700370107f83f41e20ef07303901840b505101f35c1a80d00660324184099044021c0aa04d0245041fc08003f81d80dc05e01f4b815c03e01800bc04c0250077f02b808203f01bff03e01cc0de06c035c18c0b604b01d80adc00c004001840bc05c02c010407c0380107f03b814c08e02080fc06f7807c02000f2068030815c070037e806c033c192091044021c0916007002000f206102b814009e020b0038010007903081540a004d0104001fe0fd07a035417409e04e024811407cff07e83ec1cc0e4061028a000f107603a01920910387f83e41ee0ea0720308145bc0be050027c132091043eb032016c0970478218091880a404a0230110085ff07903c41de0e4061028bd01da0bc05c02d4128034e606302d815c0a8051025811c08804380dc05fea0d4066031418408402a8137a605702aff82c015e0aa053023805dfe0d806b834818c09602b7f83f41e80ec06e02f00f9f703c815fe016c08003c81d80e805801f00e006e02600b7f83f41e80ec07003681a80cc05e02700f805ca0030010004101f00e0060025,0x1a8f1a2b19e2198918ff188217f8177a171716b4161d158614ef148c144313ac136012fc12a6125d120711631100109c10120f7b0f250edc0e860e230db30d1b0cc50c3b0bbe0b270ac30a5f0a230999090f08b9084807e5077407030678062205cb0575051f04c90480042a03d4033d02da02b70261020b01b5019200fb00640000)) else (if page < 25 then (0x52019006802b81540a004f0268127101620940440217841aa0cd064831813208802470834019e0cd05e82d413c09c049023011404c8003c41d80e106782bc0e1f20c906102f41700a90510248114028aa811004802280a0030017808002200a0045f01f808003e81d00d805b01e6c03081700a705102801320960490228031c0c0fa07b0330190077550220090045014009e0300100044014008b805802a414808f04380a2000f1076039c1a00b00385f81fc07f03d01e40dc04101bd54045002800c004cc054829c098037013fc83c81d40e906102a4145fe0e105f028013e096047007bbc16c0a7051023c10c026d104f023c10c04f008f7037819e0cd063023809d7007801f40e20680308140061b00c505c028013208500c5c01e008003881b80d0050e0607203501980c9fe0f907883a01b00d705c01e3801980c003c81840aa05002681240820380104001fa0f4076036c17807cc6c5d38802400a00200088038011f20dc06a831016a09902a5301a20c503081540a004d01efc82e016a0b104a01f40ea055be03f01f20b805a82c412808003e81b00b805501e5b02000ec04101f00f007003701900c004c0209b03dc16c07f01c00dc05e02600b6630615c02801320930440062f80f907a82d410007d0360170079fe0f907883a01b00b805b81e2000ff07c83c41de0e807203601840b805a828bd81e00de064826410e07002b7d03b81d80eb06502ec0d5e40f107683981840a2ff07c83c41d00d005781c3e41e80bc05a826410a034bf03f810007f03701780ae04101bfc83601aa0b50500264110018f107781fc0dfd00d0066832418c0880240117fc1e20e8070834019e070c720c202d0108075e20e806c033c1920880438123660f305aea829013208c044021408bb00d505a82a41320960440063601aa0b705a826411008700c5f81fc08003f81d80dc05702780faf00f804001e40e806802b80e3541920b5048822010b700b505902500fa07903ad3019806c02e013c09a0440066102cc1140860426c02dc16a09904a022010e018,0x177f170e16d2166f15d815811504147714131389133d12b0125a1203119f1160111710c1105e10080fbf0f690f050eaf0e580e190db60d1f0cc80cb00c590c030b9f0b3c0a970a00098f0977092e08bd085a07c2075f070906c0066a061405a30540051104ae0458041903b60393033d02da0277020601a201590103009f00630000) else (if page < 26 then (0x7f83e41d00e106c02e016e078bc03e0100079034015c07003700cff83b81760b0057823805ddc0be05e82bc11c02eff07e83841bc0d806803340c17807c02000fa07903b015c0aa038aa8110048022809e049018008002200aaa808a0248044014009ee07682f815e08e0176b02d812e092047815c06f4c06601b00c20550268124023f00c004001fc0f207402c010406e020b705a82bc15208801444012004d02480c004001100450415c090037014009e03e01800bc040011d506482c4128088042fa03701b00d506682d410a054f0054829c0e0037013fe83e81e80dc05881f2800c0040018408203e01e00475c1a00cf06483101840a204c82481140488802400c204902080c002200c0047803a40f2070034fa83a81cc0d506102d4145978b4e0a201d008803dc0c1e0070b803c010007f03881a00c204fe106e035417809d04c8232000e106e036019e0a00307c03c010007903b01c40d806802c0140070030aa811006782bc11e08a02801240400110057403601ae0d506803241840a204c82481140488003c41dc0ec06482c00e1ae0d505c02dc14009904a0063e41b80d506102e016a0a2050026412408a02a0063a01ae0d006683241840a204c82481140489702b80fe07101d80c005e026a802d00e805001e00e57f05400a35419a0a404c82301100858003f41d80e106a82d40f97c07e02a01000740360170078028f107482a00d2028f907a03841b80d506202500a9e20e905401e40d2028f606f03601ae0c205c028814009904b024811405600c6603200d806802e01600a004d024804400b4d04a811006a00c0040017d41aa0a803a80a3a41920a803881a4051ae0c905c02d414009904380635c1920c205c02d41440a004c82481140189702b80e204f01f00c005e02a008d8010007f03081700ae055028008220061028013c0820300178044018008fc07c02000fa07903b01d00d806802e0160079f20f10680324188099044012354148094046022010a0458802400a0049018008002200597044015c09002800f806002f013008002200e8003f41f20f406e03601840bc05c02a414407c03c7a83501a60c2049016c0ab3605b01fc0ae03e01c00dc04c019f0060024010007103401400820380180080022008,0x19b7195418e3188d184417e1177016f016a4165b160515a1152414db147713ec13a3134012f712ae124a11c0114f111310bd1071104c0fe80f920f3b0ea40e170d800d290cc60c220b980b340aeb0ac60a700a1909a8096c090908c0080f0785072e06f206a9064605bc054b04da045c03c50362030c02a80210016b011500a40000) else (0x15c071028013c07c03001780980400110060022800c0040010406e0350180082900c803401840aa050024804400b0007e83d01aa0cd05e01f3c01d80e006e03341900c404802300a004cfe06a82c40fd4103781b0078030017809001e00ce8070836019e0c9044021c091e20e806c035419a0c9043812220090026812406002f008801ff81aa0b505881fbf816207e00c8026f00f804001e40d005702480e006f550220090045013c0600200088030014008e106a83341920b10265c01e0079038813409204101870837c19e0ba04e02481151007f02400fc05001800bc040008ed4703fd07c83841b00cf06682800c19808403601700a004d022009002800c0040016000f907a03601ae0b704c81e3fc1fa0f907603981c80c205a82880f9b00d506783341920c60440123fc1f20d806b833c18c09602b52019006802c0140092044003d801c008003c81840ae04f0100046900c8034016009a0490088017c01b00b8050025811007000c7403841ae0d0064822010e048f507802d40f20750384001c20d806782800fa05d02ad54045006402200a004fe83e41d80e106e02f016a07cb0038010006102d81600a0020cc05a706d828807402200f7083341600a00488238111aa0b8050026412c08800c7e83e81e80d506682f00f99a0c906102d4144099049022810b0007f83f41f20e606e03081780a203e6203081520a204c825012408c04502177715fc1840a2021008b3016a41740a204f008aaa04401e009004781c00600200060022000f607a03c01b00a903c01c3fc1e00e105082640e1700af05482901100870147f83b01d60cf06682ec13c09c049022b3012006c02e013c09a0440178080023b00d505c02d41600a905202641100870140062800c002080dc06a0300178082900c803401540a00490230023e41920c205782a41440990490228051fe0fb07a83981c80c2051027813809204544415c06e01f00c005e02600744012004f02680c0040011003f7839c1700a904400a3f41e40ed0730308145fa0fa07283841780b503e4001fe0fa07b037815e07ea003000fa07902080e0060020d805c026412c08802a805400b4806401e40d00550280124022005,0x18f9186217fe178d173616ac167d160c15a9154614e214a6146a13f9136c132312bf126911f811e0117d10e6108210050fa20f3f0edb0e6a0e060da30d400cf70c930c470be40b800b270ad10a7b0a2509b5093708ba086e082207a2073e06f5069f062205a5050e04aa044603c9033f02db0277022e01e5018f013800d400710000))))) else (if page < 32 then (if page < 29 then (if page < 28 then (0x3e41ee0f506c03501980c9063030811008402a8134091e009003881a00a004f02680bc0400118003e41d00d505a82640f13605b01e40ae03e01c00dc064016ff07e83c41d00af0387f83f41e20c905802bc0e1fa0dd0308176020fd07c03d01e00ec07003701800bc04001f3c01c008003881a00c205802a8134060020ff07c83d01d00d805c01e3f41aa0b5054826406971060020008203701a80c0041c20d505c02d41400990440062920d402e01600aa0520220053f41f20e106a82d413207c01a7f83f41f20f107303901840b505101f31c16c0ae053828804d1102c00e004001900b0050011aa0c90548264118088042fe83c41c20d505a81f2000fd07a037016207cf8060024010007903a01a00b005002080e00400110047483501900c506102100aa049f806002000f206802c01540820350180083e018008003f81e40d005802080dc0410007c83d01b00c905a82a40f17007802000e20680308134061fe0fd07c83c81cc0e406102d414407cb883300d805c028013408800cfd070834019a0c4046013220061024810406001100700300119006802c01400920440120050018008002c401a00b00500230110050018008002200c0047e83e41c20cd06482800c17007802000e206802780bc023c20d706102e016a0a2050026412408a0440062e00e906482a4100071026804777169c1840a202d010807402200f4401200710268080022008d406601f40f207102c01540a004d0220050019b00b8050026412808700c7f03e414208703f7f03c01cc0de068033c19a0c605702380e204e017f603a41b80cd06482300980498003e41e80f106a8324170078f207883bc1c80cf043d2019005802b814009e04902200233012006c02e014009a044018008002200c0047b03841b00d7067831812c056a603300fa07102a814009a0440067f03e41c20cd05a81f80f9fa0f9070833416a07cd806783341920c4044021c091f20d806a831c16a099044021c0310007e83e81f20ec05a81f3e41e20e106483181100489702b80dc04f01f00c005e026008dc01e008003881b00a004f017ec035416a0a9053826411008700c500180079038810406a0300104001fa0fa07c83841aa07cfd07d83e41d20a904f027010ffa0f907603841b80b503e4441e00c004001c40d0061028010407c011,0x1a6e19bd194018e91878182f17d917aa17121688163215e91585152214be145b13de1395133112db129212481197113410aa102d0fc90f650ee80e840e2e0dbd0d330c9b0c450be10b4a0ae60a730a1c0985092f08f3084f07ec0788073f06ce063705d40563050d04c4046103f1039a034402d3026f01ff019b014400e1008b0000) else (0x4001fe0fd07603981b80c205e02d414407cc804801a00b005502681240600200088022000ff07e83c41de0ec07483401920c205a82c014407c0386402400d005802a814009a049018004401c008be03f01c20dd06682000fa07403600f2f810007c83a01b00b805a82000fa078036017007910048014009e0300178044018008aa83e41ea0b504001f40d805c01e6602400fa05502681240600200088022220cc03e815409a049008c001fe0f907883a01b00c205c02d41600a203c01c2000f906c03541700b705a826411007801a0062e20e403e81b00d006502a81240497c07e035410007d036015408a03ce106e833417409e04e02481155406a01f40f205802a8134092014f0064830013208003881a009204101c006402300070835c1aa0d0067832413209604401800ac048f807802000fa07903881a00b005502800e0061f00f00748320150068b8044012008003881b80d00500180080022008be03f00fa07902a8134083fe0fd07083781b00d50500182fe0d603b01780b0057029005a900c803401600aa04d02480440110007f83d81dc0de057810407e037ff07c83a01c20d805b82a40f14006002000820370178080033ac0d403b01d00b005702a814808c04400b0053e01e00c004001e40e807103401600a004101f00e0061e00c004001f40e2068024810407c0380180046e00f004001c40dc04d0180046c00e006e82000c205802a81400414006001f40e204101f00e0061fa0f907403841b00b805a81e3f81800ae04001fc0ec057027810405e020008dc415c090037014007c030017804401c008ff07c83841b00cf06682800c17007801fc0f207103601a006002fa482400a00300088038018008ff07883841b00cf0500182f008003c81d80e806802b81540717007802000e206802680c0023b00b804c82501100410108046980cc06281f40e205502801340190007f83841b00cf06482800c1400600200082037018008001bc0c0fe07d03d81980c971060020008203c01b80c0041fe0fd07c83601920b505481e3d01d80e807283341920a40325c418008002080f8070020ff07e838419e0cd0500183c018008003881b00d004902080f807803801800475019806c02e01600aa05202801340880140067a03701b009302a78030015c08003881b80a004101f00bc04c020f005702000e206e02800f807a02f0137c83541780b50520264069f20d505a82c8132034fd07a81e40eb40060020008203c01b80c00414d06401a00ae0500248110011fe0fd07c83dc1cc0e406102d414407c,0x1d0f1c841bfa1b3b1aa41a2619811910189f182217cb1726168e161d15ac154914d81441139c130512bc122411cd116a1106109510240fc10f5d0ec60e150d7e0d1a0ca90c450be20b4b0ac00a5d09ec0988093208c1085d07fa0789072506c10675061105ae054b04f4049e03fa036303270290021301bd0174014500e1007d0000)) else (if page < 30 then (0xf006002000fa07903881a00a004101c00c0041800b504c822010a07102881000236a0ae04c822010a04c02400bb601700a004c824c031fc09204501f8092011004f8030010007f03881a00a004101c00bc041e00c004001fc0fa071034014008203e0180083c018008003f81f40e206802080c005e020880384142099026812406001100457f07f01fbc81d40e906483081520a2f006c03201700b5054028013208a04202000f206802480c00500180088023b81bc0cd06302a011c04e0144401c20c0050826412408a028012408003001780466411204801454016808203d014007aa80d403a01700b005702a813408403a0110078038014005001abe154c1255f8aaa092a5816807401e00e002a6605a01d007803800a8b816807401e00e002a1e05a01d007803800a84816807401e00e002b901a80cc06402d010807402200f00700156808403a011007803800a0030013901a80cc064021008801400600257c084022005001800959021008801400600252c084022005001800947021008801400600243c084022005001800960012408a043021001400600244012008402801100600140090030013ec0fe07b03901980c804201d008803c01c0055a02100e805e02200e004401e00a0027f03e81ec0cc064021008803c01c00552019008e03401600a004e026812408402e011007801e00a00445812c05600f006002e0069902c80e403a01a00cc045aa0cd05a8264110085afe0c004f0103b01b80d0066822410a04caa80ee05f02bc11408902780b802200f0057703781a00cf045813ba01c20d806683241840b5051026412e0920450123fc1600af055025c10e02ebe05301f80cc04902000fa06c028010807803a011007803800c00500180095fc19804cbe05301f80cc04001f40d805b028013407800cff07083601aa0cd06482800c1f80f806e82000fa07903601a00aa04902080e3fc1c20af050027c12c01e007fc83d81e20ea07303601840b805a82880f14c074036019e0c906202200d805c02a814009a0480064001fe0fa07c83b81d40e406f030814407ef906a82dc16a099044021c03161078030010007103401400820380180083e41aa0b50500264110018f906a82f016a0a404c81e40330007e83d01d80bc03e01840bbae0d505c02641280880438063f41f40f406e033417807c8003fc1f20f107783a01b00c205c02d4144078,0x1b301a991a2919c6197d1927189d1806177c170b16e61690159e153b14961467141e1352132d130812be1274122a11e01196110d109e102f0fe50f9b0f510f070ebd0e570dda0d430cc70c4b0b7f0b280ad10a880a560a000973092a08860830073d07180680061d05860523049903e7035c02f9026e021801b5015100ee00980000) else (if page < 31 then (0x3c0190061028804780120080030815409a0490208044011d80bc0580290117980920450210098004f807802000fa07903b01c40d005802a81400611004802200a004802100c0050022010006002200e005001abf052019009204502100d005802a814009201100557e049022810800a0027c030010007d03c81a00aa0410180080033f00f006002000f207403881a00b005002080e0060020f106482d41520990147f83d81b00d7067832412c056fd81fc0fb800860420103f010c08403e6e03501a00c8051024810c0840267802e016e0a904402100f206902480a38010c08403078032010007103401600aa04d0248044011a80860420153581900c7061029c10c057024d7025c12008f045021805e011fd05e02e016a09904281e40ea055f006401e40e206802c01340920410088016e20c8034016009a0490088017c019008003881a00b0055028012408803000a0044018008002eb02b809e04902380baf00f806b02f01700b5054029012808003e81e40d003801444019e08f04380c00400110060022aa03c018009004502000e206e028013c0820380100044014008e806c02a01100870388144090028008c401a00a8050024411808802800c00500200088030010007fa07703ac1b80d00678334099dc0de068033c18c0ae04f0240114086027003a2c032011004fc03a415207803881a7e81ec0d4066032016808402200f007001400600278030015c08003f81c40a00410178098041800ae048020008203e01c00bc04c0200088038011e009004001c40d004d01000440115fc1e00c205101c3811b141b405afc060027010808003f81f40e8066032015408804202080bc04402000a004401e00a0040017c012008003881b009e030017808002200cfe06002b815008003b015c09e0280100046fa0fe06002000fe07d03b01b80cc06402b810808203e0110044015d00d80618220091e008604201c2200900388134060020008803ae00f004001fc0e204d01800bc023b00d006482e0152092045022010806902400a3dc1e60b805a8250069f80c803e81e40d005502681240820110047e03e01ba0a804001fc0d005702a80a003c01cf106e03401880a8046013005190090034016009a0490180080022008002ef03601ae0c304b015aa00fe07d03d816805001e00e50413807d02a80f004001d00a0033b81c20d7068032415008e02700a35815c05a02b010807401c008803c009a80ae02d015008403a00e004401e004be03f01c20dd066822c0f206c020df01f80e106e833411408604201e40d8041,0x1d1e1ce21c651c291be01b491a8a19e31997190d185c181317b0178d175e172f16bf164216131589155a14f714941424139a1336126b1222116310f210240fa70ee80e850dee0dbf0d760cd30c490ba50b350af60ac4099e0914088a07b10775074606e2067105da059105070470040d0383033a02d7026601f6017900fc008b0000) else (0x8003d01c20dc06d83601aa0d004c82500c00548803c41c209904402140a00300100044018008aa04001fa0fa07603841a80bc03c815409a04900a5e02d415209904a01e40ea0558003f41e20e106c0334140060d603901a80cc06402b010800c004ae043021005dd80d0066831011604c8003841bc0d004c81f40c005d02ae6031016a09904402140fa05502681240600200088023841700b5054826412c0880428062000ec070836c1a00cd04c82300c004cec068033418608c0266603200fa06c03401600aa04d02480440115406a02d413209503e81d00b00550268126000e106f03701a0099030548264112023f00570240100071028013c05e02601000473115541840c005102701240420200088039e00e006a830016a0a904c821810807903881a00c20500268104060020ec06e033419208b02667021810804ef004802000e2068028013c05e02000880230015209904a02140aa0490228103c018009004001e40e20490208064023c20db067833416204cf004802000e2068028013c06002f0088030011e00e105c0284132096048022010808003881a00aa0490180044010005e1064030014209904502100f2071034015408002f008e0027812408a0420100014004b803f01e00ce04001e40e2068024810405e011c804801e40d0055028012406002000880165c0ae038813c07c03b01800bc023750b520ce057028813c02e011004401fe00e106e833410c08404001e40e206802a8140082030f0064830013208003c81c40d00490208064023f80d404201f40f205c02c015408804100a003001000592045821000c004e106c030c11004c0247c0218108078fe04302100fd0007083601a00a004c82440c005d00c8047fc1f60f807a83981c80d406102880e94d0780300120080038813408203801780800234c064831410a07102e015409a011aa80c0057024011408003c810407c02f0130080032011007002b841b40ba050826412408afc07803381980ae049024011408404001c40980300100047b817c0a8053023805c028d406001f40f206102a811008203e01800800296106482d4132088042814008a03001000440180078802400a00300100044018007e006603000f206102a814009a04101c008000bfe0fd07c03c01d80e006002f010007903881a00c205502801040700300107f83f41d80bc03c81d40c205d02aff83f41e80ec05e01840ba055cc0430210099e00c805c02dc1520a204402100f206901478030016a09904001c40d005002080e006a0300100064022008ff07d03ac1b80cf0668324099dc0e906f033c19a0ca064831409de009004402000e2068028013c09004201800bc050022010006002200a0035841e00c004802000e2068028010405e020008ff837c0c205f,0x1f801ee81e501dab1d481ce41c741c451bfc1b8b1ada1a6a19ec19a31919188e18371808177e16f1160c15c31594150a149a141d13d4133d125811a7114410ac10220fb10f310e800de90d380cfc0cb30c840c550bca0b4d0ab50a44097609200862080c077506d0066c05d504e30473041003e10357028c022901b900c7002f0000)))) else (if page < 34 then (if page < 33 then (0xbe05301f20f507483981900b5051022c10c08404001f40d804901e0047f41da0860420133e41e00c004c82000f20710248104032011a6033010c08403e81b00aa049008d382000ff070836019a0a004302100e206002b812405e011b882b8124090045021810807f03e81ec0dc050024810807c03000f0070022004e106682d413a099f907882d415209904400a29a0f907a82d410007d036015409a03ca403200d005702a8140092011002c401fc0f0060024812008a04001c40d8050024810407802f0100047e41e20b5054821c0514806401a00ae05502481180100058003e41e00ec07303841a80c906002f01700b705a82b81520a204c823011008604201f40a20480208098040011f9070833416a0b104302100f9c20d805a826412c08802080840230007e83e41d80e9070833c19a0bc05a82a41320870307c83b01c20cd06402f016a07c0247a03a01840b805a82901280920450218108028f9070835419a0c405a82640a914086042010fd81c20d806b833c12c056023d520430212e20ae049024011408604201b80b4050024810807c03a01800780380110027f03e81ec08403a011007803800a0030013c018008003f81c40d805002080f006002f010640218108048fd06a82e016a08501a7083241700b5054026410a07d03c81540920410140046000f807083541800b805a82a013208503e01240500118003b01c20d505a82a00f8028b803c015007d03c814009204101800a2000f1076032418a0910248046000f807883b01a00c806282c01500790380126000f807083501800b805b82d415009904281f00c00490140046000f807883b01c20c805402400e00550268124082028008801e2010007883b01c20a804801c009a04901800a0022007e006a024010007403081700b005502800c0040011002c001f00f107603401600a803c81a4093e40f107203781a00c6054023810e04e0147803801a80c0048023811007903901c40c806102e015409a044021010405002200f004401800a0037e033015007d03c815409204402080a002200cf405e02e016a0a404c80d002b9c0a801780a002200fef06f832c15004e0144001f00f107603901c20dc06a034019a0c805402100e004c02200a2220cc04201700aa04d0248050022008002fe83c41ca0cc06403101700b505402640f205c02c0124088034014004400ba808403c81700b005502200d4018008002c001fa0fb07883841b80d106402d41620a805002640f206002c014009204402080a002200cce054015c0920470144001f60f207883b01d00e4070837019a0c4061022810e070026c001fa0f107083241700a8050026412c08402a8124082028008c001e20e106e033c19a0c405402640e006002600a2000f1076037c1a00cf06582c00e1980a804801f40aa04901800a0040011d605401e40b205501457024010007103601a009e0300178098040011e106f835c15004e0146002b810007f0278104078030017809804000ea683000fa07902080e006002088038414209902800c002200c0047003601800b804c824c12002000c6b0218108056,0x234822622226219c212b206c1f6c1f301eda1e5c1deb1d121cc91c581af01a8d1a1d196b18fb1864180117d2176f174a165715ce1537150814bf140e135c12f8127a1216117e10b20fe60f340e830e050d7b0c3b0ba40b410af80aaf09d6094b085907cf06a8065f059304c7042203b1033402eb0254020b01740110009f002f0000) else (0x17107e03e41c20cc05c02d41500a004f026410007d036014009203c01400780380180088032f80fc07c838419a0b5054027813208504001fc0fa06c01e00a003c01cc720c203f81f40f6042b804401f80f907803a01c20c806202e016e0b50540280132090046021410007d024810405001e00e0060022008fc06b02000fa07a03b01cc0d805702a812408c03c00b7e032010007f03e81b00cc06402b81540a004d024810807802200e004401e00a004001ff019008003f81f40d806603201600aa050024811008403c011007002200f005002000f5502200e106782bc13208a04402140a0049018008002200c0055a82a013208804281c40a2028008dc01f20f007403841800b805b82a013208804382000fa049014008002200ca6033015007d03881540a00440140033d01760b805b82d4148094f907083341880b505402640a8028a6033015007d03881540a00280060017f41f20e9070832416a0a804c81c40a2028008fc83841700b705a82a013208103e0104050011aa80c805a826412a08a03401600a0049022009001800a0047e83e41e00e106103001700b705a829014409904a024811408804001f00e204d02080d40234107802000e206802680c0023c00c804001a00c205c02a8124040011002f8032010007103401840aa0490180050022008002c001e20e106c033c1740a004e0248114060a802e815409a03a0140078039fc0f00700204083f20e705c02dc1520880147b82d815c0a7051021804d7c07f83f01f20f5076039819e0cd05a82a810a08003e81b0079fc0f006a030015c08003881500a00410130083fc1fa0f907b03a01700b503c700330100071030815409a0490100047e41d00e006002e016e0b5054826410a08003e01c0050020008fc83d01d00e006483001700b705a82a413208504001c0050011f907483801800b805b82d41520990428200050011f007003000e0021008ff83f41f20f606c02e016a09904281f6200b504c8140092035018008003201100644016a09902800d406002000c8044018008a483c010007103401240400110070023fc1fa0f907303901840b805b82d41480a204a01f3e41e00c005a82b813208504001fc0f807103401400820300178083e41d00e106002e016e0b5054826410a0800140047c01a80cc04801f40e004d02480c00400110045f418007d03c81040700300107c83a41c20c005c02dc16a0a904c821410007d02480a00230007c83d81b00b805a81d4073fe0f9078038419e0cd04c81c00c10007e83e41ec0d805c02d413208503efc83c01c20c806002d415c0a904f026410a08003e81a00a20480100046980fd070837419806c02a8134092011f907483841800b805b82d415209904282000f80490140047fc1f80f9078038415c0a904f026412809004282000f806803001400400110047c83c01c20b503e01440920118003e41ec0e806a82e016a099b003f41f20f407483801b20cd05e026410007c0308140041fe0fd07c83d81d00d805c02d7d01780b50548274132034d805b82a41320870208084023fc0f007003081440920480228100071034018009202f01000470010007f03e81c40d005002080c005e020d60670218108049023c001f20d805c02dc16a08604202040e2041a904c824811200ba603f41c20dd066021810806c0268124023e00cc03f81c40d806802e01540a004d02480c005e011,0x26792552246c242022b8220720ee1fd51f071e971da41d261cd01c601be21b4b1ab419f318cd186917df173b16b0164d161115bb156514991402139f13221257118c10e8109f10220f970f0c0e8e0dea0d120c6e0bd70b730ab50a5109e10963087e08000742064305e0057c04bd045a040403a102d6024c02030178013c00b10000)) else (if page < 35 then (0x2020e106f82e01320940440062020e106f82e013209604a0223601a00c905882a414e0880438123580b405602100e803c01c0030012f815406a02000fa074036016c0b005502200f33416a0ae054822010c0540177802f01700b505202640fa07903a81c3c01c20c604c82580f207703800dffc1e20e106e03601ae0d00304b82200e1064030015c0a104e026412008504001c40d204802080f8070026008fc030010007f03c81d00d004101e00dc0617c09b04b81fe0fc07083341900c606102d816a0b105702a41440a104c825812408e045022010007d03c81c40c004e02601200820370130047781ae0c904c821c0f207702b00dee00f004001c40d804f0178047f81e00e607083341900c606002b811c08003e81e40cc064024010406e026008fe83c01cc0e1066832018c0c206002d415c0aa0510284132092048023811408003c81200820370130047f81e00e607083341900c606002b811c08003c81200820370130080023c20cd06482e015209904381a4090028f6070835c19e0c904c821c0ad8a0b8050026410a05902a8126900c8034015c0aa050024802000bf00c004202000f207603a016008804101f00e0060014006002000b4907c02000f206802b8124070037f006002a413208904302000d004902080e0040011bc8300108080022010407c0380180050018008002f083341700a9052026412208804380a2f20f8078030010007903b01c40d0058028010407c0380187f83f41cc0e1066830816a0a203e7083601900b805a829c1320880240104042011b8054829814809104400a2f2084028811004802100a0044018005fd06e03601aa0cd06482d4132054bc03e01ee08003c81a00aa03801bf403601a00c905c02d816a0a9051026410804801b80a2800c004001b40820370180082f00f804001e40d005702a80e006fc20dc06d03601a00cf05d02701320920450183601700b705a829013209304401f006ffc0fc07c03c01800ae04001f00e2068028010406e020ff07e83841b80d006782640c15fc1f80c205101f3fc1fa0f407303901c20c205882880f9fe0fd07a03b01cc0e407083081780a203e6002e016a09901b00a00230007883b81d80e104881c2000ff07883b01d60d806682a815009c04c82300c005102480a0023fa0f907883a01a009103e80473019007d034015409a04902300440111007c83c41d00e106682e016e0b5054029013209404802000fa0550280124082028008801e2010007883b01d00e105402400a004901800a0040011f907883a01c20cd06202e016e0b505402901320940460144092028008fc83c41d20e106682e016e0b5054026411208504001f40920410140046000f907403841980c806002e016a0a804802000fa0490140080022005f9066031016a0a804c82400fa04902200c00500200088033e41aa0c405a82640fa05d02a0137e41e40f1074834019a0c6054023810e04e01450410804401a8050018008002f082d415009d04c824010a07d02480c0050020008c001e20e106d036019e0ba04e026412408a0307883841b00b504c82581220880388047c41c20d0066826412208e0444001e40f107603a01c80d006102bc145f20f107082d415009904281f40a004801800a0040011f907883841920990488238110070,0x254a24e62482241223a2230a22a7222a21ba215720571fcd1e0a1d9a1d361c371aea1a051988192518c2185117791708166415bf154214831413137c132612a8123811c7111610b210410faa0f2d0e7c0e190dda0d5d0cd30c7d0c260b4d0aea0a6d0946089407af06ca05e4052604b6041f03bb0317027f0202019f012100700000) else (if page < 36 then (0xc0048020009a04902080dc05e0190088023841980c005c02d415209904402000f20690240100050011f0070830016a0b1054829c13208804382000d8050024010005e0110065c0298110078033012008003881b00a004f026811006002000880329811006602400de06c028013c09a044018008002200ca083841b00b804c8250110050024010806002801100800300110060028009f00c004001f40f207602c015408203e01c00c3c01800ae04001c40dc06c028010407c03801800bc04dc20c005c0284132096044021010005502801100820370088030010005a0030010004101b80c004a020e106c035c1aa0b805a829013c09404902280fa07903a8153981800b6057029c10c04001bc001fa0fa07c03b01c20d405e02000f807903b01a00aa04d0248053c41600af055023810c08402080fc06ffa0f107083541700b50548264113800b605802bc14c08b01f00bb541800b5054826412008604202000f204d02481040700200088023901a80cc0640314184049d4066032012008604201a00b00490180080022008a403200d0055028012401e008003e002d810007f03c810406e026010005aa810007f83f41d80e106a02f013c09c04902280f205502681240297807c03c41cc0e407083581a80c205a8288100079034016009203801bf083081700b5051028013208803c8164092018c0057024010004101f00e005e02601000440100078803d01e20e105c02d416009904a022009a0490180080032011ff07083601ae0c604b01e40ee05601bd3019806c02a813409203a01100780380110030013b81c20d0064031811c071037812005fac0c805b027812e092043012006fe00c804001e40e206802a81340920110044401c20c0050826409a04902000c0023e00c904c82000e20680268124040019008d2c1c20d0067832818c09c049023811405a027007803800af806402000f206802b81540a004901c00dc010007f807803301900c005c02d4152099044021810007903881a00920410140080023f00f006402f01700b505802a413208804301a0068028f006603201800b505702a413208003c81c40d004d024810406e020008801a800f006a830016a0a904c82000f207002080e0060020f0070830014209904001c40d005002080e00600200088023e018008003f81e40d005502080dc04110070836017009904a02200a004802100c0050022010006002200c0050013f41c20d806a831016a09402a7f03e01e00c004001c00d005502080dc060020f006603201800ae04001c40d004802080e006e020008f803a01c20cc064830016a0b105702a414e099044021c10007c03881a009004101c00dc040011fe07803301800ae04001c40d005002080e006e020008fd82d81660a204900dc06bfc0f006002b814e08604202000e205002080dc05e020f007083341800b805702a413209004382000f206903081200820370140047fc1c20cd064031811c071037813809002faaa0e106002841320920207e02180f8006fc04381f0009d00e1066832418c09904401230015c090040010406e02f013006402200e00464030010006802a814009204402080f006e019008801f2010c06802a813c09202600b0044010007ee07603841a00cf066831818a0b605a82c015e0a704e025c12408f045021810a04e00b6402180d0055027812404c0160088038010007fe07d03d81bc0c8042017808803c01c0057083781b00d0067833418c0c505002380c004eddc6c5070833c19a0b103e81740ab8009904b821c0ac040,0x281c279226d425ef25162464237122da2229214420e020221fbf1ee61e691df91d961cbe1c681bc41b531ad619fd1917188017dc1710169315ee15711501147713f9136f12b0120c110d105c0f6a0eb80dfa0d7d0c8a0c270b900adf09ac08fb08a507f407020678061f05f005c1055e04c70416038c027301dc015300bc00490000) else (0xf007083241840c005c02d41620a9051026412408a044021c10007903881b00a004d02000c005e028008f803841800b805a82a41320790268104050011d605b025c12408b043021006f840b0053024810c08402080fc06e011007f803841920c005c02d415c0a904c822010c08404001c40d80500240104070028008f803841b00c005a826412c08804001f40f207103401400820380180046200f007403841b00c906102e016c0b505702a41440990490240114084038013406e0300140080022006f007083001700b505482640f807902680a00234c06601b00aa04d024810407e037011004400c004e406a03301900b5052026411808804281340930007c83c01cc0e407083201800b805a82c015c0a9053826412408a044021810807c0340124082037008f3030c16c0ae054829c14408601bf803601a80cc06403001700b505882b813208804302000e206802e013408203801b8046000fd07c83601920b805a82b815209904402180f20370144001fa0f907403601700b5057029c13208603c80dffc1f60f706f029c14009f043fc03841800b805a82a4132028008f083541800b805a82a4132096044013409204101f00f006e0110047f83f41e20e106782c00e1c20b805a82a413208804280dc02e007ff078838419a0b005781c2000ff07e83ec1c20dc06802701320920450183841780b805b82d41520a704c822010a037e106a83201800b805a82a414e09904381e40d004d0248100050011f804801e40ec074034016009a04901c00c00400110046a033010807402e01600aa04d0248050022008002d5406603201700b5050026412c09004502200f206802e015409a0490208044014005e106c03301700b504c825812008804201700aa04d0248104022008002ff83d81c20d806b834818c056f0057021010007103701b00a004401f00c005e02600a0030010005c0048021010004d024810406e02000a0044010005f107403841800b605702a414e0a204c824811208003c81c00a00370088033b81a00cf063023811604efc066021810807902a81400920410067e83c41dc0e807082c00e180090040013409204101f00e0040011004708300142099040013409204101f00e0022008,0x19501803176c1709167f1573148e134012a91204116d101f0faf0e960dd70d320ccf0c5f0b870b310ab40a5e09c6093c086407b3070f0600051b04b803e0033c024a01f40177012100970000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2341 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (6059+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6059 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6059 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6059 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6059 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6059 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6059 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6059 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6059 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6059 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6059 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6059 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6059 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6059 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6059 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6059 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6059 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6059 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6059 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6059 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6059 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6059 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6059 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6059 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6059 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6059 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6059 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<6059 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<6059 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<6059 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<6059 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<6059 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<6059 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<6059 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<6059 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<6059 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<6059 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 37, refAt (2304+i.val)<6059 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2341) : refAt i<6059 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he27_32 : i<2048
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
          · by_cases he30_31 : i<1984
            · have h := seedPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases he34_35 : i<2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6059, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2341) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6059, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2341
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf8f017780584040a0c8101ac801bc04f2089705578390c047a02bf005e83ebc0b7e09ff07ea825ec20020a730353c125c0af30f030780409e61b320f62807fc44a40166086301da848a408fe00ff017781a9c10e20897013c80584040a107b0557838541dfe029b005e802e406b2006f083082f9c1d16057907c783ebc1eb205bf0126806ac1f76028b052f81c2e04ca100082bcc23f4116208b3069080cac23a2077d03bf80e46049a0361813280a2a04f300ff03538225c10e202ef0894802cc10c603b50914811fc11fa07c9013c82a6414860373082581edc0a0e057d02ba8451c1d5e0eff0851834140f76016700b180554052202b7012681ee4055a0499054d83f840f8e04ad0130838b40f79027983e481a9c01fe02ef0894802cc10c603b50914811fc123a0923013c81edc1d3e070907c781c2c0e56074503bc8140c14720edb018e802e4215e0c610590838a41c7a0ddf000880334019603ef02208322204f30923048e81f240d4e00ff0177844a4016608630914811fc20e60361082581ddc063a00b90714838f4019e00cd006580e440a0e0a6b013c842bc157e00a108b682f9c00aa034c81c8c1ddc05de0863023f83bfc1de2016300aa842840f8e07b901a9838d206c3091d04888243c122607c9007f81a9c112e02ef0894802cc076a1229023f823f40a060a39021a8358c23260bfd047c844f412ae1241036080e5c07220361083080e2c0af2106483e4c03fc0d4e08970177844a40166086301da848a408fe08fd069081f2415320a4301b982b1418d207b703bb8451c09da0365046684534201a0d0508af81ee404760ac105e5c2b0c046107c9847e83484114608ad0457803fc0d4e08970177844a40166086301da848a408fe0bcb05358232420c20d05011d833dc0f6e0779078d84594085a07c8867bc44a4016606a70431848a408fe00ff01da823f41a420bcb05358232420c20d05015b80334019e023b04668231406be036301b2807e403fe09230483822b4115e08b107d98225c05de115d08ce8458c0eee05bf08b281ee413fe116108b442f2e05de00b30431811fc179607b7051c845ec11920441091f42f2e112e02ef00598218c17020777005c838f4047602b70115845941c66016700b181ee40f8e04b5054d833dc0932048f052ec29740f750b81851c810d422f506a7807f80bbc225200b3043180ed42452047f035384264040a107b05e582e0422e20d99074f81c241f1e070b076d80c7417ce0cf10831445c621320863023f83d8c232e031d05f38000c20c70e2908d842e062452047f007f80bbc0d4e107b05e5808142132112900598218c076a08fd07af8001c1702037304648418423620a4085c0c1a9c245203b5023f803fc05de107b05e583d7c000e08fd06908228c040a10990894802cc10c6091304918320406b20e29083083a2c06360321046480c8c14c20a3902be82e0420bb0d8506c942e06000e082f00598218c0f0e07ed005c8340401b6011905c082d021ebf08a30456846541b320f788353c03fc05de1129005980ed42452047f079982a64123a06a707af81f540b86122e87afc2ff420c50f3383db81af61b3207c48353c23f41a421229023f844a4124606bd051c81a9c06ca117b0464845740882042d083081de41fba07c8835ec243c1226105d03db41a9e08fe0503051c845ec1192043508308469201ff112900598218c076a1229023f823f40e2a0751038b81cbc0f5e0f2f03e883b6c0d2e02e7007f82a641486037303e08141c19ba0cf10353822d41642031d07578236c173210a90911838a40fd203bf08c68475c1a0a01ab03ef82014023210a507bf835320d4f0717038a81cbc0f5e0751079783b6c245200ff054c81f0419e20a4302be8141c11fa037301da81f440d2e02e70894802cc10c6047f040c845341f8e08c904668318c20c21171041783414052200cb01458322c19aa024d08b9810ec0fd20917048a824b41fd2031f07d180d3201ff122901da81f440d2e0871017381cbc0f5e0751079783b6c0e2e07150894802cc10c6047f047e8243c123a092303c1802e422e600c701488032c0d4e07c10678803fc116a0b21018e8004400e60e290799403fe0e2e0715039781ebc0ea20f2f076d844a4245203b5047e8243c0fa2069708b9824740f0600b9043180b9c01660871006380a44019606a703e0833c4019e0923083981d3c0f5a047f040c8228c18c6082f066a83f1c2436028b02838080c03fa0f5f053083374119200a508308322c1e660d65007f81f7c214a0805035e848ee0fd20e8905ea41af6105e02e7068182cfc1e56084102a281af40715121b823f8098404ca080503f9816fc1a460a730257847f6083204dc87e3c06ac036a019d03f48376e0fe60c8d818f83a120d4f092303e881a5c05ce072f03d781d441e5e0edb038b81c5401660863023f828e417fa043506b183c841646117b03f482324119a01ab0830845c419160103014541a5e1b32080281dac48a408fe08fd091d8226c248e073d03c681bf40e46079905028219405ca015b07e383d94063a03b5054c8290c0f1e050702bd82a4c046a023d011f8470417ce06a700da81a5c00120aa504f18041c191a079481dac491c1f8e0f65091d81e6405ca0865039e81e340e4606fd05028226c2452047f047e8243c076a078f010282a4c046a023f08e08493417cd03b5892383f1c1eca031d039e81e340e4606fd0502831f41222079900ad848ec05ca086504198376c17fa03b503ca83674047e0e2b0102847f21f8f123b092381e6405ca0865039e81e340e4606fd0502848a411fa08a3069081dcc24920a9901b982b140f1e121b071581e5404860fc708e18002424951249891d8491c0f3202e5043281cf40f1a0723037e8281411361229047e8243c2492078f010282a4c046a023f0121847042496124d835383a24154a07948925c1e340e7a047f06d783a2c23a20321073081e5224931247039e81e340e4606fd0502823f41a42077303cc8056c247602e504328226c2491) (ReplayFast.packedGroup 3 0x98e077e020500d582a4c047a01070004833c423320342805ac03fc0f32122901da81e44141a02e5043281cf40f1a0723037e828140e7606fb03c5811fc11fa1129040c834840ee6074500b080814152e0235011b808f405360ee503e481a94036a00b5000480424020e069d034d8098c20b2079484bdc123c1951026381028058405ca086501268340401b2028b07618098c04be02650765803e404220849000d82b3a0f9308a3039e81e340e4606fd050281bec068a0e8b046480c8c0f2a0a390756834041ee1074583c781cae17020a98807fc0ed42452047f08948218c016600ff077180c04060a0303017e80bec1e42))
def a0 : List (Nat × Nat) := [(90,0x3c01c20c005c02d415209904381e4050011), (127,0x3c01c20c005c02d415209903c8104050011), (305,0xf0070836019a0c8062830017009904a024811408804282000f207103601540a004902000c002200a), (316,0x3e41c20cd05a821810807c), (432,0x17804001e40e806802c015c070037), (456,0x2f008003e81e40d005802b8154070037), (474,0x3c01c20c005c02d415209903c8134050011), (700,0x2f80fc070837419a08604201e40d8041), (843,0x3e41e00e106682d40f8070), (851,0x17c070837419a08604201e40d8041), (862,0x3e41c20cd06402d40f8048), (901,0x1ac08604201e40ee037), (917,0x3e41c20d8066832416a0a9044021c090028), (930,0x7c83841b00cd06002d41520880438120080028), (1213,0x7c83d01c20d50668310128054), (1326,0x2f80fc06a03200fa0790360170090041), (1472,0x7c83841b00cd06482d41620a9044021c090028), (1509,0x5c01fe0f0077832010007103601a0090030), (1606,0x6b83541700b504c822010e018), (1773,0x1e00d505c02d413208804381c00ac018), (1945,0x3e41c20c805a81f0098048), (1967,0x7c838416a09204381f0098004), (2019,0x1e00b805a826411008703c81c00b2049), (2094,0x4001fa0f907603a416a0a904f027010e07c), (2302,0x8003841bc0dd06c0334140060), (2333,0x7c83c01b00bc05a829013209604401e40e0054)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb23023f823f413e20a8106ac8011c091e04e105328357a008f0911048980adc0d2e08a3045681c54115e08b3045883cbc1db60b23058f83b74199a081103a781eb40fd20a0906e980a8c054209ef06da81264164a0c3d002383c2a1503069704888244c09da02b704f883f3409ee10730451822b40e2a08af0459822c41e5e0edb059182c7c1dba0ccd040881d3c0f5a08fd01a983e8c0d5a0837053281264091e02ad015781fa405420c3f06da80c841e160b248532c2444121e091304598228c116209ef02098037407f603c304a380c7c143b037f01c741b3611fa114d091481a5c20e608a3045681c54115e08b3045883cbc1db60b2300ed83484016a047f08948140c15320a39063a810d41c76090701b282324119a03f7083080374074e07e90681808cc0b9202ed016f815fc0b020805069180d3409ba038702d581a760b6a02e584cd8295a04670871038a82c8c105e0cf103c1802e40e9e07ad043183814019a00cb015b83c2c167e0cd5001f833cc10ae084b04218005c0fbe0a09004284294230e080480edc218c11fa0d210459822c4016a1229023f844a404660871017280bac112e069d03bb802e403b607b704198056c0d9a0e41071583634043e0217028381ee40f8e0a6102df837b4096a0363046282334228e0dfb04eb810741c0a07bb0200804d4131f01c9009541b360f6e015b0419822cc0f3e0b11057a82bbc15d20741038280bac10e208630451822b4115e08b1023f808ec047e0e05054080d6400d200650714841841d16031b019181eec16620d9d0593809c601be0f7080edc44a411fa0d21034e81ddc0172023301728225c05d608710431848a408fe114d00ed8290c06e60c69028382334228e06cd07028059c047606eb01184076e04e208fd08a6844a41a42069d03bb802e4046602e5044b80bac10e20863005a848a408fe091304888076c14c20363046282334228e06cd07028059c02aa02d3015b81ee40dd609f106f68160c0f8e0dab01378263a13e308b304588275c12a30c3301fd812640825072b82df813341b5506eb810f8471a03b7090f0839822bc115a0705058f83b740eee00b9045981e7c16220741044b80bac10e208630458811fc11fa0507027b81bac152e0237011d80904057e0e3d070283364150200ad01ac801a400ca106106dc8382c164a032303de81eec165e0ae7057682bcc16260afb057e825440d5a0a09039581ee40436001b064b8211c1a720b0300ed821fc0285072b84888244c08560a4d04ff81cac160506ad82a281ab212a30741044b816fc0b8607c7039582824054607c9869c82c0a0dd709110489841cc115e08ad038282c7c1dba00b903cf81d0405d608630459822c408fe016700b1805540f720a4d037580d6400d600690032841841b720b25019181ef411de0837066782c4c15f60afd0581838d40e57089703e38085c04da02a104d1808c20dd709070489841cc112e02eb0438822cc115a08af0458811fc1c0a0ef1015b81f1c0b7e09ff054d80d4c09320bf7061981b46173e05848138c23f4229a1129069081a740eee00b9011980b94112e02eb0914811fc02b606cd0530809c406e506cd83bb8218c06ca08c504668451c1e6a0e0f04f88466c0f8d027184878056c10661073045981e7c16220af5057782ba4115e08ad038282c7c1dba00b903a08225c05d6087104318228c1162047f047e8141c152e0239011d808fc057e0e3d070282a04015a035900348019420c2108f06dc8382c164a0a23019181ef40f760b31059780724164e0ae7061983b6c15da038b059182bcc01be0b13009782bec15fa080f040881ab4141202ad044e821fc1122025705818313c1a720271003a81aee012a009e8356c243c122605c3024b81a961b0a05a6834ec08cc05ca02eb04388218c11fa0d210451822b4115e00b50914811fc22520503054c828e422f60e3b049182e04119208cd0220810b420c203f107d083814106600cb009a800ec1c4e0add018f82d9c09b2034c8172c08cc10c608fd0690822cc114608190456822bc11621229023f844a40e2a0f2f03e081e0c1db60503054c828e418ea117b005c82c8c12460b81046480d7c119a042d055881f4420c203f103ef848f401c200cb068e82b7c03920e0b03f4408ce116608b1005a848a408fe11290172808cc0f8a054502e1838ec0b0a04ed027b81a7405c60e0103e341a762452047f005a844a405ca023303e2838ec0a0e05450497822c4116605c30643816141e66015b047e834840eee00b90431838ac047602d9034e80dcc18d20365046482334228e0e0f07248087c238e04d301a241a7609ee04ed03e28170c0a8a092f0459822c41226112d06c981f1c12d2021701378317c0d370a650167408ce08fe02330431823f41a420503054c828e422f60e3b049180d941192042d03ea81e1c20c207e3005c81a1e04360685800d8344412ed02e583e08200c04c70503071d408ce1b32072b03e2402d62452047f047e844a4016a0a6f02e3824941ed604fd0834841c406e20ee3018080c1405fa0f6500598098c05ce0871011983e3c076a0f59017280c7c23be1097036b81aac0d9a03590705838241e320ef9049681aec070903b587c78226c02ae0833083c8481c035606eb00c1824bc0a8a06d1073080dde06420a908172c055c106602fd07b2802cc10c603050180813f4124a05c7023f83d640a92031f08ef8425c145e035900358099c07320ef901a482814241608cf046880d7423ca00c7006780284014a06850343826fa04670f650173802cc10c605c704ba8258c0dae06ad00b080814112e0a5301128254418b6023301b4808ec06ee11e5071e4098e05fa03050180813f4124a05c7023f823f41ec6027904978151412c211e302cf848b41f1e0f7b07ac8126c093a01ab050e8246c06ee1205044c8081401ff0aa3009b8393a016b1229023f823f4076a00ff039e81e340dfa06fb039181e640f220a05043282834112e02e5005a83d94063a0efd069883abc11b60b9903c78098c0f29) (ReplayFast.packedGroup 2 0x4f70276841cc114608ad038a822bc116608b1079783b6c1646047f047e8244c121e091107e68011c10ae0a8102a48123c14ca11368540c13b4114608ad038a822bc116608b1079783b6c164607e9006d8374c167e041501908012407f609d705484011e12220913085282014056e04f7027681a5c20e608a3045681c54115e08b3045883cbc1db6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x43b000b81f7c214a0805002380dcc06ca08c901af82334159207f30532808cc0fd20c1100588320a046707150591811fc01b60d03011942996125e05c304b38417a008f) (ReplayFast.packedGroup 0 0x8f00390693800fc19e6))))
def a1 : List (Nat × Nat) := [(35,0xaa814109b04401f20f007483841b00cd06403001700b505702a414809c04c8240114088043821010007d038018009804902080f807803701800bc0500200088030014008), (90,0xe106002e016a0a904c81e4050011), (127,0x33019006c03401700b00550268124022008), (237,0xf007083001700b505482641100870240104050011), (281,0xaa80fc07c83c01c20cd06002e015c09c04c825812008a044021010007d038015409204101b8098040011), (305,0xfd07c83841b00c905c02d4152078), (312,0x2bf024811408402a813408a00a), (370,0x3fc1f40e106f82f81780b2055027012408a), (443,0x3d01780b50548264068015), (474,0xf906602d415209904302100fa07902a8124082011), (834,0x2b812006e027813407c0300178098040011), (835,0x2b8120071027813407c0300178098040011), (845,0x17e07f03f41e80eb07082f010007f03e01d80dc03e), (846,0x3fc1f40f7070837c1780b2055027012408a), (850,0x8003f41f20f407603a41b80bc0548278138087), (854,0x3f41f20e9070833416a0b10548278138087), (861,0x13605b02cc0ec03e01d80dc04c016), (870,0x3c01c20cd06483001700b505482641100870380104050011), (872,0x4001fe0f907a03a81c80d806102e0144078), (885,0xe1068032018c08e03881bc09002f), (917,0x4041f20f007303841a00cf066831815c0a104701c409c02f), (996,0x36d9980b4e0a202d00e804401e), (1192,0xbe03e41ea0ec07583841a00cf06682d411808003e81b009803c), (1223,0x14c06601f40d8055028013409400c), (1272,0x17c07c83d41d80e6070834019e0cd05a823010e08003e81b009803c), (1294,0x7a03cc1780bb05c02d4148094)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a3040c822b4115e01010004804141822034701a280c8406a6023300a08209c10620023059183b6c164e043b03d283f740e720775076582274113e017883d2c218c0e8e077b005d83222087708970456822bc085609f102bf837b4099a0ef7010c80854083d014180b08032c19160897011d808b4056e08b3061b82bdc15e208a30456822bc1162003b0785820a416460edb059380504082e0739058c83ef2082f0fdd000b81d1a028308970456822bc0856014104f8815fc1bda04cd077b8086418ad023380b08218c191608970175821c4106601c9078f82aec1866012f0414809241bda08770765841ac0e710223823f8418402c208630451846540f0e082f00038322c01720d7f00458032c0fc60adf070581fb41a0600db05a18212c10a6008507028088c043e0ac106cd400b611fa114d08398076c008e0161043183484116608a30456822bc11621229023f844a40a0e05030276813dc0466087101758225c152e0235011d808f4057e0e0501ac801ac00d200650830836e41bce08c901918232c118603730356800b40f4a070f03f282c040e92077d057d802e4161e0e43057a802b415de0ae9059882c9c1db60b230678820bc142e003d006a8037408760adc8016c0bac10c6087100b082a5c04760e050032801a4057e023f011e808d4112e08b30451822b4115e0dd30504800b41a2e0417044082994007a0827041782604164600e7076d81dfc10fa0b268532c20a41302001b07a542606114608ad045781f6c0e8e0197059383dca110309110489827bc0876070d824c82602082f0d17043a822b4115e0833006880724007a0a170097820a402720127043f822440fb601250215846f2005b0161043180bac152e02bf04388225c141209110489808ec1c0a00650034808fc047a02370013800b4082e0881041581be4159e00b9010d8390c0e1a00ad021d4220605d60863043880584152e023b07028009c000e00650034822cc186e0af70578822b4115e08b1067883b6c164e087d039c82c641661087d81758218c10e20161054b808ec1c0a0065003480afc04820237044b8206401720e430056810ec0e8e021b064b820f4108e082d80a283b340f47087f00a1c21f402850145843b821d4028907478459822c40f460747058582cc4161e06cd857482bd415dd043b84888243c122608b30456822bc1162042b07e68105413e208ef01fd80e2c06fe0946820bc001c10e2089701758282402c20863045982064115a08af006880724055a012f01248095c105a08770093821fc11220cf1076d82c9c16560ae7057682bcc161a0a8d0406810ec091a04170215812a418fe117903bf802dc1f7d04a9843b820b40e8e0489876280492087708190456822bc11de0b05041b820441d9a08810627408ce245205030283823f4229a01db00238058410c60d210459822b4115e08b1023f844a41b32071d08ca844bc0f0e082f000383b6c0172043b01ac801bc00d60e2906dc8379c0fee07ed00cb8036c04660abd086f800f4047a0857000d82a4c0fc605c90171827fc1b35043b8894823f41a42122906cc81e1c017208af0459822c4225e0edb00ed84654000e071d02818141c229a004700b08218c115a047f06398032c15be023303f68382c10be090f01548346a04670117004583664232a0007041781e1c02c2086304598228c115a08af0458811fc01b60abd068b8285c035a07f70195826ac07ba0d0307e482d0c05c6084b06cd8325c1a9e07e28023c076c10c608fd0690822cc115a08af0458802d42452047f089481c541e5e0783076d802e419e2004703e8808cc1c760a4305308200c124608c9043884184244e10ac8119c076c114608ad038a822bc116608b1079783b6c1646004703e88035402ae082f06788218c016a122902838140c155604890558810ec09520359003583a2c046607e9009b82ada08771229005a8076c008e048904388140c0a0e07d1045681c54115e08b3045883cbc1db60cf10894823f41a420783005c811fc1246037304648489c0fd201c9021d412a6156207d100ab839bc1b42111303f4412260a06050703e8822b40e2a08af0459822c41e5e0edb06788228c1646047f047e8200c125e054502e18321c0922049b024e81fa408761213046480c8c06e60d8504898286a087708a3045681c54115e08b3045883cbc1db60b2303e88035402ae082f0678823f41246035701b982324069a0d4700d680ae619460857086f4011e114608ad038a822bc116608b1079783b6c1646082f00ed833c4225208fd069081e0c017208630914811fc0d2e114d043881b34008e02ed016f820141a4610a503ef805440036003d00658045c055203450119823240a0e0a608154c218c00d600b10064408ce114608ad038a822bc116608b1079783b6c16460db9074581fcc22ae07e88023c48a40d2e0871047e8453420e61129069081e0c017208af0459822c41e5e0edb00ed8218c114608ad005a811fc008e0e3b052182984121e0365046480d7c20c2023303f481524063e0c110705837b40b06038f00588201403bb026f00b6c0244187500478366848a40d2e0871047e8453420e608a3045681c54115e08b3045883cbc1db60b2304178076c19e20b1f076e834840f06074f03d68218c08fe0507002380d6400de006b0034801941c52106106dc83a2c164a0321046480c8c0fe607e9059780dcc0d5a00db06e98065c15ce0aed057982c34151a080d00b6807740fbe0151000d838c4142d01dd84888244c0fd20ccd0408810ac214a0fcd08c181054100a0b0501fe805a4054201dd05aa805ea02db07e900cb8228c115a07150457822cc11620f2f076d82c8c01b6082f0678833341022074f03d68055c11360e4f00e4839e403020137015c80abc02f6012f000d805b402d2012703ef82c141b6a048d025480aa4091100478366848a40d2e0871047e8453420e608a3045681c54115e08b3045883cbc1db60b2304178076c19e21129069081e0c01720863023f83814019e00cb067283354008d) (ReplayFast.packedGroup 2 0x523028881264038603fb01ff8105c069a04df01c381a72082f08190456822bc06a60fa3020b820dc0e72077503bd810ee00320ecc8119c058410c60c8b044b80bac10e20eed083580506053a0105839c81dd41d950023844b8058405d60863023f8418410e20e05011d808b4056e0e3b050482234152e01fb01008032c1916017f009a8033420e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x20100658322c112e022d015b841cc116608a3040c822b4115e08b10504822340046003906228209c10620b23076d82c9c046605bf06f6816040a9609d70619831c40b2a) (ReplayFast.packedGroup 0 0x8e03f6))))
def a2 : List (Nat × Nat) := [(17,0x1700a083f01f20f007603a01cc0e106c033418c0c005e02e016a0ae05502a4132096048023811808804382000fa07803881a40aa05002481040780370180098040011), (22,0x1e00e907083341800b805a82a41320880438104050011), (35,0xf007083001700b505482641100870380104050011), (130,0xae03901a80cc064017002800c004), (160,0x2b80fe07d03d81a80cc064017002800c004), (161,0x14e06701ec0dc05b028013c09400e), (162,0x53819c06e028013c08600e), (182,0xb605982000ec04101f00f007003701a80c004c020), (238,0x1ee0b605982000fe04101f00f007003701a80c004c020), (273,0x7e03e41c20cd06303001780b805a82b814809904b024011c08804381f00e204902080dc04c011), (340,0xa0030008203e01e00dc032011), (348,0x15501980c805a826412a08a03401700b005002681240880110060028010005), (541,0x16809e04201d0088038011007802800c004), (580,0x19406a02d0138096042011002800c004), (596,0x6703280d405a027012c00c004), (870,0xcc05d5), (902,0x5f01f80e106e833410007d0360154078035), (931,0xb520ce04f021c09c01e), (977,0xa703380f606e02d814009e00e), (1046,0x29c0ce03d81b80a004f01d008803c01c007002800c004), (1088,0x2f80fc07c83981c80e106783341880b805a82c414809e04e021c10007d036015409803c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ad045782a4c046a023d077280d34068a031f01908015c16020100802bc06b40f3208650457822b40ee60161044b82a4c046a0ee50121811fc03b6043501fb81a7c0d4200e505858017400ae0b8103ce837b4150e054b061bc126402ed0b81815f808e4046e0799044b821940ee602170060830e41c1a008302c18006c13e207928585c1e6410ca06fb07e9831cc0f261185076d812dc1d5909a9801181e642452047f005a823f41a42077300168225c10ca08b30451822b4115e08b102838140c09ee078f00b08076c13520791055482c2c152e022f02e480b740436079d03c9812d41702079502a480c7c18860585022b8122c0926055d05cf81554089a0c37046480c8c06e60a1504e98243c18b7092901c7430de063e08ad0457811fc069a0bd507d181a4c125a0e0a85c0c1e440f1e0aa50068804dc02620a17008383b9416ab079700d6826aa16170791041981e3c03b606fb0451822b4115e0235011f83b94156e0795018f82c2c069a00d50595c0c8c1f8909a98914811fc0046050303c78076c0f3201610283802d411fa0d2103b9800b4112e08650894845341352079502a480c7c091e0ca901dd82c2c152e0c55011780b7404360b1983ce81e4c1627042b054d42c2e0f1e08ad0457808d4047a0ee5050b84604069909a9883981e640a06078f00b08141c112e086503b9811fc135203590580808f4152e0c5501178172405ba021b03ce827fc0f250b0181ac81e3c0df608b30451822b4115e08b10580829041b72032303cb83ab4032e0f728580c1e3c0e7606fb03c5830dc00be0067055e82b261fb60b2284d4c11fc0a06078f00ed81e6402c204ed02838225c10ca0773037d8228c115a08af00808172405ba02e903ce828841d5a0edb0591831cc01b609a9008b80cac15030a1703cb4288606a604bb0500426a60f32078f00b08219401b60c8b011a8045c045e0d17050b8086c0f2e079301ee8353a0e1f08b30458824bc0a8a049704b380f6e174605a680edc1bec115a08af0004833c41db60ead00e8c0c8c06a60a408080c1e640f1e0161043281dcc0df608a30456822bc15260235011b808f41dca0c8b059183b6c1d5a08350191829040012003907e9831141a2e084f03c980074085603db025b828841b560351062b80d9413520047810f80212005b07990432822cc1162079b0506824bc0a8a05c3071d81e441b9a058506438141c09da04f700ad822640f1e07a50248812740f3a108103ca4008e11fa0d2104598228c115a08af0458802d42452047f08948218c03b6004700b08008c005a0871055880bac0e1e0e3b052182984124608c9083083814047600cb009a80adc152e0c8b054483de410660ab706d983c7c1d3a01010004820a414b6034701a283044164601d1018d80d4c16020749076d83c1415f60b270532c20dc10fb0b0f069441c3e05d60ab104388058410c608b30451822b4115e08b1023f8141c0a060a97011d808f4047e0e05054480d6400d600690032838a420c20db9074580c6c0646087d03f281c3c1602074903e582bec161e0af5057782ba416620b27076d82c8c19e20981806a8285a10fb08a30456822bc154a0f79083681f32005b002300ed8011c02c20863047e83484116608ad0457822c42452047f001680d6400de006b0714841841b720e8b018d8232406460a6101b9828e40a0e09130491810040faa119503c381fdc0fda089900038065c1eb60e79065181724003601cb034ec331c0fc5040182e184172005b002300ed8011c02c20863047e83484116608a30458802d42452047f0894800b41c760a43053081f54232a078704878248c06ca0363046482314119a0833044c80354000e00b90645835fc011600cb009881f8c1a32012d070581fb41a06120d05a18172405c6084b02bf8202c010a09d7025a814a406170401020e400b6004601db002380584116608a3005a848a408fe112902838140c09da04f700168172405c602f5018581a7410fa07d508ca81fb410160833044c82aa401aa0549062181614092a055d00948380c0fed087d8459822c4125e054502c28321c0f4a049103f741a7608fe030b0431823f41a42087d03ea846540f0e080b005c81a741192032b01b981fdc12460197078841a760faa0833047e834840f0e0161023f81a7403960981049180d5c06e60cc701b2829261afe07e284c0c465402c20c8b06fe83c44022e07e300cb8345c07b6089f86a781fda10fb047f018580584116608b1047e824bc0a8a0c8702c2812740f4a07d704198226401a2069d06d0821de1192114483d2c22cc11620e00834ec058410660899006882a8c1b42013701ab8041c082f01ad052040c2e116608ad0457822c4000e0ef708ca8354c0a8a095d0368400b62452050700118011c03b60863047e83484016a047f0894800b406160007020b81f540f0e07ed0798838ac063e0357011d839241b5d0417841780584116608b10497815140b860c870248812740f960899071580ffe01aa0dc68185c13dc09da05070431822cc114608ad0457822c408fe08fd08ca83de4125e054502e1838ac0b0a0c87011b808ec0922049b06be838140efa038b04e6821340172039506858325c1aa60d9303ec836141256032301a9812dc061603a50524400b62452050302838008c03b6004700b08218c114600b5023f823f42252002d00038036c044608c9019580dcc12460c8b07988045c070f0a1703e64088e01b6000704178058410c60d0308f782904035a0f4c8016c22cc114608ad0457822c4232a0f790497815140b86089907158321c047e109e8011c076c008e01610431823f41a4208ad0457802d42452047f089484534005a0e3b052182984155a091304878241c06ca0363046480d7c118a08cd08308088c10e202eb044b83814047600cf0065808b40046038702a480c7c1c160bd506f68160c071e00ad034a82ed4012200a481c3c05840efa0fdd0835808ce043e0ac103ec4008e02c20863047e811fc1c76022301758418410e20e05011d8008c152d) (ReplayFast.packedGroup 3 0x578451822b4115e08b1002b8172405ba02e902bf81e7413ae0a2105fb83ab40f260edb000d8086c1646082f006d8340c007a008b05a1801b610960ace802bc11fc03b6079900b0838ec0ee6002d044b821940e7606fb03c5822cc115a08af04588015c040201fb008081e4c0856005d01a28090c045a0235011b80afc0d3e006d00318019c0d420e3503ce41a86112e00c1075b838341411069f82158225c10ca077306d9800e4109e08590042827c4018203f786f681e7204870793010f8085c1582079c8080c219400361165010d808d4046e003d0072c213c159d005d83c981e6402c2086503b9811fc1dca072b011a815fc045a09d7010f8281a00af079900b0841cc08fe077300168225c10ca))
def a3 : List (Nat × Nat) := [(17,0x7803841800b805a82a41320880438104050011), (22,0x1f20f007083601800b805a82a410e07c03c010005e011), (35,0x12e07782b80e203e01800bc054026), (43,0x3e41e00ec07403981c20d806683181840c005c02d816a0ae05502a413809904b024011c08c044021c0fa07803881540a004902000dc06002f0130044014008), (46,0x1f20f007403981c20d006683181840c005c02d415c0a2050826412408e04502000f006c0270124080011), (54,0x9702b80dc03701800bc04a00e), (114,0x9702b80dc03701800bc01c00d), (128,0x7802b812008003881b00a004f01b80bc022008), (232,0x70836016a09f04c822010e018), (237,0x3841b00c005a82641100870248100022009), (273,0x7803841b00c806002e016a09904b022010808003881a00aa04902080dc022005), (281,0x3fc1c20d4066831811c071037815009c02f), (289,0x1c20cd063030011c071037813808002f), (389,0x7703ac1bc0cf063023809c04b), (451,0x2900d606603200d00500260124088008), (493,0x4001fe0fd07a03b01cc0e406e03081780a2), (507,0xf907a03a01b00c005c01f80f0040), (511,0x17106601b00b80500268124018005), (512,0x3f41f20ec074838416a0a904f027010e07c), (523,0xd805a828013209604401640aa049), (846,0x10007e03841b80d805001f00c004e), (903,0x2000ff07e83e41cc0e4070833416a087), (978,0xff07e83e41ee0e607202d410e07c), (1083,0x5c02a4148097048822010e028), (1086,0x34516a41840ba0510278084022), (1103,0xff07e03e41b00cf06302580f8056), (1216,0x14806401a00ae0500268124010005), (1236,0x7803a41c20c005c02d4152099044021c050011), (1296,0x8003fc1c20d8066827c132060), (1316,0x1f80ce05701f00e205001f00c005e0260100044018008), (1330,0x34516a41840a204f0108076022), (1344,0x2900d606403000d00500248110080008), (1380,0xcc40c2060028813809204502100840400110070014004), (1417,0x7f83e41c20dc06c033c19a060), (1420,0x1f20e106e036019a0c003f018009c040), (1429,0x18009904b82481140870420100014004), (1450,0x6c03081800b805a8288140099049022811005902b0154092040), (1563,0x2a80e106e835019a07402c0154088014), (1581,0x7a02fc1780bb05c02d4148094)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb7076b809ac01de009f080083ac407020327073182b32058f0f5902838218c02c20a97011e8140c1a2e08970438813b41226091d049183fcc020200b907ea810ac058e08cf046981c0c1ba60ff107278065c13ba10008163c3f5408560ff300b082a5c047a0d1707aa80b1c01b60a170800812b407ae04dd02df836aa006b00230914811fc005e08710431844a40a0e0059001680584152e023b070280d6400d60be7074583d64186a10610032801a400de02bf044b841cc09da00b5047e8001c00060fb505118415c006a0373047c80e5c116a073f037f82514013a0faf02df8288406620a5f0257810641449009d804c82824125e054502e18125c12ce007502c2816bc0b4d009981518413a00eb054502e18125c0b0a04df0137811940ad5003580038000c1f6a105704388218c0a0e0161054b808ec1c0a003500138019400d2006f015f808dc112e04f70276823f4121e091d07f9802e41c8600ad016383f5404360c9700418212c1056083d04238212400ea0099004e83afc20a20b2900de830cc071608fb06018250c128a0385047382ccc15d60af1057b82be415f60afd0407820441cce0b1c8163c0afc112e0d590504803dc05870e3507d7403de1fe6105700b08085c20e900598017821c4005a122902768140c0a0e08630011811fc11fa1129038a81d440e2e072f03d783cbc1e420edb018e83abc11b60b99085482c8419e20e2903f480efc1c0a00cd00658046400ae091d01b980164231e010d05f38208c06ae0c44802cc140c0e2e0715039781ebc0ea20f2f076d833c41e420eaf03f482c8424460507066e846340fbe042b048e80464019e08db018e823f4173203bf023f838a4163e0edd0666820440e9e07ad08398055c02be10a504028016405860c79007b82184149a09c105bc40b0e0fbe042b03d780d4c062204b70193846141eae07f2807bc02f4085602b700678236c063a08710839831e406620b6b0256802bc14120acb015680a8c093201cd07f082c940aee0db506128003c16a200ad016180282015f05c3024b83f8200b300bd09118140c0a0e047f07f5802c4035a0c8300508042c0fe60567007b8367a00af0715038b81cbc0f5e0751079783b6c1642086303c1802e400220073004380da4109e03730491800fa005f002d09148140c0a0e08630011811fc11fa1129013c81a5c1b32109904548229c114a08ab018e83abc232e071d089781fb41c521223000183b6c005e091d01b980d74231a07e3002b82a4c046a023b0711843c200af08a504318216c10ba0e050065843c2005f002d0011848a41b3211970001844a404f21223046d80c7411fa0b9901df811fc1c520eaf03f6822a42132109d034b813b40a060507043181e1c2162001100398366c231210b501b481f8c021a0a1706a680dcc01ee07f700d18248c1a9e0327084d400b62452050302838218c0046063b005a8190c08fe08fd089481804209607c1018e8236c17320e29035e821c4112e0e05011d8033c056e0a970715808c402ce016300aa81ee4005a091d0673814b406e60abf002b817c4015e0357002c8176c005d00af835e821c41d5e07bb018e811fc17ce0d5901a6802c400aa0378802cc140c157e07b9029682474056e00cf035e8225c10e2104b075781eec08fe031d07148236c11fa0b99039481c1c20e604f702768141c06a60c7905b580b1c00b607c7002c83fac015e0421025684712015f087103a181e842096037505cd82de4065e096704af8282413ae01db00568309200b705bf054d827ec1ced0059805881ee40a5a02b700658033c112e087101df81e7c0e8207050431802f404260c8303de812b408420375018982de4007e0967042a820c414120b5900ed8012e00960eb68017c140c11fa091d01b982afc0f72052d067380adc019e06bd043881e840f3e0b11057a82bbc15d2047f082580c741c5205e7075781eec0e82070503a181ca40e0e06510017800a40bae005b005782f9c1ab200b1002c80de6141201db019bc38d40f8d01db805e80b04014100af8281823f4123a0373055f817ac0c720ce702fc81ee40c2a0633030d8184c20960eaf03dd81af413ca0623018e8177c11b60b99040b81e7c0e82070503a181e840e5207070839818340a0e0637027b813b40baa047f0315817ec0bde0353019b831e40bca0ebd05b58488c103e063d02f080cc40c0e04ad0318802bc13f2046902338187c0c4a064101638108406ea037905bc81034153605ff032781f1c1ece01da8163c102407f2091b00f4c240c1f4501db81df8180c06ea041b05bc8184412ce095f03258251c030b0c1502e7402be084e041f02048462a00b702b700bf8033c10e208db018e823f4173203bf023f838a41d5e0817083983fac069a00b10030800041a7e0059002d80d4c1d920edb0785831e4164e0b6b0598845dc02f200bb005082d44058e04b900c2807a200af07b903e080dec1de207c7054d812d4080e04208016c140c0f82015503dc8058c02ce05070431811fc1df610a1077880d4c096e0a8303e34008e016a1229023f823f4225208a30459834840046079903b982194005a089704d48290c14c2092304648233400ae079100578172405ba057f02c0837ec0f3a054b02ae81e540f2e01c9034f8076c154a00d100cb839bc0306017701ac81a860642034c834fc1e540f220dff03c7402be0f32079100ad820cc06be08c901b28248c121e047f00168225c10ca08ad0457823f423f601db034f81e540a92031f070582f541bda058301c780d340d2a00af03ce802441dca00c10055802920d3f079903c88056c112e0865023f82a941cde023f00c180d64045a034d01a28085c063e032100d681e741576005d82a5837b200af09a9053082334118a035f046480d8c06ca0a4304918241c12260aad001181e642452047f005a823f41a42077300168225c116608ad0457822c42252074500b08076c00ae0795018f82d9c069a05c9026c8040400b90057823f8076c0f320161083981dcc005a0865037d822cc00ad) (ReplayFast.packedGroup 2 0x239815180a8417f5007581cb823e410ea02bf011c821c420e6047f045a81cfc0dfe0945049b824cc1452025907ea803ac01ce00e9080080c9c00ea0faf004ec157424210075815f80274105e00db059a8210c1d6e0a0902e1827ec00e90259837f81cfc10e2047f02158356414620a0901568092404ae025901618288c10ea1073005e80a8c0542))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1053076e82c94165e0ae70576809641faa00eb007383ed42002082f001e804f4027602c30188c3ebc0b7e09c28161c08e414120ad102e18125c14e5025986ac828240586) (ReplayFast.packedGroup 0 0x9dc23ac11ca06f10381841fc1a6e))))
def a4 : List (Nat × Nat) := [(17,0x3c01c20c005c02d4152099044021c050011), (22,0x3c01d20e106683001700b505482641100800240104050011), (23,0x3c01d20e106683001700b5054826411008003e0104050011), (26,0x3c01d20e106683001700b5054826411008002080a0022009), (37,0x3f81f40f6066032010806e02200e006402e00a), (43,0x25c11007803981700b605702a414808804301c00820370140080022008), (44,0x3c01d20e106683001700b505482641100800380104050011), (45,0x5f01fe0f907083601a00cf06682d413c09c049022810007d03a01b00c003c), (46,0x7f83e41d00d805c02d40f0075), (58,0x5c41f20e607083341700b5054829c14009904b824811408604202000fa07803601800aa049023810406e01e00e0050022008), (76,0xfe07d03d810804401e00e002800c004), (78,0x7f83e41c20d806b834818c056), (87,0x7e83e41c20de0680334132060), (123,0x2e20ae049024011408604201fc0fa07b038812407c03000f0070022004), (157,0x17e0be05302200f907483981c20da06c03341900b805a82c01440a004e024811c08b044021810808003e81e00d806002a814009204702100f006e03000f0070022008), (194,0x10007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60d706a034c1a00cc06583281900c706201e60b5), (237,0x26c0b603f81ec0de04101c00dc04c016), (244,0x70836815e0ab050826412408a), (284,0x31b83681840ba03f81f40f6042), (300,0x31b85f01f20e106d036019e0cd06102e814008604202000fa06c030015408403c), (355,0xf907803a41c20d806a03341620a9050025c12408604202000fa071030012408203700f0070022008), (392,0x1f20f407083601ae0b804302100fc078), (411,0x1f20e106c033c19a0c805001f80c0048), (847,0xf907b83d41b00d406603181840c00440210090040), (848,0x6c02e016a0a004c8258110015)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc3017180bac081e0161004b81f54232e071d08978202c10661223000183b6c0836058502ae8157c0fee00f102338243c122a0373091b8304c00f60a1705a480da4022e0013087881f8a08cf055f02aa80c74114e08a9047e83094071e009101c28239c143e0feb085c81196033e09c8820dc465c0006080b03ea80c74115608a50453822a409ee04ed02818141c11fa054902b8847740fda123705ed831f4122a08d9073e80dcc032e01ad090e801ec0fee0feb01b480c9c095e0d1306834025e063a047f004b4103e063a08ab045481f140f8e10b301654030e08fe031d0714822ac114a08a704548172410c608fd038a83cbc0f8207d1076d820cc02ae0b2106788488c018602ed016f82ac4100a0d2305f380d34081e054902c281574143e07f3025d803c4033e04df008481254022e013707cc8296c0cb20bda8207c22940e2a07c10453822ac11520f2f076d833c40fa207e908ee83fb20813069905f24030e063a047f04018025e125e0545016581614072a038e802bc48a4006a05c90016813dc09da05030011802d408fe0f21082583e3c05c602eb0843822641f5e0f6302a2816140aaa055d02b08400400ae0dc90393848a409da04f7001a8008c1e4202eb017183ebc1ec600b5023f817240a8a058502aa800b40a06104b084383e3c1132056102ae8400400ae0dc90381824bc10660161017a8141c10c61129004b80d6400d6106101bd83a2c14460ced051583d64143e023f009b812ec045e0c7f07ea814a4144d00978914813b409ee0035001183c8405d602e307d783d8c016a047f02e4815140b0a055500168140c2096108707c7822640ac2055d08008015c1b92092f0419805840a0e0863047e844a401860aa101c78024413ee038502d18238c1456023f0098808bc2172009701a14030e245204ed027b800d400460f21017580b8c1f5e0f63005a811fc0b92054502c281554005a050308258421c1f1e089902b0815742002005706e481c0c125e083300b080bd40a0e0863018d8030c045e023f05158168c06f603d781a98267201870023001683e3c24520503082580c7c1eb200d1018d813b409ee0035079080bac05c60faf07b1802d408fe05c902a2816140aaa1087044c815840aba1001002b83724126a09330381824bc10660161017a8141c10c608fd08948025c01860373091a814ac06f60a2b009b8285c18fe000907ea82904096a0ced020e40dee0b46013382d58137a0187104b02ae84004063e0f5900cb80c6c0e060f6302a2824bc1e42016107c78244c123a092306c982f441fe611db02d5816a41bfa00090513823cc148100978914813b409ee0035001183c8405d602e307d783d8c016a047f02e4815140b0a055500168140c2096108707c7822640ac2055d08008015c1b92070304978141c11fa112901a982f44133a091302d180dcc09960983091a80e74133d0057891483d8c0a8a092f07c78172408fe08fd0894823e40de6098905388015c06e600ad018f80c8420c200c306eb83d641446049d00688065c1546013300c18028c012e0176802bc48a41ec60545049783e3c10c608fd0894823e413120a7101b980c7c123a0dd707ac83fcc093a0d19009a82a8a006b002d09148140c0a0e0863023f844a4006a031d07148015c06f60871044b8381404760a93071581eda06f700570914811fc006a031d0714822ac005a04f702768140c0a0e08630011802d411fa112901ba84274059607d508cb838ac0006023b0798838141afa0bdb042f8382c23b902cb818e822ac114e08a9023f80b2a06eb086303db81f141c560de905f24015e2452047f001a80c741c5208ab04528229c1152002d02768140c10c60023047e844a40e2a0f2f03e081f441db6083300ab82c8419e203750438842a41c0a00cd00658015c008210f101bcc004c0fbd037589148140c0f82031d04558229c115204ed005a811fc11fa1129084e8200c0597092f02a28170c17ca058501c78024412da09f706858286a006b002d09148140c0a0e08630011811fc11fa112907908412c1f1e08990715808ec047e02cb07b1800d4125e0545046e8237c071d02cb8431821c420f20e0507ac80c7c1c5100358431848a40a0e00230790800b41f1e0e2b016c808fc04760235044c8140c209600b5023f844a41ec6092f02a28170c0b0a02cb001a81c0c21060c86801ac3d8c0b860545049783e3c1132083300b0811fc006a08b50498828ac0b46035d06758310c1eb1035d86638137c1faa05ab07d7802f4042a026f04c640b2e2452002307b18170c0a8a092f001683e3c1e4205030283811fc11fa1129047c8262414e20373005680c7c123a0dd7024e848c2006b0f6302e181514125e0a8907c7820cc10c6035901ab80d4c06aa0c8b0702835f400760f9904be821bc10d60de30414822d41eb2073f049a828ac01a20aa30762848e4239205a30096806ec00320839050782674024a0faf044780b2a005b1229027b813b40a06050704318008c016a047f047e844a4005a05c90017800d402c202e3017a80bac1b36027906cc82884115208a70452822ac063a0eaf046d82e64232e071d089781fb41c5203bf09118000c1db6035d08ac827fc020e07e3008b8463418d6007b08a240d761b32112f076d8000c0e3a0357009d81f8c058f00eb067980b0e022e0d16809dc41cc08fe0075821582a6c091a040d020783e8c18f20d1f002cc251c13ae0a1c801ac140c005e05c90839813dc09da0507023f823f40e2a0751038b81cbc0f5e0f2f079081a5c1db6031d07578236c17320871017680b7c16420cf103f480efc100a12230691842941442034d01a1845640fbe0a1f00a8846340b0a010700398275c1a26011903c182f4c0551002f83e080bac0d79002d8839848a409da050302838218c004600b5023f823f42252002d0017821c400b20161044b82a5c046a023b011e808fc057e02d9070280d6400de006b0034801941c521061061a82f9c1d16032107ac800d41a2e0875016380dcc11f2007504768233c0275) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8b4801ac008c1e421229023f802d4005a0e3b07b18225c05d608710521824741fe60a61047c8244c155a0863089483c8c2096043508c9844f412ae0399072580e5c0b060faf08308275c209a0e0500ad80554056e095107ea400b610c60023005a848a408fe08fd08948141c0a0604ed027b800b4006a05c9002b822a4114e08a5045580c741c52) (ReplayFast.packedGroup 1 0x5787b18225c05d608f904318085c1e6a022d01ac801ac20c20237061a80e5c0106036906ef8006c003a0941068683f542412))))
def a5 : List (Nat × Nat) := [(22,0x7803a41c20c005c02d41520990440104050011), (23,0xf9078038419a0c805a8204090041), (26,0x1e00e106683001700b505482641100840240104050011), (43,0xfc07803841b00d006002e016a0ae054829c13208804302100fe071028010407c03701780a004c011), (44,0x7c83a81cc0e406102f01760b805a8290144094), (58,0x3fc1f20e607203841b00cf06683141840b805a82901440a104f02701320940490230114060), (75,0x10007e83e41cc0e105c02d414809904281f00f0037), (153,0x10007f83ec1ee0e106e0360140060), (157,0xff07c83981c80e1067833418a0c205c02d41480a205082781320940490230114060), (353,0x8883200d0055028012408c008), (355,0x155019009004501a00aa05002781240600200088028010007), (357,0xfd07c83981c20b805b02d414809904281f00f0037), (430,0x5f82000fb07b83841b80d805002181080800388180082037), (442,0xf907803301900c005a826410a08003e01c40d004802080dc040011), (444,0x1e00ce038004401e007), (445,0x8003fc1fa0f707a03841b80d805e02800f8060), (491,0xff07e83ec1c20a104e026412408a), (516,0x3f41f20b504c82140fa019), (519,0x3e41cc0e407083201700b5052026410a07e03e01e0090037), (562,0x11106401a00ae0500248118032008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ed04758239404720063862382cba00bf093101e14008e054602a1043a83c84112e016107f98085c1c6e0025075c8036c166a120f04218222c1d6d0009843a820cc01a201c9001e804bc027209d88001c02d42452047f08948008c0006073d03c681e2c0dfa06fb039d81c8c0f320f6504328205c1dfa0009071d8290c14c20a5103cd8243c243a077308f48225c00ee0955002b816040b06079d02e48152c0a920217006081e54045a0e0d011b80afc055a0cb700454002600060799001183d941dfa031d039181e34016a1229023f823f4225205070281813b409ee078f004781e441066089900318172400ce02e9016e81e740102035905f38002400be020d048a822e41fca07950621815241c16048b02c28115c0aaa055d0117c1a4c0899020d818e811fc069a0be7002a848dc18260549008381614026e0a1f0094812ec03a701d3026f40206000607990031844a411fa1229005a8008c1eca04ed02e48019c05ba079d004781e441132050303c7813dc063a0865039181e340e7a047f004082454122208d5045c80dcc243a11e9010681e541886054907058122c0b0a038f022b815540aba0b9f0048811340f2e052101c281abc0d260cfb067683faa041b0791023f82a941cde013100048470417cd0081800181e6400c61129047e848a4016a002307b2813b40b920067016e81e74011e0791044c820cc0a06078f027b8141c1dfa031d043281c8c0f1a073d023f848dc1826054902c281574173e055f03cb80834123a0905029080b1417ce034d00048015419da0a170198808f4022e08f50117801040102037c8162c1e3c0e4606fb037e80d4c23820ead008b83b6c19e20a168106c48a4000607990031844a411fa00b5001183d9409da05c9003380b740f3a047f02a4816140abe073d03c6813dc173e0555004781e440a0e0efd018e81c8c0dfa077308f480dcc121e0923070580e3c1bfa009103c980e14096a08e30473824a413a50067804b81e6a00c7000303cc8023c0f2208990419848a40a06078f02838008c1eca0efd018e8205c10ca0723039d81bec0f16073d023f823f42252022b011a808f4047e02bf08e082f9c0012020d055b842a40812079502a480b1400be006300338041c02120c13006b8245411aa09e3022b80e3c007a087304b88024410460ea1041b80e12058b078f000481e6410ca0791077e822640456023508e0808fc047a083307988010412460bdb046a819641b7e012d0086810cc0497013903c9408362452050303c7813b4016a08fd089481e6c213a02ca8047c000c2452050303c7813dc09da050703cc8008c1eca0efd018e821940e4606fb037e81e340e7a047f047e844a4141a0eaf046d8225c0f2a0b9907e88023c152e022f062a8172405ba079d051083ab41db60b2106788488c02760793010d846340ee6007b00c7c247406e5013b823f82884027609fe8047c1e3c1eca0723037d81bf408fe0235011e800d406ae0353075683b6c16420cf100868208c06b20c44801ac2f9c005b11590013c0024020d00038011802d42452047f047e844a410c6002d071d8290c14c20aad048782474004e031d090e82e641c520003001a8063c10e202eb0702804d4011e020d02df8015c1bf601cc8106c1f5c1ad6083300ad8389c0fdd008f823f80c741c520863071d82474121e121d001a8063c10e202eb070280adc026a00cb011d8225c102e0923047e8083402c20a930826808b4151209950100807ec0ef20739037c8085410660e9d006b82a9402520f99009681df403a60ec50765804940a920e0b044380a7404d2024b004782d6c0d8e04588106c218c1c76091d001a8063c10e202eb0702808ec041a07b7078e81dda041b0863071d82474006a018f043880bac1c0a02b7009a808ec112e08f906708073406d20ddf04aa80fbc0b0604410216830cc209a022d05b1807240ef901cd8630801dc1066015b071381df2031f119703c381f5400f6015b002b8202c00fb02e3079a400d611f20e3b03e88200c19ba0783044d821c400ae0369005c8201412aa02df04bc8160c056e05490619807240fd100038914811fc004e031d0714800b4155a08fd05cc822ac102e08a504538298411f20a43049182474120e0913005a838ec10c600230894832c41a6203bd01df800d40006087101758225c1c0a023b008c80644056e01cd02df837b400ae058102a5830cc1076007b055f80d9c00fa007702ae81584173e02b1024c80584152610cb08ba81be40eea077f044281654045a020103bd8070c032e00e7029183b2c021e051100b580024080a018b00c783fac0d060fe080e6c11fc063a0e290431821c405d60e05015b8032c019a023b044b8229c114a08ab047c834c4102e0923048e82ed4072e01610549841ac045a020100fd845d40e7206f903ba81e24041a0c3d050480734053a02c5075b83b2c106a1223020dc003c16a10397844b824740e0a074103cf82afc0eee07bb03e3832dc187e0c3d010b8022e159601cd075c8020a000708f9071d8218c0d7a1197038e844bc0f0e01610001801ec00220edb005c831cc00ae008b04058030e042e0082801ac009c114e08a50455800b414c208f90698848a408fe031d0714844a41486090f090e8248c123a08630011802d40e2a0f2f03e081a5c19ba0783076d821c400ae036906ef82c8419e20805068682554002202df02c08464420120feb05f3845fc0fbe0f55026c8107a004f002d05218247414c21229023f802d41c7608630011844a41e420f6307f9821c405d60897005c801dc00ae0faf010b800d41f1e083300ad839041e6a0237011f80afc06b2006b0034838a401060cb7004282a241d3a0e8b0190820a4004e084b041e83ae41eb200df059a4015e11f205bf067f843340b010035801183c84006a016100168298422520a43048e83fcc00ee00b90914811fc016a0e3b07b18225c05d60863010b8015c045a042b011b8363c1fa9005780168298422520a43048e8008c1fe60077005c83c842452047f005a838ec00ad) (ReplayFast.packedGroup 2 0xbd014f80a8405460e43076c802b4001200d9007a82a44041b09bf048b823ec00ce09e3009cc3f9c08320ada807ac0c840666008a806cc21d401b600d90060c0264011f00f5075b4022e0546029d015080a7c10ea023d050b8400420aa0fd50075803a401320ecf0044c20bc10860b348012c21d4109e082f0012802640103082500444019e116a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x863017582a4c047a0303068b821d420e60871011d8381400d210530035811fc06b20ef9076e82c94210a0065015f808fc046a0fdf0180816fc0b86057702b983ebc1412) (ReplayFast.packedGroup 0 0x1eb0507013c8225c1eca))))
def a6 : List (Nat × Nat) := [(1,0x1e00e106002e016a0a904c8220050011), (4,0x29814a088033412007d03601a80b405502801340920470180044014008), (17,0x5c41e00ae048021810808003f81f40f6055024811c07c030011008403c01c00a0044014008), (18,0x9701fc0fa07b037011c07c030017808804201e00e004401a00a), (19,0x14806401a00b00500248110032011), (22,0x2900c806282e014009904281a00aa0500248110032011), (26,0x14807c83601900c505c02d414009904402140d00550280124088011), (43,0x3fc1f20e807083601700ae05382180f0026), (47,0x1c80d40640314108044), (49,0xc6c5a7051027804401e), (51,0x2d3830814409204302100fe07d03d810804401e), (62,0x1e00c005701fc0e205002080bc04c020), (64,0x12e037011c07c03001780a801c007), (68,0xb882100ca04400a0044010005), (69,0x5c41ec0e106c032012c08604201fc0fa07b0340140092047022008803c01c00a0044014008), (71,0x3f81f40f6064024811c08402200f0070014007), (96,0x3f81f40f6064024811c08402200f0070014004), (97,0x12e05701fc0e203e01800bc04c00e), (108,0x1fc0fa07b02a812408e045011007803800a), (122,0x10107c83c01d20e106683001700b5054826411208604201c40aa05002480dc022008), (156,0x1d80e1066830c11804c), (157,0x8003fc1f20e6072038419e0cd06283081700b505202881320940490230114060), (199,0x2e015e0a90530290110028), (230,0xa603501980c505702a414e07d03880dc04e011), (233,0x10007083781b00a003e81800ba04d), (262,0x169c1e80e106682f41700b504a024810c08403f81f40f604c02100d004401e), (279,0x1e40da06b034c1840b504c824806a019), (293,0x19c0c0025811c08000f), (354,0xe10640300142099034015c0a004d0220100060011), (525,0x14104f017807c02000f8058022007)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97504b1810dc14a6022501b482e5c0a36123281b4c225c1eca02eb0438803a40a82047f07d7802f404de056b01b480d6400de0a01026d80ba4093202db061940da6017a02eb00b08218c10e20e05011d80b4c01960e570167800e4188a0c8b0100807ec053f029f01b3c209c06bb08310007403d610c6047f071d83d8c10e205c706fd83d640afe0f8f0737820cc11360157006880724156e03590037804dc05760c33016f83ebc189a0e2f080083f540013019706d14000e016a1229023f844a40bde0003077180c04060a02fd017d83f7c1eca0f21007a838ec1ec6087101758225c00120f8f012080d6406ba05bf06f6837ec1eb2106f083c40d7620a60f65089483c841ec60871017583e3c0482006b077c83b7400ca006900748225c02c20863047e83ebc017a002307ac81524063e05830517809bc0692105b01cd81bcc119e08eb04728238411a203a3059280cce00ce02a30197c268c045902a3810b80864053b0ff3048e80df20483086307028022601960db28011c3e3c106600e9079083d8c112e02eb04388058410c61079073780724047e0131015d801a400ca02af054b82654007a02a1014e80a8c040201fb041483b3a00130003017d80bf41e421229023f802d40bde11290771803d41c760f63044b83d9405d60301047e841cc004603590037801ac1df200890004816fc144209ff02c0828041faa055d02d9816d409561001013580c4c20ee024108b240c4e1fe602c1848e8097204d708cf04b94097619f60cf9067783dec11dd0089823f83be41eb20549018f8123c0b060a2f01a48116420b6039b02318491200130003017d80bf41eca112907d7802f4004603590914811fc00d60ef908428019400d2006f007483c84016a05ef0771803d41c760f63044b80bac10e20161043183f7c0012020100fd83adc141202bf016d808b4042e0219010a83fcc1faa091d02158262c011201730264812e40b02020d813780b3202e702fb017e83f541d4e0a050499824d4084d0089821583ebc159a04e10800812e413210023800180bf405f600e90790848a408fe00b502f7844a41dc600f5071d83d8c112e0f650175821c402c2086307ef80c1406020e05011d8032c056e0a970116800e4188a0c8b0100807ec104e08310011815fc1bf6054b061983d6405620c7100e78070c111a000f07d782c4c1faa0013000c83cda001f029d00074008e000602fb017e83c841dc60f650914811fc016a05ef0894803d41c760f6301758218c02c208710702808ec152e01fb010080c04060a00cb06228225c045a08fd02df83ebc0112104d010c808541eb20ff307ea81524063e048f048e829fc0856031302c18384408b2098b01b88008c04de0955022e8049612d6056a8074c1c0420ad0089817d80bf41eca0faf005e83c841ec608970175821c41dc60161043183f7c060a0301070284134047602d3006580adc1fe6022d04ca836cc00720c45064582824123a0219010a80b04104e0831014e8262c1faa042b0189802240e4a000f87658003c1d6d0089817e80bec1f5e0f63044b805841fbe030301828008c099202e9056a83d84200208b507328065c0e0210f307da4008e05f602fd07ea83a9c144e0a048004c000c05f602fd0790848a408fe00b502f7844a41dc600f5071d83d8c112e0f650175821c402c2086307ef80c0c060a0a93011d808f4057e0e05068b8282406b2006f003583be4210a000902bf828040a8e0c3301358073c1a820a73084440026000602fb017e83d942452047f005a817bc22520ee3007a838ec1ec60871043183c8405d608970549808ec1c0a006b01ac83be4210a030500b080c0c047a0d17043a8019400d2006f015f828241fbe05bf07d7802f401b20e43050b8041c015a100100048160c186601cf00b982b341faa00eb00748026401120eb68004c3b8c06020305017d80bf41e420161044b808d4047e108502df83ebc0542029f015183b640012100108398414c1dba0b25043a80b641fbe047f02b7809bc05d20023010682a82004702fd017d84004210a087507ef80c1406020ee3019080ccc00460f0f048e8262c00cd00f5817d80bf41e42016107b28218c060603050180811fc0a0e04ed027b80db406de00f507c782264024a05c9017180bd405d60faf07b1824bc0a8a058502ae8400404b60f59018f8361c145e0a7105d14096e01a20197050b839f4026e035905518127406f50125879083e3c1132083300b083d9410c6047f054983cc4046a023f015f80b6406b2006f0035800f415120ef9041480b7410e20ab707ac81524063e0a2f05548490c18860e43024881254015a0e9d0157804a4025602ad07048224401aa00d3044e8300c04b608d307da8097400260124816ec3e3c11320f630497815140b8605850841806de1ec6035d02d1403d606da05ed0283818dc06de02fb017e83c8402c2061907b28218c0606060d01828174c060205db07ef818ec0c86047f0315817ec0c020279043880bac112e06510549808ec047a0e0501ac801bc00d605e9077c818cc0bca1085007a818841eb20549018f8123c0c7e05df051780d240c5e0c43022c80eec0c060107050b804340c4a100100db821d415ae0cbd019380cbc08c2044b022f8118c0c2e0fd502fc817840c12061d03188137c09c206410075816fc0b86040b0202831641d8e064f07d78192c0c26061102ec820bc017a09eb07b383f2c0bfa05f107f9847840b9e0c0302fa403d605f602fd07b2809e410e20863079080bac112e05070549808ec1c0a006b023f80d641df21085003780b64057e023d027b805841fbe030301828345c01ea02dd05048280404d604b502578422204d70f2100b08225c1eca0863017582a4c047a0d17043a821c404760e050032801a405b20faf005e8390c053e02a1014e80a8c01b20a170800812b405d20fd502b3809ac01d610a707678026410860b568174c3ebc095a04b304cb83f5205bb02790175824bc0a8a049704b38161406ba05a6807ac0c1405f602fd07908058401e9) (ReplayFast.packedGroup 2 0x2fd874281da2044b076d03ad80b84086e0963039081bdc0ebe073703b7824bc0b8a049706578167c0ece0551005a846bc19d20cab00d5806640ec20cb903b4402d606b2006f026d4000e225208fd0914811fc016a000305378171c124a0f6b027e841a420e2057f02c080dc41c760ee3018080c1405fa0fdf02a3815040732095507b183d9401ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x30f01fd8369418ae03d904a340c160eda0721037b81d7c0e6e076106b7832e40ece0cf503b440c060eda0289014180944049a0767018f8123c08aa03a703b08359c036a) (ReplayFast.packedGroup 0 0x369801f8104c0eca))))
def a7 : List (Nat × Nat) := [(1,0x7083001700b50548264050011), (4,0x148064015c0aa0500278124088008), (7,0x7f03e81ec0d4066032010804401c008803c014004), (17,0xfc078033012008604201fc0aa0490208088022008), (68,0x5041200710268080022008), (90,0x10007083701b00d004c8104042011), (116,0x218108043), (122,0xf907883a01c20cc06402e016a09904802181080780248104022008), (146,0x3f81ee0e606b034c16c076), (185,0xee06f03401520a204c824811204e), (219,0x17e08003dc1e80e106e03601780a0043021010007c0388180082037), (262,0x17e07f03dc10007f03d017807c037), (274,0x1f00f1070836019a0c005a82a013207f03e00dc050011), (288,0x300120080038813408203c01b8080022008), (301,0x8003fc1fa0f707a03841b00cc06402f013209003e01b00d006002b81540a004d02480c0022008), (302,0x7f83b81b40be05802bc14809e04e024811c02e), (309,0x33813c090047821809e011), (334,0x7702f81540a9047021810802e), (335,0x1fc0fa07b0330190084022008803c01a004), (337,0xbe05502a411c08604201fc0e206f), (352,0x7f83b81b40be05782a414809e04e024811c02e), (366,0xbf05301f20e106c03301700b5050021810808003e01e00e2060024810406e011), (372,0x5f81fc0e106f835c10c08404001d80e203e), (382,0x1aa0b805402641280880438158050018), (384,0x2f00f8070836019a0b805a82a013208804382000fa07603400e006e028), (386,0xbc03e01e20e806c034019a0a804c821c10007d03b0120070028), (393,0xff077036817c0a90520278138092047021810802e), (407,0x7f03c010007f03d01d80e206e036014007c030), (409,0x2d383f81e00c205f02a81520a2049023810c08404001fc0fa07603881b00a004201f00c004401e), (430,0x7f03e81ec0d406603201080440110078034014004), (435,0x3f81f40f606a0330190084022008803c01a004), (436,0x4401e40f107603901bc0dc06803341840a8051024011808702701300600280100044018008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97704e2404560006076103ad821c410c6076d0173844a4016600bd006380a4404c20763039081bdc0ebe0737045a833d406fa0769065583304177500ed8001801540ec6076d03b581c8419660edb037b81bd41646075f039b822d40eb60863089481dbc125e05c504b0832bc0ece00df008a80a5c05e204410221810f40862044503b081d9419e201ab0226832ac01da010f00c08045c223a0e2902258418201db06f7037a81c8419660edb067881dbc195e0767049781d8c1646075f039b822d401ce00ed03b480cac095e12130235812740ad20e7e8226c06ac125e0863073e835241c52106100c08112e063603210191847520883076b03b78171412c20caf03b3824bc0ec6076d005981c8419660edb037b81bd41646086302058329c08660cf100d5811041a920293008b83bbc09b604dd024d812bc0976076905b7809940aa202848220c1db40ed6076f02e282584195e076700598102c086601ab037b81bd40e420cb3076d833c4194e092f03b182c8c0ebe0737045a8218c09d204f3073f82e8c177a049d02d28449c2426055101958485c0ed203210132838a42431043383b68329c0e420cb3076d81bdc0dea0b2303b181dbc0b8a0961065781d9c01be092f03af81cdc116a076105dd813a409e60769073f826641746026500cc8127407ea05a50465815441a0609a7014240a5e022a00030390832cc1db606f7037a82c8c00aa076303b581dbc0b8a0961065781d9c01be092f089481d6c0eda00b303af81cdc116a029702058110c087a0431022281d840eca0cf100d58106406b2006b0714841841b72031b019080c8c0ed2099d0073829e41ff50419837b81bd40e420cb3076d833c416460763006f820bc0eb6086309018483415c200b7005d8011421a60da08205c1c8419660edb037b81bd41646076303b581dbc0b8a0961065781d9c01be092f03af81cdc116a053d04ef824340a2a0bc505de839fc14c60883024d826740b6204e5041a80c8c06a60c5d01e38405c17c50297808a801542252000303ad81db40166076b020581d84087a02968205c000c0eda076b0653804540e420cb3076d81bdc0dea0b23002a81d8c0ede05c504b0832bc0ece00df0497844a40eb600b303af81cdc116a0cf100ab806ac08160d49014980464026e028106b3809540ed20b8901958127420c20bc28205c06ac02ae05c504b0832bc125e04e90279839fc17460bbd024e81694224e0551090b8375406420e28814bc1db4194e0721065983b6c0dee06f5059181d8c0ede05c504b0832bc0ece00df049781d7c0e6e08b503b082eec09d204f303b4839fc13320ba300cc844e4093a03f502d280a5c119605510681805da022b00030390832cc1db606f7037a82c8c00aa076303b581dbc0b8a0961065781d9c01be112903ad81db40166075f039b822d40ee200bd01708098406fa0cab01e1833c4022a0157090080b5c0886043d02188480c0eca006b0830836e4065a07690202c078401ce09ca816bc000c0eb606f7037a81c8419660edb0678844a40ee200bd090081d9c0ed6096102e281d7c0e6e053d04ef82484124e0c1f03ac8480c23fe006f0034801941c521061005a836e409ba03210191812741306076900f2820dc18460cb5016b80f6602d2017a81e1c1dc40e420cb3076d81bdc0dea0b2303b181d9c01be076b03af81cdc116a0761021e8305c0a7a09df01f682484183e0b6d01e040df60006076d03ad80b84225200bd0390832cc1db606f7037a82c8c0ec600df0059820bc10c6075f039b846bc06b2006b0032838a41b72032103b4844e40522029500638216c10a60ee1059d806ec00660128802ac44a40006075b03b6802cc0ed60863002a81dc4072e0759005c80df408fa0471023b812040ed20767013280e6405ce11f281ccc1dac0b820437083981db40e4206f703b78093c125e0497052780bc4243d037d800181dac00aa077102e0810dc0eda075b019480b9c06f9039784908488206fb000303b5801540ee205c1021b8258c2252075b03b6802cc0e420cb3076d81bdc0dea0b23041781d7c0e6e08b5043180ca410e2036f065582f0418360921049381d940eb200b9000d8031c052200cb0182833c406e30151001e40c160eda0721037b81d7c0e6e07610182832e404ca076881b7c000c086e05c10194844a40eb6076d005981c8419660edb037b81bd41646082f03af81cdc116a086301b6833c406de0767018f8123c1c520d0501488032c1ace07690742845bc0cbe0cd481b7c21c410c6024d006d806ac154e0bed014b80d6400d60e29005a8379c06420c3681b6c000c0652112903ad81db401660721037b81d7c0e6e08b5043181d8406da0767018f82fbc1c5208cb01e783414068e07690148833f206db000303b080ca42252075b03b6802cc0e420cb3076d81bdc0dea0b2303af81cdc116a0863012680da406b2006f0035838a420c200b5074d836e4064208cb024c81da407ea026500cc833d401c609a681b4c1db4049a075b0438802cc1a0a0bed01488066406020769013380cac079e0ab48194c41cc0e4206f703b7824bc092e0a4f04ce80d4c17bd005588948000c0eb6076d00598218c017a02e101308015408fa0477024081d9c23e6024f83b081c8419660edb037b81bd416460767006d833c40ed6043704b181db40ebe0737045a81dbc125e05c5024b8293c0b3e055102a181534050e03c3081280a4c20320ca70727401560006076d0894809840eb602e1005e81dac086e0963005981c8419660edb037b81bd41646082f03af81cdc116a08630112821c4018e00cf01488032c03220301065580c1419e20115014380944049e024d03b380c7c091e0e2906038278c08aa045904b880edc00aa0357077780da419e60cd5020983f84204e09de802ac10dc0e420cb3076d81bdc0dea0b2303af81cdc116a0daf01a6801540656032904618028c0ed2110703458322c01f6018a81b4c1bdc0dea0721065983b6c19e2043704b182c8c105e075f039b822d406ae0eef0266833cc06d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x737045a80cac178e034d0030833f403660357072e835940ec902978279813a40006076d065381d9c063e112903b8809840eb600b3029780a5c19fa0769019580f3c22fa046b01ca82eca052f000303ad81d9c063e0e29089481dc4017a117f06f38303c1d0a034701ab80d4c09aa0769019682324119608c3022c8028c12e20381081880e8c1e4e) (ReplayFast.packedGroup 1 0x8830fa3050a83ffa07470761006580a440eda0721065983b6c0dee06f50591820bc0ebe))))
def a8 : List (Nat × Nat) := [(42,0x7c038419a0c005c02d413208804201c0050011), (118,0xf807083601800b805a826411008403e01c0050011), (138,0x1f00f107083601a00cc06002e016a09904402100fe07d02a8120050011), (295,0x7c03841a80cd06402d415008404001f00ec07002c00e0050011), (331,0x17809b04402020fe07c03d01e20e907083601a00c906002e016a0b304c822010e08002a0134050011), (363,0x1fc0fd07403841b00d406803001700b504c822010e080038016009a04902200e0050011), (386,0xbc03e01e20e806c034019a0a804c821c10007d02400e006e028), (404,0x4001fe0e106c034019a0b505402640f8028), (436,0xff07c03841b00cd06483001700b5054026411008704001f40d005501b80c0050020), (438,0x2000ff07c03841b00d006683001700b504c82201080800340120050011), (439,0x7f83e01e20e106c03341800b805a826411008404001a0050011), (440,0x110048013c0920300088038018008), (446,0x3e01c20d806603001700b504c822010807f0340154050011), (459,0x1fe0f1070833415e070), (460,0x1fe0f8070835019a0c805a82a013208403e01d80e005802080e0050011), (465,0xa084001f00e106c035c1aa0d005c02a0132094044021010006802c812007003701800a0040011), (481,0x2000fe07603a01c20d806a033015008804201c0090028), (492,0x15406a01700b605802b8154088014), (514,0x6b03200fe07602c015c0a004f024811002c008), (517,0xff07403841b00d006602e016a0a804c822010807c0380104050011), (524,0x1980c0054024010808002a814009203801b80a0040011), (537,0x3fc1f00f107483841b00d006602e016a0a804c822010807c02400e006e028), (544,0x4001e80e106c03541a00ba050827813209404902280c0054), (550,0x10007f83f41d80e106c03501900b805a8264124090045022010e079034015409a0490208044010005)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ef041b832d405420169072880b3201df0055000181dac09f604ff01a78065c0e420cb3076d81bdc0dea0b23006d803b40eb602df0022833c410e2043704b1841cc0b8e047f041781d7c0e6e08b5043181cd40eba112907028032c023202b706a48419c157a00e70077803cc02be0765063b83d1c0eb21111088381504007e0a13000b83c64063e032106e982cfc1e161015042b8210c1d6e049705044078e00aa034f000181c8419660edb037b81bd4164600db067881d6c01da087103b58258c0b8e047f041781d7c0e6e08b50431844a40ed2032b06dc84184068e11ef07028054401960765063b812b4135e03d507a381d640ac6056505c94011600aa034f000181d6c01da087103b5810dc0b8e047f0390832cc1db606f7037a82c8c105e075f039b822d410c61129005980b9c008a039703ac802e4018e02910065804640206026502888067409fe057b027d80a2c049a0767087380c7c091e03bb07148078c08b1051183b580e5c0eb206f7037a81c8419660edb0678810dc12ea0c1b04938135e0eca049d80a8839ca02070437023f8218c0e420cb3076d81bd40dee0769019581574095e106102358231c07aa11070057c33cc0ec90045800181d6c00aa00ed0173844a40166034f043881dac086e05c7023f81c8419660edb037b81bd41646082f03af81cdc116a086303b8802f404c200c7016980a44019601190081801140ece10e702a480c7c091e03bb071481164015e076900f1825d4150a09df084b8243412d6094f07448303c0ad501e380ce81bdc0dea0721065983b6c19e20b23041781d7c0e6e08b5027f8285c0516010b00a88301c01e6076504b883d1c222100af8390832cc1db606f5037b83a140d52066907f0833cc20150045800181d6c00aa00ed04388218c05ce1129005981dc4017a00c7006580a4405a60261037b81bd40e420cb3076d80d3c19e2076b021b841cc0b8e0b23041781d7c0e6e08b5039a81d74035600db012680a2c09fe020300fe825d413be092104938307c0eb20cd505bd83194015e076900f183adc00d200450785402be20e6047f04178218c065604b308308340c015e0f2b001f4040e0ee202610173802cc0dee06f50390832cc1db60cf103b5810dc0b8e047f0431813ec14fa06db03718277c1ac606e503b382dec0356024d037080a2c14020103080240d3e000600ed03b5810dc0b8e047f03ad81c840dee075f039b844a40ec204fb053e8323c1d4a0a9f065c8277c124203a9083081d940ed20759000d830bc0ee201e1013680b7c17d500ed86cc81dba00ab000303b581c8419660edb037b81bd41646082f03ad8218c2252076d0059801540ec600ed023e811c408ee034f024081d840ed2076706788055c01aa0265025581dbc125e05c504b08127408860431026b8133c0eca059f02d08039c0aa2101d008780a4c022e02850143800f4195602e1000d8481409fb0771028d81d62093b000303b58015401da047d03b0811dc0ece04ab03b7825840b8a092f03af81d8c0e420cb3076d81bdc0dea0b23006a80f1c2252076d023881da404ca048101a781d6c01660737045a8135409ca0d49014980a1404a602550531831240b3e058b02c88126c093a08ef081080c8c172e1127090a413960ed6076f04b081db40ebe073706558080c206609df048681454177a0bc50272413560ed6076f04b0817140eda026503b181d8402ae075b005981c8419660edb037b81bd416460863039a81d740ee200bd017080a5c1956020300fe840cc13be090d04938106400d20065026a8137e050e0a6d014a8216c1dc204d980dd82a8a09ab092f01298091c04aa0a6301c5831241256095904b781664055702ab075d40a5e22a60d488076c01542252000303ad81db40166076b0390832cc1db606f7037a82c8c10c600ed014b8110c087a044503b0812ac0ece031f071483414097700cb064540a5e0006076b002a803b4022a05c103b18226c2252075b03b6802cc0e420cb3076d81bdc0dea0b23043180a5c19e20157006a812ac0ece031f0714834140196013507778322c14b60de7032f83eb209570003037b81bd40e420cb3076d833c40ec6089b03ad821c40eda02e70894802cc10c6075f039b80934154a01ab014a804d402620287054783bbc04ca044b86dc81da2052f000303b58015401da011503ad81db405ce07630894802cc0e420cb3076d81bdc0dea0b23041781d7c0e6e08b5043181d8408960767018f838a41a0a00cb02558306c052d04ab814880c7c0ec2076b02e081db40e4206f703af81cdc194e04e9027980e8c0ed20cfd060582eb41bce0c0701a980d5408ce092d01bf82b1c18520b970234c2434197d0467852b81186142a0fe081d1c0a440ec2076d039081bdc0ebe0737045a812bc178e03a3067e8459c0505044b800181d840ed600550076804540ec6089b03ad81db405ce1129005981c8419660edb037b81bd41646082f03af81cdc116a00df00e48068418360d4503b281da4180a0441813280a5419e901a1800181db4049a076103ad821c405ce1129005981c840dee075f039b822d410c60ca7027980684063e0e2907b782fb41d0a100e80d0c1c8419660edb037b81bd416460763006f81d840eda075f039b822d40eb6086305dd80f040ed203f500cc8232c20c20bec808ac000c0ee201a103b0810f4022901a1800181d6c10e2086303b680b9c225200b3005e8031c026a00cb013081d8c11360721065983b6c0dea06f706788480416ca0de7018f801ac036a120305368249c0cca11cc808ac000c0eb60871043181db405ce1129005981dc4017a00c7006581d8c0e420cb3076d81bdc0dea0b23041781d7c0e6e08b503b0804540ece031f00d08305c052f03ef03b28232c029e025181a680d1c000a100480d0c000c0eb60767018f838a40ec20871043181db405ce1129005981dc4017a00c7006580a44019e0261039081bdc0ebe0737045a8329c22d6028301288301c052e03a303b48066c03420de7060780d1c06a6032d005180e040881) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb6707348284c1d0a04e7013783c640ad503d5800181d6c225200b100568015401da0771016f802f4008a034f03b5810dc0b8e047f039081bdc0ebe0737045a8078c04da019701dd803bc12ea09df02bf824840a8e054103ac838e41b4a076481ddc1dc405be1073039081bdc0ebe073701ac801bc00d200650830836e41402097f019680c8c03ca) (ReplayFast.packedGroup 1 0x52182ab8444207ab000303b8801140ed6005502e3811fc0e4206f703af81cdc116a075b0894802b4016203d503b381524063e))))
def a9 : List (Nat × Nat) := [(34,0x7083341800b805a826411008403c81c0050011), (42,0x3e01c20c005c02d413208804201c0050011), (87,0x2aa044019c0a80480228092030014008002200a), (118,0x3e41c20cd05a82a00f8028), (119,0xe907083341800b805a826411008403f81c00ae05501a00a0040011), (129,0x8803fc1f20f1070833416a0a804c822010e0560248104050011), (138,0x3f81f00f107083601980c005c02d413208804201f4050011), (208,0x1f00f107483841b00d006603001700b504c822010807d02a8120050011), (241,0x38419a0c005c02d413208804202000e005602a80a0030011), (296,0x110070836017009904b02501100500180044018005), (331,0xf806402000f206802c015c09a04901c00dc022005), (341,0x3ec0fe07b03901980c8042011007803800a), (423,0x7c838419a0c005c02d41320880380120050011), (465,0xa084001fe0f807083601ae0d506802e015009904a0220108080034012007003701800a0040011), (477,0x4001fc0e106c034019a0b805a82a013208804381f40ec05802b815408203e0140084030011), (490,0xfe07083341800b805a826411008403800e4050011), (544,0x14d07c02000fa07902b8154070037), (549,0x1c20c205c02d41500a2050026412408a0440158050018), (560,0x4001c20de06a834017409e04c8248114060), (563,0x8003fc1c20d506802e813c09c04c8248114060), (564,0x4001e20ee076032414a070), (590,0x110048013c0920300178044018008), (597,0xf807083301800b805a826411007d02a8124050011), (605,0xa082400a00490180080022005), (618,0x3f81f00e106803301900c005c02d415008403e01c00b005702a80dc050011), (619,0x44019c0a8048012406002f0140044018008), (620,0xa603300d805b02a8134092011), (623,0x3e01980c005402000f207603a01600aa04d024810407c03801800a003c011), (626,0x8003fc1f00d006202d415007c03801a4092028), (638,0x1e20ef05401f805c028), (648,0x11008003fc1d00e106682a00e004901800a002200c), (656,0xf907b83c41d20d7068033418c0a8047021c09c028)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47f039081bdc0ebe0737045a81d6c10c6112903b0810f409f60d9102058306c13be0c2704658231c10e20765028e81d6420c2110107028053c01720ce28062c000c008a076303b5801540b8e047f0390832cc1db606f7037a82c8c0ebe0737045a81d6c225207710077833c4018a02e1016f843840ede092f02a2838ec12c20caf02cf8284c09ce0d9303b38072c04de096905ee815ac12b2032b08938484a018b0003002281d8c0e420cb3076d81bdc0dea0b2303af81cdc116a005500778035419e2075b089481dc4017a076b02e3811fc018a0443020281d9c063e0e29090180b5c01660c430252837ea080b000303b58031408620765021e8110c008a07630390832cc1db606f7037a82c8c0ebe0737045a8015401de00d500ab833c40ee205c7023f81d6c225204d70297801ac20c2034f019681da404da01970202414be0ec601570390832cc1db606f7037a82c8c0eb61117020c81dbc01660e3a826bc000c0ed600c5021881d94087a004503b181c8419660edb037b81bd41646075f039b822d400aa00ef006a8055c19e20771023f81d6c225204ff026b801ac20c2034f019681da404da0197050b814b603c204e380738271a018b0003002281d8c0e420cb3076d81bdc0dea0b2303af81cdc116a005500778035419e2075b089481dc4017a076b02e3811fc018a0767018f838a405ae0c4302528277c16ce0c1f005982efc24021203065d8197409c504a5827d82aaa05af076303ad8218c0922049503b78226c12f202b9809a8296a018b0003002281d8c0e420cb3076d81bdc0dea0b2303af81cdc116a005500778035402ae0cf103b58171c08fe075b089480ae4018a03590037801ac1c5200b504bf80d3c1d16031b00e581da4094a0197071d802cc05ad00c5815c8000c008a0763039081bdc0ebe0737045a8015401de0157037a832cc1db60cf103ad844a40ee200bd03b58171c1646082f0431803142402120305168249c0196053d0295c24641b7d00c5800181dac0ee2005502e380ae413be0c1f002281d8c0e420cb3076d81bdc0dea0b2303af81cdc116a00ef006a8055c19e2047f03ad844a4016600b102bf80d3c0a8e054103b483694018a0764815cc000c008a07630390832cc1db606f7037a82c8c0ebe0737045a8015401de00d500ab833c40ed605c7023f820bc0eb604ff027d8135c06b2006b0714802d41b7201cb03b48065c057104d7802a8000c0ed604fb027f81c840dee075f039b822d401de075b089481dc4017a004503b1832cc1db606f50591803cc016201ad05168127602320d488079c01540006076b027d813fc008a07630390832cc1db606f7037a82c8c01aa01570678811fc105e075f039b822d40eb60863089480d3c0ed20197050b83c44023203570702803cc1b5d034f8417822d4065611ef06dc4040e19e2082f0431802cc1a0201ab008c828b4018e0e290079c214c21bd00ef800181dc40ed605c7023f81d6c22520761021e813ec1b220c1706a28277c1196076503b48307c20c200c5017080b7c1c76076e8062c1dc404da01e103ad802f40ed60863061183c9c05a6092104bc82f340edd0045800181dac00aa05c7023f81c8419660edb037b81bd41646082f03ad8218c0ebe073708948258c086e034f06788011401de039703ac802e408ba04f1006281d9c0a92031f0509838a40aaa0b97029f8449c121e090d01c482b7c01960cd5026b4031600aa000303b581cdc0ebe047f02e3810dc008a00ef022e813ec09e204e7027f844a40eb6039703ac802e40dee06f50390832cc1db6034f0678803b410e2107305918218c01b60103016f80bb4144201e303b48031401e600cb008b80324142e035900a8827fc0ec900f383b580e5c0eb206f7037a81c8419660edb0678810dc0b8e047f0591820bc0ebe0737045a8218c09ae03590830827fc11860765088381272018b073703af81bdc0e42076b023f841cc0b8e0437022e8139c09e200ed016f80bb4144201e303b48036c09f604ff037a832cc1db60cf104b18218c018a00ad026b8045c142e106700a8803cc0eca0e2f028c812d415360427029f8123407f6090f048683e8c17ba052384eb8148606fe038a826bc1dac0e6e075f023f8171c086e045d02788139c12c6107302908284c0aaa04d705cf414860ed6043704b1841cc0b8e047f03af81cdc0a8209d7026bc2e5c0a7e112704888241c224a0c8a80f1c171c0aba04af0509815041a260b9702dc4040e0006073703af81dac00aa047f02e3810dc008a00ef022e80e5c0eb2034f03ad803b410e20721037b822d42252010b00818078c019600b105474042e0e420cb3076d81bdc0dea0b23006d8065c0215045d87408277a021706f7037a81c8419660edb067881d6c01da0871021b8171c08fe0b23041781d7c0e6e08b50431813fc09f6010b01ac801bc20c209ff046181d94220e0151000d838c4020d010b837b81bd40e420cb3076d833c41646082f03af81cdc116a075b04318381401960119050b8042c02a200f303b28146407ab0f470560403be008a0003037b81bd40e420cb3076d80154069e0cf103ad803b410e2076b021b8171c08fe0b23041781d7c0e6e08b50431844a40ee200bd016f80f54018e00cb01ee8139c01de076702a480c7c091e0a13022c809bc12d6045d02b583004072a068d0704411760656045d01a683f8402be100481eec1bdc0dea0721065983b6c19e2076b021b8171c1646082f03af81cdc116a097504ef815fc1242092702a3815040eb20da5026b403be00060721065983b6c0dee06f50591820bc00aa034f067881d6c01da0871043181dc405be1129005e80f54018e00db002481dac086e05c7023f81d7c0e6e08b501ee809b4032e00ef003580eea00930049088740f7600aa000303b5813ec09fe034f0390832cc1db606f7037a82c8c01b6075b0076821c410c60771016f844a4017a03d500638046401960cf1021b811fc105e075f039b822d40ed201e30195801ac035a0abd00858054407ba076507a38148420a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf10062811fc0ebe0737045a81d6c225200f301ac801bc00d60e290830838bc069e031b019181d940ed200e7089081dbc125e054504b082f4201e70055000181dac09f604ff002281d8c0e420cb3076d81bdc0dea0b2300778035402ae0cf1041781d6c10c611290079806b400860d4906e08046423d900ef80628000c008a076303b5801540b8e) (ReplayFast.packedGroup 1 0xb5e1c520491024a81dbc10e2089b015c8381201e70055000181dac09f604ff002281d8c0e420cb3076d81bdc0dea0b2300778035402ae))))
def a10 : List (Nat × Nat) := [(34,0x38419a0c005c02d413208804201c0050011), (36,0xa082100aa04401a8030010005), (98,0x3f81c20c005c02d413208804201c0050011), (119,0x7083001700b504c82201080800380120050011), (121,0xe907083001700b504c82201080800380154050011), (129,0xaa80d806403001700b504c822811008003c81a00aa050024811008203e01b8044014005), (133,0x7f83e41e20e907083341800b50540264110084040015c0aa04901b80bc050011), (241,0x1fe0f907883981c80e106c035c1840b805a828813c09c04902280fc078), (348,0xa083300d805c0268124088011), (363,0x7083741b00d506603001700a804c8250110080026812408804101b80c0050011), (423,0x1c20d706103001700b5051026412408a0440210100055028011008203700c0044010005), (490,0x2200ff077038419e0cd063021c09c0300100044018008), (494,0x8803e41d00e106c03341700b505402100f007002480c0050011), (558,0x10007f83e41e20e806c03401840b805a82880f0070), (590,0xa083200d00580268124022005), (594,0xf907883a41980c5061021009a049), (625,0x14906b01d80bc05802b813c092016), (656,0x7a03cc1780bb05c02d4148034), (657,0x7c83cc1d40e606102f01760b805a8290144034), (661,0x8803b41a00b005002200a00300100044018008), (662,0x14906b01fc0ec05802b813c092016), (663,0x8003e41d00e106c03301900c005c02d415009004202000aa04901b80a0040011)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x99d068440e7e0b7a092f04668231c07a209fd054e80e74073e0983073f414360ec6075b011d808fc145a0e050094802dc0176086f08694135e0ec2047d03ad81db401660863039081bdc0ebe0737021a8464c1d4a0cb901e8841840ed20265026b813ce1a0a0291067a4135e0ebe073708a481dba098f0721037b81d7c0e6e08b503b0811f41ae2076507a181d6c05de00b3065983b6c0dea0b2304178218c0ee200bd01308085408660763044c8037c1c82023b011f8031c145a01290437821ac00ca10d28219c1dc40ec2047d03ad81c840dee075f039b810d423260ea5065c80f3420c2076903b2828b40603021500d0c078417710055800181d6c008a076d0177844a401660721037b81d7c0e6e08b5065983b6c0dea0207002a8068419e2030103b380c7c08ee0e290219814cc0a6a036f082181d8c10e2024101ab811360cc60de68219c058410c60e59072f8320406ae0dae8180c011403420161000181bdc0dea0721065983b6c19e2076d010381d6c05de1129005982c8c01b601ab0180811f408e2010703b480e8e052611388180c01140602053502998000c0eda01a100d581bdc0dea0721065983b6c19e20055010381d6c05de1129005982c8c0ebe0737045a80dbc0ec604ab03b78410c07460297022681da406ae066304d640e8e125e0899029a814cc035600db00b08081c05de00b30351813a409e6034f073f8474c03960295052d40c060006076d00d0806ac0e420cb3076d81bdc0dea0b23006d8011402c20cf1002a8081c0eb602ef0894802cc10c6075f039b839641cbe047d01f480d3c0ed2026507bb833140ede089902de80ca40ec501a1802a801140006076d010381d6c05de1129005981c840dee075f039b822d410c60761023e80c0406de0531029c814d409d2043300d081d9c063e0e2906828033c052203a303b482eb404ca0cfd06058379c181e0347060380d4c06aa032d0233824ac0702037f04948028c0ada00bd02db40c0600060761023e80154008a076d010381d6c05de1129005981c840dee075f039b822d410c6030103b380c7c1c5204c703b18056c1c560eff011d81dbc1b12092f02de8153c172a10428263c0c7c08fa0c7b024780e9c07a2045502a9814320603000303b0811f4008a076d010381d6c05de1129005981c8419660edb037b81bd41646082f03af81cdc116a0863018081d8c02b6089907158037c0476023f014d804a4227201bb03b480cac20c2036d85168381406d300bb077040c0600060761023e80154008a076d010381d6c05de0721037b81d7c0e6e08b50431844a4086a036d02de8131c0ede087101268225c06d203590037801ac193204e103b48126404fb0199008ac09941921005580228000c0eda020703ad80bbc225200b3039081bdc0ebe0737045a8218c0ee200bd013080154060205390299814d404fa0767018f811dc0229027d8022805840006076d0894809840eb602ef005981c8419660edb037b81bd4164601ab013e80f9e05060293055e40c06000606f7037a81c8419660edb002a833c40eb6112903b8802f4008a076d010380bbc01660b2304318390c1cb2076f023e80f9c05120767016bc0c7c2355028980b08098405de00b304178218c01b611af00d5838a405060cc501908215c16750055800181db422520771013081d6c017a0045010380bbc01660721037b81d7c0e6e08b5043181d8408fa0055029c814cc0a6a027d03b380c7c022b104307148045412f202910180409f608fa000303ad801140eda02ef039081bdc0ebe07370894846bc06fa03590037801ac00d20065005a8296419320f1503b44015600060761023e81db42252026103ad802f4008a02ef00598218c00aa0767018f838a4145a023b0148838ac051207630077c327c018b048f04fa4015600060761023e81db42252026103ad802f4008a02ef005981c8419660edb037b81bd41646082f03af81cdc116a086308d780df406b2006b071484184086a0c9901908232c0ed203f500cc844e40756029100638216c10a611430662401160006075b03af81cdc0ed6005502e380114018a00ef0297803cc0ece0dfb084b80b9c0aaa055b06148410a01e7052f03b181c8419660edb037b81bd4164600f303b08035402ae0cf1023f81dac105e086303af81cdc04fa03590037801ac1c520e2f06dc80c840eca076900cb8039c09ae010f02218147204fb052f03b1803cc0ec20157037b81bd40e420cb3076d833c408fe076b05918218c05ae0443073781dbc1c76027d07e0414be0ec60721065983b6c0dee06f50591803cc0ec200d503b58171c08fe082f043181d7c0e6e04ff0273813c41556040501738102c0ece0549018f8284c1c520555088a830a4172e11268205c1d8c113606f7037a81c8419660edb03b0833c40ebe0737055283f94026201ad00cb83bbc0895040582788139c0ebe073706f081dba01e7076b02e3811fc0ebe0737021e813ec081602e7022e403be018a0003002281d8c0ed6005502e3811fc0e420cb3076d81bdc0dea0b2303af81cdc116a075b0431844a401de0cf100ab803cc080a0767018f837ec212e0e290059815540ab60c2908218341401960c8b0777819a41b5d040580798000c008a07630390832cc1db606f7037a82c8c01de00d500ab833c4018a0055023f81dac105e075b043181d7c0e6e1129020280d6400de006b0714838bc069e032103b281da401ce0197026b8110c087a010f028ec045c026e0b41001e8215c00360aa503ac837dc0edd04d7823f838a406420359003583a2c0dee06f50390832cc1db60cf103b181dac0b8e0b2303af81cdc016a040b022e8072c049a12168202c03cc01de00c500228000c0ed6005502e3811fc0eb61129016b8110c087a052e816bc1d8c0e420cb3076d81bdc0dea0b23006a81dac0b8e047f04178218c0ebe0737020581174202211230816403ce0006004503b181c8419660edb037b81bd4164600ef006a8015408fe076b03ad8218c0ebe1129027d82aac01e60767018f80b5c1885) (ReplayFast.packedGroup 2 0x86303b780e7c07e203ef028e81da40332045100028010c009e0ddd0519411460b7a092f045a814cc1332031f02298114416fa034706eb8242c1d45053382de824bc1276094b0684839fc0b2204d304dd8260a0a3b043f006f811f4105e08b5043180cac1a06051d0002828cc0482052f842982d0a0a3b092f045a82f1c1932031f018d80d4c0782))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x50d072084594043a04510229c401c1b390451800181d6422520721037b81d7c0e6e08b503ad801140eda02ef002a8135c0ec60761023e802cc19660edb037a82c8c105e) (ReplayFast.packedGroup 0 0x8a30761023e835c40eca0f430059820bc10c6))))
def a11 : List (Nat × Nat) := [(34,0x1c20c005c02d413208804201c0050011), (42,0x3e01d20e106002e016a0990440210050011), (98,0x7a03841b00d50668324128054), (119,0x1c20d806a83341920a804a01d40a8028), (121,0x7f83e41c20cc05c02d4150099044021010207002a8104050011), (138,0xfc07c02000fa07903a01b00d005c02c015c078037), (208,0x14107f02000fe076037015c09e03e), (318,0xfc07c02000fa07903a01b00d005c02b8154078037), (324,0x7c03c01b00c005c02d413208804201fc0f2071034015409204101b8044010005), (363,0x7e83841b00d506202d4132054), (384,0x14107f02000fe076038815c09e03e), (436,0x2a00b404101f80f406e028), (438,0x5001800a8040016808203801b80c0050020), (463,0x3fc1fa0ee070832418e0c205a82bc144092045021c0f802e), (465,0x14907c02000f206802b8154070037), (499,0xf806402000f207603401600aa05002480e0022005), (514,0x7f83e41e20e905a82a00f8028), (517,0x1c20cc06402e016a0a804c82200fa06802a80c0050011), (537,0x1fc0e807083341800b5054026411008704001d80e204801f00e0050011), (550,0x3c41c20d505c02d414009904882200e2011), (552,0x7f83e01e00e807083301800b805a82a0132088043821010007903881b00aa04d02401100820370140080022005), (553,0x1980c003e81e40e2055028013408804101c00c004000c), (611,0xfe07803a01c20c005a82a013208804201e40e205502400dc050011), (619,0xff07c03a01c20cd06002d4150099044021c10005502400dc050011), (633,0x7c030010007d03c81d80ae05502080e0060020), (646,0x5c41980c005402000d8055028011007003701800a004000c), (663,0x88821008803d00a0030010005), (665,0x1fe0fd07283841b00d106283081700b5051026412408a044021c0f8018)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75f039b822d40032076700bb81aac1b2a0d9080bbc44a40006075b00598015408fe001903b380c7c1c520863039081bdc0ebe0737045a801140ec2010303b1805dc0a7a0d05009a8032c0476089900ad80bbc19660edb037a82c8c105e022b0720832741ae20765029a82dc407e2043f01d8847da02ef075b0177802cc0ec2086303b8810cc017a0505027d8436c1459010383b380e9c21cd0019800181d6c008a02ef0894802cc0ec20055023f81c8419660edb037b81bd41646082f03af81cdc116a0863039a81d7402060177034081aac09f60d91021e81ba41e860d71046580f3c191e076508308340c14820769036c80dbc06aa11ef00cc8099410e208970377809341a0a0f0b040d80a440196017f015b82d4c0516003b00bc845dc141208930434807fc03f2001901cec05ac1d9d0177802a844a4000600450081816fc0eb602ef005981d8408fe0721065983b6c0dee06f50591820bc0ebe0737045a8218c02ee03590037801ac1c52106106f38389419320321046581d940ed2015500cc80994073a0ea501f880fbc0ec600e3028e40e760a0a04f5027580a34049a0a9701bec0a6c0515028d82df820bc0ebe073703b7803b4125e0d2f06a981d8c03960861006f809fe1b8e0e2a80bbc01542252000300228040c0b7e075b0177802cc0ec2047f0390832cc1db606f7037a82c8c105e075f039b822d410c6028d07a1835c40eca036f044b834141dfe023b009a809fc045a1165010e81d6421ca00b30682805fc049a1073021a8464c1d4a045301f6827f41a0600e3005f80e7402ee0f9d052b83fba06df05bf023f81c8419660edb037b81bd41646082f03af81cdc116a076f0076824bc0a8a109303b1815540ab607a5044c8037c1a160d2f068483124093601cb02c8816ac133a05ad009483e8c106a032305ce80d4402620345032983c7a051b05bf03ad80bbc0166047f043181c840dee05050146821c4112e024d068283bfc056e015b00b38058c02aa0763051081d9420e6005a8146c13ac09ea050503ad80bbc0166082f043181d7c0e6e076f00768438c1aa6076304308037c0a1a0e2a8081c1d8408fe0721037b81d7c0e6e08b503ad8040c09f60d9106b88232c079e07650830814cc0ed1010383b8809840eb600bd0177802cc0ec20721065983b6c0dee06f50591820bc0ebe0737045a8218c098e050502ba8040c1c7a0a2d006381dbc01da0065042d83b8421c6076300dd808ac051300df06e34040e04760291071581d8c01da024d054b80a2c02aa019903b28456c0ed1005580228000c0e420cb3076d81bdc0dea0b2303ad844a40eda00b301778015416d201610081811f4036b0471023b812040ed2076708a982af20207000300da81dc4008a005500b082da40dee06f50390832cc1db60cf103ad81db405de1129005982c8c105e075f039b822d410c6010303b380c7c0a7a0e29068283bfc0196100502268322a0207000300da81dc4008a005500b082da40eb6076d0177844a401660721065983b6c0dee06f5059181d7c0e6e08b5006d806ac05120d01008180a4c01720aa706b380a0c0eb2076f03b48099c0b7a032b0257839340a3602228144c015400060721065983b6c0dee06f505918036c036a077100228058416d20cf103ad81db405de1129005981d7c0e6e08b50144819e40dba05c101b781a8c0ec604ab020c80d3c0ede0e29083081da4125e0961018d80c840646026504ce8479a0513000303b68015403560721065983b6c0dee06f505918036c008a016105b4833c40eb602ef0894802cc105e075f039b822d410c60e5f01a781da404ca0d67066280a3410ae1005059d8094606420dae80dac011400aa0161000182da40eb6076d0177844a401660721065983b6c0dee06f5059180984051201b5023b8120407ce076680dac01140006005505b481d6c0eda02ef039081bdc0ebe0737045a844a404a20767018f838a41b9e01b500ce80bf20513004500018015416d2075b03b680bbc0e4206f703af81cdc116a1129023e809440ece031f07148373c036a019d05e381da204a3000303b6844a404c2075b005e8011400aa0b69037b81bd40e420cb3076d833c405de00b305918218c0356037d014480a0c044a0291071e4015600aa1129000181d6c0eda00b3002281c8419660edb037b81bd41646082f03af81cdc116a086303b0811f41e86045103b380c7c1c520433029e8341401960553021e80fbc1196025082a9c44a40006075b03b6802cc0ec2047d022881d9c063e0e29043181c840dee075f039b822d4008a00550219814f41a0a01350065808ec08a60763044c835c40eca0f430177832cc1db606f50591820bc0a6a03f101f780ec4087e11f8829ec0c7c0e4206f703b7824bc0b7a054f02488410c1496091902c78164419920ba507d180c8c069905358022822640006075b023e838a405de1129005981c8419660edb037b81bd41646082f03af81cdc116a0863046580d34068e0357000283ca41e8a024103ac8087410e2039f03b74114e086a0bf08219c1d8408fa0d7103b281d6c05de00b3043181c840dee075f039b81dc40a6600bd0130808540ed204330516833040ec6023b021e8390208a30003039081bdc0ebe0737045a801540ec2047d06b881d94008a0f4303ad81db405de11290059832cc1db606f50591820bc10c60451021e80fb41a8a03ef007181da4119603d10830844240a6604d703b18226408a6076302e081c8419660edb037b81bd4164600e3041781d7c0e6e076f04978258420860e7f05c88126c03960b6f06d080d4c1a7e03448299c1d6c05de00b303b88085403c301e105df4114600060721037b81d7c0e6e08b50022801540ec2047d07a181d6c0eda02ef065983b6c0dea0b230417844a4098e04d703b18037c08a203590035838a420c20de7064c80c841196076901f880fbc0332051d81e0836c40a66076e8228c000c0e420cb3076d81bdc0dea0b23089481d7c0e6e08b503ad801140eda02ef002a8131c09ae0763006f8226408a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x47f0390832cc1db606f7037a82c8c0ebe0737045a81d6c10c60b1f076e81cd40eba10730076810d410e2089704bc83bc4047602b703ac808ac0462015508718084c04320765050480c341b2e03cd01508108c18ae00e301fc812dc17c20b15057682bcc161a0a8d040682c1410220e2104218095c16b10019800181d8400aa047f002281c840dee) (ReplayFast.packedGroup 1 0x4af0979009481dbc0396054502e18360c149605850109c25a41a15017783b0813d40a0a))))
def a12 : List (Nat × Nat) := [(12,0x3841800b805a826411008403c8120050011), (42,0x1f00e106002e016a0990440210050011), (129,0xf907083341920b505402640a8028), (187,0x7c83c01d20e1066830016a0a804c822010808003f81c40aa04801f00a0040011), (218,0x7c03841b20c80540264100079034014009203801b80a0022005), (240,0x7f030010007f03c81b80ae04f02080e006e020), (265,0x3f41f60f707683981840a2), (296,0x6c02e016a0a004c821c030015), (299,0x29814007c83981c20d806603081800b805a82a014407f03c01b00aa050026811008203e01800a004000c), (319,0xf006602000e206c03401700a004d02200c002200c), (324,0x17106601b00b80550280134018005), (326,0x1fe0f907803981c80e105a82a010007c03881a00aa05001800a0022005), (439,0x3fc1f20e807082e016a0a804c822010807c03c81c40aa05001800a0040011), (446,0xb882000f207603a01a00b0038), (462,0x6a03301900b405702a814c08403a011007803800a), (537,0xfe07403841aa0c005a82a013208804381e40e204801b80a0040011), (553,0x7403841aa0cd0648264110048), (670,0x7f83841b00d505c02d4150099044021c0f8028)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76302c2808241132055b02ae834bc0ed201cb00cb8328a02d70019000181c8419660edb037b81bd4164600db00228058400aa047f03af81cdc116a0b1f076e81d6c0e6a075d0894805dc040a02090100807ec1c76076f044b8088c1bda05bf02a38152c0a92058105cf815740ac2088503b48065c038603590037801a400ca0e29083080c6c0642032d019182c94165e0b17057782bd4161e0afb057e8203c10220c4f00b5805e40306019305b28280c031901c382a481d6c10e206f7037a81c8419660edb0678811fc105e086307028032c026a02b708028322c16ca0c33021c8073c03860a868111c011400060055023f8006402ee02090102838ec0ede089703ad821c403f602010390832cc1db606f7037a82c8c01b60161067881d7c0e6e08b5039a81d7422520771005e8088c06b2006b00348019420c2034f06f383adc119608c303b48282404da02db015d83c94059a0b65010a8095a0447089703ad821c40e420cb3076d81bdc0dea0b23006d8058419e2082f03af81cdc116a08630702841340196013503ac840141916091f0183834dc21d50177807e8006400060721065983b6c0dee06f505918036c008a016106788015408fe075f039b822d40eb6086308948088c0656076900cb8285c1eb6023d03b182a5c01d900fd802a811fc008a0003039081bdc0ebe0737045a81d6c01fa02ef01fa403f6003200030390832cc1db606f7037a82c8c01b6004500b0833c400aa047f03af81cdc116a075b043182c7c1dba073503ae844a401fa05bf00bb80d6400de006b0034801941c5210610712832641bce031b019080cb40646076503b482c9401ce0197059782c5c15de0af5058782bec15fa080f040880a3406de03d1050c837b40b02054b04eb81584110a01130100807ec189e016b07234044e061a011281e8c065c01660205012682abc04ca037c81b7c1c840dee075f039b81dbc125e054505eb8424a051b00db00b081bdc0dea0721065983b6c19e20505027a813ac0226028d0186c08f4152d0177802a803f40b7e0045000c80584000606f7037a81c8419660edb0678811fc1646082f03ad8218c225201770186821c4112e0e05011d8032c026a02b708208322c200a0a3306f6837ec0cee0a8706198126416c9030d823f81dbc06de0e3a80bbc1d6c10c60505027a813ac051a0871070f82a5a01fb0019000181c8419660edb037b81bd4164600db00228058419e20055023f820bc0ebe0737045a81d6c10c60b1f076e81cd40eba112903b8802f402ee03d101ac801ac00d2006507148418419320de7018d80c84065a032304658230c0ed20b25013682cbc162e0aef057a82c3c15f60afd040782044061a0e3b03b7821c4112e10fb050480afc168e0a9304ca8210c03f600fd087b8313a061b006f01ac8058408fe0863028280fa4061a0763044c838ac047e0b65009481dbc039605c3005a40f46003200030390832cc1db606f7037a82c8c01b6075b089481dc4017a017700228058419e20055023f820bc0ebe0737045a8218c07a20e3b03b7821c4112e097908268032c026a0759064584014123e06750183834dc16c903d1800181d6c22520771005e8011400320161002a8218c0a0a0ef3002a813ac0a0a0019000181c8419660edb037b81bd4164600db03ad844a40ee200bd00bb8011402c20cf1023f81d7c0e6e076f0076815140b86076302c2846fc1e62026f01a7819cc0cda09cd02b5405de008a001900b08000c0dee06f50390832cc1db60cf1002a811fc1646082f03ad8218c225200b3033d808141c860c810076838a40ec6032106b082264166a0853070a4006600aa047f00228000c0e4206f703af81cdc116a075b0431844a40ec2001901fa80f4402ee0767008181524063e076307148056c1132042d03b8837b40a7a050504388387c0455042d83b0811fc085a023b0115808b408a30c9d010a810d61ae207648216c1d6c017a0d7d04bc8378c0edd03d1800181d6c0e4206f703af81cdc116a0045002a811fc0ec2001901fa832cc1db606f50591820bc10c6112902e3813ec1b22043d07a1835c41c76057f046580f440eca076f02a38150420c211090438830a41c0a1105006581d64081b001b001d40fd60b9202e3017581dc40ede02a7850c815141c76021d82c2813d40f490177800c8000c0ec20055023f801140e4206f703af81cdc116a075b0431844a402ee05bf015383d0c1ae20ded071d82d9c0b02076502a581dbc10e2021d07028418411960ea506ff81d8a043b076f044b81d84047602b7011684594195a021d03ac8073c039201c303b1810d423260fe102da827f2054f0055000181d8402ee047f000c816fc143200450390832cc1db606f7037a82c8c0ebe0737045a81d6c10c611290282813d408a210730076810d40e1e042d04388225c016a03590037801a400ca1061024c812341c4a0a0105108232c11de076501fa820dc02aa04070206832d4045602bf0504830cc0b2e02a702c282e7c0b660c2a8228c20bc0ec6015b006f838ac051a044d811f83672085b0761028281d6c10c600ed021a821c4112e0e05011d808ac0462016300aa81d94096a0a9b06cb814a40763040707c3405de0032000303b08015408fe0045039081bdc0ebe0737045a81d6c10c6112903b8802f402ee0f4306b8838ec0eca076f010a821c4112e022d011d80afc12f20a0901d3c01a400ca02d9815083c3202ef000303ad844a40ee200bd03b08015408fe0045039081bdc0ebe0737045a8218c0dea0b1f076e81cd40a0a04f500bb80d6400de006b0034801941c521061064c830840636032304658230c0ed20b25013682cbc162e0aef018681d8c13320e2b01fa80b64085a076501aac08541819030d83b88218c0eba075f0076836f410e20897087d82824057e02db0115808c4059a0155012bc086403ca0ee680bbc000c0ec200550275814140eb61129005e8006408fe00450390832cc1db606f7037a82c8c105e086303af81cdc02ee076300ad8226401be0e2b011d808fc04ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd0080b5c000c00aa00ed000c801140ec608990390832cc1db606f7037a82c8c01b6076f007e825841b0601cb052d804dc02c20cf103ad81d7c0e6e11290104813ec19460a1700d680d3c0ed100fd80228006402c20055023f8000c0e420cb3076d81bdc0dea0b2303ad81d7c0e6e00fd00b58172405de02e3017581dc40ede00ed0497815141c76) (ReplayFast.packedGroup 1 0x16b85918036c008a0161023f81dbc01da054504b081d8c1b06089900e58296c026e016b02bf81b9c040a))))
def a13 : List (Nat × Nat) := [(12,0x1c20c005c02d41320880420120050011), (126,0x3c01c20c005c02d41320880420154050011), (137,0x7802000fa07103401600a00490230110060008), (181,0x2aa04001f20f107083001700b5054026411408804202000f805502480a002200a), (270,0x2000ff07e83e41e80e907303601920b805a821c0f8078), (339,0x8003fc1fa0f907083601920b805a821c0f8078), (364,0x2a00fe07d03d80a003c01c), (390,0xa483c010007d03881a00a0030), (426,0x17e07f02000fe076038815c09e03e), (439,0x3fc1f20e806c02e016a0a804f02700f8028), (467,0x5401fc0fa07b02080a0042011), (472,0xee07483781ba0cf066832418a04e), (518,0x110048014009e030017808002200c), (538,0x1d00e106c03241500880438138090028), (550,0x17106601f40e2055028013408800c), (552,0x7083601920a8044021c0fe07103781a4090028)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33905008136c21aa04b7024780e840afe09df01e2c151c0a820da481d0c24b40ed6076304b181d940e4206f703af81cdc116a111106e98150406fe0a1304b4815640742099b04848241c074b1013020a40ce60006075b03b58060c04f60871023f800641dc60721065983b6c0dee06f505918036c0ebe0737045a823041176000b04178218c22520359019c838140196004901ee8444406a3054101a7c3c641425034d83b28171c0ebe073703b4812b4083e046b028b8144c0aae09b48164c02f410e205c7023f8036c016601ab012680984018e02d3014880124051604ff04ba82a1413be090d060f8145c0a2602c904eb812e4071203390500409ee0b8e047f000181c840dee075f039b822d4003208bb045e81dbc125e054504b0834f414c6049b013d8101416de0589041a80d4c052b05ad062e409ee000600ed03b181dbc12c2092f069e8072c0936001907718055c0a8a0a6302e3832bc08fe0721065983b6c0dee06f505918036c0016073703af826f41362082f045a81d6c10c6112903b8802f402f20a1302bf8253412d20cab02788251c139e035300d683c441946022380358215c21be0dae80d6c000c0ede09610497834f40936072102a28298c0dee05c7023f815fc09e20a1304b481d7c0e6e094d04a38273c06a6083504ac8256c0b26075b089481dc4017a00ed03b18072c00320ee300ab822d4117608bf045e8002c137a0cb3076d81bd41646082f04318068c035a0197086a836bc0ed2076501908355409621023026e80d44007a053704c280e9202f3001907718000c0ec60157023f81c8419660edb037b81bd4164600db000581cdc0ebe09bd04d8820bc116a075b0431844a4016601ab020c8480400d6006506d780c8402f212170063809ec02320d0080c1c000c0ed60721037b81d7c0e6e08b5000c82304117608bd04de83b8c19660edb037a82c8c105e075b0431844a40eda00b300d58088c10e2024d012781dc4051a030703b18404411360359003582adc052a0183014380c8c04ca0349023881da20647031f07f140c1e0ed6075b043181db40356087101268093c0ee205c1005980e5c0eb200b9006380a4401960aa7065581442051b015700a881d8c0eca0257828c82b02049f00b3005e82a2a0447001907718000c0eda01ab089481d6c01660721065983b6c0dee06f505918036c0ed6000b03af81cdc1362076f04b081714195e00fd023881da404ca024f03b180f1c02ae029700e78139409a901cf83b78171412c2092f03b6810c4099e076502cf8039c0aa20177808780a4c050d00fd800c83b8c0006076d00d5844a40eb600b30390832cc1db606f7037a82c8c01b6075f039b822d4118208bd0005826f41362082f043181cd40eba0021007e81dc402d60763020c80d6400de006b0034801941c5e0daf03b280c8402ee020300fe805e40386026500738043c05260119009b82d04050e00c70123802dc10ae012d8096804a410f2011d808e83b3a03870721037b81d7c0e6e08b506d780c840ede05c504b0832bc19660edb037a82c8c01b6016b01e381d8c125e01ab041781da4095e0a9506528072c0ad21217080f809542042112a80bcc1d8c0e420cb3076d81bdc0dea0b230770806ec00a9017783b6806ac052e004508e581da202d7076f02e2810dc065100fd88948000c00320ee3001081dbc0b8a0961049781db40356075b005981c8419660edb037b81bd4164600db000581cdc0ebe09bd0417822d410c600bd0130808940ec604190900801ac1b5e032108aa809540b3e01cb002a8031c026a0b3f0051c215c02510055842d8214c1aad004580d580f9a0043076f02e28055c088a0763011280ca40ee10019800181c8419660edb037b81bd41646082f03af81cdc116a075b0431844a4008a0055023f8006419e20161007e81d9c063e0e2900518042c0042087107028032c200a0c8b033183082014702e30175814f40ee10021800181d6c00aa047f007e81d9c063e0e2902a48011400320161037b81bd40e420cb3076d833c41646082f03af81cdc116a086308948042c10e208970702808ec019e00cb082082a4c045a100506458010404120c2101a6800840b060ded0876802c40cae06610196823240cce0e0905d7819540145010b83b381bdc0dea0721065983b6c19e20b2303ad81d7c0ede00ed02e1832bc1bc6049103b18259410da0c43006a809040cda03c4807ec015408fe0045000181d6c01fa010b017780b8c05d6077103b7810141c75010b802a803f40b8e0019000181c8419660edb037b81bd4164600db00228058419e2047f041781d7c0e6e08b5058f83b740eb6073503ae844a402d60871044b805e406b2006f0035801a400ca0e29083080d3c1bce031b019080c8c0ed20b2500cb82cbc162e0aef057a82c3c15f60afd00858070c10e205c7021b83fdc09b6097f024c82c0c1f6e016902bf839c402f5010b80bb8000c2252073703af81bdc0e42075b065983b6c0dea0b23000c833c4008a0161006d803f402d60179003580d3c0ed208b5002a811fc20c208c30191838a40636006f01ac8171c10c60209027d814ec0a6205390205825fc021608ef067d81d6202ef00190001844a40e6e075f037b81c840eb60cb3076d81bd416460cf100228058401b600fd00b5805e400d6034f03b48065c00aa047f071480c8406b20de7044b821c40b8e082f045a81dc4017a01770136806340387076305b2836c403920193815d839d2031b006b021b80eea02f3089703ad821c402c206f7037a81c8419660edb0678820bc10c60e050065804d4191600410221819fc0042110705b2405de0006075b089481dc4017a016b002a803f40b8e00190390832cc1db606f7037a82c8c01b6004500b0833c408fe075f039b822d410c60209027d814e408160177003580d3c0ed20197013680eea02ef075b0438805840e420cb3076d81bdc0dea0b2303af81cdc116a086307028422c01960759064580c1c220d016b802a803f40b8e0019000181c8419660edb037b81bd402d5) (ReplayFast.packedGroup 2 0x87104178218c016601ab012680984018e0291006580adc05161005064583354040601fd07fb8136c00d2006501d0c126406730eb7050840b260006075b089481dc4017a076b00c1809ec0b8e047f039081bdc0ebe0737045a80064118208bb07718002c13620cb3076d81bd41646082f04318055c02a2015f022281d8c0eca107304b1831dc0592))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x837065a80a8407d202cd02b38160407ce0a1281f4c0b6c16720857015740f9e0ae20c85023640f7610c60203064540f4610c6035907778080e01960e0480fec10dc017a) (ReplayFast.packedGroup 0 0x2a1837a82c8c0ebe07690258812cc11de))))
def a14 : List (Nat × Nat) := [(12,0xe106002e016a0990440210050011), (16,0x1f00f107083601800b505402640f805102480dc050011), (34,0x7c032010007903b01a00aa05002480e0022005), (42,0x33010805c028013408803d00a0030010005), (81,0xa603300b8050026811004a00c), (126,0x1f00f107083601800b805a826410808003e0154050011), (133,0x7c83841800b5054026410808003e01c40a804901b80a0040011), (142,0x7203301900b404f026812c08403a011007803800a), (150,0x14c06601c80d8066032014009e04d022010807402200f007001800a), (181,0x1fe0f1070836019a0b505402640f8028), (187,0xf806402000f207603a01600a00490230110070008), (188,0x7c83841a80cc06002e016a09904202000f205c02a80f8050011), (193,0x7c03841800b805a82641080800380154050011), (198,0x2000fe07883841b00cd05c02d4150099044021c0fa07602c015c0aa04101f00a0042011), (201,0x14d08003e41d00d805c02d410007d03c01b00b803c), (214,0x3f81f20f107083001700b504c82100f807802c8154050011), (225,0x1fe0f107083601900b805a82a014009904b02100f807903001580aa0490140060022008), (231,0x3e01e20e106c83441900b505402000f807602c015c0a004902200e0050008), (254,0x4001e20e106c033418009904802000fe07d03c81540a0049021010406e0220088028010005), (257,0x88830010004101e00dc060020), (273,0x55406c03201700b5050026411408703681a00b005002481100820210088030014008), (295,0x3e018008003f81e40e805802080f006e030), (299,0x7f83c41c20cf066831811c04e), (317,0xf907883841800b805a826410808003e0154050011), (326,0x1fe0f1070831815008e0288124050011), (330,0xff07d83dc1c20a004f825811c01e), (336,0x15502000fe07e03e41e20e106f83681b00d406302e015009c04b024811408404001fc0fa07802e01580aa04401f00f005001e00e0050018008), (356,0xfe07083001700b504c821010007002a8144050011), (387,0x1f00e1066830015008003e81c00aa04901b80a002200c), (401,0x2a80b504c82540fa07402c015409a049), (412,0x2f80fc04001fc0fa07403301900b8042011007803800a), (422,0x3e41e20e106c034018c0b805a82a012c08e03c015809c028), (423,0x1f20f407983c41b00b805a82500f0034), (424,0xf907983c41b00b805a82500f0034), (464,0xbe03f01c20dd06682000fe07d03a01980c8042011007803800a), (466,0x8003c41d80df068033c19a0c405802300e004c), (482,0x3e41ea0f1077833c16a087), (488,0x708300142099040013409204101e00dc022008), (494,0x300120080028012408203c01b8080022005), (500,0x17f07e021010007d03d017008803c00a0030010005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x690032806b4063e031b01908079c0b7e00e703b182adc03920189011f80aec18660a9300dec08241bd900e7839081bdc13fe0a0103b2812bc14ae0769041b8065c01ce0cb50087806f402d20de480f3c218c0e420cb3076d81bdc0dea0b2304178036c041608970438805840ee200bd016c8079c0ec60ab700c4808fc05760a930504808241c7501e783b88225c0e420cb3076d81bdc0dea0b23006d8058404460a0902e1835641402076500f3808540493098701164088e0ee201610390832cc1db606f7037a82c8c105e075f039b822d41032073503ae80afc05b602b505a382a4c045a0995001e8210c03f60215010b808640eca001f062b8282c0972026901664082e02c2076f0076815140b860763044c806240b0a057f0104825341c56050b011f82524025201b580e58360a0313020508e14035600320ee300218058400160003039b81bdc0ebe072104de826c419660edb037a82c8c0eb60863089481db416d200b307e78320406b201b507744010e00060721037b81d7c0e6e08b5000c82304117608bd07718002c137a09b1065983b6c0dea0b2303ad8218c0ed6004303b380c7c08ee013d00d6806240b8e0549010580b9c05be0b67050981dc41956055d014681da419160117050b8035401ba10e703b14082e0006076b00c48171c0eb60721037b81d7c0e6e08b5000c822f400860767018f811dc035a013d043882304117609bd0771832cc1db606f505918218c225203dd07028055c02a2015f022280a3405a6076303b281dc420e6096308738123c017a03b707f0812e4095a0d5f03b4824b404da0c2301668307c054a0a55029f83cfc09ce090d002c406260006075b039081bdc0ebe0737045a80064117a004303b380c7c08ee01ad03b5804f410e208c1045d826f41dc60cb3076d81bd41646112903b680b9c07ba028d00c4406b606b201ac80c4c44a40006075b03b6802cc0ed6004303b3804f410e20477018f81c840dee075f039b822d4003208bd07718002c137a0cb3076d81bd41646082f043181dc4017a00c700658062407ba100500d6c01ac06910189800181c8419660edb037b81bd41646082f03ad800641dc6000b043181cdc0ebe09bd089481db40166076b002181d9c027a087103b8802f4018e00cb066a8064405220261018f822d4118208bb045e826c402ae0151022281d8c0eca096302478062406b201ad063b83f840eb204b9025682fe40ed209df01058359a0313048f03b6811dc15ae0349027081da41476004f025c833f401f700fb00c4406b60ece048f083981d940eda075b009e821c408ee031f039081bdc0ebe073701a981334083e0425028b8144c07f20cd104778116408aa03b7081880dfc08920c0700c1c1da4033a024e809ec37640edd0043800181dac0e4206f703af81cdc116a00190460822ec117e0ee30005826f413620cb3076d81bd41646082f03ad8218c225200db009e8172c0086047f00c180b7c05ce02ed03b880a34035a076308088226c06b20ab70717804c40eca003d000d81d6412420b8d07358241409ce04f100fec2e7c1d2901ad83b8811fc0ed60721037b81d7c0e6e1073021b80e5c1442045d03ac832ac09ce04f100f181da4142e01170802800f41c5e102880c1c11fc0b960003039081bdc0ebe0737045a80064117608bd03b7824bc0a8a0961069e8286c1892049b00c1810140b220b6f084983e8c106a029480c1c000c01da076303b782584125e0d3d00e5800641dc6015702a2811fc0b960721065983b6c0dee06f505918036c0016073703af826f41362082f045a81d6c10c607710170806b40afe0cab07888328c06b202228021c1dac0b960ee30390832cc1db606f7037a82c8c01b6075f039b822d4118208bb045e8002c137a09b1041781db4016601ab017380b8405e2076f03b8824bc12c20caf01468010c08e20341019e81da404ca039901e38060c03870431026781d941cfe05a1080e8167c01ce051502a88043c240a0293010580a120307076b03b782584125e076d00d581d7c0e6e04e5068080a4c050a0253012a80e2414c6090d04808319c1745018183b6806ac01b6076b07e08322c09ca011702188406c021d004383b581dbc12c20caf049781db403560721065983b6c0dee06f505918036c105e075f039b822d410c6016b03b18010c06b2006b0032838bc03860daf03b28039c06360321008780604022e0ffb001e8267402fb001b074b81d620087076b03b782584195e0721065983b6c0dee06f505918036c0ebe016b01e381d8c125e076d00d581cdc1f820c8b02728045c0862010f03b28039c0ed204af0235815a41cfe01cb02698408c008601c2809ec00641dc600030390832cc1db606f7037a82c8c01b6076b03af81cdc116a08c1045d822fc001609bd041781d6c10c6112900c1811fc0b8e027b0438804f4051a03dd01ac801bc00d60e2f06d781d94063e031b0190805f40ec6089b00e48408c156e003d015d8006c1866075904908146c171a0ea9054e82414017e0a7b05ee805e40aaa0a1280bec1dac00de0359071781d9400ca0069043181c840dee043701cb82884140200b504bf81d6411de04af024c8006c106e0769001e832d4032e017d01ec404f60006075b03b58060c04f60871023f800641dc60721065983b6c0dee06f505918036c0ebe0737045a82304001609bd04d8820bc10320863039a81d7422520771005e80b2407ba03590035801a400ca0daf019080b6403ca031f03b18226c03920ab700bc8408c05aa0137015d83284168a003d0157830cc056608450421824bc1c760a13012480e2c1956026f04b684484142e02cf05ee82224027a0885007cc2d8401f101e58001809ec0ee2075b089481c8419660edb037b81bd416460019077181cdc0ebe09bd043880f7400d20065016c822d406b2047f0035836bc0642006f005e8171c01b608c1045e8002c105e073503ae841cc086e01fd005a83fdc1402097f024c8123c0542026d00f280fa4059902a183b88171c0e420cb3076d81bdc0541) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfc806ac00641dc6004300b08000c0e4206f703af81cdc116a08bd04de832cc1db606f5059181d6c225200d5023f8079c0ece031f00d68042c0447087101ee4079e01aa047f000c83b8c00860161000181c840dee075f039b822d4118208bb045e8002c137a09b1065983b6c0dea0b23041781d6c10c61129006d8082c10e2089701ee80d6400de) (ReplayFast.packedGroup 0 0x1fb09b1065983b6c0dea0b2306808011405260265055381da408e2))))
def a15 : List (Nat × Nat) := [(33,0xe106002e016a09904201c0050011), (106,0x1e00e106002e016a0990420200050011), (115,0x10007f83841b00d406683201500a004e01f40c0055028012408802800f0070028008), (124,0x3180e406a03301900ac04e0238108044006), (125,0x2ac0d603b01a40bc05802b8144092016), (126,0x7c03c41c20c206002e016a0a8051026412408a044821010007903401540a004901c00dc050011), (158,0x3c41c20d505a82a00f8028), (190,0x3fc1c20a8050027c12c04f014007802200f), (192,0x10007f83e01c20c806202d415009003e01c00ae05502801240600280100044010005), (193,0x1f00d606002a010007f03c81d009204101e00dc060028), (196,0x1e00c804001e40e20550268124022008), (214,0xe106c02e013209604a0104042011), (218,0xfd07c83b01c20b503e01740aa04d), (222,0xff07c83d01b00b803c01c40d2049), (225,0x10007f83f41f00f107603841b20d106403081780b5054028814009903e01e40ec07003001600ae05002481100820380140044018008), (242,0x3f81f20f107083341800b805a826410808002a8140050011), (254,0x7f83e41e20ea07303901b00c205c02d4144078), (261,0x3e41e00e106c03201700b505402000f807102a81240880300140044018008), (273,0x30012008003e814009204101b8080022005), (292,0x7f03c010007f03d01c40dc06c02f014007c030)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5bd04368337c0ee20763005e8046e11320e148010c44a40006075b03b6802cc0dee06f50390832cc1db6000106788002c102e0c6300108046c16d201af023e811c42376076880d7c000c0002011b05b4806bc0eda01ab089481d6c016606f7037a81c8419660edb06788002c10c6028503b7821c4112e104701268093c17da0e99078b81dc406b2006f03b1810dc150d028580018000402360b690010806bc0eda01ab089481d6c016606f7037a81c8419660edb06788002c102e0c63018e824bc1ea60281014980a141c9e0d4d03b180efc086e08db024b83c4a050b02ff033c838a41ba9011b8010806bc0006076d0000806ac2252075b005981bdc0dea0721065983b6c19e2000b040b8318c0ebe0737014281dbc0236092f02e28258408fa047107a98079c0ed210390078809940ec60287021b8236c05260dc5014ac0efc021d02858010806bc0006076d0000806ac0dea0721065983b6c0dee000b040b8318c0eb6086303af81cdc22520871082380934049e077102e0809ec0ec604ab041980344113609bd0559825842071027b83ad8218c0eda01ab0126821c4049e0771005980c1c072e084f03ac802e40022007300638081e019a0086808dc06bc0006076d000081bd40e420cb3076d81bdc00160817063181d6c0ebe0737089481dbc0b8a0961008d8079c2072076300b5808940ee101e784de8110c124e103d05ed4046e0006076d000581dbc125e0f5300d7817140042000100d5844a40eb600b3037b81bd40e420cb3076d833c4063a0863017f82ff41c5207630674820cc0ee20ffd00658046a004301af000181db4000201ab089481d6c016606f50390832cc1db606f700058205c18c6016100ab8054402be044503b181d9412c6003103b780084027a092f02e28125c08e20f53063b840ec2262076903ac81dc4176a026d00288079600e60b848018c05440eca015703b18111402c2076d00d581d6c01660863043880c1c049a024f001881dc417da0cab060d406be0006076d0000806ac2252075b005981bdc0dea0721065983b6c19e2000b040b8318c10c6075f039b81dac02c20b69072d81dbc125e0f53055c83db405020e45044c80d6400de0293005e81d8c0ee20d31070b8052602120019807581d9200030003037a81c8419660edb037b8002c102e0c63047f80c740eb60863089483b8c0ec2047d05fe838a40ec60833000c804ac0292000103b382f2418120549048a83e6413d201798065835f20293000300058006402560ee303b082ff40ec60833018e81d6c08fa0e29043181c8419660edb039a81bd40dee075d08948440c0292076f0065835f417c9000180018002c0032012b077181d8417fa0763041980c740eb6047d071481bd40e420cb3076d81bdc102e0c630431844a40ed6000100ae821c41c0a00cb009a83e641c4e0bda80aec11f411fe076f02e1838ec09d600968095c3b8c0ec20bfd03b1811f411fe031d03af81cdc02b6014f00ae81dac0eca0c8f027d8171c1b2203b3052a82a140796051304eb8251c071e012184b6816220033000307718002c0ec20bfd03b1820cc063a075b023e838a40dea0721065983b6c0dee08170631823fc10c6075f039b844a40eda00b3000c81d9c17920c0901d78245401ce0291006583e641a1e015b00ae81d940ed603ed066b804f40a020f48808fc2b1c181500e783ad802cc1afa0d05082481dba00331129000181d6c0eda00b307718002c0ec20bfd03b1820cc063a047d07148205c10c60721065983b6c0e6a06f5037b81d740ebe07370000810f40216092f02e2825841ea600e7087782264029200190065804c40ee20e0506be828b410de086b0824827a4017600b9065a8150c0a9a075900dd84414025604e905bf80484023e0fab05ec4039e0006076d000581d6c10c6031d077181d8408fa0e2905fe81d8c225200b30085824bc1ea6000102e2820cc0dea0721065983b6c0dee081706318228c0e6a075d00738053c0032077100a48032c1a0a011a80a4c3b8c102e0ffd069f846b202370961049781d6c0ebe073706be828b413d200b905e281d6412420cbe8085c1d6c0ede00fd88558395201cf076503b0810f40eb6076d005983b8c08fa0e29043181c8419660edb037a81bdc0b8a0961063b81d64017200110039828b417d20291028f8277c224e050107d2844e4068e076907aa83c220003000307718002c0ec20bfd03b1820cc063a075b023e838a40dea0721065983b6c0dee081706318218c0e6a075d089481dac21de00bf07cc846b406ae08d5021f800041e8100d5800881d62017f076303b5822640eb600b3041981d8410c602350065804c404560e0505168081c10de086b005d832d403760fa7009583a4c0087011b03b24006601660ee307148218c017a0ce90516806bc23e9000b800181d6c10c60721037b81d7c0e6e00190771826c4137a000b002180584017e02ef017b80b8c05ea02eb03b681dc40ede00ed023f824bc0a8a0e3b03b1816140412094d044c815741a5e076902488096c0ecd00bf800c83b8c00860161000181c840dee075f039b822d4117608bf045e8002c137a09b1065983b6c0dea0b23041781d6c10c61129006a8042c0ece00db007e811fc0b8e027b04388225c07ba03590037801a400ca01ad018d80c8402920e2f007381d940ec60ab700e4804c405760c33001e8006c0eb20921028d833ec138a0a57005f8137402f2053906f6405260006075b089481c8419660edb037b81bd416460019077181cdc0ebe09bd00218058401aa010b03b3803f404f6087101ee8019400d2089702e3811fc01b608b50460822ec117a000b04d8820bc0ee201e5005e80b640ec60ab700e480b54026e02bb00bc830cc14120a1302bf81bb404120539016680b3c142e014901a64042e01aa001907718010c02c20003039081bdc0ebe0737045a822f4137a0cb3076d81bd41646075b089480c7c08ee013d00d68088a01fb1129000181d6c0eda00b30021800641dc60b69006a805840dee075f039081cdc01f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x48f04f7406be0006002103b3811dc2252075b03b6802cc0002000b047f80c7410c60721037b81dac02c20b6900d7821c4112e0aaf072183bfc053602bf005b802ec017a03590037801a4035a0d67065a81dc40ed204af01938394c23d60c7080d7c000c0002076b05b4800840ece0477089481d6c0eda00b300058218c0ede104508248153c0922) (ReplayFast.packedGroup 1 0x60e19be0eab022d8327c106603d10152801bc035a04e105438117c030607708152c218c1a0a02a1806583e620527015700a881d8c0eca0963046d80ee4050b))))
def a16 : List (Nat × Nat) := [(0,0xe106002e016a0990400120050011), (5,0x7083001700b504c8210050011), (12,0x19c0a8024811c050007), (16,0x1f00e106002e016a0990400154050011), (24,0xf807883841800a804001f40aa05102480dc050011), (33,0x19c0a802d8134096028), (95,0x11107803601980c0054022010a08003c81540a004801b80a0040011), (106,0x15c0a8014004401e007), (115,0x14006a83001700b5054021410007901b80c0050020), (126,0x1f80c003e81e40aa04d02080e0060020), (133,0x1f80c005401e40aa04d01c00c0050020), (141,0xf006002000e2068026812408203e01e00e0060011), (143,0x17807c02f01700b5052025010007d03c81a00ae038), (144,0x8003e41e80f307403601700b3), (149,0x3e41c20b805a82a01320850288120050011), (164,0x52019c0c805401a00b005002480a0010007), (174,0x7c83841920b805a82a013208503e01e006e028), (188,0x88830010004101b80d4060020), (193,0xf807603841b80d806a834019a0c406002e016a0a804c825012008904282000fa07902a014009204101e00e006e0300140044010007), (215,0x1f00f007083001700b504c8200050011), (242,0xf805b02000f207603a016007c03801b80bc02c007), (243,0x2000f807883b01c20c806102d41500a204c824812208a04281e40e0049), (259,0xa082b807c03001780a804c00e), (317,0x3e01e20e1066830015008003e81c00aa04901b80a0022007), (322,0x7603841aa0cf066831011804c), (329,0xf107083541500850288124050011), (330,0x2900cd064031410a058028012408c008), (336,0xa082400a00300100044018007), (338,0x30012007d03c81400820380100044018007)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4150477820dc196a014d01688032c029602b500ef80e5c1c5e04bd03ac81d94002200eb0091c048c028d01df83ad821c40ee200bd016c8077c159600c70166809bc214d014d800181d6c010600650034841cc0e4206f700108049c0b8e006f021b811fc06b2097f000580c74035a04dd047b823bc106e0cb504b1844a40002015d0431805bc03f608db00358314c082a06f5065983b6c102e0c63002981cdc0ebe0e2904de800fc19e208a3010080cc4095e04ad025981d94002600eb0091800f4028e085d00a68026a04030737037b81d7c0e4209bd037a832cc1db608170631823fc063a1119088f4026e0006075b0032801a420e60721037b80084024e05c70037810dc08fe035904bf8002c063a01ad026e823dc11de0837065a844a40dea0cb3076d8205c18c6005303af81cdc1a6208630000805bc02ba087106788228c0ee200bd016c8077c21fa00c7016d802cc059a026d01378026c0ed205810256832ac231a07648041c049c22520003000580c7400020021023f8171c02ba075b0431805bc20e601fb001f81c840dee075f039b834c412c6087107028032c0232008304de80d5c124e0bdb04ba80efc195600348041c1bdc0dea0721065983b6c19e20cf3063981d9418ee0758801fc002c11b6043704b1841cc0006075b08948008408fe05c700ae821c40dee06f50390832cc1db6000106788205c18c608ff018e8228c02a2015f03b283fa418ee110b03ac8239c00220073001f80d6400d60e2900d68137418a60053025680cc42232111a801fc02e418ee08630702803340196008300438147c109e1127001f407ee086e096303ad821c40dee06f50390832cc1db60cf1040b8318c11460863058f83b740e6a075d03af81cdc10660157006880f440306006f0034801941c5201ad026e825fc164a09bd0029823dc165e08ef058b820dc15de0c190097840dc007a06d500098402c0661012f80e48226c026202b500978062e10fe0a0880c1c055c1066086307028032c02e30ffd04de8339202df047f02e3805740dea0721065983b6c0dee0817063181cdc17ca0961011f81b3c0ce207630736840da02bb08ff018e81c840e6e076f04978151417ca096101c781694012209f7036080e54142501278010811fc00020003037a81c8419660edb037b8002c102e0c63018e8228c0eb60863058f83b740e6a075d03af81cdc2252076b00ae821c4112e0183009381d8c20e6023f00b880d6400de00690032806b4164a005300b781dc40b7e0a2105008287c165e0a5702c081614162e083701048152c15de0c19054980afc18e1016f800181d7c0eba0737039a81bdc0dea0b1f039083b74024e0763083981d6c02e20069059282cb4162a0aed057982c34151a080d0894832cc1db6000b040b8318c0042047f018e806b400a60e2904de801ac06b20c530032801bc10c6000100ae808fc11b60d3103b58225c10e2016106788228c017a02d9050480afc056e02b5054b808b4132a0e3d01048080403f60217010c80854015a10f903ac81d940316016f03b480cc401e20ced047a82d3400f609c480b7c1d8c085608db0839823fc063a0721039a81bdc0eba075f039b80c9c15b20c79059781234184a038d058b823bc0a96054101c082bbc106e0af5060c82c3c15f60afd040782044189e026900b782d7203170765050480af40dea0721065983b6c0dee081706318014c0ec608a303af81cdc1046001500c881da40662019701368062c21ee08e900b480a2e189e0f2c80c8c10ac11b610730193812b418f20c5702108309407a609e680b8c44a40006073703908002c0042075b04318000402ba012703b1808fc11b606f703af834c40306076b044b821c402c2047f037a832cc1db60cf1040b8318c1c0a023b006580464032202b7054b808b4141202090100807ec0516077102df837b40b020c3302b0815740ed200f100288065c03160171008740a2e111a076b044b81d6c10e20161037b81bd40e420cb3076d833c418c60863039a81d740ebe07370826808540eb2076502158330c04ea09bd01ab8247c0631027587cc80d741889023f847f80c74125e054502e182f94092e096701c781b0c234205a68093c060c0006076b089481d6c10c6000b00008008402ba08970438811fc039201270552808fc026a02bb071583814186602090034801941c760ded0126c0abc035f02d903b84049e2252000303ad800040dee06f50390832cc1db60cf104318002c0042015d043880f440ed60161023f8205c18c608ff018e8228c0ebe07370839834c411b601af0037801a400ca0e2900d6826f400a6024d009381dc40b7e0a210500812bc14ae0331049680e4c0d7e038c8126c1b2c17c901af80e4820cc112e0871043183814048200cb015b826f40cfa0439061e836fa024f01c90068820cc0ed6089700b081bdc0dea0721065983b6c19e2073503ae80b64141202bf015a80aec1c56022d001e804bc040201fb010c80854002a0127087a81d940ed2042b0256810820307000303b5844a40eb608630005800040042015d044b821c402c2047f0059806ac040a0a3d012683bfc1c2a029b015f801a400ca00b7005e80a2c196a0771013a842ec18e1015d83b5811fc0dee06f50390832cc1db60cf103b7803b417ca0763041980344041606c500ae40086000606f7037a81c8419660edb0000833c400160817063180c740eb6086303af81cdc2252076d0059800840ece047700d7804f410e2029300c181d8c1066089b01e880acc00de006b0034801941c5201ad0629826f400a611ab005481dc41c5e07650009800f401960131015a8031c1d3a0261805b832d201530763044d820cc0eb6087100598218c017a0261016c8031c019e00cb009a80adc007a0e9d015882084196a0c07004a802a205670863068280a94019609bd07fe4060e0006000b0000800840ece01af014981d6c027a0871023b844a40eda00b3037b81bd40e420cb3076d833c4102e0c63018e8218c0ebe073704b1810dc1d5e03b90247826f40305) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b7087e4020e0eb6086307028032c023200828075c26f406ae066301a14020e02c206f7037a81c8419660edb067884474188a020908ec400fe22520003000580c7400020021023f8049c0b8e015d03ad8218c02de107300fd8236c086e0963037a81c8419660edb037b8205c18c6003f004180d6400de006b003480194035a04dd04bf8314c11ee) (ReplayFast.packedGroup 1 0x4dc1cdc1a62003f00758020c035a006f021b80d6409ba08f70032801a4112e086300b781dc40136))))
def a17 : List (Nat × Nat) := [(16,0xf807083001700b504c8200050011), (31,0x38419a0c005c02d41320800380154050011), (65,0x2000f107603841900c0054024010007102a81240780370140080022007), (77,0x8003f81f20f107603841b00cd06103001700b50540264128092045021410007d02a812408203c01b80a0022007), (84,0xfc06603001700b5054025012008003f81f40f205001b80a003c01c00b0044010007), (117,0xf107083601840b8051026412809204882280e2011), (145,0x14e067032c0bc05b028013c08c00e), (147,0x1e00e106002e016a0990400154050011), (151,0x4441f808003e816c0aa050026811007800c), (174,0x8003e41e20d805c02d415009904281f006e028), (183,0x3f41f20f107082e016a0a804c82140aa04901b80c0050011), (184,0x11007883841840a204c824811408502801340920300100044018008), (193,0x1e20e10610300144099049022810a080026812408203c01b8080022008), (197,0x17c07e02000fa06c02d815409603c), (200,0x1f20ee070835c19e0cd06102d414409904b824811c08a0428138098034), (215,0x3f815007d03d80a003c01c), (287,0x7e83e41c20cd05c02d414409904902140fa037), (294,0xbe03f81f80a804001f40d805c01e00a003c01c), (304,0x54016808203f01b80a003c01c), (314,0x22009003f81f40f606a03301900a00420180088040011005002000e004), (325,0x1b141b407203501980c805a), (345,0x3c41c20c2060028813209204502140fa07902801040700200088030010007)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2910067807c41006092f03fc8218c0b9a059b001e811e4090a047303f481fcc1a960bad013281f7c19a6028701e68290c14c20d4307fc8244c06ca035f019083e4401420bb100f58061c02ca015900bd80fcc075607d0801ec20040e5e07af03a883cbc1db60717038a82c8c105e08b50401824bc0ff208fd000581fa4063e0deb02a780e3c1a660013804881f4402b200130002842da0027031f03a881cbc0f5e07170502830441d0a0c0f0196837e40fe5000b83e0820040e5e071703d781d44116a092f03fc8069400160ba700f5807b41f02001103e880a1c12ce0d4307c84004604ca026706164002e100201a503e081cbc0e2e07af03a8822d4140a016500a983c6c0fbe1139014181fcc04ce0003819583da200031129000181cdc0ebe06f7037a81c841966075b076d8218c00160817045180c7411fe0c630000800fc08fe05c9005581dac02ba02e7016f80bb40ee200b70678800440ece008302a4837ec05260da703b181614195604e702788157c0aba055505cf81da418520b97007880144224e1037008b80434021200d700cf8310c09160493001e838bc06920765050f833b4002608f505a5801ec00e60f9e801ec0d4c09960fa304dc824b418b5001183b5811fc02ba00b703b881bd40e420cb3076d81bdc102e0c6304518218c0ebe07370008826f406ae044305f3838bc08ba065b002681d94195600bd0205400460dee06f50390832cc1db6076b023f80574016e0cf103b88205c18c6031d04518218c0ebe0737000880d641c5201ad0717826c400a60765000980544017a076304198226c007a0131055b402f60dee06f50390832cc1db60cf103b581d7c0e6e043701cb811740eb20cab003984632002306f7037a81c8419660edb067881dc408fe076b00ae8205c18c608a303af81cdc2022110d021b834c4072e0a21022e81d64195604e702788004400e601e3018a81da401e2005100cb82d2407be028d0084402de08fe031d043183b8c02560e290881402ae0b92047f047f80bbc05d6076f02a2838ec012e009b84a681612007f000100058000c0eb60721037b81d7c0e6e076d017780b9c05e6076b03b7825840136003f04de8079c207e0bda801fc000c0dee072103ad800040eda02e7017980bc405de076b03b780b840ee2001503b18026c02ae0833009e81d9c12c21129005981bd419660edb00058205c18c6031d043181d7c0e6e1039081b80bfc08fa043d00208032c02620e2903ac800fc013f00b900644026e0006075b000080bbc0ed602e703b78258405c20771017981d7c0e6e0761021e8026c124e0ba1073d8449a01371129000181d6c000202ef03b580b9c0ede02e103b881d8400820759005c8002c063a0ee3023e838a4087a06f7039080bcc05e2001503b1820cc027a0767005981bd419660edb040b8318c10c6075f039b80084029e0d0f0065804c4007e00c88020c24841be9003f84b0824bc063a085b0436827a4178a0cbf04ef831f409d209db00e5839fa0043076b03b0810f408fa0ee304b081bd40e420cb3076d81bdc102e0c63045181d941c4a0c770912812d40a320c1b01a981d6418fa001101f183cf2002b092f0839810dc092e121f052740006000606f50390832cc1db606f700058205c18c608ff018e8228c0eb6086303af81cdc2252000106788008408fe003f03b3815240106076304198005402ae05c7009e821c407a201830037801ac1c5201ad0629832ec137a0053022b8124c0082003d000981d94086210d5026e8239c21d20079822f80cc20083000303af81d740e6e0735037b81bd4163e0721076e81d6c2252000b0000832cc1db60cf1000a80084007e008303b181d9c027a087100c1801a407a2006b065d8124c164a0b2d058a82bb415e60b0d05468203409160495018e811fc18a611ab040b8318c035a005300328226c0b8e015704198218c015600cb009880ad41d3a0a5b015780ab4196a0b050069820dc016e0867040882854018e0c6d01928429c00f20273004f400560006000b0010800fc0106076303b38152408fe06f7037a81c8419660edb0000833c4102e0c63018e8228c0eb6086303af81cdc2252076b00b08026c10e203d10020801ac00d200650714806b418a60cbb04d8826f423560457024a803ac017a0769000a808d420820e2b0054c08240afd0015802981dac02c20763041981bdc0dea0721065983b6c19e2075b043181cd40eba073706b6800f40eb20821000a8004c0eca012702c2815fc04120e2b00a3808ec0151014782938157c0ab60a1f01b5823d413890127844c80814147a019d011e83ad2017b087103b581d8c113201610419811fc10c603270231843fc208205848054c014c0eb6086303b8802f401520e3d02c2815fc015a039b078c809bc08c6094d02b5403ae00a6075b043881dac0ec6089900b0820cc0dee06f50390832cc1db60cf1043181d7c0b7e04d1026481dc4015202d9015780afc056a0e2b0116800f404120215010c8208c002a058303b28107c08c6095301ef4010602c20833037b81bd40e420cb3076d833c4102e0c6303ad8218c0ebe0737070280904019609bd00208004400260759087881d920137000303b58002c0042003f004181d8c0ece0549023f823fc063a075b039081bdc0ebe0737089481dbc1bc6092f02e1846ac071e0d87045b8024421ba09f68041c1d9c077210e6801fc008408fe0003037b81bd40e420cb3076d8000419e2000b040b8318c063a075b043181d7c0e6e112900938171c02ba087100b7800fc0ec6083300ab80344113601c900c182acc154a0e29009880aec136209bd001e830cc1046057f065584482007f000303ad844a400160021023f8049c0b8e015d0438800040dea0721065983b6c0dee0817063180c741146075f039b8258c086e0d31001f803ac010603590037838a4035a04dd0029823dc013604af019881b5c22320c30804dc000c0eb60021023f8002c063a1129037a81c8419660edb037b8205c18c6000100938171c02ba087104b181d7c0135) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1c700508129c1762018702148307402f5000b800081fe4100201a5001e81f0422520751039781ebc0e2e0a05047e822d41a420783005c842f401660a2d0148807c41006086300058201423520ce9066983c6c1a860a4300b2838fc1bad003d83e0844a40ea2072f03d781c5c140a08fd045a834840f0600b90000842f4100200b30516805fc0196) (ReplayFast.packedGroup 1 0x3f83f98352c175a026503ef8334c050e03cd0521829841a860ff904898375c06ca035f018d80c841892))))
def a18 : List (Nat × Nat) := [(0,0x3841800b805a8264050011), (1,0xff07b03601ae0cf064826410e056), (5,0xf807803601800b805a82a413208404001f00e00550240104050011), (8,0xf006f032413208703c81dc0e0037), (9,0x9b04401e00d806a83301700b505982a413208703c81c00c203e01c00dc06a0300100044018005), (10,0x8003fc1fa0f1070833416a09904902280f8060), (16,0x4001fe0fd07082a013209404802140e00600270120050011), (30,0x8083e01e00c005c02d415209904202000f80700240104050011), (31,0x5e02c015409b04001fa0f807803801ac0d406483001780b805a82a413208804382000f807903801840b0055024010407c03801b80a0040011), (32,0x1fe0fd078832415e070), (60,0x6f834c16c09e04b824810c016), (65,0xf9070833416a0a804c82140a8028), (77,0x8003e41e80e90738360170078), (79,0x140060010407803801b80c005e020), (84,0x10007c83d01b00b803c01c40d2049), (85,0x7c83841700b5054026410a081038810406e028), (147,0x3c019008e03c81c40ae050027013409204202080c005c02200f003c014008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb07069583b6c1646082f089483b8c11fa0f5d069081e04017207fb005981efc0ffa000b0431828b4047600cb000d81f9c1bd6047904368210401a207cf06db8056c11320e41052182d4c1246007f803f800ea01a3049f08a04006e2252000103fd802cc1dc608fd07ae834840f0200b90516805fc019600cd01488033c0e260711039681ea40f56074b03a682c1c1a560edb0591820bc0ffa092f03df8002c10c60029000d811e4090a047303f88099422720287053582b1403fe01f9012a8091c04a60ff901b280d7c1226092301c580c841e6a0c89070780294007207ff000b8089c0422007f004a8207410360b8905a9821bc1d9e016900df805ea00371129000081fec01660ee3047e83d741a420781005c828b40522023b03df8002c00360923052182b141b6e0dbb03e781f740852007a800dc002c000207fd0497800a4225207fb005983b8c11fa0f5d069081e0401720a2d009a8032c0522023b038981c440e5a07a903d581d2c0e9a0b07069583b6c1646082f03df8218c0072003b069f8006c0fba03cd003d810a40f9e0db7044c8390414860a6101f8826dc042e091304648072c0ffe0c1105c882e2200531129000081fec01660ee3047e83d741a420781005c828b4019a0291038981c440e5a07a903d581d2c0e9a0b07069583b6c1646082f03df8218c02ce015503ee80f3400f60485023981fc404ca11390143829ac0a12022907fc80d9407e6008505f480c8401c6084b001482cfa00f707fb005981efc1eba072d038983b8c1e3611af089c81ffc0fe2032b089f83da200170863047e80004225207f9038a81d440e2e072f03d783cbc10060edb04978002c102e031d0631803240a8a0be501c78024400f610d1017c80bc400a200130243811d408f607c107bf81fcc0fd20cf100788034c0fa20833006880704021e0117009b833540252066b0430827dc14d100d3847e824bc063a054501c78281411b609670696829a4077a09f708678354a00f7112900058200c01920be5047e824bc063a054501c78024410da00ad038a81cbc0f5e0751079783b6c0e2e0817063182814000210bd03fc8218c1afa01f100658046400f607c107bf833c401a609f7006b81fa41d5e07d10419833941b860923046a8208c14860c1302838043201af080303fc8068c13c20a3503e8837cc1d0500d3885f8430a00f70715039781ebc0ea20f2f076d81c5c102e0c63045182814000211290281828e421820d150241802f40b06007b0866403260e2a072f03d781d441e5e0edb038b8205c18c60a050000842f40ff20863047e844a4100200b30178802f40f820f7f0678806c4019207e90757846cc0fa200cb008c820cc19ca0dc304918235410460a4506098044201930801000081fe4225200b3005e81f0403620717038a81cbc0f5e0751079783b6c19e20f7f01788205c18c608a3049782814217a086307a98032412460a4506e8846da01930801005981ebc0e5e071703a88375419a60a610528801ec0f0600b908e7402f60ff202f1038a81cbc0f5e0751079783b6c0e2e0817063182814217a086305fe81f4410660159005b81fa4181202a108d9402de02b2083305fe80bc410c60ba707cd82f3a0017000103fc8002c21a202f901788200400a2047b03f480004001610d103fc80be405e20051038b81c540e5e07af03a883cbc1db60801040181514002607c1067883dfc140a08fd045a834840f060b230497842f410c601a30039831cc12460a430283813b409ee0d7b06978354c026e01c70049c218412ce0aa303e8401ce0a8a001304978218c11fa112900658045c1a320abd01c48141c0636033b0521829840b0e09130029c29a417a205ab0915401461006080102a281ebc0ea20d2506f6815540ab604f706e44004e09060dcc8005c1cbc0f5e0751079783b6c0e2e07150591822d4140a08030000842f40ff208fd08948002c0026015f002881fa41bd6047b043680f7412460657068d40146000207f900098057c0e2e0715039781ebc0ea20f2f076d833c41006000b02a282c8c116a092f0502842f411fa1129006d8013412460a4301b98141c11920051054c835ec21b201f300e0842540fa10051806d8057c105e08630894800fc1af60d03008c847b41681004d84178218c191603dd0429821b420560b42801fc036c105e0863089482a641472092304648322c07ba0d0302974004e1006000b02a281d440e5e07af038b8281411fa08b5069083cbc1db607150591824bc000210bd03fc844a40f820503054c828e40906036501b18232406be08cd08bd80fc402ca03c900098160c1bda07c103a881cbc0f5e0717050280fc4079207d103c1802e41e5e0edb038a82c8c116a0803049781d3c0f5a10bd03fc8218c11fa08050137800fc0fd2031f06f580e3c015a086d00b6400fe07e200e100b28248c105e092f0431823f403820d03001f82a44068e00ad04368069c146d003f80e0809bc07e203c9005c82064063e031b04cc824f41106093f02b5800f4145a01f1006780334026a0c9504c982694014a0c390620826dc14ee087b00eb82d3c10a208950759802141daa0221004982d7a007b092f0056802c407160c9b01ad823a411ce08f1025380e1419b60599035c82b8c0d6e046e8009c1f440ff200b307cb848ea0017112903a881cbc0f5e07170502823f4116a0d2103c1802e41e5e0edb038a82c8c105e0803049780004217a07f904318200401660a2d00f880a440196000b06788057c03620cd50649807ac124607df06f98290c06e60a4501b180a0c05020bad06e78350c0fe6080505c48130412ca001102874002e22520751039781ebc0e2e0a05047e822d41a420783005c80004217a08010059828b4019600cf079783b6c0e2a0b2304178200c125e07f9043181f04007a000b03f480c7c08f20deb02a7835e40026038e8005c00f40f82112903a881cbc0f5e07170502823f4116a0d2103c1802e4000210bd0400802cc145a017f01488033c03e20803049781fe4034a000b023c811cc007d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x605014d80a3c052200c7042d8213410da023107198021c0bee021f032681ffc06ca063905d1817b406e60647048881044082a04a301fe80fec0c5a060f0775830540a860a67031f82a440bf20321019a8177401d705e302e84035e105e1129005983b8c10c60e29078d8365c0642113900718453a00370001038981c440e5a07a903d581d2c0e9a) (ReplayFast.packedGroup 0 0x3c60ca20645031d818d40bf6060102f78142409f204ef01f2818dc2272))))
def a19 : List (Nat × Nat) := [(5,0x3c01800b805a82a413207c0380104050011), (9,0x8003e41e80c905a82a4132078), (13,0x7c03c01800b805a82a413208404001f00c004802080a0040011), (20,0x1f00c005e02e016a0a904c821010007103001540a204802080a0040011), (30,0x7f03f41e80f207503801b00d706a03301920c606103001700b605a82c41480a204e026412c092048021c0f805c02080e406e020), (31,0xf906c03241800b805a82a4132088043821010005502801240820280100044010005), (38,0x3d01800bc05c02d4148099048021010005002481100820370100044010005), (40,0x2000ff07803601700b505481f00f0070), (41,0x3fc1fa0f907b83d01d80bc05a829c14009c049022810e07c), (57,0x4442000ff07e83e41b20c005c02d4152099049022811008703e01e00b0055028012408202f0140080022005), (61,0x5e01f00e006c034019e0c005c02a413208404001800aa04802080dc050020), (63,0x220090037814006002f015808002200c), (73,0x14c07e83c01da07002e0154092011), (91,0x7003241800b504c822010a079030815409a04101c0080022007), (94,0xf007003241800b5054826410a0790380104070011), (100,0xfd07c03c01800b805a82a41320850380104050011), (104,0x7e83601aa0cd06482d4132054), (105,0x7f83f41f20cd06102e016a0a9051026412408a04281f0064028), (107,0x3e01b00d006783341920c005c02d4152099049022810e08404001e40ae055024010407c0280108044010005), (117,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301940c80638310096), (120,0xfe07d83b01d60ea07483a01ce0e6072038c1be0d706803301900c706201fa0f807803b01d20e006c834019e0cd06483081800bc05c02d415c0a9052028813208804382000f2071030015c0aa04c02080f807003701800bc05000e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf100e2804c414d60ac500ff807e406ca08c5049180032027f00050639404c6100e00b303c3802e4145a029100d2800cc2266028303fb83e0422cd00778239811aa0073000b000d8058c00de0ee3047e800042252003903aa81c640ea607b1038d81cc40f660ae507d88356c1a42081103c2834ac01720edb0591820bc00ee0a2d00f8804d41326013103e982264025301c1006fc037c02510131889483b8c11fa0d2103c2802e400de0a2d0065808ec0f66075500058058c12ce0131079c8290c14c2092301b280d8c118a08cd079a83f741c1e080903f0804de043e00ba8098c058c00de0863077a836ec18a2080903f08087c1f0203cd062b804ae061209ec803bc00e40e360719039881ec40f66075303aa82b941ab60811069583b6c1646082f089483b8c11fa0fb1069081e140172092f00058006c02c6006f0000802b401620deb003b83ce414860a6104898248c06ca0363046482314119a0f3507ee8383c101207e101138087c017607d300e08037c025201f504c9807ac1f0201a900ca8107407e2034703fa811bc1722031b049c82e0a0177092f021480fcc084603a9020380fec16ea0b88803bc20bc02c60863003b81f4c11320e2b00e080a2200ef0163089483b8c11fa0d2103c2802e41b0200b1040c81ec40ea6071900378218c000200770702808ec03e20dbb06288264c0fc2021f010b80f340852080907c08107c0612030f07ba401de02c611290771823f41a420785005c83604016200ad05728356c10220819038d81c64163e0731076e81ecc0f62075303aa801bc10c60001042d8213410de086b0115808dc048a0c9704c981f84079a007706f7807ac1a760df3005d80d94118a0f35070782024022f021f0086c3e0418ad00bb82148259c125e0ee3047e8298406e6091104918104c1eea03fb041c83bac1b6a0543084882c9200ef07e1021480f340f0a07b303aa806a4032a03ef06cb81fd4065604c30235811bc12d60eeb01fd83e1c084a0525018782b3a0073092f00058006c02c6006f07718218c11fa00010894802cc034a0039004a829ac0a1208f9052182ab41226091d049183fcc01720077051683cd41fba0e0f00f88033401960faf07ea8087c03d6099305d3832241f020df307c7800741fae0adb04f78315c116a0ddf01f0844d2012b01a506f7841f400550039800d80694225200b304978002c02c6006f07718218c11fa00010457822b410320d21001c800ec14d60ac500ff807e406ca08c50491801a4047601f101488032c03d6099305d3834ec01e201c5074f81c241ef20779076d80036021e0c7300028003200d300b300b1801bc10c60e0505168216c10b2086f0435802ec01720739037c81dd40ef20f9705d383b041d9a01ef00fa828fc003e0f1e801dc069401660def001581de410c200b9070c808aa00730ee3047e83484116608190456822bc1162001b00d2844a40166092f00058058c00de086300008259c00560a6b0562807fc03f2036501b182314119a09230032811cc00d2047907fc800e41c0a0a3500f880a44132600f101438043404ca00b9070780844021e07a707fa400e6034a00b304978058c00de0863042c821b410de086b01c480254145a023b00f880a4401960993069d803c4050e003b001c8003404ca00050088c1e9c1e0d009580d2802cc00de0863005d802e4176a0739037c81dd40efe0265014380a64174e0d3b004a83b3200d3047300fc807fc12ce01a50894802cc125e0163003783b8c10c60001018f80c84067e0069011d807c4052200cd0065807ac13260d3b00e2803c4001a010d005c83cd419120fdd07078087c1052010f059183b6c1dda0f9107c08154418ae0287013281f6a021f00cd00658218c02c600b9003783224105e0039040d80422021b01a503bf8099403aa028707c981e22021300b907078089c1ae5000d84318216c10b2086b0116800ec0072013f0414820e41da60ed1000f8003404220815040983b3a01e3024704d0401a6034a00b300b1801bc10c60e0505168216c10b2086f0435802ec01720bb5039c81be40eea077f0132801a401e20ecd075e827541a7500f183ba81be40e72096700d2824bc02c6009507c8807ac206a024500f7807dc048e022d07ba8031c007201690071c207402f500c7876983b3c041e001e804ac06940aa2054302a683eac050e103504a380a641be60ba907c481dea00d301a500b1801bc174e01c100f7807dc1dbe0db3012383af401be102e8032c1424115a08af078d800de085209b28015c06941d1a0f9507b6807ac0b9a025507434006e1dc6000b0324800040ffa07bf000d800ac0fce031f023c838a200571129000081fec1eba07bf0035801c4193607f101328019400d20713038881cb40f5207ab03a581d34160e0d2b076d82c8c105e0ee3047e834840f0200b9049782c7c1dba00b304318066400560033053582b140a1201ff00fc80d9406c608c901af82314119a09130483834d40696031b019082c94006e07cf044c8037c01ae0db504358031c14da00cf012a8094c014a009501c54035e02d201bb0709400de0f0200b903fd802cc0f7e074d03d581ea40e9600370063829b4019e025501238094c014a038b01c18025414ea0ccf058682a34101a0aff05848386c1635003783c081efc0e9a072d038981eac0f52074b043583834199e021701088086c043e0b0d03ff81f7418ae0a8d021481314101a03f305fa82bfc07520b1d0584400ce0332026500598452c2271002b800083d740f7e006b00388326c0fe2062702f2817a40e260711039681ea40f56074b03a682c1c1a560edb0591820bc22520ee3047e834840f0200b903fd802cc10c6015b00b3805540066002b001b81f3c0c2a07dd02ed80f3401ae00f1053080fcc06ca08c9007180d2c06420087006380334176e0b3e8043c214c109a0b3d0043403c60f9e07bf077180f3417de062303048259c0bae061b030981fec0332062905c782e1c11fa0d2103c0802e40bfa05f30497802cc0e9a07ab02ea8182c01e1) (ReplayFast.packedGroup 2 0x7ef03ec83da409820b8b02148365c12d60569021380ea413e5014d823c80342029707ef056e81f94079a014782608315a00730a2d06be802e41bd6077c8006c002c00360163003783b8c10c608fd0000844a40072080707b181d5c0e3e073303da81c74225e00b300d2820641a421195076d81e1c01720a2d011d807c4052200cb04c9807ac1a76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb3001c80a44047608ad04578058c1c560bad00a783de40f9607cd018f837ac1d0a000507c54053e029a07e50195811cc0efa07e501e783144116608b1077a836ec043e) (ReplayFast.packedGroup 0 0x153803281df4090a00b9079a83f741c1e01ed03f780546022e07d880a7c218c00de))))
def a20 : List (Nat × Nat) := [(6,0x7c03c01920c005c02d415209904202000f80550240104050011), (13,0x3e01e00c005c02d415209904202000f80600240104050011), (21,0x3f41f00f007603801800bc04001f00f207103401840aa05002080e0060020), (25,0x1f00f006002000f2071034015c0aa05002080f806e030), (27,0x7803a01c00d806883341920c604802200a0048), (28,0x2800fd06002d415c0a904c82000a804101c00dc060020), (29,0x7e83e01e00e006603001780ae04001f00f207103401840aa05002080dc060020), (50,0x7803801b00cd06483181700a9048022010e0840348140090028), (52,0xa003801980c0057024011c08003c81c40c205502080dc022006), (59,0x7b03781ae0c9063026412c056), (67,0xae042011007c03d01800bc04c0140070030010005), (74,0x7e83e01e00e006002f010c08404001f00f207103401840aa05002080e0060020), (93,0x1fe0fd07703b01d00e606783341920c606102d414408e04401f009c048), (99,0x4701c80e206f03301900b404201d00b804401e00e003c014006), (107,0x6a03300d805b02c015c0aa050026811002800c), (111,0x14c06601b00b80550280134018005), (113,0x15406a01700b00550290050012005), (120,0x17807c02000f207302c0154070037), (132,0x2820f006002b8100071034814008203c01b80c005e026012008001e00c), (134,0xff077033c19a0c604701840be04e), (135,0xa083c01800ae04802000e206903081040780370178098022005), (136,0xd605701680ac03a00e004401e004), (139,0x3fc19e0cd06302380e206f030817c09c02f), (148,0x14c06601b00c20550280134018005), (149,0x110067823c10e050018008002200c), (152,0x7e03e01e00c906002b813208704001f00e2068030817c0aa05002080dc060020), (155,0x7f83f41d80e8073033c19a0c9063030816a0a204702200f8071037813809002f), (159,0x2aa044012008a02800c005e02000c8044014005), (163,0x7f83b81ae0cf066831811c04e), (165,0xee06a03341920ae047021c0fc05602a013802200f), (166,0x3f41aa0cd06482d4132054), (167,0x3f41f00f006483001700b505702a4132088043821010007903881a00c2054024010406e011), (168,0x7f835019a0c604701c40de06102f815009c02f), (169,0x2c00f0070035019a0c906303001700ae054826412008e044021c10808003881a40c205402801200820370140098040011)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2d00f881f14034a0ba700f581edc038e096702cf82e240afa07c7053082afc1e69006987718002c0036016300378001400021129054c828e40906091d003483d8c245e0ff302dd8467a00d30503024183c8c11f20923048e8243c122601630037802cc1032036501b182324118a08cd08bd80fc407920069008c81fb40efa07cb0864815141066089907d482e241aa60df304e84046611fa0e890608401a602c6006f00d2801a403e201eb05d381f540ef20545079a83e440fad001b8894802cc000a000b0431823f40002071103a581ea40f560713039681d341eba0b0703fe828141a420d2b03c083b6c01720b23000d80584040a0cf1004a804641a0207e7018f837ac08f60e290436819bc07b90119883d8081402c20863051c8120c0cf608c90640801c41481001b8894800040e9a072d03d581c4c140a08fd069081e04017207fd02a2824bc0166000b043181efc0a060a99051c8120c1226092301b280d8c118a08cd01f780fc402ce03c904d981f3c113211f1010b8086c043e07ff02dd829a421260b8906a9831240b1a05ab01d6810740fce040300e581b2421220b728002c002c000200050006c0bbc05ea07fa8002c002c10c608fd0000844a4000a0161000d8003400de071103a581ea40f5607fb038981cb40e9a0f5d058381ff4016602050502834841a560781076d802e416460095068081f9c1bd600a104368046c0f9d0095811e8046416ee0a3c8006c006c0016000500b08218c00021129000683ec41eba0f63005980814125e115108dc8025401420f588006c006c000a000b0431823f4000211290458822bc115a08b3017d83484001a071903a981ec40ff60ae5040381e141ab60811069583b6c16460cf10417805a40fd60deb0050821b41afa084103e9808ec019608990720835cc1b8501698497800040ff601610431823f4225201a3006d805941e720a4305568244c12460c8b07be8013403de07d302a78153403d604a3002f835da02cb01610431835ec02bf023d008c8041e2276022a8006c206402c208630059808141d1a000d00af806c403d6015708ca81e1c0fda000707a8802e4190207d505168235c0942023b008c828f41f86010704308037601ba09ee80abc02cc040a01b107b683a3403d6092f001c837cc1c0e023b051e8218402ad015f810281ff40fce00a108da81f3a001b02050059822cc115a08af04588058410c6000d00d581ff4232a0f6d086c8001c02ea10d6800dc002c000a01610431823f40002112901818006c00de0071003581fec1eba0c9b0059808141a4207f103c08359c04ca019d0098c02e42295001b81818002c000a01610431823f400021129000d81ff4100e0f6300d8802cc040a0d2108ca83ee41d1a000700f6832040262092303f680dcc08f20d8a800dc002c000a01610431800042252092f000d83ec41eba00b30102802541eb2014d07ec83e3a0037030300058001402c20863047e80004225208b10457822b411660d21000d8056c0e32075303d882b940fd60d5b06f5820441afa066d06958032c19160f7080adc24bc02c2086300598081400720e8d011d82a4c1ac2086100aa806c403d60f6d06f9805661c0e015785c4817340b3d015583f3805340f9d001b8181823f41a4208b30456822bc116200050005800042252000d03fd8006c029f10c503e94006e115a0719045781ec411660753045882b941ab60811069583b6c19e20b23089480c0c11fa0d2103c2802e4000207fb00d18058410c60967000d83ce414860a61049180d94118a08cd064583cd41fba0e0f00f7820240fc2021f0086807b2003700db04178068c060601610431823f40002112906f78360419aa0923046b8290c06e60da901f582324038e0d0300f5807c423da0b368006c24bc02c2086300598081403560f6d07fc80c84001a003b04b3800aa001b0863038881d2c0f520b0703c0834ac01720edb051682c8c19e2023b04178036c15260857059f4001600160863047e8000422520ee3000d801bc02c60005082581f140e86070503a081e7c0f8608190690824bc01660777005c828b4047600cd000f800340f76031f06f58153c10da038f004880284234e07b7053582b141f1a01ff00fc8390406ca0923061d80844021e025f0765402860a9e092f04b38127c1be20bfe8006c1ee4145a01f103bb81f0c0f8a099305d381edc12ce002b053580d94118a08cd079a8383c0f8e0ac30086400160036006f07718002c10c608fd089480034000a0755038c81d4c0f62071b039881ecc15ca0fb1040381fac1ab60d2106f5811e4029a081103c2821b41afa07d30695802e4047600cd06e5836dc1db6001f078d82984164607e1021780d94021d000580068006c00de0ee300058218c11fa11290059800141ec60757038f81ccc0f6a071d089781fb41a420edb023c81e1c01720a2d011d803340196001f03f180f341aa207d506e5836dc14d60bab0464836cc00c30d3f06084007e22ca001784288325a000b000d000d801bc1dc6000b0431823f4000211290497800141eb2031f06f58153c08f2014d051780e3c10da0d7d07c78300c04760db704728238414860923012080d6c1e7603428002c44a40166000d00058006c02c6006f07718218c11fa000104578206411660d21001c8032c029e01f1053582b140a120365046480d7c118a08cd04918054c002e0739037c81dd40ef2077d06d983c7c1bd604790608826cc000a0061034883b0403da0839000f4005e1246091300fc807fc10c6006f0059800e403e20135006580334052200cf04978058c01720f35070783224044e021104148005c151200a1023c8121408e607ef00f581f941be6026505f982e2201430923048981424125e03f10050807ac1be6015502a782e241ae90155849781f2c0e9207ef05c4815440a9a028701e08097c01c20eca8050c066c04ee01b3005080294068e0345060883acc107e031b03f781f9416be035b05c58221c114208e902274054e1dc608fd06908058c00de000108948053402a5) (ReplayFast.packedGroup 2 0x107b047e80c0c15320a3903698120c0cf606df047c8400c1902000700b4805be232a0f6280b4c243c0d8a0545066d80e2c0d6a09f68034c002c003601630037844a401660005047e800041dc60069082581f141a42092f02a281ddc01720a2d0067805a40f76031f06f583a2408f60e8f074280464071e07bd0196802441bf10169805981ddc0172))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa2d049180d94118a08cd011d8320418a20ef7079a8332c03b2017f810c805ee18ae077a80bac006c00de000100058058c10c611290059801a4040a0e8d00d8807ac000a) (ReplayFast.packedGroup 0 0xc3c22b4115e01ed04b38167c1712057d05da8290c14c2))))
def a21 : List (Nat × Nat) := [(2,0x7c03c01800b805a82a413208403e0104050011), (6,0xf807002040e2041), (11,0x12e05701c40da04f01f00c005e011), (13,0x1e00c005c02d415209904202000f80790300104050011), (15,0x5c025c0f005702000e204f01f00c005e011), (48,0x2aa03601aa0b5054826412c08a0440044014009), (52,0x1e00c005c02d415209904202000f80790240104050011), (74,0xa483c018008003c81c40a004902080f8070030), (80,0x1fa0f807803801aa0cd06002d410007c), (110,0xec06e033c19a08c026012408a005), (131,0xb805001e00c004001c40d005002080dc060020), (140,0x1f20d806a82f016a0a904c8258110079), (152,0xbc83e01e00c004001e40ec07103401600a004101c00dc06002f), (167,0x3e01c00cc04001e00e206102a8124040011), (169,0x16007e83c019a0c906303001700b5054826412008e043821010007103481840a804802080a004c011), (170,0x7e83801920b504c81800a804c), (171,0xfd07c03c01c00c005a82b815209904001f00f207103081500a004902080dc060020), (172,0x7e83e01e00ec07003701800bc04001f00f2075), (173,0x7e83e01e00e0064830016a0ae054826410007c03c81c40a804902080dc040011), (175,0x5241e00c004001c40d005002080dc060020), (178,0x1e00c806002000e2068030815409204101b8080022005), (180,0x1fa0f906e03241700b605a82c41480a204901f00f2049), (183,0x7e02100f8004), (186,0x1e00c906002e016a0a904c821010007c03c8104050011), (189,0x77037819a0c6057023809c02e), (191,0x1bc0cd06302b811c07f03881bc09c02e), (195,0x16007e83e41e80f0070037019a0c005e02e016a0ae054826411008704001f00f207103401840b0050024810407003701800a0040011)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x5bb02a280584116608b10283813dc1aa607a504308259c0b0a022b03e78121c1e9d004f83fe823f414c203730283813b409ee091304918354c2119003d817d823f41a42000103c08140c1472048306f680d9411920068800ec0bec11fa0d210459822c4000e000500058218c225200b300378058c007a07c503bb824bc0a8a00b9000e81eec063e0deb023d80e3c015a0d7d0048805b4047600cf006682afc06be08c904668007c1e6a00a705ea81ee40f8e004f06a781ef2003b1129017d823f41a420777005c81f14125e000b00b1801bc116608b1043180004003a0a2d011d807c4019a001f04c981ee402da0abf01b182324118a08cd079a8383c0f8e0ac302dd83e041a5e0c57020f837cc0f6e0447018b807ac134a048701a2405b60f8a08fd053080dcc0a0e04ed027b8244c1dea0d5303e340076225202fb047e834840eee00b903e281514125e000b00b1801bc116608b10000802b401620e0b054880c6c02da07b700e080074157e0363079a8383c0f8e0ac3010d816ec0f720d2f05b981674094e095d04b2812fc1d21001d817d823f406e60913000e405b60f8a092f02a2844a4015a0a91018d802c405f608fd069081ddc0172000b00b1801bc115a08af04b380074157e08c5046683cd41c1e07c705618086c17a207b9009ac131418ad001d889480bec11fa0d2103bb802e40f3e0741038281f14001601630037822cc103208b104318000414c203730283813b409ee092307c1836041aa60f7507c28264c0f8e001d03dc807540f7a00e1819582b4a007b000b00028001c01660163003780bec11fa0d210459822b4115e08b10000844a40a060a99051c8120c18ea117b01b280d7c06c608c9046680fc40792003d08ca81e1c0faa0f3500708202c1bda054702a480f02007b048302818058c00de02fb0431823f40a8a0e1d02c182ed4007a10c9018f837ac17aa038f0056821b40d2a016c801ec2ed4090602fb028180fc41246016300378218c007a0a2d0065804d402ce077904198226402eb01c104db4059e1e6a0d5d06d6835a40689003d82a28248c090602fb0459822bc116208fd0056802c41c160a9101c5829040636096d06d6809bc1e6a056b03bc807041332093d001e402ce05f608fd06908002c000207fd03c081efc0a8a0503054c828e40906117b06f680d94119201670034c1ffc1e6a0071000dc01ac0689000780028002c10c600010894802cc0036006f00b1801a4040a01b10746807ac02ea000707b1845441be6018704b383e3c1896019587ec83d62030f0f6302a2824bc0b3e0b8902be83ebc14860ef5048e83fca000f000b083d8081402c6006f0894802cc10c608fd017d8061c232a0165000381fb41902047b043b82f52030f02fb047e83484116608b1003780004001601630431844a4016602050746806c403d6092f02a2837cc030e11a302dd82e24148e0d2e80c3c01bc0002000b00b18218c225200b3010283a34036201eb06f981514125e02fb047e83484030d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8fd0690822cc115a08af04588001c000a08630000844a40e22074b03d482c1c0ffa07810695824bc0a8a00b9076d82c8c19e2082f001e8013c00e2006b074581f9c01b600b305218298412260365046480d2c0636032100428085c0ffe00cd80298431a010b120f04288215c167a00848059c0bec1d1607e7006d822b40e2208af03d4822cc0e9608b10583834ac1db60cf100b08141c09da006903ff8085c18a2023d055e8285c090e00a784d581fc2009f000b00028001c003a0161000081ff40a8a003d045681c44115e07a9045981d2c11620b07069583b6c19e20b23049780bec11fa0d2103c08218c2252004f01b280d8c1e6a07ff02dd801a414860dfb049181f9c012300db0026401a60ffa) (ReplayFast.packedGroup 2 0x46c02c400e3068f051680e2c019e06890052401be0346006f0431823f414820c1101a380c6c06b608e90473820d411e2006b01c5802b410da0c3b01ee828d4011a01b900e283b3200d7096d02b580e140d66046f035882b8a009f08c90459822b4115e08b1079a8059c1b5a00cb0724831ba007b000b000e8058405f6))))
def a22 : List (Nat × Nat) := [(3,0xf006002e016a0a904c821010007c03c8104050011), (13,0xd805c02801320960440104042011), (14,0x1e00c005c02d4152099043821010007c0240104050011), (30,0x1e00c005c02d4152099043821010007c0300104050011), (39,0x1fc0f907803601800b805882b814e099048022010e080038814008203701800bc04c020), (52,0xff07c83c01d20e607003201700b5054826410e08003e01e00e206002480c0022005), (53,0x1fc0f707303781b40d806a032418c0c205d02d81660a204b02480ec049), (55,0xfe07b83d01cc0e006c032418c0c206002f01700b605a82a414409904b024812008804001d80c2055028012408404101f00dc04c02200c0044014006), (56,0x3d01920c005e02e016c0b50520264100076024810407c03801b8098040019), (66,0x7802b810808003881b80a004401f00c005e02600a0030010005), (70,0x1e80c906002f01700b605a829013208003b012408203e01b8098040019), (72,0x3d01800bc05c02d4148099048021010005502801240820370100044010005), (83,0x1c00d806102e016a0a2050026412408a04401800ac018), (89,0x1f20f007483801900b805a82a414009904382000f807803881800920300178060022005), (102,0xff07e83e41e80ec07402f01700b50538280138092045021c0f8078), (112,0x35c19e0a604c8238110087), (154,0x7f83b819e0cd063027c11c04e), (186,0x14c07403601920c604401b00c2055028013409000c), (202,0x1e00e006002d415209904302100f207103401840a80500268104060020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2343 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2343 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2343 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2343 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2343 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2343 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 26, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<2343 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<410) : outRef i%2≠0 ∧ outRef i/2<2343 ∧ newAt (outRef i/2)=i := by
  by_cases he0_3 : i<192
  · by_cases he0_1 : i<64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases he1_2 : i<128
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases he3_5 : i<320
    · by_cases he3_4 : i<256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases he5_6 : i<384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<410 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<410 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<410 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<410 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<410 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<410 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<410 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<410 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<410 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<410 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<410 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<410 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<410 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<410 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<410 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<410 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<410 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<410 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<410 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<410 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<410 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<410 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<410 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<410 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<410 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<410 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<410 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<410 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<410 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<410 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<410 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<410 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<410 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<410 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<410 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<410 → wantedMask (newAt (2240+i.val))=get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 39, newAt (2304+i.val)<410 → wantedMask (newAt (2304+i.val))=get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2343) : newAt i<410 → wantedMask (newAt i)=get4 s23 i := by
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
    · by_cases he27_32 : i<2048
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
          · by_cases he30_31 : i<1984
            · have h := newPg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
      · by_cases he32_34 : i<2176
        · by_cases he32_33 : i<2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
        · by_cases he34_35 : i<2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
