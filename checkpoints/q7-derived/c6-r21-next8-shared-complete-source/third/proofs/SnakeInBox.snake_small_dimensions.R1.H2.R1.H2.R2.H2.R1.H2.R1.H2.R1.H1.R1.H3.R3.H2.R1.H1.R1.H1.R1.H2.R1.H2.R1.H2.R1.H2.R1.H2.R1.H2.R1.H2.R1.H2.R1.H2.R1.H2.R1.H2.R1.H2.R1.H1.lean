import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x19c8b9719c4ae52b90b9615b086215c456e29805212bec5582970a61297ca5829582ed21542ef0bd033803a414121d813e0d687ed19006e118bc62e1c2063118c0679080064218fc1ff15441fd15381fe16356f916445a404f013a02dc54f02c854d0ce40d80ce812a04a00020204115 else 0x5c6c29c0a7429e0ad42a73b517445c3023a08f4e5e39757385c68e1a34fc1d2074c1dd0760e1b385d6fa03b014b0528d870524d860520d8136000cf0338d5c355c0cb35480c9354172e5c649fc1dc075e1d687e328d89b326c09c026fc70b2ea0ba31c349b226f4b9916e86782be065c) else (if page < 3 then 0x38b86a61a48e203f746a53f70e1f1aa869438a904038a46a43878fd740fc5ab4118d973e40d933648f8f3e38d915d497475ced71d3518535152053b3fb56f63e1cf860de0f723870e193860ed53824e08381cf33384ce123b38ecd38157463cd43460d14d8e3990d8b36283495d15739 else 0x3d2c9dc45049df3914e41457ce3f38e913438f11405d817545d2173d5c78f591f687d61f347c81fc8f6e1fc07f71fc4f6f5d707021c50f3c42b8f411c4cf3f41110433ce10704104ee61bb0ff11bbcedd1ba8edc42386f11bacee33fb06ee3fa0edb3b88eda3f8069641786ab38c0695)) else (if page < 6 then (if page < 5 then 0x5be0c1e30ad2865dbd76c5d9d7625d5974a5cfd7345cad7204150c043008bfe2fe8c0d30456f72d38bcf2f38bbc2f110482f2d04a450cbc94008b1e3fccfff2c74ff24854b353fed1383fe4ff847f976b5d857555d2573e5ccd71f2888a3228b0a263dd4f7327509d327749e427489e3 else 0x182c6c21af86bd52f06c01afc58316d45b453293d04f3d4c753193ce15954be4e2d4bb0eb83b00ecc3130c443534f203560d554770d5147551d14035dcd7715d0572231acc693198c8231fcc8042dd22a321d0b546317725dc176d5d8d7575d2d7405c84c4d3130c48310d75e5d41737) else (if page < 7 then 0x35bd39a35b939835cd3975830c8c54314e92de4b722f74bd85344bdc5340bdb55c14cf534956f52ccac62b74b412cf54c256c94c12930a7f56c55b056bc9e7520147f55b547e55b092055a886e224d3db225d56b4f688961f787fc1fe9490537148d538148e1b694e74fcc601180c612 else 0x3df14993de149d5940f7b525d631527d49e5261633526d64c58c14723ca4f153c5cf213c7cf19522d487522948952114613ac8eaa3ab4ef258516123968e73591164139c163f58f8deb37b0ded37ccdef3958e5558d4e52584160e394d6265824d7d3670d9b367d3e1588d60a3530d70))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x42f968d5a2d084422109b5405503594d0a0541509a595968759490995955686594565441a105641994f241954f853c506353d54ef53d14f753c14f653cd03a4099034409d02e40a54da414162c5a2962b59e4fbf3f08fc74025007587500a58716193e08f9959dcf6c3de8f795280f77 else 0x5a4920d48695c348715c657215c5571d5cc57295c947ed1df47d91fa59cd1f859c51f959c96ce46495a059a519846715a459a96685b5917b45c1150459916855ed57955f557c55e957f55f912f43f1106440952759b566c54a166e5a550a754490b95441661598d0bd597d51642ed664) else (if page < 11 then 0x52e054c0f494730c513ff5dd57795de97805e193454d0d3425ad56b75ad96b85ae56e35bbd3354cc93304cbd32e4cb16b14ced5e44bd52f24bbd2f14c153064c2d6ab4c292814a392904a496a1578928f4a456a349b12675a6527a5b4527b5a6122d48c55d457495d75a45230574d5d8 else 0x19ac666198866019686580cfd3475bcd3385bc92fd5bc16ee49c56ed48956ea48396e047a96dd461d1525acd6ac4229694415d68840f96833f5967659acf6d596cf2c592cecb58f4e5b58bd62235f960735355f357a8c7457695cd2e08ae356b9593265893f21cd5211f8062d531458a)) else (if page < 14 then (if page < 13 then 0x32b43940e4438f0e383880e1c3840e0c3820e003cf0dd83750dc036c0d903cd4ad425909611b0095d0d40958254094c25137f024f515825f32a424d092c2490f20244444cff73bb0e473218b322ca4b242c80b172bacae922046b41acc6b11a8c69f1a7469b1a646901a3867319b866d else 0x34b8ec134b4e0034acca53290c9f3278c9d3270c9a3264c973254cd63248b5e2d74b582d50b522d3cb4d2d30b4a2d24b7f2d1c97125c096f25b896c25ac96a25a0964258c992258095f257083b20e883920d883520d083320c8831210083020bc82b4add23e46ed0d9407ceb837f54ac) else (if page < 15 then 0x51013d046004f5e9d7a65e9529848e123546a11a646850c8431d0c54311014404d0124030fac3ea8fa83e8cfa03e70f083c14f043c0cefe3be0ef63a4ce913a40e8f3a28e843a00e77370cdc236fcdbc36e0db536c4dac36952f934e126f34dd1e434d910934d103934ccfd234c8f26 else (if page < 16 then 0x39bc9563668890450920445e913939b0f9339a0e6b3e48e6a34a8b0031446e62bf8c222990c262544a6328e89ab26a91803160a40315c2d02138a3e0b3c9580b349542124959253494c21300c120b03310cbc5921b8d07a30c87191bc82d40b2008f090c125045011101f4d3e05400d4 else 0x51bd5e851ad5ad51a95a951a558e562558c5621587557d47c53394cd51e547a53314fc50b15df52b951554354fa52b54aa52994a54e1d464518d383515d44d51313df4f493d14f253c64d5d3e04f353c14e553894e0536329ecf963e5520129e51ff3ba51373ba117c44d8ee745d5174))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x2b44d754c4d43314f4be118f542b2e5143556047c107894430794bbf1ddd6805b996e459696595b6d6585b5158f564559055cd62d5b1961f5af56bb552560658156d85b296035b096ba5925646592169e591d67d5a71602580560057fd5c053f55be56d958a562d5b555e149355d945f else 0x2484dff2f347554254fbe3ef43b11e642b43b310e416989d54e843b216149a32528bfd356935c075907c4a24a1e2024c3a385540150909a22944e923cb8e853ab0eb01ef0ab21ea50050eac3bb2af87a81c053261f242a80ae057617f0a2554f05333b5d3282afce0650c83ba48dc7b4) else (if page < 20 then 0x4ea82f843b1151484115d43c0dba3c7488417a4a033850ce045fca0f2460e0d3830beb2fa46672b349272f90d3528a067d436cac243250fd194154718f86db395c86335111fd441477127e915e19452da2b80ab70d952f42494cea50ed44924543b74ba931150d0eb438f891d2838923 else 0x187cedf4d951b140a12f04134ff50e7544a26e8d7b18254170df88544e4c9bc02112eb42052b140006973a30818204c84425102940b7c0fc01740621bec8261b7c6de1b7403e038424144a513b44acd1d349d03d3cad10e41b4fd53b252fc5e8979e5e657955e412700ef8ea83b0945c)) else (if page < 23 then (if page < 22 then 0x507516d3788dcb4b88ddf1d60c613fa47ba17793340f08ab446e536c2d087983f2c3661d5885c45c86154ac079c4e205da180038643303051e74a3c1ec07b61e7d2be2fbc7db4b8479b2e9902347603ad2fa13a72e449661ee47b12b043aa371d54a27ec60a0e78dc63b913645530999 else 0x3c6ca2117803773d89128376879e17592ed2078fcd4004c39252435b17fc35e0e48c4b0ef0a9b0b0481b20142400f0cc1d553cab32ebc61d46443c51b0cc1b3c1c57c3508a392018c411d5c28c31093192ed0d6d184c5f02fd4c464db4adc31dd2110a88bf14d645e30a2c3934e08b6f) else (if page < 24 then 0x1770fd91714bc00da0926453c29a4dc0b660db90204b4953957791e946cc917579ca04282cf562cb9153510085b17092de34903a84c5113a0ea4a2e0e40b2617e0624056cc3c48cd3272f307b2381136f3a6d1ca4caca0924b8c3d188c804244402454bc23854b81273cbd32d2670b23 else 0x17bc5fb1bd0a2f4dfc5f64c40f713acc9ce273cf614a7d4142e6d1d60a952dd274074318352e01cfce7d02f8dd22e1cacf28347695ea0ac90a292bd40a814619147c31bdc75418443720e293804b2137d2070639243ceab246c744076c92c506d58624ad5514b64c531db0670262cac8))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x4a209fd50b52444b44a0149550ee2d0c73126a0bea43e10e944a874b4944ff42864b2d44f10f11c748612b5d2161d289f7490463a4cc50904fec78449a0ad81868af7285ca102aa93691dd431207905494b4c74515bce271d047935708a1a31f02aa0efd23a432c0ef3abcf0607b8b19 else 0x3594a3529023008a4228089c22600180210074017004c0110f303cb00240e6347804332ec97900102113b20be31c0024e29205c7490862017c544438bc948276c61e1ad51fc26c45e5447c3154ddc85f1e14bc321492ba150c2c6151072f2a8490b18852224ed4a02269cce14ab0633) else (if page < 28 then 0x2a2cb51329929c2d890ca3ec0e2d451ca0527b8a143ff08a9012c3472408da108f8eca18ed3f618e115b2a90aa71c7d42023bd1be23e053152d853914c853e46ac8c4347c0e0011d214337c22526a51081d98a270c355a82db91aa1ce952c31e808d1cd89ae276152d30285bd16ecde9 else 0x48e530e2298c0848180df18dd3bf0ba478e2ab8a9217314162dc090d4fc4dbe1dd073403b4f2402fcfeb2cf0e9636d87421e8ce791e0c6d72aa00ee2a98b7a214c77e36c90b1514c2e52d9404c287c636177c77f1d948f324cc8ab40cd05d4c015bc2a940ba0b8cac34e38a893ff82ee)) else (if page < 31 then (if page < 30 then 0x151c5403ff4e2441ece281cd4eef2d14b7e147c97318186b72da4e322d8d29e2df531e1760102176c0f803dc7823a2477836d05c43a9c61900150162714b4828488f723c472b002c71e18149281d1c9ef2abc77c17643501a0cf0a1b3c7ff3e68ec02d688a348a0e4e27c08a720008cf else 0x2e18b8c38d099d26bd2bc23c08af2e347904b2d1ba18d05e12db4fb452d47bd1ee09291e887791c8d25652bd3f93ea4d621e9c5ca4ae07321b1123f1de8c144c0d2a24ff4e111dd8733265c99e537491e1d1872e1c80dc54d60a9c4c113d71b711a54060e334c4873c18d4a902d5d055) else (if page < 32 then 0x64c5933635193d635593561898f261b0e0e2f5cf144ed057e04e51c52f545d24690e4b4ec885a3e913fa4a2cba427d486539305692fb0b88174ca9f2190ba2206499a22a10e815cc7631e44fbb27cc72239fd29d03c004d0514dcd27d89691decd433e6d19d2f1c9f127d13fc31b8e21 else (if page < 33 then 0x67cd9fe67c59e767c1aa06a71a266825a7b6935a6d6919a4a6525aab6aa9a6468359d667f5a2a67c99df676d9ed69b1a4268d1a8467b99ea61e192462298f764b58b6620d92e62058af62118c462218b561f9891632d8cf63bd80962e990862b18e7632582b644d88f61b97ae635d919 else 0x1aae6849a3266a1a186689a05684da0f6695a076851a166a419a166ada6866819d46699a9668459b066cd99f669d9c46645a3d6a5d9f56921a4b67d1a296a05a6669f19d0))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x26813a04e810004e806f022400c008c07d03cc07f04e40f5020804d03700e900d802a027808d004c04f0458105044812104d410e024c06401c00720048123046407b03f40f600e800101580ab02600cf03e004e00f008c036801401800af02b40aa027404a02b00a8012c00000780ae else 0x46813a01b80d904a813a02200340318017044413a001813a01b00c304e801004e807e04e80f90460031007013a018c07604e811004e810704e811702d800a04e813a04e813a042413a04e804404e806904e80dd00b006b04e80110248096049c113003413a027013a020413a021013a) else (if page < 3 then 0x4e80c404e813a008010f049013a016c09904e807304e803b04e80ed02c410404e8128001c0db04dc13a04e813401b413803840bb04e80ca002008b00a00ec03ac08004e805804e813a04e80e701c413a04e812c04e813a030810604e8025038007c02840a203a802600d401a04e813a else 0x39413a0388132042c04701940b003dc05c026c0d504e813a04e813a04e813a04e813a03fc13a017405004cc04303f813a04e813a003c09f005413a04e813a04e813a04e800904e813a04e80ba04e813a015409104e813a034013a04080e804e813a04e8022014813a00dc00304e813a)) else (if page < 6 then (if page < 5 then 0x4e813a04bc0a6001413a031413a029c13a04e813a02e00a404e8041023813a04e808a019813a04e80fa04e812504e813a04e813a00ac0b204e813a0214136021c10c04e813a04e813a03300de04e813a032013a04e813a007402101e40d6032413a035007500b813a04e80f2009c13a else 0xfc13a025c13a01a00f100c013a04e813a04e813104e8094007c09004e813a04e813a04e813a04e812004e8024031c0f4020c13a04e80c104e80a304e810d047802f02e403300e413a04e813a04e813a04e813a04e813a04e813a04e813a04e813a034813a04e813a04e813a04e813a) else (if page < 7 then 0x4e80e604e80ef025412d04e813a04e813a04e811b04e813a04e813a04e813a04e813a049813a04e813a04e813a04e813a04e810a04e806704e813a04e80d704e813a002c13a04e813a047013a04e80a004e811404e813a00c812b04e810802f813a02f413a01d006a04e813a03ec13a else 0x2f000404e813a045413a04e812204e80a904e807804e80e404e813a04e813a04e813a04e813a023c13a04e813a04e813a04e813a04e813a04e813a014413a04e813a04e813a04e813a04e813a04e80d104e813a04e802904e813a02940f004e813a04e813a04e813a04e813a015013a))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x4e813a04e813a04e813a04e813a04e813a038c019003813a006c13a04e813a04e812e04e813a04e813a040408604e813a04e813a00e013a04e811d04e813a032c13a01dc0d804e812904e813a04e813a04e813004e813a04e813a04e813a04e813a011413a04e813a04e802d04e813a else 0x4e813a04e804c04e813a015c13a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a017c13a04e813a010013a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e810304e813a030013a011813a04e813a04e813a04e813a04e813a0108018) else (if page < 11 then 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a02d013a04e813a04e813a04e813a02cc13a04e813a04e806204e813a04e813a04e813a04e813a04e813a04e813a else 0x4e813a047c13a033405904e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a)) else (if page < 14 then (if page < 13 then 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e80bf04e813a04e813a000806102dc13a04e813a else 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a) else (if page < 15 then 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a else (if page < 16 then 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e801604e813a04e813a04e813a else 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a else 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a014c13a) else (if page < 20 then 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e807a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a else 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a)) else (if page < 23 then (if page < 22 then 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e80ce04e813a04e813a04e813a04e813a04e80df04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a034c13a04e813a04e813a04e813a04e813a04e813a else 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a) else (if page < 24 then 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a else 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a else 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a) else (if page < 28 then 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a else 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e80b504e813a04e813a04e813a04e813a04e813a04e813a04e813a)) else (if page < 31 then (if page < 30 then 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a else 0x4e813a04e813a04e813a04e803e04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a) else (if page < 32 then 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a else (if page < 33 then 0x4e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a else 0x4e8048012405e016813a04e813a04e813a04e813a00f413a03b813a03f013a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a04e813a))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x3c80e406e019f204101c80de080e406e019f203901b80d6080e406e0358203f01c80de6c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037013005a6c0b603b00f806e032013005bb80fc06e0339a01d007803801a80c8048014b503a80e406b6a03901a8056d4166035019d981cc06e033b301d80dc0676603701a80cf980dc06a0339702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc04c00ede03f017803e4c0a603300d8050027011001a9c06e027003d380dc05e027dc05e027003c801400600108078038018008508184082021c204101080670810404201dc202100e80660808403a019c2041010807f0808403e0198202100f8066640b203900ccc80e40320099902c808403332039010806664042019004cc80e40320159900c80540133202100c805664032017004cc80840320178b843e6412e01900bcb815c06e0179702b805c00f2e03700b801ea80d402a005aa03500c8057500c805400b5403a01900aef02780bc01f0e047013803c010007802800d1e04f017803e3c09e00f003c780bc01e007840220050018008002400c00492019004801648064012007,0xe3e0e100de20db40d860d580d2a0cc60c620bfe0b9a0b6c0b080ad90aaa0a7b0a4c0a1d09ee09c0095c08f8089408300802079e076f0740071306af06800652062405f605c8059a056c053e050f04e004b104820453042403f503c6039703680352032302f402c502960268023a020d01df01b1014d011e00ef00c0005c002e0000) else (0x29a12fa601b00b8050026812808800ca603300b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800ccd02e814409b4b0a3d2c22b4a035016809c04c02581080154a06501a80b404e02581080159604f026812f5813c09a04ba485069212fe20690288126900c803401600a00490230112900c803401400920460220022900c803401600920460220022900c803401600a00490230022900c803401600a00490220023240d2051024e481640a2049a3843e8c0c6033015809c047021001b1c092047003e7024811c00f8e057024811eb812408e007ce057024811e7812408e007ce04f024811eb813c092047c5026811400b5409a045002e502a813408b8a0550248116a812408a005c5026812408b34092045002d5026812408b4109bd0425f40060020008203e01e00e006140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00410407e039010c101f80e4063fc07e037017fe03b01b80befc08203f017ff02080fc05f0407e02f00fdf810407e037fe04101f80de080fc06e01f8203f01b80be080fc07602f8203f01d80de700b803c00e406c0340140063c8104072019f204101c80d6080e406a019,0xe960e800e1c0db80d540cf00c8c0c5d0c470c310bcd0b690b3a0b0c0af60ae00ab20a4e09ea0986092208be088f0860084a07e607b70789075a072c06fe06d006a206740645061705e905ba058c055d052f050104eb04d50471040d03a90345031702e902bb028e025f0231020301d401a60178014a011c00ee008a005c002e0000)) else (if page < 3 then (0x1e40c2059024f902c8154033640aa04900cf902c8154093b206102c8157081640aa019f206102c8157081640aa049f205902b8066c815c092019f205902b8127c81840b2057c205902b8126c815c0aa019b205702a8127081640ae055c205f02c815f5c0ae04700beb81dc0be057ee05f02b811f5c0ee057029eb815c0a6047ee057029811f5c0be057029f702f815c0a77c0ae053023d5429b550a4d5428355097d501a807402e01600aa0520225501a805c02c01540a404400a5501a807402e01600aa05200a5501a807402e01600aa04400a6a81d40ba055a984279815c0aa053b605702a814ea00d0030014409c04c0240043440e2061028e881c40a2049d10308144093c40c2051024f1030814409ba205102681278814409a049c20510268127881840a204fe205102781270814409e049e205102781370814409e04da204f02681269e149e206f028813f7813c08e00fbe04f023803f7817c09e047de05f027812f7813c096047be04f025811e8813c09600fa685269a141,0xbd90bab0b7d0b4f0b210af20ac40a960a680a3a0a0c09de09b009820954092608f808ca089b086c083e080f07e007b2078307550727071106fb06e506cf066b060705a3053f051004fa04cc049e043a040b03dc03ad037f0351032202f402c60298026a023c020e01e001b2019c016e0140011200e400b60088005a002c00160000) else (0xfe071037813f881bc0ce02ffe071037819f881bc0d602fe903c81a4093d20710348127a40f2071034f903881a4093c40d2065024f903881a40cbc40d2067024f903881a40cf610aad8429b610a4d8428361097d801c008003081780b80580285801c008003081780b80580105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500107081840a2021e103081640a3840ba051010f081840be021c205f02880870817c0ba051af854ebc0de03f017c0b4056027007bf817c09e01ffe05f02d813f7c0fe06102fef81840be04fc205f027807ff81840be04fdf030817c0affc0c205f02be102f815c09ffc0c205f02de102f816c0afba07d02e8137e817409a01ddd03e81740abf40ba05500eee81740aa04dba0550268077e81740aa04ddd03e81840bbf40c205d00ee102e813403bf40c205d026ee81840ba055c205d02a8077e81840ba055c205d02a8137e81740b604dba05b02a8137081740b6055f20590248067640f206102cf90308164033b206102c812708164092019,0xc440c160be80bba0b8c0b5d0b2e0aff0ad10aa30a750a470a190a0309ed09d709c109ab094708e3087f081b07b707880759072b06fc06ce06a0068a062605f805ca059b056c053e051004e104b304850457042903fa03cc039d036f0340031202e402b502870259022b01fc01ce01a001720144011600e800ba008b005d002e0000))) else (if page < 6 then (if page < 5 then (0x5ec2137a07d01f80f60720350168075f40f606b01dfd81fc0fa07bbc85c6f2161bc855ef2155bc8536f2149bc8506f2137bc84d6f212fbc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f207502c80e7c81dc0ea039bb8426ec0f603f01dc0e406602b00dbdc0fe07701bfb81e40ee037f207702b80dfc81dc0ce037f2077033815ff81e40ee037fe07903b815ff81e40ee067f207703980dfd40fa07502afd03a815406bf40ea06502afa81e40ea055f207502a80d7c81d40ca055f503e81e40ebf40f207501afd03c81d40abf40f2075032fd03a81cc0abe40ea07302afd03c81d40e7710b0dc42ab710a6dc4293710a0dc426f71097dc010007103701b00d00500185c01e008003881b80d80680185c01e008003881b80d80500185c01e008003881b00d00500187881c40de051e206f0348147bc0de04f017ff037813c05ffc0de067017f781c40de02fe206f02780bff81c40de02f,0xc130bfd0b990b6b0b3c0b260b100afa0ae40ace0ab80aa20a8c0a760a6009fc0998093408d0086c083e081007fa079607670738070a06dc06ae06800652062405f605c70599056b053c050e04e004b104830455042703f903cb039d03870371035b0345032f03190303029f023b01d701730144011600e700b9008b005c002e0000) else (0xd805c028013209404400636414209900cec826412a019a104c8254033b20a104c82576413209700cd0826412e019d605b027812e092043005b5c13209700bdb826412e017d705b826412fae09904b821edc132097043eb827c132097b704f826412f3e09904b821ed413209500aea82d4132095b504c825410b6a09d04c8256c01400910470230110010d0058024411c08c0440043401600a00488230110010ce057027812008f045003b3815c09e047822810c00ecf047821c01f9e09f047821f3c12208f007d7824411e00fcf057824411f3e091047803f3c13e091047d7827c12208fa904c82441137f0bcdfc2e37f0a0dfc25f7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe076037017807dfe07f02f80fff81bc0be03ffe07702f80fffc0fe07b02fff81fc0f6077fe07b03b80fff81ec0ee05ffe07b03b81befa179be85c6fa161be8556fa14dbe8526fa141be84bef80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f2f6153bd852ef6139,0xcc80c720c430c140be50bb60b870b580b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce0878082207cc0776072006f106c2069306640635060605d705a805790563054d0537052104bd045903f503c60398036a033b030c02de02b00282026c02560240022a021401fe01e801d2016e010a00a60042002c00160000)) else (if page < 7 then (0x33418a085022f2833418a085c9062821408bca0c90628217541920c5022ea832418a085e5066832418bfe0bf05780fffc17e0b704fdc82d4152099f605f02e016e0b204b00dbd81700b7059029812c036f705b829c06f6e0a704b80dfdc16e0a704bdf82dc14e037bf05b829c12f6e0b305380dfdc16e0b3053db82cc14e097bf05b82cc12f7e0b7059829fd01780b805a82c8148094bc05c02d41640a404a00d3d01780b805a82c8148034f505e82d406b7a0b504a80d7d416a0b304afa82f416a0b3bd05a82cc12be40ba05b02cc1440920195d82d4166033f305d82d4167e60b705a82ceec16e0b5059d7829c11e02fef057829c11f7e0af053823fbc15e0ab053d782ac14e08fbf05782ac14f700b005482981480880147482c41520a7e605b02b814e0a2043009aa414e087013f382a414e087b7054829c04fce0b7054829edc1520a7043d782a414e027e0060028413c09c048008384142099010d08264122021e10508264123c20a104e82668413a099048f0828413e099a104f8264123b80bc050027412808c00e708364142099d805c028013209604a0222e014009904b0250110018d805c026412c0940440063601700a004c8258110018,0xde20db30d840d550d260cf70cc80c990c6a0c3b0c0c0bb60b600b310b020ad30aa40a750a460a1709e809b9098a093408de08880859082a07fb07cc079d0747071806e906ba068b065c062d05fe05cf05a00571051b04ec049604670438040903da03ab037c032602f702c80299026a023b020c01dd01870158010200ac00560000) else (0x1c20d10648147841a20c9048e88334122051f10688334123e20e106883374419a0c9028e88334192091e10688334193e20d10678247841a20cf048e8833c192091e1068833c193a20cf0668247841a20cf066e8833c19a0c9ee06f034019e0ca063023bb81bc0d0067832818c04ede068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013bbc1be0cf047f7833c18e08fef067832c11fbe0cf065823f3c1960c7047f603701a00cd0650310119d80dc068033419408c02676037019a0ca0620230099d80dc068033418808c0266e833418a04ddd068833418bba0cd0658317a81b40ce065830811404adb067832c097d60db067832fac1b60cd065e7833419604beb0678334197b60cf066832f601a00c90630310110048e8068032418c0c40440123a01b00c90630310110048e806c03401920c60440123a01b00d00648310110048e906c8324093d20d10648127a41b20d1064f4832418a049e906c832418bd20d10648317a41920c7024f483641920c7e9064831c18bcc0d6064031c1840860236b831c10e047cf063821c08fae0cf063811f3c1920c7043eb833c1920c7d1066832418bc80d4066032018a0c20226a831410a045,0xea50e760e470e180de90dba0d8b0d5c0d2d0cfe0ccf0ca00c710c420c130be40b8e0b380ae20a8c0a3609e0098a095b092c08fd08ce089f084907f3079d0747071806e906ba06640635060605d705a80579054a04f4049e044803f2039c036d033e030f02e002b102820253022401f5019f01700141011200e300b40085002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1c20df06b817ffc1c20df06bf0837c1b60d7e006e83681a80cc04e0173f01c00dd06d035013805cfd06e83340bbfa0dd0668277f41ba0d504efe83741aa0cdfd07083740bbfa0e106e8277841ba0cd02efe83841ba0cdfd07083741abc20dd06a8337741b60cd02efe83741b60cdfd06e836c1abba0db06a8337841ba0db066fd03781b80db06903280b5f00e006c83581a80c802c7c8364132059f906c8324133c20d904c8167e41c20d904cf08364192099d906a82640b3f20d906a8267641aa0c904cf083641aa099f906c835c133b20d70648267841b20d704cec835c1aa099f606f03601ae0d2063015b781b00d7069031812c056f606f03601ae0d204b015bd81b00d7069031812c056f606f03601ae0c604b015bd81bc0d7069031812c056f706f835c12fb20d7063815fdc1b20d7063fb837c1b20d7d906b834c18fbe0d906b834f701b00d50690310128054f406e03541a40c404a0153d01b80d806a8310128054f506a83140abb20d50628157d41b20d5062ee83641aa055dd06c835418bb20d50698317c81b40d40698308124052db06b834c0a7b60d706a834fc01c00d10670330190050f106882440a3c20d10488147c41c20d1048e88324122051,0xe090dda0dab0d7c0d260cd00ca10c720c430c140be50bb60b870b580b290afa0acb0a9c0a6d0a3e0a0f09b909630934090508d608a708780849081a07eb07bc078d075e072f070006aa065405fe05a8055204fc04cd049e046f0440041103e2038c033602e002b102820253022401f501c601700141011200bc008d005e002f0000) else (0x1fe0f907b835ff01f00f507903901a8074f506a82d40ebea0e506a82d7f41ea0b503afe83d41aa0b5fd07a839416bf20f506a82d7e41ea0e505afe83e41ea0b5fd07a83cc16bf20f507982d7e81ec0f407983481640728003c41dc0ec06802c00e1e20e906881c6020f107481c6020f10748347c41da0e9038f883b41d20d1f107783a40e3e20ef0748346020f107783a7bc19e0af037ff83bc19e0afff07783ac19fe20ef06781bffc1e20ef037ff83c41de0afff07883bc19fe20ef075833ffc1e20ef075fe03c01da0ea07203300d9f40ee07603ac1940aa0357c03c01d20e607203200d1d20c905481a7e41d20a9034fc83a41920a9e90728324153f20e907282a7c41d20e5054f4839c1920a9f9074839c153e20e907382a7d01d80e80728310148064e106f03701b00d00500182000e106f03701b00a00304001c20de06e03401400608083841a20a18083841b20d1e106e83641a3c20df06e8287841be0dd068f0837c1ba0d9fe070037c1b40d604f017bfc1be0cf04fef835c19e05fdf06b833c13ffe0df06b833ffc1be0db067ef836c1ae05fdf06d835c19ffe0e106f827f841be0cf02fff83841be0cf,0xd750d460cf00cc10c920c630c340c050bd60ba70b780b490b1a0ac40a6d0a3e0a0e09de09af09800951092208f208c3089408650836080707d807a9077a074b06f5069f0649061a05eb05bc058d055e052f050004d104a2044c03f6039f0348031802e802b9028a025b022c01d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0x6541299500a6440218f04763c01d890444001fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc065032018e0c44041fc0fc07c03801800808083f81f00f007003001010107e03e01e00e00600202020fd0788386020fd07c8386020ff0788386020ff07c8386020ff07e8386020ff07e83c6020ff07e83e6000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fdfe0fb07b837e020ff05f81fe000fd07d03d01d80dc05e4001fa0fa07a03b017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd07683740fbfa0f506e81f6020fd07a81f6020fd07a8377f41f60f503eff03ec1e40ea06d02e80f5f60eb06d81effc1f60db03dff83ec1d607bff07d83ac1b7fe0fb07982eff41f60db03dfe83ec1d607bff07e83ec1b70007c83d81e80d805c01e3e41ec0f407403601700788083e41d20d9f907a83a40f30107c83d41d3f20f707481e7e41ee0e906cff83dc16e077ff07b835c0effe0f706b82dfdc1e60d705bff83dc1e60b7ff07b83cc1aff20f706b81dfe41ee0d705bff83e41ee0b7,0x16c716b1169b1685166f16591643144b1253105b0e630c6b0c140bbd0b660b360b060ad60aa60a760a460a1609bf0968091108ba0863080d07de07ae0757070006a9065305fc05cd059e056e053e050f04b9048a045b042c03fd03ce039f0370034102ea029402640235020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3c416a09903880d4033aa0b504c815406a019c905a826409203500ce282d413204501a8066dc16a09901b80d4033f20b304c81e4066019fd05a823c0fa035007c02080ff83fbfe07efe83f3fa07cfd83ebf20f8fc81e3ee0f6fb81dbea0f4fa81d3e20f0f881c3de0eef781bbd2068f08383be0deee8173b20d8ec8163ae0d6eb815baa0d4ea8153a60d2e88343a2050e7833b9e04ee683339a04ce5832b9604ae483238e0c6e3811b8a0c4e28113820c0df82fb7e03edc82e36e0b6db80db6a034d982cb5e0aed780bb52028d3809b420a0d0808332018cb825b2e016,0x6e6069d0654060b05c20579053004e704d004ba04a4048e04780462044c04360420040a03f403de03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000))) else (if page < 14 then (if page < 13 then (0x1800930207f02400fc010fc04801f0021f009003c0043c01200700087002400c0010d60480158021a809002a00433812004e008660240098010c804801200218609000848010c021800900200042d812003600857024005c0109001180424c120010fc04581f3f00f800bf803c002fc0116070f0038002f80116060e0030002f580ac00bd402a002f3009800bc804581232009000bc3045e1802f00116040c0020002ed806c00bae017002e4011601090008002ff41e20e103e81c40c3fa0f106a81f40e2055fd07883340fa071026fc83bc1920790378127f41e20bf03e81c407ffa0f105a81f40e2035fd06f82d40fa05f01afe836416a07d02c80d7f41aa0b503e815406bfa0cd05a81f409a035d505b82d40aa03701ae982dc16a05301b80d7f416a0a703e80d404ffa0f904c81f40f2019fd07882640fa07100cfe838413207d0308067ec19a09903d8134033f60cb04c81ec096019f906482640f204900cfa832413207502480678419209903081240339a0c904c8134092019f906282640f204500ce982dc13205301b8067f416a09903e80d4033f20b504c81e406a019,0xd050ce30cb40c850c560c270bf80bc90b9a0b6b0b3c0b0d0aeb0ac90a9a0a6b0a3c0a1a09f809d609b409920970094e092c090a08e808c608a408820860084b0836081407f207d007ae078c076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x33809c043cc061813330098043c8061812320090043fe06001f8081f80c003e0103e01800780207803000e0040e00600180081ac0c002b01035018005402067030009c040cc0600130081900c002401030c180040c00218103f816c07e01b7e02d80f8036f805b01e006de00b603800db8016c06001b6b02d80ac036d405b015006d9c0b602700db3016c04c01b6402d8090036c305b00dad8086036fe05701f805df80ae03e00bbe015c0780177802b80e002ee0057018005dac0ae02b00bb5015c0540176702b809c02ecc057013005d900ae02400bb0c15c02eae02180bb0015c0400175b02b806c02efc03e008fe00f0023f0038008f800c0023d602b008f500a8023ce027008f30098023c8024008f0c04780040011db00d80475c02e011fe024c0f9f009303c78024c0e1c00930306b024c0ad9809302664024c09186093,0xa0609e409c209a0097e095c092d08fe08cf08a008710842081307e407b5078607640742071306e406b506860657062805f905ca059b056c054a052804f904ca049b046c043d040e03df03b0038103520330030e02df02b0028e026c024a0228020601e401c201a0017e016901470125010300e100bf009d007b0059003700150000)) else (if page < 15 then (0x21801e3003d801f80178b1c0f811bbf771b6ff81f807e03e7f03e00fc078fc07c01f00f1fc0f003f01c3f01e007c0387c03c00f0070fe07001f80c1f80e003e0183e01c00780307803800e0060fe06b01f80adf80d603e015be01ac07802b7003580c0056fe06a01f80a9f80d403e0153e01a807802a7803500e0054e006a01800a9ac0d402b0153f819c07e0277e03380f804ef806701e009de00ce038013b8019c0600276b03380ac04ed4067015009dfc0cc03f0133f019807c0267c03300f004cf006601c0099c00cc0300133581980560266a03300a804cce0660138099fc0c803f0123f019007c0247c03200f0048f006401c0091c00c80300123581900560246a03200a8048ce0640138091980c80260123f018607cfc03e010fe0186078f803c010fc0186070f0038010f80186060e0030010f58186056d602b010f50186054d402a010f3818604e,0xa5e0a4a0a370a260a1609fe09e609ce099f09700941091208e308b408850856082707f807c9079a076b073c070d06de06af06800651062205f305c4059505660537050804d904aa047b044c041d03ee03bf039003610332030302d402a502760247021801e901ba0198017601540132011000ee00cc00aa00880066004400220000) else (if page < 16 then (0x7b035812f781ac057dc0ce047de067013f7037819fcc0e7d606be5032fb02d812fd816c0a76c0a604bbe05b025df02d814ee816c0971c087f407a035fa04101ec101e8076080f406b0407a03bf603b019fb01f80eff01d80aff01d80cf88104063c406202f82031017f681b6f407b62031da03df401be8097680c71006ed015d600df405758096ac057ac05e02bec05e02bca035012ea025002e6023be01f007c201f007c201f00bdd01080776c0b77603b9f00fce80763401b3403a00d9a00d002f802e7007801ee009003f802400fa009002e1810e1c00f0a005,0x6d706b60695067406530632061d060805f305d205b10590056f054e052d051904f804d704b60495047404530432041203f203d103b0038f037a03650350033c03290316030202ef02db02c802b502a2028d026c024c022b020b01f801d701b7019701760161014c01370122010d00ec00cb00ba009a007b005d003f002a00150000) else (0xed046f682f6f411bda0b1b1046de82c6ac11b7a0abb1055f582ec157d60af055dd82bc1576a0a9052df827c11fbe09f04bdf827c12f3e097047d0827c11f4209f04bee828413bb40ba04f027012408adb05ded824f6c13f7609f9f04ee9824ecc1272e09395049e6823410b9a091046ce824411b2208d042e5822e3c1171a08bc7053821f1c12e087a704b821e9c11e08797047821f0814409204502181098608793043c5821f0c10b260858b042c38217d81cc067ec0e6053ee073029fb03b81cfa81cc067ec0ea073fa06d026fd0368197881b409bf40e206de206d032ed0358137e81b40d7c40da06b,0x754073f072a0715070006eb06d606c106ac0697067506530631060f05ed05cb05a9058705650543052104d804c304ae04990484046f045a04450430041b03f903d703b50393037e036903540332031002ee02cc02aa0261024c02370222020d01f801e301ce01ad018c016b014a0129010800e700c600a500840063004200210000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0x3d01700b505902500694806401a00ae05502801340920468003fc1d60de05f02bc13c09c04902280fdfe0fb07582781380920455e41a807402e01600aa04400a7f03e010007f03c81d80dc06802f016007c038b0038010006102a814009a02000cfe83741aa0ba04f027012408abc03e010007903a01cc0b003801bff83f41f609e04e0248115f40be05e02ec1640aab0038010006102f01540a0020a403200d005802a814009a0490047e83841ba0ba04f02481154806401e40d0057028013c092008d605b027812e092043015c06f4006001fc0fa04101f00c0041ea0f3069fd83d41e7ee0f5079fe83b419be20ed066fe83c41dbda0eb066f883b41d7d60cb055fd83ac157de0eb055f4839c14fd20e7063fb83a41cfd20e5062fa83a41cbda0e9072f903a81cc0e4061028bcc187d60c3f3075f9839f94187e60e5e7072fd836c197b60d3065ef836c197f60dd06dee836c197ba0db069ef83741b7a60c3cb061e3830f14187fa0bd05ade82d413b7a0bb05afd82ec167760b3055df82ec1577e0bb059f882c4153620a9048d882bc153d80bc05802a814808c,0xcda0c910c200b950b3f0adb0a4409d3097008ff08a9086007fc078b073506c4066105fd05db05b90597057505530531050f04ed04cb04a9048704650443042103ff03dd03bb0372035d03480333031e030902f402df02bd029b027902570235021301f101dc01c701b2019d017b01590137011500f300d100af008d006b00490000) else (0xf906482d41600a90520220051b00d006483181880a90246f03601ae0d206301e40ee037e006002000c205c02c014008203c01c00c0041ba0d506181f40bbe80d806182500a9e80e106b830c128054c3058028011c08c0440042800c0040010407c0380105301fa0e106e833018606c02801240196007002000c205b02c014009e04d8003781b00d006182800c12e08a04200dc02f9c0ae04b823c11408602780bf1814c096047022010fe20e104c82441180880087f83e41ee09e04b824810c016f007002000fe07103601840b805802b814006002fea05982b81560a204500aa920f804001e40ec06802c00e3e018a08503c012408b9809c0480234114084a403200d00570280124088008be03f010007d03d01d00b9fa0fb04f027012408a03df8038010007d03881b80c205e02c01540a00308781c80d406603201080457c07e02000fa07a03601540796007002000fa06102f01540a0049c205482881320920450226000ff07e83e41c20cd05a827813809204578038010007103601840b805802b814009e030017fd82d81660a204900ca000ff07883b01b60cf06682f811807e0265801c008003081700ae055028013ff01d80e006d035019e0cd062027011805c02676037019e0cd0620230099d80dc066832819208c0265801c008003e81840ae0550280083d01780b805a826410a034b0038010007d03081540a00490107740fa055d006783081600a2050024812208a0440043b41400910470220021e80b805a825011a034b0038010006102a814009a0490107d03780fc07b03901a80be05a02b013807401eff07d03d81d60de06782f80fd7107002000c205c02c01400415506601b00b805002681100194c064831410a06c02e01540a004d00679035816c0b3051025c124086019005be41ae0c205c02d41440a004c824811408800c5241e008003881b00d00500187c83d41d40e606102d41455406a017c0b805802b815408e04400a7002400e2051026c001fe0fa07b033c17c07ebc05c02d414809301a5801c008003081780aa0500268127f41f60eb04f027012408ad0050024411c0880084001fe0f907b03841b00d706102f81700b505101f80f16007001f40e206102f014009a020,0x195c18f918a3184017a9176d173116e81692163b15bd154c14f514b91456140d13b7135412b0125a11f611ad1164110010a910530fbc0f650f010e900e3a0daf0d0b0cc20c370bc60b2f0ad90a830a1209bc094b0928089e0855080c079b070406a1063d05d9055b04de044703e3038d030f02d3027c023301c2016c012300710000)) else (if page < 20 then (0x1ae0cf05b829811c088043cb815c06e01b80c005e02a0077083701b00d70678334140060f807803ac1d20c80345e02e016a0a404a01f40f2075b805802a414808703c81c40d30007f83841b80cf06682800c1fe0ef06401c40de048ff077038419e0cd063023809d900a9053812006e027d805b82a4140099044021c031f00f004001e40e807103601a00b005001c00c3381900c7061029c10c04f024df01f807d03c81b00aa04d020f803300fa06db803c00fa07903881400920410187402e015208d04400a3a41980c8062830810804d024f203301900c5061021009a049bc03e010007d03c81a00aa04901c5e01f00c904001e40e805102480e2f00f804001f40f206802c00d4033f20f405e02d415209401a7c832416a0b00548220051f00d404001f40d006102180e2a80d403e81e40c2043b803c010007d03881a00a0030b0038010006102e014009204100cff83c41c20dc06b8280132060f405e02d415209904a00d3f01f00f007083701b00d00600280100060ff07083701b00d00500182800c0040010407c03c0180067fc1ee0ea072035c1840a2b0038010007d03081540a002000cfe838414009d04a0230039d80ea06e036819a0c4061023011404c0255e416c07601f00e006e03201353019805c0280134094044e860f20394001fe0f907083701ae0a00305f418008002080f80780300107c030010007903b01d00b004101f00f0070030b8054829811007903881a6800c004001e40c204101f00c0033fe0fd07d03e41d80bc05a81f3f41e60bc05b82d4152034fd06a82f01700b504280d2a414e09001b809c021fa0fa07a03b01c20bc03e7402e01520a604400a2f80fc03e81e40d805c02a8107fc1c20df05d027012408aea05d02b81560a20457403081700af054828812408a04400a34019e0af04882301100108003f41f40e106682f00f90007f83d81cc0e406f030817c0af051027813809204501fbfc1f60f304f027012408aec070836c1a00cf0668230099e00b5058026411007903801a4093d00b505802a41320880145c01e007903881b00a004902080c3e41920b50548298110028,0x184917f3178f172c16e31680161d15b91570150d14c4146113ca1367130312d41263121a11b7115410e3107210010fab0f550ef20ea80e440dd30d700d1a0c900c3a0bd60b800b0f0ab90a2f09cb0974094f08eb088707f0079a072906c60670061a05d1057b053204ce0478042f03b2035c0305024601f0018d011d00c700560000) else (0xd706482e016e0a004c8220031ea0d4066031418408402a8137d41ca094046022010be00ce057025c11e070ff06c035c1a40c604b015bfc1fa0f4076037017807cfb81e40afe00bc05c026410a07903a81c00abac0b604b824812008f0430043ec15c0ab051022be018008003f81e40d006102b8104078038017c001fe0fe07e03ec1f40f807b83d01e00ef07703b01d40e9074039c1cc0e507203881c00df06e036c1b40d906b83501a60d0066032c1940c806383100560236c02dc14009904a0220031fa0fb07303901840b305102781380920454c8224090010fe05702000fe076037017807c03001780a804dd80c505e02c0154085fe07c02000fe07903b01b80d005e02c010407002faa03500e805c02c01540120058003f41f40ec06a82f00f90007e83d01d80e006a033017809c03e0173fc1fa0f407882f013c09c04902280f9f20bc05a82a412807d03a8157e01a80590248067381980ae03881bc0997b03901a80cc064021008aa607203501980c80420115041c807403601a00ca0440125c417407a01f00f00760320155c40d803c01800a804800ca082780bc03e010007c02c00ea4821808c02600b0038010007a0821008802400a0030010005b8821008802400a0030010005ba85a9051027804401eba85ab051008ad5160413801cb5057f04e0072d315f413801caa808a0420028009550114086005001aa90228015c0c1d40e607201a80cc064e8471707503980d4066e8470307303900cc064cc20c80610120085a28cc20c20216b306b015b45833809dbbc1c0060db60da02d6b306a0153458330099dac1f807cdb46b3d6468bcc0639c70611c205d5ed60f803c67832415e0a00488220021d80dc066830c11804cdc068030c099b80b5050027413208c,0x143013cd136a132112d81282122c12091199113610fa10630e6b0e150d8b0d5c0cc50c7c0bd80b740b1d0a920a1509b20976092d08d6087f081b07b7076006fc0698063405d005840552052004ee04bc047d043e041903c00374032802e902b70292026d0248022301fe01d901b4019c0184016c0154013c011700c1007800490000))) else (if page < 23 then (if page < 22 then (0xff07603ac19e0cd05502781380920457f83b01d60cf06682a813c09c04902280d5d00d506803341920990440123a01ae0d006482641100870247f83f41f40f907602d40f9aa0d0066832418c0990440123e018008003c81d00d005802080f00700300107f03e010007f03c81d80e806e03401780b003efd076034019a0c404601840ba055b0038010006102e016009e020f906c02d414009904402140310007f83e81d20e706f01fb4017a0a00488220021fa0f905a826410a034ff07e83c419e0910386202d41320910440217f81ec0c005c02dc15c0a604f025807c036f806002000f207603a01a008203e01c0083d01b80db06c035c1aa09402a7403081700a9051024812008a04400b8050010e006002000c205e02e014008203c01c00c00412e05701b807c03d01800bc04dfe0fa07603ac1940af0357c83601aa0b504c8258110018ff07e83e41e80ec05e027813809204501f3801980c003c81840aa05002681100820380107602f016a0b0055024410bb00c205c028813208a0440218108018d805c026412608800c7b0378192099048021c0ac010e006702b813c08f04502180c14e06701b80bc04f026811801d4c0a0033018008002e014009a04402080e00414c06601700a004d02200c6820e004001e40c205502801340416007002000c205e02c0134041f00e004001e40e806803081540a004d01c0083fc1fa0f107783981c80c205a82880f97807c03d410007903401600aa038bc838010006102f01700b00208003f41f40f307602d40f979060020008203e01c0083f815c04101f80df6c1b00d706a833c18c09602b7f83f41e20d006782c00e1a00b0048822c110010bc05501f00d404001e40e805f02e01600ae05502200e31816e0a904c8238110087bc03e010007903401840ae03801bf8024411e07002700bac00e004001e40c2057028013c0416007002000f206102a814009a020bc05c02dc16a0a7052025c128034cf06483081600a2050024812208a0440043381900ae04f023c10c048ff07e83ec1cc0e4061028a800c0030810407c03c01c00c35c1700a004c8250110018d605b027812e0900430043581900b604b823c10c048fd07a03601aa0c404a01840ba04dc40520250118088042ff83c81e20ef072030814540060020008203c01c00dc06002f,0x1a5819db195118ee188b183517d2173b16a4163415d0156d151614cd1484143b13f2136812de127b11e4114d10e9109310300fa60f0f0eb90e3c0df30d900d2d0cc90c310bda0b690b050a6e09f10980091c08c5086e083207cf07790730067e062805b7056e04fd048c041c0392033c02e60282022c01d60180011000c700710000) else (0xee06f033c19a0c6047013ae00f003e81c40d006102800c36018a0b8050026410a018cd06282400920450085c01e008003881b80d0050e0607203501980c9aa0cd06483181320910440123801980c003c81840aa05002681240820380107c03801a80c805c028013209404401600310007e83d01d80db05e01f33015fc1740a204f0270045f20dc06a831016a09902a7c82e016a0b104a01f40ea055be03f01f20b805a82c412808003e81b00b805501e5b02cc15c0ab05102481140320154e02641000700240060021700a004c824c110018c004e01c00900180087c83dc16e09003f0042f80f907a82d410007d0360170079a00cd058024411c0880087e03e01c80d405e02e016a09904281d00696a8138090042013402000db560c20510278084022b560c20510108074022aa808a042015409a0450057883341400910440042f40ff04f027012408a03f01ec0e406a02d00ebc81e20ed0730308145f20f405e02d413208501a5f81fc08003f81b80bc05702080dfe41b00d505a828013208800c7883bc0fe06ff10708308144099049024411808a00857f061028813c09c02d010807402200f00731c83080b404201d7f83d81dc0db068033c18c0be03f013af20d603b01780b0057023005a980cc02f81700a004f026811c089e00ae0380104063dc07e03901c00de06a033019009c0420115841f808003e81d00d805c01e7c030010007d03c81a00c205502080f007003001070033010007d030817809e04d02200800197907e02000fa07403601700790007f83e81ec0e105f02e813809204501fb981900b605702a414e0a2043012006faa0a404c8230110085022ec035416a0a904c8258110018d806a82dc16a099044021c0317807c02000f2074034015c0717c07a835416a08003e81e40d805c01e6a832416a0910440217541780b805a82c8148034fe06602b809804101fdc02d416409403e81e40eb4c06601b00b804f02681100197807c02000fa07903401840aa038c2059822810c084d805b82d4132094044021c031c00cc04001b00c205c02c013c09a0440100033841be0db04801f8021fa0ec05a82c015408c042f503a41c80c205f02e016e0b5053028812c036,0x191c18c61862180c17c3176c172d16ca163315a9155214f914a31440139b132b12d5128c124311fa1189113310a9105010040fb80f5f0f160e7e0e350ddf0d6e0d0b0cdc0c5f0bd20b930b160ab20a410a05097b0917087307e9078506fa067d062705c4056104fd047f043603e00397034102dd026c023001cd013600ed00970000)) else (if page < 24 then (0xd805a82a413209604402140317807c02000fe07903a01a00ae055d806102f01700b705a82a414e0a204c824811403400c6b02d812e092047815c06fd00c205c02a41440a004902441140880140042dc16a0af0548220051f00f007483981900c50347e03300fa07903601540a004d0248104019aa0c90588250110085f605f02e016e0a904c821c06de80d005c02d416009404882381100340087b03781ae0d5063026412c056fd07d03d01b80b103e7a83a81cc0d506102d4145f40ee07603ac19e0cd05df0307801c3fc1e20ec07082bc122070e806102f416e0a905102481140880147d03b81d60ca05efc03c010007903b01c40d806802c0140070030fe07802000fe07603881b00c204f01f00c2c00e004001f40f206102f01540a1c0c0fa075035019806bc0c0f207203881a80d3fa0dd06682e813c0920454b815c07f03880ec06002f0137e83e01c00c805e02e016a0a004c822010a05801a0062000fd07603841aa0b503e639061027c0859e0c20580288140092048823c1140880087f83f41dc0e106782dc13c09c04902280fdc0c0fa07903a81a80cda00c205782881400920488228110010b804001e20ee076034016008003701b00a00308003f41e80dc050024411c08803e0042f80fc04001f40f206c02e00d75c1920b805a828013208700c6b83241840b805a828814009904902280315502900c804501a00b0050027813409200a0047e03e010007d03c81d80e806c03401700b003c8003f41f20f406e03601840bc05c02a414407c03c7f83d81e20e106782f80fd0007f83b81bc0be03c81dc06f6007001f40f206102c014009a020a403200d005702a814009e04d024e202c4128088042f0834019e0cd05e82d413c09c049023011404c8003c41d80e106782bc0e10007f83d81dc0db05f01fbe01e008003c81d00e206e03601a00b00380187c83241840bd05c02a414409204500a2f80fc04001f40e806c02d80f3601840b8053828814009904b0248114018cc05a705d028813c04101f80dc045700b0054829011e087014554045002800c004f907903a81d20c2054828aaa02a414e08a017809c015e40f107503a41840a90516802c012208c04400bc01e007b0038010007d030815c0aa050027ff83f41ec0ee06f02f80fd4006001e40c204101e00dc06002fbc03e010007903b01a00b0035,0x1ac01a5d19ec193b18e5184e180517af172516dc167915ef158c154314ed14971472141c139f136312cc124211d11185113910e3107f0fce0f770f450ebb0e310de50d680cd00c520bee0b8b0b010a6709d0092b08d508710800078f075306bc0665060e057704fa0496040c03990343030402ae025501ff019c012b00d500640000) else (0x3541920b705a826411008700c70835c1840b805a82881400990490228110018ddc5a706102880b404201d008803d70074832415208003881b00a0030cd06483081520a204a0248114085d805c02801320940438063f81f20a104381fb2416009104702301100710308147b01be0db068033c19a08c0267f03c01cc0de068033c19a0c605702380e204e017d841e008003881a00a004f017d841e008003881b80d0050fd07a03981c80cd05b82d416609e04e021c0f9b40ba0508270132092048822bec16c0b305102480760378003c41d80eb068033c160070a603300fa07102a814009a0440067e83e41c20cd05a81f2e00f004001c40d805002780be800c003c81c40820350180083e41ae0b704c8250110018fd07c83b01c20dc05a81f2800c0040010406e0350180083c01d80e006e03341900c404802300a004ca0821009a04901a8090032005e8070836019e0c9044021c0917807c02000f206802b8124070037f405b82d416209401a5c01e0079038813409204101850018007d030810407003001076a381fa02f016e0b50520250069e00cc06002000fa061028013408804101c00c004000cff07e83e41d80e6072030816a0a203e7b03cc1b00d706a831812c056a403200d005802801240880079b02d80f205701f00e006e02600cd801c0080030816c0b00500106602d3836c14403a011007b8018008003081700ae05002080f00700300106a82e014009904b02200313807903801840b203800878034019e0af04602200e0010cd064830816a0a204c82481140858003fc1fa0f907303701840bc05101f3101840a90510264128092046022810bbb8afe0c205101080454006001f40f20410180080033700af05482901100870147603ac1a00cf066831011804cb805b82cc1600a9052025c110028a003000fa07902080d4060020a403200d0055028012408c008f9064830815e0a9051026412408a0147f83ec1ea0e6072030814409e04e0248115fe0fa07603ac1b60cf05577839c1700a904400a3f41e40ed0730308145fa0fa07283841780b503e4001fa0fa076037008203da003000fa07902080e0060020bc03e0100079034015c07003700cf702f817a0af04700baec1700b705a8290128034,0x197e191b1884181117a0173016da169e162e15cb152714c3146c13d51372131c12b8124711fe119a113610e0108a10260f9c0f380ed50e640e1b0db70d530d3b0ce50c340bb70b540af00a7f0a1b09c2092b08d5087f081c07ac072e06b10665060105ab054804d8047404100393030902b3026a022101cb01740110009f00560000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0x7f83ec17409e04e024811407bf8078030010007903a01c40d0058028010407c0380186f837417409e04e0248115fe0f9074038416e09903c4001fa0f9070835416207ca003000fa07102080f8070030fd07c83a01c20d805c02d40f1fe0f9070836019e0cd0500183d81700b7054826410e04101f80da800c004001fc08203c01800bc0417007801fc0f207103601a006002fa083e010007d03c81a00aa04901c7f83c41c20d806782800c10007f83841b00cf06482800c1c0c0fe07d03d81980c971060020008203c01b80c0041fe0fd07c83601920b505481e38181e40ea07103681980ab4107802000e20680308134061c0c0f2075035019806bc0c0e4071036819bfc1fa0e10678334140060f006002b8100071037014008203e0178098041e00ae04001c40dc05001f00f405e026f906a82f016a0a404c80d3f41ea07903ad0018008002080f006e0300107f03c010007f03b01c40d8061027810406e0308003e41d00d505a82640f1e00e003e81c40d006102a814006002000cff83f41f40f607883b817c07efd06e81840bbaa0c905c02d414009904b0223c01c008003881a00c205802a8134060020ff07c83d01d00d805c01e3f41aa0b50548264069c20d505c02d41400990440062f00f803e81e40d006102c00e006b7007801f40e206803081240617007801e40e206c0308124082030fd07c83841aa0b504c81f0069aa0c90548264118088042d0018007d030810407c0300106702fc14e08f045021801d4806401a00c205502681240117906a01d00b805802a81480290007e83d01b80b103e50018008003c810406a0300107c02d810007903a01600ae03e01c00dc04c016e906a032018a0c20420154093f00c004001e40d005802a810406a0300107c030010007f03c81a00b004101b8083f41e80e807283541920b5b803c0100071034018409a030bf05b810407f7106601b00b805002681100199a0c9058028012208800857f07c02140f15fc1c0085030468214098006fd070834019a0c40460133f81e00e606f034019e0cd06302b811c07e027554045012403200a004df01f807d03881840aa035,0x185b17f8174716f1169b164415e0157d151a14aa143913c813571301129d125111ed118a113110cd108110420fec0f550ed80e820e530def0d580d010c770c140be50b820af80aa20a5909f60985092108b0084d07f70793073d06d90675062b05c7053004cd044303c60370030c02dd0279022301f101bf0190013a00a300570000) else (0x53019807203601980b8055028013c09a0420110030014006af855304957e2aa824aa205a01d007803800a93816807401e00e002a2e05a01d007803800a87816807401e00e002a1205a01d007803800ab404201d008803c01c00500180097b021008801400600254c08402200500180092102100880140060024240840220050018009f40f207503501980840220050018009600aaa0920480042bf154c124090008520190084034014009404400a00300122c09602b00780300170035481a407202d01580a60428a025006801c00c00540095fc18009e0207f83841aa0c205a82bc1440a004e826412e09204500baf814c07e033012408003e81b00a004201e00e804401e00e00300140060025001800b403a0108078038018008002abf8330099f80f806e82000fa07903601a00aa04902080e2d482d806c01ea603300d8050022002fd01c20d806a82e816c0b304f027012808a02a00cbe41ec0f506b82f81700b705a826411003600c7f83f41f20d505c02dc132078f906b82e016e0a004c8220031f20d505b82d41320880438063f41f40ee07603ac1ba0cf066827812408a8003e41e80e805c02640c2059024d982b81560a9053828812408a04380c8055c0c0e407103781980c802ff906a82d41400990440063e41aa0bc05a829013207900cfd03d81e80f306b8354164072a003000f206102080f006e02fd706a82e0132094044021c031fa0e006e83681a80cc04e01873c19a0b00488230110010007ea833416a0a904402165c0ae03701ac07c030017809bc01c008003c81c40d006102a8134060020e0607903b81c80d406401bcb815c04f01f00c005e02a0134001fe0fd07603981b80c205e02d414407cbc83500fa07402c015409a04900a50018008002080f8060019006d501a807d03c81600aa04d0248053e018008003f81e40e806802c015c08203c01800bc041aa0bc05c02d410a07501a6102e01600a9052028812408f0450210051ae0d505c02dc16a0990440063ec1f00f7073035816c076d806b83541700b50500264110087f807802000fa07903881a00b005502800e0061f00f004001fc0fa07903881a00ae05501800bef80fc03e81e40aa04d020c001fe0fd070833417809e04e024811407ca0030010004101b80bc040019,0x19f71938191318ee18a4185a181017c6177c170d16c31679162f15e51569152a14eb146e141713c01369133712861193111610f1105a10280fde0f3a0ea30e400ddd0d7a0cf00c7f0bf50b9c0b460ae30a800a1c09b9095608f308aa084607bc076306ff06740603059f052e047d0427039d033a02e4027401dd014600ef00640000)) else (if page < 28 then (0x3f01f00e406f03701a80c805c02d41640a404f025011008503c815409a034e0054829c10806001b600218108040fc04302100f96c08604200db8010c0840306a0218108054d6064031c1840a7043015c093f00f007483981900b805a82c815209904281a3e01e00bc05c02d414809404001f40f207103601a00b005001c00c3e01e008003c81d00e206c03401600a004101a80c3e01e00bc05c02d41640a404a02000f207103601a00b005002080c3f41780b805a826410a07903a8157e01e00d406403141840b805b82d41520a604e026412408a04402100f207102480d8051f80c2051024811408403e01080099e0b70548264110087023803fe01e00e607203201700a905302200f20710147e83981b80d006682e016e0b5052026411008502701300914a075833c0d405a027012c08400afa07703ac1b80d00678334099f00d806002e016a09904a022810c08404001f40f206802c00c0040019e106c02e016e09f04c8250111f80f806c03401900c005c02d4144099045022010c08404001e40d00410180080033f00e905481e00e2069fc07c03901920b805b82d41620a404c825011008503c80d3f01f00e406a02e016e0b5058829013208503c80d3c01800ae04001fc0e205002080bc04c020ff07d036816e0b505882781380920457c03c01900b705a82a4132094048822010a06801457f0780308144070f105a82a413208803480a3f01a807d03c81600aa04d0220104029fa0f305c02dc16a0a404a7e035010007d03d01d00b805802a8110029f80d403e81e40e805802a813409204100a5f41a807402e01600aa04400a780218108070d806803241700a9049022811008403481200515206d835c0e405a02b014c0855f812408a043002800d700b60520278138088042010407e03601400136018609903e81e40ebf80f804001fc0fa079034015c0aa04d020e501a80b404e025810807401e00e002afa0f007782000e206c03400c005f0107e03e01e00e00600183c018008003e81e40e206802801040700300105041e008003e81c40d00500184001fe0fe07e83f01f60fa07c03d01e00ef07703b01d60ea07483a01ce0e6072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031004a0077f83e81760b705a82c7fc1e60b705a829813209601b78022810c08403878030010007f03881a00a004101c00bc041e40e906783341960c906102a4145fc0f805701e008203fa603300fa07102a814009a00c002f8030010007f03e81c40d004101800bc0417e07f03001700b7057029813c09604001fc0f4079038810406c02ff807802000fe07903a01c40d005702a814005fe40ea07483241840a90517c02f01700b5052024c0820398083f41f00e106c03341900c205c02dc16a0a9050826411408804201f009204101c80d80500188083f41c20d806683081700b705a82a414209904a822811007c02680d0050018d8068030c110048,0x215a2068201f1ff01fc11f921f631f341ed11e3a1d621cbe1be61b761a5d19ed198a18f3183517c41761167c1619150d14c41406136212d8125b11b71178112210a5104f0fc50f3b0ed70ea80e110dad0d610cca0c810bf70b7a0b090ab20a1b09b707bf0776071306d7064d05dd05940523049903c0032902d30270013c003c0000) else (0x3e010c08403c7f021810807ef807803981900b805b82d41640a904c822010a07903881b00d00580280104060028d805e02e016e0b5054829c13208503c8104073fe0fb07c03d41cc0e406a0308144074cc049022810c04c005001a000f807603981c80e106a03001780b805b82d415209e04e026410a08003c81a00aa0410180080033fe0ec075833c1740aa04f027012408f045021fc01800ae04001fc0e206802080c005e0200077603a41c00cf06683241840c005c02dc16a0ae05482981440a104f026412c09004601300820360104001fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e207003701b60d906b83501a60d0066032c1940c8063831007e01a5e02e016a0b205201e40ea05501a7f83b01c20cf06682e81700b705a826412408c045022010e04c00c7083681740a104c8248115fe0bb05c02dc16a0b1053025806da20c905c02dc152099047022010e028d805c02801320930447e03e01ea0f206a03401920c604401d0091c00c004001f40c205e02c015408203e0180083e018008003f81f40f206802c015c0aa04101800bc041560a3035818c07603301780b605802b815409c048021001bb81a00cf063028413e04ee006603000f206102a814009a04101c008000bfe0fd07a03b017806102e8157ec16c0b50598288124035cc0430210099aa0c805c02dc16a09904401e40c20590247c030010007d03c81a00c205802080d4060020f5070035416a08003e81e40c20580280134078020fd07803b01c00cd064031012008c03081740a004cfc07c03901a80c005e02e016a0a904c821410007d03c81a00b00410180082bf835017409c04281680a801cfc07c03901a80bc05c02d415209904281e4069f808503e010800df80f807203501700b5052026411a08503c80d3d81e60be05c02dc16a09601b5e025c0f805702000fe07903a01a00be05801f00c005e02a0134041fa0e006e830016a0a904c82500f206102c01400820300107203501980c806283080aa048ff06f81840bfd80bc05802901176106002b810004101f00c005e026010003bfc1ec0b805b82a413e09904380db3012408a0420130009f00f004001f40f207603881a00b005502800c3e018008003e81e40d005502080c0040019d805b82d41660a9053826411008500c4041fa0e006e83001700b505902900f206102c01400820300107c03c018008003c81d00e206802c01400820380180083c01b00c905c02dc152092045022010807903881a4051e20c905a82a41320288083fc1f40d706a03241700b705a82a413208701b00a3fc1ec0d806b833c19209602b6a03200f206102cfec0fe07dd982dc16bf80f806a02e016e0b5058826411008503c80d2e016a0a004c825811005500a8017f01800ae04001f40f205c02a810407c03c01800bc04c0200074041fa0dd05a82a413209401a7f837c1ae0ba050827010b0107e83c41d20dc06682e016e0b5054828813208502600d2e016a0b204a01e40ea055a482b807c03001780a804c00e,0x229e226f22402134209d20201fca1e891df21d5b1c1b1a2319b318db188518151798174f16c5162e157d14be146813d1136e131812e9125f11c8112410800f8e0f280e910e550dbe0d5b0c8f0bc30b600b310af50a6a09fa09b1091a089008130747069605e5059c04ea0487044b04280405036e02fe023301cf017900ba00640000))) else (if page < 31 then (if page < 30 then (0x15408003f41f40ec070835017807902a8134092014aa03f41c20dd06a01d00b00550220052f016a0a904c82500f207502ac001fa0ec07583901a80c805a82c01520a204e826410a07c02a8127e81dc0ec07583801ba0d406602a813806a02e7203741a80d10640314184055024fe03e01c00c003f81f40f206803081600aa04101800bc0410007e83e81e20ee06683141780b0026e002a414e08402000dabf82d814409c01b4001fa0ec07503801a80cd05c02dc16a0b0057029014408003c81840b0055028013409204401a00800295c08604200bae016e0b305382801320940440062000fd07883ac1c20cd05a82c013208500cf883bc1d80e906102f01700b705a82b81520a204b025011808a01b7c035016e0b5054826411008503c01640935501cc0b605702a414e08a04300da000fd07883a41c20cd05a82a414408503e57f06102d814409e04e00da000ff07d03d81e40f1072030817c0a203f4001fa0ec07583841700b705a82a81520a704e026411008503e00632010c06802c015c092044013006401c008003f082e016a0a904c825811008500c6402180d005802b812408802600b0038010007c804301a00b0049023011004c016007002000ff00e106002f01700b705a82a414e09904402140fa07903401600aa0410180082000ec070836c1a00cd04c82300c004cfc07c03901a80c806002f01700b705a82a413208804281e40d00550240104060020c805b826412e0560247082f01700b705a82a414e0990440214068018ec068033418608c02670835c16e0b50500264110018ba055026810807402200f00700140060027f83841860b704c822810c08402b4001fa0f807883701a00bc058028011408604202000f807903801a00c005802a810405f900a90538210090036fc078021810807903401840aa05002080c3541920b8054826411008503480a3e01e00e406402e016e0b505802a413208803400a2bf85802000fd07903b01cc0e407002f015c08504001840b0055028012405c020f8078032018a0b8054829811006802100d8050027011002800c004fe07803201800ae04001c40a004802080bc04c020e105c02dc13e09904a0220031ce0c905c02dc1520880145841e00d506002d816a0a904c81e40a004901b00c0041f80f005b01e40d006102a81400820360186102f01700b5052028811408604200d3c01c00d506002d415209904302100f207103401840a004d02080c0041840b8051028013208a0440218108018cf06482dc14c099049022810e00fbc03e010007903a01a00b004100ce7021810804eddc57d0a003081800a204e02000b404202080f006002f0110080039bb8b4e0c2051016808404101f80bc045a80b704c825c0ac054e106d833c19a0b10264001fe0fd07503a41c20dc06102e016e0b5058829814409904b024811407c01b7c03c01900c005c02dc16a0b2054829812c08804001e40e205802a810406c0300147b82dc0f2077e906b03381900c70610126000fd07c03d01e40f0075037019a0c405d02e016e0b1054827013208a04382000f207103401600aa05002600d8061f00f006402e016e0b505902a414c09604401e40e203601a00a2bf85f81c20df06782000f207102b810405e022c906282d41600a904c8220092028,0x252d2488240a23a722ce223721c72109208b204220031eb51e861e161d8b1cb31c291bb61b2b1ad21a47196e18d7186717d01739163a15bc14b0146713d013871324129b122b111110c8103e0fce0f2a0e280d500cac0c490bf30b410ab70a3a095508d8086807f707c806ed066d062405db04db03cf03a0034a01d5010a00700000) else (0x2e20f804001e40d005702480e006ff00f004001fc0f207103401600a004f01c00df701860b504c81e40b2049fd07c03c01d80dc06a03001700b504c821410007c03c81c40d0058028010406e030017fc03c010007f03c81c40d005802800e006e02fff07e83981c20cd06102d414407cf807803901900c205c02bc1520a4051024811408803400a3a01b00d006482e016c0b5054828813208402400dc0517807c02000f206802b8154070037fe07e03e01e00c005702000f8071034014008203701057f07e030814407c8003c41dc0ec07082440e171070030013208003081700a004101e00c0040019f906c030816a0a2050026412408a0440218031f20f305b82d414c09904b00dbe41e80e106a83101700b705a829013c09904a0248114054f405d82e016e0b50520252c00ff07e83d01d80e005e02000c205802a8140041e00e004001fc0e206803081540a004f0107c839c1700b70548220051f80f907002e016a0b104a02000fa06c03081540a004901e0083f41f20f0074038018a0c005e02e016e0b505702a414e09904282000fa07103081400920410180083f81e00d406002b810007102a01400820260107f83f41f20f607402e016a078f405e02e016e0b5053829012e094f907403541780b805b82d414e0a404c8250111fa0fa07a03981b80d806a83081780b305102500f8054fc07c83801aa0b5052026411008503e81840a8045b003e41c00c805b826412808804001f40aa0500240083e41900b704c82501100560240063fc1fa0f907303901840b805b82d41480a204a01f3e41e00c005a82b813208504001fc0f8071034014008203001780837715f41840a204e016808403a0110078039f20e806a82f01700b705a829c14809904a01e3c01b00c005e02e016e0b5054829c13208504001f40f207102801240820300104001f20f606c02e016a07501cc001fa0f907b03601700b504c82140fbfa0f907303841b00c205c02dc16a0a4051026412809204502200f9f20f607403541780b805b82d414e0a404c8223b81bc0d4067832018c0c506102381080550270126800c004001b408203e01800830010007f03e81c40d005002080c005e020c004001fc0f207403401600ae04101e00d406002fc004001fc0f207403401600ae04101e00e006002fe106682d413a099f907882d415209904400a2800f606002e016e0a904c821c10004101e00d8060020f006002000fe071036014008203c01800bc041fc0f006002b810c08404001c40a00410178098041900860420123d01840bc05c02d41480a20450218109f80f807483501780b805a826410a07401a7e83841ba0b805b82d414809e04a024811407dff06782dc14009f043ee03341780b5050027413201c8003f41e20e406e03401840bc05802880f8070d604302100adc00d505c02dc13209404401e40b20498003fc1ea0f107303841aa0c205f02f416a0a204f027012408a03f7c03c41d80e006a83081800b805a8288138099046022811008604201f40f206802601240820340180083e018007d03c81d00d004902080c0040019e106c03541780b805b82d414809e04a022810c08402a00d3e01520a704201e006d7807c03dc16e08003c81d00d0058,0x248e241d2386233022172180211020521fa11f301e7f1e401de91d441cad1c4a1b8c1b361a911a0719b118e617a6170f16ac163c15a514f41450139e132e128a11b21125108e0f8f0f2b0ead0dd50d3e0c9a0c360bac0b080a640a2809d20920088907e507b6073906af061805cf056c04d404a50428034f0202017800ba00710000)) else (if page < 32 then (0x7e83e41d80e907082d415209e04e021c0f9fe0fd07c83dc1cc0e405a821c0f97c07e03e41cc0e4070833c19a0c405c02d41620a404f027010e08003e81b00aa04c01e7a03cc1780bb05c02d4148094be03e41ea0ec07303841a00cf06682d411808704001f40d804c01e7e83e41d20e106682d41620a904f027010f3605b02cc0ec03e01d80dc04c016f005c02d413208804381e40e0059024eb83541700b504c822010e018e406a03301900b505202641180880428134093cc0c305b02b81520a7051021806ffe0ee070833c1920c6047013b3c18c0a604f8264110087ab03580fe07602c015c09e04900b7082e016a0a904c822010a03700b801ffc1e20e106682c015e070e105e02e016e0b5054829c13208804280dfc01c20c205c02d41440a004c824811408803801580310007e83c41c80e106683081780b005101f00e1fa0d806a832416a0a904c8258110049c605f829813e096044021fc01800ae04001c40dc06c028010407c03801800bc04dc20d806b83541700b5052027812809204501f40f207502a7e83c41c20d505c02d41520a704c8250111fe0ec075836c19e0aa03df882c015e0aa047021810804101f80dfe01c20d806a830c1800b504a021810808003c81a00a804d024810406e0309b03b81ac0b605802bc15409704901e40ae04101b809b901a80cc0640314184049c005b02000fe07902080dc04c02000b5e01f00bc05a82a413209404001e40d005502480e2f00f80708350144099049022810c08404001e40d005802480e006fc20b705a828013208804302100ac018f807203501780b805a82a413208503c81d40693607f83c41cc0e4070835c1aa0c205b02bc14409e04e026412e09404902280fc07902a010406e0268003fc1e20e406f035c1840af051027813809204501f808203f01be8a2aa83081740a204f027012404201150018007d038810407003701800bfe01e00c805e02e016a0b0054826411008603400d0051fe0fd070836019e0c905001826c0b603f81e4082037013005bf41f00f006002e016a09904282000f207103401840aa05002080e0060020f806002000fe07903401540820370107e83841b00d506202d4128054f807b83c010007903881b00d005802800e006e030f8078038418c0c005b02d415c0a904c825810007c03c81c00d004101b8098041d80d006102881240860420150099fa0f1074838419a0b5054828810a07cfc04301f000df808703e0012820c803401600a0049022001f601a00c905882a414e0880438123e01e20ec07083401800b0043021010007d03c81c00d0055024810406e030cd05a82b8152088043015005df00e106002e016a0b2054826412c08804281f40f20680248104060020a403200d005802b814009e04902270836413205602a7802f01700b505202640fa07903a81c3c01c20c604c82580f207703800dfe018008003c81d00b005702080f807803801b80c3e018008003f81e40e806802080f006e030e106a82e016a0a004c8258111fc0de06002e816c0ae053828013e08701f6282e014009904281640aa049,0x23132289221920ff209c1fc31f391ec81e4b1de81d511ce11c7e1c281bb71b3a1ae41a5a19a919111894183e178d16cf164515ef1572148013ce137812fb1256117d110010690f280e4f0dcf0d5e0cad0c4a0be60af40a770a1409700871080107840755072606c20652056004fd041803a7036b02ee027e01da015000ed00630000) else (if page < 33 then (0xbc058026c0f807003301900c005c02d41520a704c822010807d03c81a00c205002080dc0416007003501980c803e81e40c20540280082f013607c03541900c005c02d41520a704c822010807d03c81a00c204802080dc0417807c03c01800b805a82a413208804382000fa070034018408203701400838018007d03c81840aa05002080e0060020dd06c02e016a09d04c82581110007f83e81ec0ee04f81fbfc1fa0f906102e016a0a9053028811007c0147f03c015c08003f81c40c205702800dc06002f01378038010007f03881a00c205c02c014009ffa0d506682e016c0b5054828813209203e00dff41d20c8062830816a0a904c825811008402a8126f00fd07c02e016a09904282000f2068030815406f7807c02000f2074034016006fe40ea06a03301900aa042011002800c004ff07e83ac19e0cd0557f83f41f00f5073035019e0cd06102d41540a28083fc1fa0ec07403981ba0cf066832418c0c205a828811c08803e0138091fc0f807803981920c606002d815c09904b02000c205002000dc060026d506482e016a0a004c82200316007e83e81e80e607003601aa0c205e02cc14409404001f00c205802a0140041d80ea05e02cc1600ae052028811808a0157e83c41cc0e4070030016a0a9053826410a08003e01e40c0059024810406e020fd07c03b01c00c005c02d41520a704c822010e08003e01e40d006102c01500a004101b80c00500209b03e01c00c005b02d415209904b022010007f034018009204101b8098041e20d506402e016a0a9053826412808003e01e409004101b80c00410007f83f41f20e906602e016a0a904c82140f807802681278015c06002080fc06f41078033019008003881a00c20480187f83f41e80cd05e01840ba055b083c018008003881a00a004101b80c0041fc0fd07803541800b505882a413208003881a00a004101b80bc041fc0f907803601800b805882b814e099048022010e080038814008203701800bc04c020ff07e83e41e80ec07402f01700b50538280138092045021c0f8078f0070030016a0a904c821810807903881a00c205402801340820300107e83e41b80c905c02d816a0b1052028812407c03c8127e41b00d505e02d415209904b02200f3490780300100079038814009204101f00e0061fa0f807803801800b505702a413208003e01e40e206102a014009204101b80c0041fa0f807803801aa0cd06002d410007ca003f41800b505702a413208002a01040700370180083fc1fa0ec074039819e0cd06483181840b5051023811007c03881bc09c048017fe83e01e00e006603001780ae04001f00f207103401840aa05002080dc060020bc03e010007903981600aa03801bfe83e01e00ec070030017808003e01e40e206803081540a004101c00c0041f00f006002000f2071034015c0aa05002080f806e030bc03e01c00d8068033c1800b80548264108080030015409004101b80a0041fe0fd07c83341840b805a82a4144099049022810a07c01900a3c01bc0c904c821c0f207703800dff41f20e106682e016a0a204c824810a07d01bd5016a09904a81f40e805802a81340934c06601c80d8066032014009e04d022010807402200f007001800aa483c010007d03881a00a0030fd07083601aa0c405a82640a9fe0ee06d02f81600af052027813809204700ba18108043bf04001ee0f407083701b00bc050021810808003e01c40c004101be70300096047020003e000ff07c83981c80e1067833418a0c205c02d41480a204c825012408c0450183fc1f20e807083601700ae05382180f0026fd07c82d413208503e8067f81f40f6042011007803800a0030012f80ff07c83841b00d0067833416a09e04e024811408003e81d00d806001e7f83e41c20dc06c033c19a060,0x2adc29b5292a281d272a26a0263d25e6254f24ab2421238a22e6224121dd2154210b20741f811e9c1e391d391caf1bb01a70197d18a517e6179d171f16bc1631155914401368128311d2115510bd0fb10f340e820d830c840c130b210a70097d08b2084207ab072d065405f0058d04f604d403fb03b202b2022801d2015600630000) else (0x2f017007e83841a00c906002e016a0a9052028413209004001f40e204802080dc0600280100043f41c20c005a82a414209904802000900360146702b813c090047822809e02ffd07803981c20d806002dc16a0a9050826412008804282000fa07902080e405e010e106002d415209904001f0090028e106002e01520a404c81200800280087803601900c206002e01520a70520288140099049022811008704001b00a004f024010406e0280137e83c01b00c806002d41520a004c8244100079036014009e04802080dc051e00c806002b810006c028013c09004101c00dc04db00d005c02a41480a2050024812208802400a0021e00c005702000e206c028013c08203801b80c005e026fd07083601980c005b02d41520a004c824010007f024010406e028fd07c83841b00c906102d41520a204c824811408804301e406e028ed60fd07083601920b805a82a40f1b00d005c02d81520a204802200f2071034812006e0280086382d815c0a905382881200370087483501980c806283080aa048e106c02d41520a004c824411404801b00a0021b00c205b82d41520a2050026412408a0440063f41c20c905b82d41520a104c82200fc07c0140042000fd07d03981b80c205a82880f90107e83841b00c906002d41520a104c822010007f03e01e40d804101c80d8051fa0cd06482d413209002a00438419a0a904c8244110010d8068030816a0a9051028013208801b0060021700a304c80a0021800b504c80a00234c06601f40aa05002681240194107c02000f206802b8124070037ff07e83d01e20e607203081780a203e7c038010007903a01a00c205c02c014006e020a683e010007903a01a00b0037bc03e01700b5052025011a08003e81e40d005801bfc03800fa07903401840aa05002480dc041f20f007403801aa0c005c02d4152099044021c10007d0147c82f01700b5052028813208a04302100a9f20f0074038019a0c9053826412409004502201080500245201c00cd05a82a413208804281a00c005802a8143e41920c205c02d41520a2050026412408a044021c050018,0x17f616c2162b15c814bc144c13cf128f119d10f910550fa40ecc0df40d810cc30c530bf00b590ac20a1e09ad08ad084a07f4075d072106e506810610059304fc049803f3036902ab0221016300be0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2151 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (6831+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6831 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6831 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6831 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6831 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6831 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6831 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6831 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6831 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6831 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6831 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6831 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6831 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6831 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6831 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6831 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6831 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6831 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6831 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6831 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6831 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6831 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6831 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6831 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6831 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6831 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6831 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<6831 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<6831 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<6831 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<6831 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<6831 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<6831 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<6831 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 39, refAt (2112+i.val)<6831 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2151) : refAt i<6831 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6831, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2151) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6831, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2151
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa6301b6819ac0896048100b280b6c05fe08670861843140fbe0e1b033b81f3c022601d101ba8332c00620043003d833d40cba063703348426c1852066d01838202404c210b104e1806b4135a051d014e8301404b6025d0339808bc046609f70588801ac05ca0671056cc224c0bef089106a34147605b607df01b682794050e0671011980e96124e0cac81bac087404d6029101ba409860bee036506e74059602260481084c8219c06da10c303358386c0cee07cf0334819740c6e10c503ef8298c2136082b060f81984011a0165067a826fc00fa017d8840819e202cb021d013580982022704810862842640cd60e1b033b8202408960669032e818dc03a2086701b68430c0fbe0a63084d8198c213a0113016d830a4060e066d0175819cc02fa067904bf812dc13020b9b05d282fbc06c60a9701bd819c40a3a023d000a8068402ca0db905ac405f62132086701b68430c218a01d103358112c09020113016d8426c14c60669084e8198c0cba063700be8260417360601054b405f62132066303358112c09020a6301b68219c218610c500e88044c05b603070175819cc21360669084e805bc010a065d031b830a40cda0e1b033b820240fbe017d00218009c138601ad056c812ec1d6a03a5033880dec1b810ad980b780b6c06da09ad06e780d6416220ac5859382c6a135b0bb9014e8275202fb0085084c819740c6e066901b68426c1852066d016d8386c0cee07cf040481f7c10ce0c210148827940ce20cad075a821ec026709f705794044e21320a63033182fd40cc2036d084d819a4213a066b070d819dc0f9e0809031a819740c6e07df0415836d4063e02e704c080c1c0cf202dd0042819c4045e0e2500be8010c006e003d06848096c173a026b014e8044c19ea09e505cc8022c1af201328240c426410ce036d0861819ac1c36067703e78431410120669032e818dc0fbe0a63084d80c64090203ff01f4819bc135a066306658087418f20c5b056c426b62132066b024080fa40cde03ff018780c6410ce036d08618386c0cee07cf0862820240cd2065d031b81f7c14c6109b05fa819841e420c5b033e80874014610c90730820ac219a097d833c812dc19f10481818c8426410ce036d0861819ac1c36067703e78112c0cd2065d031b80744218a07df05318426c135a0ccb010e809ac0522026101ba819e4096e098105cd83054074e0fdf085740dd60cba066b031b819a406da109b0614819b405b60e1b033b81f3c14c60867003e834140ce20cad075a82fbc06ea087b04be8272a04c3066703348197c2136065d031b818d4145a0d61061181dd40cee07cf0404819ac08960a630415836d4183e09cb010a81984040201fd0089807e40cfa066f062681204096e0679003e82f0404c20b1b012782b12135b0319084c8219c06da10c303358386c0cee07cf0862820240cd2065d031b807440fbe0a63084d8198c17ea0661086080b6c1852066d086b819e412fe04b705f7833e40ce2067d05b380684012e09ad01434435e2132065d0335818dc0cd2036d084d843041852066d016d8198c0632086708618386c0cee07cf022580744218a0a6308668301c04d602910682819c4195a0eb505f780dd410f60da304bec274412fa09f7086ac046c21a70b1b033784346070e06728866c426414c60bf5033080c4c0632086701b68430c0cd60e1b033b81f3c08960669032e818dc03a210c5084d8020c21960dcf073c8224417ba04bb06c7819f4132e0da68865c0db413020b9b073c4369e0cfa008505ff8020c0cba0637033480db421360c29033680b6c17ea066107548386c0cee07cf04048373c1cf2036301ac80d7c10f60bdd047f82c44195a04b5073b819c40a960da704f24373e05b6036d04338266c065a04b506e74430621320a63033182fd40cc20313018780c6410ce036d0861819ac1c36067703e7843141012044b0334819740c6e01d1084d820ac1b6a031f01738363c1336032d04c0819f410f208770437819e41b360e6306c48399411f20c1103378080c042a021d014d83084163a067104f2826640cda10b782348113e076a093480e8c43142132086701b68430c14c601d1044280c54130a032d046383dc4216e044d02218113c0e4e071f085f8100c080a072503e7807cc097a0d090460801f415c20eb8885fc2214120a02d305c9842ee107a0f1c885bc431421320a6300e88427c10ce036d07b881c6c101e0683032382214065a031508618426c215610bb020180fb4080a071d085f81c9c1f620f1d080382baa1f6309ed037c81a0c0c8e10c087b8c0c5414c6109b022580ff41cbe10ba80e8c2254218a1099043380db421860a63084d819ac0cbe0637032e819a40cce0635070d8112c145a067706b0820240f9e0c2303ba8310c216610cb030c8198c00fa01d101ff80fa40cde0e1d03308307c182a09930415812ec18f202db06d1809dc05fe09f700188096a1c3b07cf04048023418b60615810e833d203a3109905318219c06da10c30862819ac2196061903318112c0cd2065d031b82254213601d1016d830a405fe10b7030a8180c0cfa09c10672c14e4126101d1884c80db421360a6304338430c218a066b0865818640cc6044b070d819dc0cce0669032f819740c6e0635051683584184607750621842cc2162007d03e78202410560f71060f812dc0cc2008d067a8087404d609cb0675808540cfa01fd0089807e40ab60bc103378096c03a20ce4830cc0db40896066703348197c2136065d031b818d4145a0d61061181dd4188610b3070d819dc0f9e089505fa842a40cc20615030c8180c010a0cb90338805f41f6209a9054b80b6c1c390a9781b68219c152e030687d8c08bc0cee0809068482e7404020113033e83ec40cdd10cb884c8219c06da10c303358386c0cee07cf0862820240cd2065d031b81f7c14c6109b018c8432c1996021d086680ffc07d20c790109819bc132610cf810181982219b1099043380db4218610c503ef819ac1c36067703e780c6421960ccb0135808742199) (ReplayFast.packedGroup 2 0xe1b033b8202406da031f017382604060e0679016e827940ce101138240842640cd6044b0334819740c6e0a6301b68426c02260165016d80c1c04c20679025b82604182a03a701b2842ba04c31099043380db4218601130531819ac0896048100b280b6c05fe007b070d819dc0f9e0669032e818dc03a210c5084d80dd419ea008d0330830542132))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x21d014d826fc012e067d00b2820ac05b6030704be80bac0ce602db070d819dc0f9e080901b68219c13ca016f0338832b41d6a0bef043d80cb413a2026181ac837a202cb) (ReplayFast.packedGroup 0 0x59621360bf508548198418b6))))
def a0 : List (Nat × Nat) := [(137,0x1c20d006002d41520990480200090028), (153,0xf806002f01700b5052025010007d03c81a00b004101e00e0060020), (178,0xfc07803841b00c906103001700b705a82a4140099049024011408804001f40e206c028013c09a04101e00c0050010), (190,0xc906102e016a0a90510280132092048022811008703c00a0030010), (232,0xfd070830016a0a904c8200090028), (304,0x3e01e00bc05c02dc16a0a7052025c12808003c81c40d806802c0140082030), (466,0x3d01aa0c905c02d415209904a022010a034), (551,0x7603ac1b80db066832411804c), (576,0x1c20c005a82a41420990480200090028), (654,0x2f80fc06482d4152099048022010a08003e81e40d805c0268104068010), (763,0x1e80e106c035417a0b605a82cc13c09c04a02280a8032), (778,0xb883000fa07102080f8070030), (780,0x3f41c20c905b82d41520a004c824011008003e8104050010), (1238,0x3f01f008003e81e40d806802e016006a019), (1355,0x3601780b705a82a414e0a004c8250110034), (1378,0x7e03e010007d03c81d00d806802e015c078038), (1388,0xf407083601aa0bd05b02d416609e04a02280a8032), (1650,0xfd06e82f01700b504c82140fa034), (1747,0xfc07c03781b00c905b82d4152099048022010a08003f01f40f206802080e4050010), (1767,0xfc07c032416e0b5054829813208804281e4068028), (1806,0x3c018008003e81c40a004f02080e006e02f), (1976,0x1c20c905c02a41480990488120050010), (2008,0xf006c03201800b8054829c1480a2050026411008704001b00a004f024010406e028), (2139,0xec07583841b60cd06482300ba04c), (2141,0xc8048823410c048), (2143,0x3401900b805482901400910440120050010), (2149,0xf906c03241840b705a82a4144099049022811008503c8104072028), (2151,0x15c09003881bc09e010), (2152,0x19e0c906382400ac010), (2153,0xbc03e01920c704802000f20740340138070010), (2154,0x2f00f8064831c12008003c81d00e20680288134070010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x313033c804bc024a011f01c1819b40cde0de5074880b7409ea0f5f07324034e2132066703348197c06da109b032e818dc0c6a0a2d06b08308c0eea0c4304a28199410ce0e1b0225819dc0f9e01d102408034c0cf210b304bf83054142a0877033081f7c1012008d006a820ac05b60c290575832b40cda09bf03388068405220b64806ac074421320665032e818dc0cd2036d084d8034c0cf20c150330802341c36067703338197c0c6a0a2d06b08308c0eea0c430225842cc142a080903ef825141302099f05cd812040f9e0113043384204105e0835003d817ec137e0ccf010e80a440ce2094902418035403de01eb00be83f5419c6066f010283fa40cf90483833b820241396021500928047c040202050336819bc13de067c8069c120408961099031b80db421360669032e82514022600d30307842041ec900d38089842641c36067700f8807440cca007d024081f3c0896063701b68426c0cd2065d04a28034c05b60c29017f819b40bf6018900928202c13d2060d049382714184a087507404034e02261099070d819dc03e201d10332801f4090207cf0333819a40cbe036d084d819740c6e06350516835841846077504a28219c10560c1f03308023401a60809067a8087404d609e1010a8275c03fa03ff80fc82f0201a706650046819dc03e2007d03e78112c0cf6089500698120c0cda08d702338428402f20cfd07bb80ffa09070637032e819a410560783033b807c40cca007d03e7825140c6a0667032f80db410160c47010e8088404ee096f00548312c0f7e07c103ed81f740fb20673065c831f40ce20609001b800b4004e00af051e83afc01e900d380f8804bc01a6012b00928047c0cda066f023383354094e067d02418091c0c0f0201047a4120603a21099070d819dc0896063701b68426c0cd2065d04a281994022603190240820ac1852066d00928181c0cf204b704c083054133e0661080480e9a0c0f0113084c8386c0cee065d031b819a406da109b0240820ac1852066d009280b6c063201d1033281f3c08960945003e807c4188e0da3010e809dc0cf60ca1044a82684216a0fc3033841206063201d1084c819941c36067703e78112c0cce0669032f80db42136065d031b818d4145a0d61061181dd41886094500898219c183e06610046812040cf210b304bf812dc13020a15043c821dc064a004b0417820d40fbe080900538087405220607006a8084c18b6103f010283fa40cdd0607833b820240cca07df033c81f3c1b1e09cb033e804bc024a011f065d819b41fee066e8240c07442132066501b6818dc21360669032e8251410ce0c1f03308023406320e1b033b81f3c0226007d00f8825bc043a026b0623819b4090209810417820d40a32080906c782784042a067d008f818b40beb09ef03374146618ba067a8240c19940cee07cf0623819b403e2007d018780c640896065d031b80db410ce0c4b03398120413b209e103388275c05ba0fd28240c19940cf60895046b8119c2142017907d58419407ff067d01b4c13dc14e901d1884c8386c0cee044b031b80db421360669032e825140cca0113033180744215205fb01b4820ac05b60c290183819b405d601250405819cc02da0397030680fc40cf2098105cd82a5a07e307cf00f88183c07d3008504f440e5e10ce0c49060d823fa06d30113084c80db421360637033481974128a044b0331807442152060b0754819941c36067703e78219c063e02e704cd80cb41302030701d080e74072e04bb025a821e410ea0877033c80b7405b20aa100c4802140ce203690404818641a9a09c281b4c19e40cc606770334819740c6e067b01c180494101602e7018f82f6413d20e8b066682fb406d2099d04328299207070c870336407462132063701b68426c0cd2065d04a28198c17ea0661070d819dc0cca0113018c8074410560c2903368049407060679025b8260419f2032301d3c372c0cf903838089842641c360677032e818dc0cd2036d084d8074410560c290336804940626031904a28198c17ea06610754819940f9e044b00f88311c043a0ca101c18363c1b46067d08638432c1b9e0da7079d82244132d0383884c819941c36067703e780c640cba0637033480db4213601d10415830a40cda0113062380874194201f104058049405b603130187825140cc60bf5033083aa408960867033d82254214e093101a88365c09e6033b05328428c05a308e50852407460626030f018c842640c6e036d084d819a40cba0945033182fd40cc20665070d819dc0f9e0113043380c7c05ce099b019680e5c09760879043782a8403a20e6f0168819f41b360e6306c48399406eb08f90608407460cba0637000583a740cdd0113884c80db42136086705318430c218a07df008982214062a109f07b882614065a0683037c81c6c217e080f020180fb4080a0725038e81f3c02ca09ed01ba83c7405b6083d016b807440e4e044d025c82bac060e09cb003d8007c06ca085f010e842f405e209bf019a802440e56055d04af8240a03a3109905318044c110a0985043380db41ee2109b086180c54065a10c5084f81c6c101e10bf02018101407da071d00b280dd41e3a0ae10460820f405ae02db04f681c940f9e08c7037c8191c03a2007d00f9842f4139604bd05fa80afc0536044d028c82bac0c02060704f2823fc168a038302fa82b6206eb09ed060f83ec4217a044d003e81c9a02cb086701b683dc40df20647053182214065a0985084f80c5421560eb9022182b84215a071e8089c43142132086701b68430c14c6109b0335818dc0cba0669031a8386c08960a2d033b83584101207cf02408044c07fe03e90337805940cc6017d041580b6c05fe007b070e81984182a09930646812ec07320c7906d182a1404ee00310846405f621320e1b033b819a40cba063701b68426c10ce0c1f03308387400fa007b00be405962132066b008980fa40cde03f1033680ffc0902086701b68430c1c36067703e7843141012044b0334819740c6e01d103ef8298c02c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d1007a8068c146e0d63064182c240692053f053a81206129e0d8d033e4074602f2036d017380c7c1d0a07cf0623809dc101608670196821d410f201f10184805f413d20fc3011c80be41b060b6c80bec219c06da031f0196821d410f20309004282c241b0a0349029e4035610ce063701b68426c0cd2065d04a2820ac0cc6031f0196821dc0cee) (ReplayFast.packedGroup 1 0x1d1818782d4406260309018c818d410160c4705a980874043e0221015c832841d0a0cb9019d819c41cca08e500bc802bc01ae))))
def a1 : List (Nat × Nat) := [(105,0xe1064830016a0a904c8240100028), (106,0x7e83e01e00e106402d41520a104c824010805102480d8050010), (137,0x70830016a0a904c8200090028), (178,0xe105a82a413209102400d8050010), (190,0x7e83e01c20dc06683201840b705a82cc1520a104c822811008704201f00f204902080e406c028), (232,0xfd07c03c01d80e106403081800bc05c02dc16a0ae05482981440a104c8258124090045022010e08404001f00f2071034014009a049021010406c03001780a0044010), (360,0x10007e83e81cc0e106102e816a0a204f024811407c), (436,0x7f83f41d80dc05e02d40f8075), (442,0x1fe0ec075836c19e0aa04f027012408a), (449,0x7e83841a00c40480230098010), (459,0x1e80b805b82d415209704a0220068028), (467,0xfe078030015c09004001c40a00410178098040010), (500,0xf807802000f207403881b00d00580280104060019), (504,0xf0064826410007903a01c40d80580280124082019), (511,0x38181f40f207503881bc0cc02f), (576,0x2fc0fe07e83ec1800b805b82b814c09e04e025812409004502000f207102080d805e010), (577,0x170078038418c09004702000fa06802480c005e010), (652,0x3e41c20cd05a82400f8010), (762,0xff077038419a0c6048023809c010), (771,0xfe07c02000fe07903b01c40d005e02c00f807002f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd504438370c130a032d0258812ac05e60663003e8267c08b2082b019480b6c093604a70288819c41a4e066d030c81f3c0c5a0c99033e8157c099207bf0769823ec1fa609f70339821f410f60c05027282e841642026d009383e440cdd08fb840781f7c00fa1065013580a7412de0b99014380224011e01ab059d41efe0cfa0671031b819740cd2082b016d8198c0cf20a8b07e983eec04d210648316c19c405b606650331801f40c6e0669032e825140312016b05ff819cc05de0fc5033e8157c1f76047d005683ee412dd06198338819940fbe02db033c8198c00fa0637033481974128a036d04338332c015a026b0625819cc1fa60f0707c382ffc1f76067c8288c19940fbe0679003e805e4045e0fab04ec82bcc0cfa029d03e783f8409f30d0503364129e0cca07df033c801f4110e036d04338225411a6056307e8827dc0ce2017907d58276415e6067d013781eec0f9e0fe10264813940cda0127084b4126e0cf20665003e812ac0626030f018c818dc0cd2065d04a280db40cf6089504698158c1fa2067107d583f0c0cfa026b052a8347412de04eb024d8024c11f60b8a822cc42640cf2066501798198c00fa0867031b80db421360669032e8251401aa088701968370c0612031900898307c10620835033081444011a067d04b7809ac18960673023e810c4049e025d00c4805e4094d02f3806a842640c6e036d084d819a40cba09450443826140962086701968370c0626030f018480c640cf200d303328044c17ea031f0330820ac0f9602db027c8186405e6067100bc808bc1c4a0e43064d82ffc10fa087b044880e5c05d6035f01b1830941cca04fd033983f1c08b208db072c80fdc0c5a03c7033e8229c0abe05508179c426406da109b00898034c0632030f0189803540c6e0669032e825141b86088704c28219c065a066505fa819840f9604f9018f820ac05b604ab025880c240cf20667032f818d4145a0d61061181dd40f7e090304be80bcc010a0f07061083e4c045a022707e9809ac067a09b103398097404920a2684bec426406da0113031b8426c0cd2065d04a2819e412060665006980c64061e0313006a8370c110e0985043380cb417ea066103e5813e40fbe031f041580b6c0956030905ff8343c06b2035f033982c441a2a0af3033e8020c1cf2055f078580e5a1207018900b58343c0ce507bf884c80db421360113006980c64061e0313006a818dc0cd2065d04a28370c110e0985043380cb40cca0bf5033081f2c09f2031f041580b6c0612067900bc8389419360ecd05ff821ec072e041b0612418b60cca07df031b819740cd2031f041580b6c0f96030f018480c640cf2094501b68219c1a4e084303388309402f20d05071280f041c860c9b014882ffc112200a701ac83994012e0b0506ff418660cca07df016d819e406da0867044a83f4413ee0e790338805e415e504f9831b819740cd2031f041580b6c095604b1033c825140cca036d0433819ec112a08d302b183e841b7e0fd1033683fb4171606710439839cc1dad00d5818c842640cf2063701b68426c0cd2065d04a2819940226067703e7807c401aa04f9003e818641b460c070092809ac0cda09d90693819c20c3304f9006a80b6c0f020113084c819e40cee01f1018980c3c063200d3031b80db421360669032e825140cca067b0307819b41a4e0609033883eac0cf904f9806a80b6c02261099033c819dc03e2066503e780c24063200d3031b80db421360669032e8251410ce0663030c818b409f2066d06938210c0ce20c2500bc80df419360dcd0759413e6213206770404819940fbe063701b68426c0cd2065d04a282fd40cc202db03c0819e403e207cf031a8199c0cbe086700928311c1b46021d010f80a6c010a008300538341417fe008b004a819c405d603970339808cc09f20b1900b582e641d6601ab043b835bc0f1b0b21061c418b621320665033b81f3c0c6e036d084d819a40cba0945033182fd40cc20113033c807c40632061906c7819f401aa02db03c080c4c061e00d3044a8183c11da066d06938210c0ce20c2500bc80df41d9a0eb306ce805f20c331099031b80db421360669032e825140cc60bf503308035405b607810089819e40cee01f1033281f3c0626030f018480c6401a6063503338197c10ce067b044a8183c0cda0d2704218182411ae06710612819f402f20e6f064d80d4406760e6500e88365c1b960e7903c683aba0c1f0895084c819e40cee01f1033281f3c0c6e036d084d819a40cba0945031a8199c0cbe0125062380874043e02770650832e40ce20179005783f0c0c1b0c39006b802140c170d6700024035602261099033c819dc03e2066503e780c4c061e0309018c818dc06da109b033481974128a086704158307c0cc200d5003e8023412de021d01358311c1896066d033980ba40a22067d0304827640ce202dd07e983c1c163d0609832e818dc0cf6089502fdc156c1a050511833c8199419320fab00c48129e163e0670806ac426406da0637084d819a40cba09450433820ac183e06610089819e40cee01f1033281f3c06120319033180c7c05ce032d043c821dc01aa07df06c7819f41cc60e6500e8827841b46021d00428029c163a0c93033882fb402f204a182888389a03a3012f00928047c0cda09890337405f6132e08670196821d410f2099b02ad823b411ca0ae902a2813cc1bbd00d58089842640cf2067700f88034c06da0637084d819a40cba094504158198c063e099b04fc8219c065a02e7060f8198406320665033d8035403a2066d0233805f401060d97033e8156c1d1d017d884c819ec03a2066d02338044c01a600d50433818dc06da109b033481974128a082b033180c7c065a0877043c819e40cee01f104cd827e405ce0c1f033080c4c063206650742832e402fa0de506cb80f0c0cfa04a1074740746213201130069819ec01aa0867031b80db421360669032e8251410560663018f80cb410ea087901738307c0cc20679033b807c40cca07cf03338197c03a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66103e5819740c6e0c47005780494043e00df05d3803240cde0fe706f0823b41cde067c822cc19ec0cee066503e58198c0cf202f3033680e0c08ce012f053a80c261b2e067c8179c311c024a080b010e82f6412de0e8b067740356213206790069819740c6e063505168358406da109b0334825140cce065f03328044c10ce0319018480c3c0626) (ReplayFast.packedGroup 1 0x1166133a0459004280c0418fa0673024d819b407060467024f814f209370179033b80c7c0cca))))
def a2 : List (Nat × Nat) := [(106,0x1f00e106002d41520a104c8240100028), (190,0x7f83f41f00f007083201740b805a82a414c09e04e024811408803f01e40e2028), (232,0xec070836c12008c0388144092010), (377,0x7c03c01800b805b82a413208704001e40e206802c013409204101c00d8060020), (388,0xfe078030012008003881a00a004101c00bc040010), (556,0x3f41f00f407803b01c20c806203081800bc05c02dc16a0ae054828814009c04c8258124090046022811008704001f00f206802c015409204101b00bc040010), (592,0x1fe0f807b83c016e08003e81e40e206802c01540a0030), (636,0x17c07e033012007d03c8154082010), (648,0x7e03e01e20e106002c015e09004001f40d005502480dc040010), (765,0x1fe0fd070833417809e04e024811407c), (772,0xff070833416a09e04e02400f8010), (773,0x1100420140088030010005002400c004), (774,0x14806402200f206802c014009204402101040720280110040014004), (775,0x7e83e01e00c806002d415209904a024010004d02480a0040004), (966,0x14806a8320148099046022010a06802c0140092007), (991,0x3e01e20e607203841b00b805b02d415e0a4051027813809904b824010c08003f01f40d005802a010404c010), (1153,0x3541700b705a826412008803c8164092010)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6790117805e40cee080900f880b6c17ea066103e58219c196e0c7d018283b141d56067301ac8020c1a0e0353073d835340cfa0a7b073b8074414020dc881f2c0c840cf2022f00bc819dc03e202db01b68219c097a0def0460822fc06b20a85049383b4c1f0a0843000a836ec0cd902f580be8044c2132067900bc8049c0cee080900f880bcc05b60665031b80db421360669032e825140cc60bf5033081f2c01aa00d304338266c065a09f9043a82e94118204bd045980f94094e00850021834241f860d4d0097809ac13860cf5017a8324c160104a7816d82e9410ee0879033c808bc02f2067700f8819a40cba063701b68219c196e0eab070783f1c09fa0083079383d7c1a1201d1042b40f9606da0e25065b8390a02fb1099033c8049c045e011300bc819dc101201f1017980b6c0cca063701b68426c0cd2065d04a28198c17ea066103e58035401a60867044a836fc02fa032107668303407ca09df0253831f4060a0ec5033980d6406be036300418341c06a60b9d033e814dc0a66020502a94129e112a06790117805e40cee080900f880b6c0f96065d031b80db410ce00850301800f41a120b9d049880d44137201d10100808140a6e0533019d80d6c10ae1073033e40f9606420895040e80db406560def07d980d640c060ed280bec044c21320679033b807c4024e02f3016d819940c6e036d084d819a40cba0945033182fd40cc207cb006a8034c10ce099b0196827e410ee0ba50460812f4181e08c301f28129c05d602e3033983c5c1a0e0a01033e805f408b308ed06ce40f96112a067900bc819dc03e202db033281f2c0cc60637033481974128a036d04338326c1b1e03e5049880d440cfa0537029980d5e06ae05528093c0bcc05b61099031b80db421360669032e825140cc60bf50330819e401a6066500898219c0cf6089506df81164110e0dc304698158c130a032d05e483b74118e04b105c5819c40cda0ef900bc8379c015e0fed043983b5c010a0fc30135809b404e2053100168009c01ae013d0093811b4024a0f108298c19e40cca0085033880b6c0f960669032e818dc06da0867064d839cc12de093101a88213c1926009701ad819f41cee0b24822cc42640cf602f3016d81e040cca063701b68426c0cd2065d04a28198c17ea066103e5803540cf200d30089819dc03e204590338832e41a4e0443065b8240c0cda0fa90279c311c0c1e012502fc8087c005a00d6822cc044c21320679033b807c406da0663043380bcc05b6067b06df822540c6e109b033481974128a0bf503308035401a60de7022c80c8406460c0d030880bac05c603590339837bc06a6098504ef813d409e60ba5029883f1a0c23036d033d822540cf20de700bc819dc03e202db0332819840f960637033481974128a0ed3018380214087a0fc30339809dc04ca0c47033683dd40cfa0097010082b541e51045981b680bcc2132067b044a819e41bce011300bc819dc03e202db0332818dc21360669032e825140cc60bf5033081f2c01a6086704cd80cb410f2087705d28230408b204a7017580b8c0ce60531033683f1c024a080b06f5832e20a63067900bc819dc03e2067b044a819940f96065d031b80db410ce0f270304819f41b160bfd00e8809dc10ae0ceb019d81f0c1e5603508253c0db421320637084d819a40cba094504cd8044c0cf2067700f88034c05e602db043380cb4174a08c1025e82314181e0877043c827e4112a0de700bc819940cc60bf5033081f2c01aa06350516835840cbe0ed307c280c1c1d1a0b010042800f41f8e043d019d802641f8609b90339833f40576011f00e8819bc10ae0e830250c219416fd045981b6842640c6e109b033481974128a099b017980b6c10ce032d05d28230410ee08790089819e40cee01f10069827e40cf6089506f3805e40f020665033182fd40cc207cb064d8183c06a2066d019d83c9c07ca02eb0171819cc10ae060900e88362c0cf903e5816d80db41da60b01004280264155a0fc28179c42640cca063701b68426c0cd2065d04a28198c17ea066103e5803540cf200d300898219c1056031f01738266c065a01f7043c821dc110e067707c2819c402f20e8d017983274101203e50182802141a12012f0092819b407060d4d01e140f960c6e0669032e825140cc2067900fb821e410ee0887033180cec08b20677040480cf406da02e707c2819c402f209f9033281f2c05b20349024d8128407ca02fb0021802141a120d4d00978270a07cb066d01b6818dc0cd2065d04a28198c05ce0f850338819dc0cf201f70330831f40ce60d07033e80f941cce066f074484324154104a18336819e406da0637033481974128a0663017383e140ce201790443819dc10ee03830233804bc1d0e0d09024f800bc2151049b8117805e4188e0223080d411660cca07df033c80db40cc602e707c2819c402f2067703e5819740c6e0e2506c780c140cfa02d901f28215c03a209e10713808741d160f2281f2c19e402f20677033183c5406de066f05f68047c094102f381b68219c21320637084d819a40cba09450331820ac063e032d0443819e40cee066505fa819840f960113006a80b9c1f0a067100bc8034c1d1a099b00fb827e410ee0875043c819ec20d202f3022c80c1c060a043d0042800b40ce60fc3013b809b4188e066d01c1804bc07ca04818471819ba08b3067b033180cf40676031f031b819a40cba094501b680b640692099d022c819b40706046701e2814f414ea08ab024f826dc0a6206110854411660cc602e707c2819c402f206770332819840f960669032e818dc188e00af00928087c057200d7006f800b418fa067305d3803240cde0fe704768120205e71099033d8219c0c6e036d084d819a40cba09450331820ac063e032d0443819dc10ee0875043c8044c0cf2099b00fb80b9c0cca0bf5033081f2c01aa00d300bc841a41d1a0459018283bec010a0e1f0179804bc07050459833c805e40cf606630173819840c6e0669032e825140cca036d016c80d2408b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x81d03c0818dc06da109b033481974128a066305fa819840f9600d50069818d40cce065f00bc808bc02fa02f5019180f94130a0bdd05d283b34016e032100428010c006e002d0011800f41a120fc305ce83534025e026b014e8270c19ea0b99021e8022c00a20d6f0768819ca0643063701b68426c0cd2065d04a280f94130a087905ee8277c0642) (ReplayFast.packedGroup 0 0x28c19e403e2066503ef80bcc05b6))))
def a3 : List (Nat × Nat) := [(40,0xf807803841800b5054826412008003e81c40d805502480d8050010), (147,0x3e01c20c005a82a413209004001f006c028), (377,0x3e01c20c005a82a4132090042020006c028), (427,0x10007f83e81ec0ee05b82cc12e07e), (556,0x1fe0fd05d82dc16a0b104f027012408a), (576,0x52019c0c804801e40d00570280124020008), (589,0x7802d413209503e81e40e20550268124082030), (592,0x77037819e0cd06302fc13e04e), (633,0x7e83e01e00c8062830016a0a904c825012008003c81c40d0058026812408203501800a0032004)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56307e883f7c0652002902718185c0c520633063e80c1412620a8b029c8218c0945002982b18234c112a0271013681e0421320ba1033780ccc0cda0117001440cce0ac608d3042180fdc1606033302724129e21320665009381f7c0226067902618009c00fa00d5031b80db421360669032e8251410ce0c1f0253819840a67026b0291c1f2c1501046780938426402260679026181994004e007d006a8034c0c6e036d084d819a40cba09450433819dc0f9e08090233820ac05b6052303388349c08860cb707c2819b40312012505ec827a4049a0531833980b941fa505238332819dc0f9e0679003e818dc21360669032e8251402f209d90684809ac024a0cf503368023410860661061280df41ee50467884c819940f9e01270089819e409860027003e803540c6e036d084d819a40cba094504338307c094e0661013583ed2024f10990089819e4098606650013801f401a6063701b68426c0cd2065d04a28219c0cf60127044a81e04103a02db02338221c11a6056304c280cb4179208c7025883e84133e0fdf0338819b406520fc30136809c400520125008b813ce1742066e8014c19c4015e067900bc818d40cce0669032f81994187200d706b380014005a002907d583bfc1522067c8233c049c05b60781084c819ec0226067902618035401a6063701b68426c0cd2065d04a2819940cee07cf0233819c41a4e0443065b832e40cda0fa900c4813ca08cf10990332819dc0f9e0127016d819ec112a0113033c8130c004e007d006a8034c0c6e036d084d819a40cba09450433805e41f86027701358311c0cda0d2704218235c08ce0c2501be83dcc0cc2008d07bc802a40256011f03e1819bc19d604cb866a819f20987063701b68426c0cd2065d04a28370c03e206768253c19e4189609d9033983e3c1a1606708093c009c2132066501b6818dc21360669032e8251410ce082b060f81984011a0679003e8035401a60113033d8225402fa017900938221c1b8608d302b182614065a08c7018f8012c1062040f024b83f0c060e03050134810f4186e0672824bc19ec17920895016c80b7c05e5040f8258819ec0ac608d30443822540cf20669023383f6c131e0f75029e819f4199a04eb01238080420ca0b8b015d80f960a4602b28179c19e402f2067b031b819b412aa08810536826741dfe0ccd01388419202fb067b031b80db42136065d0334820ac128a0671016e8110c1f0a0fa90173820c420d6099b04ee819b2024f0113084c819e40cee01f1033d82254004e066501b6818dc21360669032e8251410ce082b060f81984011a07cb003e8035401a6017901798266c065a08770093805f41df60cfd0092801440cda106b064e405f6024e109901b68426c022600d50013818dc0cba066904158251410ce0c1f01798034c05ba02d900be4049e2132063701b68426c0cba0669041580354128a02e707c28049a05e7067900bc819dc03e2067b0332819840f96007d033480c94105e0831041a80bcc0ce6043d01dd83ddc0cfa0f75023e819b40862080b07d340eee02560125008f819b40cde03218233827ea05e70679033b807c40cf606650330802340f96007d032e818dc0c6a0a2d06b0819a40cbe0f6f0812809dc0576026b009780494023e00a90336819bc0f860f750741833ac1909017d833c805e40cee01f1033d822540cca0867031b819740cd2082b060f81984011a07cb003e8199c0cbe099b01968327410f20877002883ddc19fa067d011b808e4069e099d053a824fc08ce046d002f819b4169e0c4700578202c16a60c908093c044c2132067900bc819dc03e2067b044a8009c0cca036d031b8426c0cd2065d04a28219c10560c1f0330802340f96007d006a8034c063e02e704cd80cb420d20879043b801441eee1025067e819f40ce60237011c8156c087a0c7d0286811f413460b6d021a81814081d005180978049407050027806a842640cf200d3031b80db421360669032e825140cca011304338198c17ea066103e580bcc05b6012703ef80144110e0dc301968009c0ce20d270221832dc12060f8503368021405d60359033982c441e520b1b0783819f404da004300168339c0cde0105808b8238a004f0051084c818dc06da109b033481974128a088704c2812c410ce032d04638370c0cca012703ef80bcc05b60781033182fd40cc207cb006a819e401a6063503338197c022601790117805f4020a008507128010c005a0027001e8276404d6026d013880a74137e0d05004b8022c0cda067d05a783c9c1a4e0843051b830941ac600b705c88036c027a00c702348074e138e06728082c426406da109b0089803540cc60637033481974128a0bf5033080bcc024e005106e18219c110e032d04c28231c0962017d033c808bc02f20323033281f7c05b607cb0069832dc18fa0a67018283aac0ce6035901af80d8c06420083064d827641e520265013680a740cfa0d0502af82eb40cda066f07938210c11aa03f7005f83094016e00df00e983b2c020a02f5808f81392020b066d01fb823540cfa0bad03378157c0cc20669032e818dc099604c305418262c05ea05510448823ac092e07b101e380154020a03ba8190c219c0c6e036d084d819a40cba0945044380cb406c6035f0176819cc0cf2022f00bc8261409620dc3016d83c64072e0e3b04498224409fa0c25046d83f1c07ee02f506d582ff4048a0ba3013983f940cdd02f5832e818dc0cfa055f0592405f60cf2022f00bc8221c05b6066503e5818dc0cd2065d04a280db410ce089506df8158c1fa20ecd045d805f4010a0ee5001383f0c1a36066c80bec158c06da0867016d836fc112a066503ef81f2c0c6e0669032e8251418fa03050762819cc06b2035f01b18020c1e520353033e814cc1db10051809380bcc05b610990332818dc06da109b033481974128a066305fa819840f9600d5033c8044c0cee01f10404801440ce20d27065b8240c1f0a066d00428311c024a027704f482754046603968028c049c213206770404801440225) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf504cc835341732008900478024c0326079f04e3827cc09460ecb06a8835bc0ce6066f02428404c005a0023000483b420667022f03c081f7c06da0f8707d781ef41fc607a104cc825240f3e10048014c42640c6e036d084d819740cd204a7041580b6c004e086704a28119c110e032d04cf82614096208c700938044c0cf204c3006a8034c112a) (ReplayFast.packedGroup 1 0x298134809ac053a00290682819b41e4e0843046a80fdc184a00b702918198417ea05110199819f40abe0fe1026481f3c1012))))
def a4 : List (Nat × Nat) := [(19,0x1f00e106002d4152099048020006c028), (20,0xbc83e01e20e106403081800b505802a41480a20500264128092048022811008604282000fa07903a01a00b0055024810808203c01c00dc0500260110040014004), (40,0xfd070831012008c0388144092010), (130,0x14806401e40d00570278134092008), (147,0x1f00e106002d415209904802000f8028), (190,0x1c20c805a82a414009904802100f805402480dc050010), (233,0x1fe0f1070837014009904801800ac010), (377,0x2000f807603841a80cc05e02c015c0a4051027012008404001f00d005502480dc028010), (378,0x10007883b81d80d0058014409e049), (400,0x7e83841b00d70678334140060), (477,0x1fa0e106c035c1400900388144092010), (498,0x2fc0fe07e83ec1d608003f81d80dc03e), (519,0x1f00f107483981c20cd05a82a414409004001f00d005801f00dc05e010), (563,0x1f00f0070830016a0a904c8240100028), (587,0x10007c03b01c20cc05a82c015c0a4051026412a09004202000f806802a812406e010), (595,0x1f00e106002d4152099048021c100028), (609,0xb505482641200790348124050010), (613,0xfd070833c19a0a004801f80c0010), (633,0x10007883b01c20af04801c009c010), (657,0xa0030010004101e00e006e02f), (664,0x1c20d806a82e016a0a404c825c12809204802280fa07903a81580a8010), (665,0xbc830010004101e00e006e02f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x319003d82baa006f109901898198c008e02db03c0818dc06da109b033481974128a00270792819dc00520809033281f7c0f9e044d00698199c0cbe06350516835841846077500898219c024e066104418264c065a04ad04cf805f40ce20d270278819b4024a09cb010e8087c0442029b066580c6415d6100704df800c408c6003d001b8022401ae00d9005982c8416d207950493806b401ee0d53014380a240ffe00cb05e9405f60cc602db033281f7c0cee07cf0226818dc0cd2065d04a28219c02fa09cb010e8087c199603190575805ec08c600d7013cc02dc015e01a985428210c0cd9017d831b819a40cba094503338197c0c6a0a2d06b08308c0eea066300938198405b606770404819940fbe07cf022680db4024a011f0097819b40cde101d042183094016e037d00be819f4012201a9057580c1c00f609bf000f80874015a029100378085403f7029f04a4406a61e4e080903ef81f3c0632030f066582e8c043a0291052980854129202870269807ec04f201a90671837641492091303d582712024f066503ef819dc0f9e044d00468049c15d601cd010e826fa06270047016d842640c6e036d084d819a40cba0945001383c940cee00290404819940fbe07cf02268034c0cce065f031a828b41ac20c2303ba8044c10ce0bf507ac81984062601f100f7807ac097200e1006a8266c17ba0cf907a6819f40ce2020106718084c08d7029b04a440c4e06da0637033481974128a02db0226837540cca07df033b81f3c10ce0313057580734060e021d010f80bac137e0673004b805b40cfa017d02318035c08d20671027880e041ec10469860b8031c016e00af0233c3224150904638019800b40145031381b6818dc0cd2065d04a280b6c089a0dd5033b820240cca07df03e7818d4145a0d6103338197c0632031306c7819f40aba0501079b805f41396021d014d8029c0146008b004a83ce417320287059c8283414160a3b051a8069c035602e583388349c0cd9017d82ae80b6c0cd2065d031b80db410ce0125008f804ac0cda066f04218309406fa100a8023c42640c6e036d084d819a40cba0945001383c940cee00290404819940fbe07cf02268199c0cbe06350516835841846077500898219c10560c1f03308011c011a017d00f8807bc03d604b9007080354130a099b04cf80c7c106202e5018c82e5c1f0a007b04df8008c0ce20fd5005680a4400de094900fc80fde102a0b748172c20d4105e06610332802340cee080903ef81f3c089a0ccb081f8334c0522055d065d8080c040a0cc705ac819bc13de067100d0819b202fb109901b6818dc21360669032e8251410ce082b060f819840cca00470046800a40fbe00270792819dc0f9e044d00698199c0cbe06350516835841846077500898049c039a021d04df832dc02fa067080e6c19dc101209cb010a80494023e012b0100819b40cde0cf1033e405f606da0637084d819a40cba09450433820ac183e066103c183c940cee080902268199c0cbe063505168358418460775065b831f418ea0301033980b6410620833041680b8402c6099b01968120c16a204ad025983274043e0221011180a6c02fa094900e680b940666066d07fd802fc0cdd0333860b8037c016a060a8172c058c05b200af00d08406c16a608fd011d808ac01fa00c50128c1ffc16e901cd840480494023e066d07fd819ba02fb0877002883fd40cda0b53084b4049e0cee0809033281f7c0f9e044d032e818dc0632030f01898363c1996067d010e80a440aba09cb010a80494023e012f0095807f403f2066d03378250c2002100302348118c051206710408808ec16e90047884c80db40c6e109b033481974128a0867060f81984004e0f25033b800a41012066503ef81f3c089a0113033180c7c05ce099b019683d8c03ea0879043782e3c0fe600470183842a405b200a904df808741396021500928047c0402066d0337819f41e2a0afc8054c198c1926009705ad82fb2008f0877043c8198c05ce031f033281f7c0cee07cf032e818dc06da031906c7819f40a020e6305f683994013201d106d08029a005310990332818dc06da109b033481974128a00270792819dc0f9e044d0089819ec0a32056103368202c024a0029006a80844008e021d0572801dc0fb60c530291802a406320661004882bac1326067d03008412a01ab01f1025c833ca008f1099031b80db42136065d0334820ac0052011304a28009c1e4a0677028c819b4024a080b033d819940f9e00d3010880874008e067100be832bc06320c528023c42640c6e036d084d819a40cba0945001383c940cee051903368202c0cca07cf008980494042202b901108087c043a021900148219c183e0661004681e0c0cf60561027682254089a00d3031a8199c0cbe00af006a833cc0a3e0baf0256812cc1ffa046d033e803d40402025103db81f040f22079304fe80abc1e4209bf06b481e8c039a0319002340356015e0179003e8035c0152096f03e080c64005a00f50180811b410620ca30196400a62132067b0013811340c6e036d084d819a40cba094504338198c1eb20029041580b6c1e690029884c818dc06da109b033481974128a066305fa81984022600270792819dc0a32066d00928202c0cf605610276822540cca07cf02268219c063e02e704cd80cb41ec6107100fa821e419460cf705c7819f40422099d0235811b40ce20907004b80874044200af0187803d41a3210a88013c42640c6e036d084d819a40cba094503328044c10ce0679006a8009c00fa04c3009381f7c08ce088704c280cb4118e04b104cf8129c105602db0014819c408860cb707c280624003e0365019480ccc04d2026b07d78148c0cfa055f0264835540f7e08630172821840a9a054f05d583432066706710221819e40cba063701b68219c18960531012d400a62132063701b68426c0cba06690253820ac05b6078100138219c128a0467044380cb4133e0665009381f7c022606790261801f401aa00d3031a8199c0cbe01790117800a413b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x76706cc83fc40e6a0d7b060f82e4c063e03270418820d4120a06d707c283e941f1603a101f68101400fa074f012e81d0c04da0bb305d3800b41fb9002780898426406da109b0332818dc0cba066904a28009c089a0f25033b81f3c005207df04048011c103a03130331800dc03e204b900708266c1326099f033084024011a067d010083c841faa) (ReplayFast.packedGroup 0 0x29815e80db4110a032d04c284264213e031500898426c0ca60655034581c441b8a))))
def a5 : List (Nat × Nat) := [(19,0x70830016a0a904c8240100028), (20,0x7c03c01c20c005a82a4148099048821010007c03801a0082028), (84,0x3e41700a904c824010e04101f80d805e010), (106,0x1fa0f907083601700b505481c40d2049), (212,0x6202901280900440214098010), (230,0x2e00f907803841b00a004802000fa06802480c005e010), (253,0x2f80fc04001fc0fa07703781b00aa03c), (296,0xe0607b03901980c804b), (316,0xa404a024011008502a812408a010), (370,0x5a82a41200880428150098010), (409,0xa4032011006802c01540a0049023010805002200c0040014006), (507,0xe0607b03b81a80cc064), (561,0x140060026410004101e00c0032009), (563,0x3101480940440214098006), (564,0x148064029012808804281a00ae055028012408a008), (565,0xb883f010007d03d01b00aa03c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b9073f820fc0f2a087f015e826140962002906f9808bc02f2037d084b80c3c04de1065036440f4e21320027044280af4062a00cb01b68426c02260985043380cb4118e002900fb800dc0806090505c98005412c2087b084f8393407e2082b044e8225c101e0dfb03ef839fc0f2a087f01e981f2c1dd20bf505ef80b14066e06c9073e83a641ed20247008b8158c17e20df3016e8110c196e09f702108062412ee0bb081e9c4264004e0885015e80c540196036d084d8044c130a086701968231c005201f7001b8100c120a0b93000a8258410f6109f072680fc41056089d044b8203c1bf607df073f8386c07a602dd022183f44196e09f706e9800c4010a025b014e82794050e0977021040f4e21320027044280af4062a00cb01b68426c02260985043380cb4118e002900fb800dc0806090505c98005412c2087b084f8393407e2082b045c839fc1bf60795043f812c41c360df3011780684015e017907cb837dc17ea037d01e98425c04de014b00818276404c60143006f8021402a60fbe81e9c39fc02f20117009180b040e01037d80bc80684045e080f027e826641b76029d016f82764010609268160c0b0405920ee9073f8100c062a036d02b182b8c1ed20e7d026680f4c012e09690251810f406fa08e481f8c203c1cfe036d04338211c16be090b07c2829440c060df3010bc06841359003780898009c057a088504c2800a42132036d084d8219c065a08c7018a8032c03ee0015084f8278c042e043103e7800dc11620829038a81bf4097a012506238112c07fa022106d680b4c0f2a109706f9841641e0e003101f8410c6042e0113001380af4110a098500148426406da109b043380cb4118e03150065807dc002a109f0372837ec024a0c1f05c9820c40d5a02d707c281f340f2a06e904e580884212d0037810b8044c004e02bd0442826140052109901b68426c10ce032d046380c54019601f7000a8427c0f9e0037073f8393410560b0b062382114108e0b5f0588809dc1f0a0a51074d400de042e07cf00898009c057a088504c2800a42132036d084d8219c065a08c7018a8032c03ee001503ef8427c104e0c1f05c980c7c10620905016b83e14074203ed020281e54107e017d001b808740442027701ce801f413b20523035c40e760ea21097039b4085e02260027015e82214130a0029084c80db42136086701968231c062a00cb00fb800540dde076706cc83fc40fbe0c1f05c980c7c10620835035f80b5c0dae0f8b03e58023410f6007d07c6826aa03ef08210411820f415c20b3d01ce82fca00530dc300fb807d40ecd0015884c8009c110a02bd018a8032c130a086701b680cb4118e109f00898426c00520e1b04b08100c0962087f043d81e54107e090505c9837ec1cfe0df907268158c17920df30057805e4002a0681008a81f3c10160125018781b240632007d016283f041d3202770136809bc042e00df0084c042401f1030f80928202c057a088504c2813640f9e068102b180db410ce0b9302018386c065a0bf5019183ba4061e0e9901018002c177a021f015a82e9c1d7a0e7c8187c3ba40ac60403016480b04056a0bc3073e40ad60f9e0097010082ef4041702190029404561132089d073f837e40ac60bc906f9805e41c9a0403018a80af4110a036d027280cdc1dd203190218804541e1e0ebd021e80bac1d820433021b839f4010a0e8b023f82cfc14b901158191822141bf20563020181394066e0ee903e581a041cfe0bc906f9805e41c9a02b5074c82e9c0416000b005f8038c02060115056080154036607b904b683aea056b03230442837e40ac60403027280cdc1dd207cb05e4837cc1cfe0ae301648133405820e7d004b80914061e005304728215c056a0541029280aca08630337077481f2c0d020e7f00bc837e40ac60403018a8221406da0117009181c041d760ae3016481334058203d30472839f412d20097021e80df6061e0708818cc3fac0d91030f81228219c0646033b00298099417fa00c185c0839a2002b0e7f06f9805e41bf2056301b68219c10560f1b042282d7c1b0e090b011c83f0c0bfe0015013883bf41e210029801380af4110a0985043380db4065a08c7084c8427c062a01130060800a4112e08b1041481c440e2a06e1038c81bf4097a07cf040580494089603fd063c80b4c0432021d011081e5412da0f7b0187840541be5030f838881bf4024a080b037081f3c0e2a08290320802bc01f200f503f280644034609c1073e80c3c0d92007d0189c091c17b1030f83e782fd406460ee9004b808041b960bcd06688014c137e07a306a84030606da086704228211c1092068b0346819fc0d0a068f05af83e140f9e080b00928225414a20de88014c4264004e0885015e80c5401960985043380db4065a08c7084f8044c21360029041581b7c0c7a0695037981b941dde06f1037781e0c183e0b93041882254101601250356824a4120a02d707c281f34074203ed03ca81ba4042204bd0373802bc02f2021f0110809dc0fe208bf006f8035c01f21065001e80304000600e708314032e10720837016b400a6005207cf001380af4110a0985043380db4065a08c7084c8427c062a0113084d820ac183e0b93018f80c9c1062083504948241405ae0f8501d0804bc07da087b041f812f4117e003700be8087401960751035c81cf400fa008d017dc080c19a205228065c1f3c025e017d010f8087406da0f8500658049c00f60a5102318148c01ae01f1805781ad202fb021105bb8202c149d0127809780c04007a049d024f8087c0a7a00e181088034e101607388065c04bc06da0f8503e78219c0f8607db010882714069e021f013b800f400f602fb05288011c0d8606c1035b8302c180a0bd907be8223c0d76024f03628265c0861004783e781f0c0422021f010e802341a020cd100168239c149d003d863e80c04093a049f029e81ce40e8e0ba703ad400de0f9e06cd077681b640c7606d103678311c1af6017900578087c174e00d703698320c18f900298433800a4004d) (ReplayFast.packedGroup 2 0x769035f81b5c187a0c5507ff802340932084f07c14005621320027044280af4062a00cb04c28219c06da032d04638427c0226109b0014807dc002a003704b08100c10f60795048282e4c1bf60e7f07268203c07e2082b01e981f3c024a026f016e8110c1fa20f85065b82fc410be05ff0187c3f2c1e0a0df68137c221406da086705c983934024a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x73d0046801ec05f5004783e7805f4043a017b000181b340d6a007b00238148a0007017b01108087c101600af006b803d4000601a5062a83e72006f031f02598231c0dde) (ReplayFast.packedGroup 0 0xfbc1f34000602108023c1f3c02fa021d002381ae40da2))))
def a6 : List (Nat × Nat) := [(1,0x17107c83b01c20cc06402d410e07c03881a00aa050026812403200c), (10,0x7c03841800b50548264100028), (20,0xf807482d415209904401a4092028), (27,0x1f20f007603a41c20d1061030016a0ae054829c1440a004e021c0f8070), (30,0x14807a03b01c20d106703301900c205e02e016a0a2050026412c09204502200f806802a8140092018), (35,0x7c83c01d80e106a03381980c806002d816a0ae04c821c10007c03881a00a0049020809803200c), (96,0x2f00f805e02e016a0b205202000f207603a81a00b0055), (101,0x1600a0048822c110010), (105,0xfc06601f00e206d), (112,0x2e00fc078033010007c03881a00a0030), (132,0x2980cc03781b00a004f026811c08800c), (138,0x3e01e20ec07303841980c806182f016a0a90538288138099048823c11408604202000f8070034012408200c), (147,0x3d01e00ec070834419c0cc06403081780b805a828814009904b024811408804001f00e206802a8124060018), (190,0x2e00f0067033015c08003881a00a0030), (248,0x1980ae02a812408a02e), (251,0x7c83c01d80e1066032016a08704001f00e206c03401540a004d02480bc03200c), (261,0xb882b80dc03e01800bc04c00e), (267,0x7e03e010007d03c81b00d005802a813406a019), (311,0x7c03c41c20d4066030c16a0a904c824411e08d045021010007d0388124082028), (346,0x8003c41dc0ec06802c015c08003f81c40d805002080bc04c00e), (352,0x7e83e01e20ec070833c1860bc05b82d415c0a90538264124091047822810c08404001c00d006002c0154082030), (391,0x7c03841b00d506183001780b805a829013c094045021810808003c81a00a804d0248104068030), (393,0xf807802000fe07903881b00d005802800e006e030), (396,0x73030c16c0ae054829c144086), (446,0xfc07c03c81c80d405c02d413208d04001f40f206802a8134092041), (462,0x14c07c035019807d03c014009200c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2c781018334a02270047000a8426406da109b0433819940cea066b031b819740cd2067b03e7801141c36082b044a8307c0cc2011304bf812dc130204510276821e4064a031f0193820c4106a0f9901d48198c02620385081f8337c0aae0c27081b8330420ea0a568089c42640cce0669032f80db42136065d031b818d4145a0d61061181dd410ce0c1f0330819ac1c360665000a819d4008a07cf033d819e400b60113019680c7c064e06630046801f412de021d0135802ac192a02bd03368428402e61065012e840a404bf023506904016e0cf20661033281f3c06da09a9018f80c9c0cc6008d003e825bc015a026b005580af417a2024100388016c10260cb9012f805cc0ce102bd80fc8349202271099033c819ac1c360665000a819d4008a07cf033d8044c0cda090f00e0c32540343021d0112805b618b20a99065c819c202270879084c819e406da0867060f819840cf6089503358386c0cca0015033a801140f9e10a1006c80cac063e06630046801f412de1027013580fd41ede0af903394036621320665000a819d4008a0679033d8428402e607cf070d832f419361031043c80db410ce0c1f0330822540cd2109b04cd812d4095e00d90337804840406102707ad82ddc00fa067d01128198c15220a9b0576819cc08ea0e19068e4036610ee0879044a80e241fce031b016c82164138a0935027583652008f001501b68219c2132001f044280c5c061a0311019682d8405f20047070d83c941b8606e303918191c0d060729078e83ae40e4e0895060f801ec030a06b3064c81f2c1a02072b0826809ac14aa0ab3038f4011e10ce036d084c8007c110a032d04c2800540ebe0655037781c940ed20d9904e8812ec112a0c1f018f81d9c0d7e06d70042806141a020c9900f0809ac0ed6025b012e83bec203e074f0718840c4004f0ab9039a4007e0cd60e1b033b400562132036d084d8219c02260027044280af4062a109f04c280cb401960015022683c9412fe04b902598397c008e01c1017d803640f020823016d820f415c20aeb018380b5c05a60fc7000f8217c178a04050590800d40c7a06e706ab835ec172200dd86418030c001200dd016780c741481003583ef81f3c1396021d010f8118c01ae0031001a8028a01b302fb00e08011c06da0027015e80c54002a044d072f82214130a04b3025c8219c12fe0f25084c8032c065a109f00898426c0af6058d06fd83934105607cf00928272c0442016d05fa8036412e2087b03ca8425c210d00d986fd81f7c0f9e0e4d00928272c043a06c9066580c740b16021f044d816bc112e05a5044c82274116e0315015e822140b420339016280cd406620337016380afc0b1e05b7074c8167c0baa057700d08118c006200d7006c802bc017e0df3078780b7409e2097280d0c16641c9a012503e78272c05360221010f816a40b7a05b903ef8278c0ba205ab02ec80db4089a0e5f02e4816cc0b12057502f88166c10ce0585065b80bfc060205c106f980b6405be096704968425c093601a105d3815f40b0202f103ca8178c16b205c302ee80f4c11020895044880d2c068a05eb042b816540b26047b02e6810e409fe050502f7839f40bbe0e1302b740f4e0f9e09e30260815840a76051f027f81414085a0e7d06648129202db01c1008984264004e02bd084f80bec1c9a0125000a83c94110a0985025c8011c1bf607cf04e580884043e021d03ef80c540196036d084d811341cbe082b0433825fc065a08c7077480c6407a609bf02318025c1cfa0ebd00b68254c01b200af005f8421c0e0203ed057340f4e0c820697072684044196e0ec106f981c24212e00af00b181e4412a60c39030540bee03820027015e800541e4a1099084f8011c13c6088504c2812e4089a086701b680cb4062a0113060f82e4c063e0831048280b5c1f0a030101f6810140f2a021b037281ab40dd206e7084b80ace04420c5a810dc1f7c0f9e09cb010e80884137e01ff084b81b34011a06b480ffc1ae4011a06d080e0c0db4004e02bd018a80054089a0e5f0442826140972086704bf83c94213200cb01968427c0226109b032981c441b8a073506bd807040f02081d016d820f415c20aeb05c880c1c05ae02d300598320c003e0bc5020281d0c14f200c3000480c7403870a41006e40706008e0027015e800541e4a06ef03ef80db4062a044d072f81c442132109b06e2835ec213e07350329822140196086701968044c1b320a31060f82e4c063e083103c881afc120a06d707c280c040f960405004681d3c137e0101084b4011e06da0027015e80c54002a044d072f82214130a04b3025c8219c12fe0f25084c8032c213e0113084d8011c103a0823041e82b8415d602d7016983f1c178a04050590801b40de60f9f039c81da40e8e07cf00008030c10160915006e401b609e2044d01b68219c112a05610232834cc175d0047801380af4110a0985000a812e41e4a1099084f8044c008e0711037081c640dfa012503e78202c042202210036821fc0f2a096d062a401b6004e02bd000a83c94008e0711037081f3c02261099084f81bf4024a088504c2812e410160211015c80884043e021d010d80db410ce031500658426c10520719044a8421c015e04ed04bf81134065a08c7016b80b4c07da0e9905d383c3c05f60bf5018e801b402f600d70231800940f8203d28036c1b2410520f0f038881bf41016071902b081b840f9e0899044e81904089a0301017780f4c0f820793066580ff40a3e04ff0282839f4012201ff05eb80abc00da02b300e1807040fae0d5081fec3c3c0a2a0faf021c80fc608fa0e7c81e9c1b240dfa00af040581c640ac201250414803d412da019104d78403c1cfa0faf028f40bee10520f0f074c82264113a0ee9018c8259403ef050302194011e06da0027015e80c54002a044d072f82214130a04b90433825fc1e4a1099006580cb4213e0113084d820ac183e0b93018f80c9c10620929048280b5c1f0a030101f6810140f2a083f001b8011c0dca06ad03748202c03ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa990824825ba07a706d9054c837f20673033901a5c1c8c0252071a819cc100406720737039981ad40d9a007d07d5805cc0242008d04b781cec0e5a026b054f809740e62024f01a2c10fc1c2d033980948046c0daa0761035e81d04011a007d04b7809ac20460f6f018ac10fc0ead02fb84428210405aa03f301fd80f9c1d7206b3038e80be6011a) (ReplayFast.packedGroup 1 0xbb8405831e40432021d01108089407a60ccb03da81f040fba07d901f681d840cae06a7038981b0411d201910046803d401ee0059005d81fa407fb07a506b740fb600fa))))
def a7 : List (Nat × Nat) := [(10,0x3841800b50548264100028), (15,0x5a82a41320900380120050010), (19,0x2c00f0070033010007003081780b0020), (26,0xf0064030013208003e81c40d00500248110082019), (35,0x6002d41520a104c822010808003e01c0090028), (45,0x70307e83e01800b505702a4132090044021c1000710348184040010), (54,0x3f41f20e106a830816a0a905102640f8019), (93,0xf807483801980c906002d815c0a9053821010007102a814009a0410180098040006), (108,0x1f00cd064830016a0b10548298142099048022010e08003e01c40d0028), (110,0xaa80ce06402a414e09e047822810c068028013c09204400c8058014007), (137,0x6002d41520a104c824011008404001f0090028), (182,0x5802800fd070030016a0a904c824010007903881840a004d02080c0040010), (208,0x2e20fd070030016a0a904c824010007903881840a004d02080c0040010), (224,0x3f41e00e006002d415209904802000f207103401840a004d02080c0040010), (225,0x6402180d0050024811808802600b0038010007), (251,0x7c83601ae0d206302dc12c056), (255,0x1a80b6057015008203f), (269,0x3c01a80cc06002d815c08003e81c40d0050024810403200c), (303,0x38181e40ee07503901a80aa037), (345,0xa683c0100071036014009e02f), (350,0x9702b80e206b01f00c005e026), (355,0x78030015c080038814009e04101f00bc04c020), (380,0x78030015c080038814009e04101b80bc04c020), (381,0xf0066830015c0a9053824411c08804202000e20480208098040010), (394,0x1c00d906482640c0056), (412,0xf807003301800b805b02b815209904b024410808003881a00aa0510240104050020), (418,0x7f83d81ae0cf064826412c056), (421,0x1c00cc06401c40a2048), (489,0x16007c038016c0a90538210100055028013406c020), (504,0x1c20df06b821810807e), (510,0xbe05a02100e804401c007802800c004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d01a78319c0cc501a1884c800540cea06790335819ec21420173070d840c410f2066703348197c06da109b032e818dc0c6a0a2d06b08308c0eea0867060f81984003e066503e78004400b60c9b0225819bc07c601a1057c8266c0ce6031f0331801f4089b008d055682a7a0897067b044a819940f9e06790334819740c6e067500908080c204e0b77004280894176a0443854d819ca034304af0195819ec2142086f043c822540cd2065d031b80db407120fe7002e819f420be0a7502398011a00bb0661033281f3c0cf2065d031b83eac1cde0e9d03314011e095e086f043c8225410ce0aff082f829d41b12034f019f82f3a00230015084c80db421360867002382084103e0823016d8004400ba0f2500d082214062e030d018882b84130a032d04bf82304097204ad037181c8c0e5207cf044a82b9409da03530532810f40e360129064a8087418a606cb05fa80c8c1e860ead0359410f6112a081f04108235c1596053f0210c2234179d01a1802e83c9400220047016d8208c103e0821000a8426406da109b0332819d40cd6067b03e78011418ee09d1025b8305408a20ae50276819b401de066103ed832ec1016090f0790819f200bb0011002380b6c1046081f0410800542132036d084d8219c03420885018b80c3406220ae104c280cb4017a0421070d82c5c18ee037b002e81ba40dca06ed0378805cc02520191065e82a64086f01e5055e41086118e08c1005e820f4110a0823040e8207c10420729025e8225411a604d9027181384159602d50198829b415260a59085282abc0e3e0b8b069e838ca00bb07cf04428261410ce036d01968231c15c208c1005e820f405b60823040f82084002a1099084d8386c162e0c7701cc80e6c05aa042103a981cbc0e9a0751044a8202c02520c95010e8316412620fbd02758303415960331002e839e417f6043380c2827a208430ae101cd80dec05b6081f04118208418ee07cf005e80db408420761039b8202c02520c9500c8832f4043a0221007a8058402ea07c103ac80c0c19960431817581b6208430885041e82b84073202d5016d8207c10460821063b81f3c118e00bd040e81e0406da08670210805cc197a0c9b039c8353c0c92089506bd824c406a20b91027583624181a0acb0198821b4119206b5042b82e3417120e6f019480b3c0e76035b01aa810b609160b848210c2214107a0ae101cc80b54072602db040f8208c10420c7703e78231c0f02036d032781d8c19160733044a835ec10160b9102018046c00120c79010c8087418b20931027583034159607b1019881af4171a0405810180152080708210645835ec112a064f0442820f405aa07cf04638208c103a081f043381d04132202c9035e839bc171a07650194836fc1b120c0d026782b2c10da08cd042b8122c07bd01a180088011c05b60823040f82084002a109901b68426c0cca06750335819ec0cf207cf0022831dc0cda080b0487803bc130a01a1063c403be2132066704118197c06da109b04108207c0c6a0a2d06b08308c0eea0015016d831dc0cda090f0405822541c36066503e7819d40f02088305f782e940cc2067101bd80de41bce017300c882a64159a0cbd01128079403ce007d00428020c03da01e9062d8084c123609b3009e8050c0cc6066f00fc81e4c1ab207eb0754803bc1bb60a2a8008c011c2132001f044280c5c061a031105b080bf407da001103718386c0ddd03ed843383c9412fe07248008c4264003e088504c28219c06da032d046382b8411820b61016d8208c103e0821000a8426c00220e1b06e181c8c0e520895046982b2c022603ad038f813d406a60a6507a58223411e103ad8719817f419710113844a8221411a60acb039380214030a083d040e80db407f20d27016a81c7c06620de7054981acc04b60ae303e5809ac0e56009704d34004616c20ae1041e80b6c1046081f041080db40ebe070f032981a9417c2072503b481d9c030a0a2d03ba82c5c18ee04bb01cc80dec112a008506be81d3c0e6a0acd0538806440232025b03a1809d404d60271061582ae412de013d00a181afc012a008b000881f9c1e7d0047800a80db410ce109900238044c110a031704c280cb4118e00130792825fc097204b3037181c8c0e520f1d075c81f3c112a04ed060f82e4c064e06b3017d802340e360129064a8372c043a072b0629825bc0aae0ffd04e9801f405ee051e8009c2214130a0015084c80db421360867005e8004c1bf60df5078e839fc0f9e0e1b01a58393402520c9507508089406ef0a9906f940d2e1bf2089506fd81f3c1cfe0df50420840c411ae03f306f9838bc02e60cbd064d83b0c1d450013844282614017a086701b680cb4118e0015084c8426c10520c1f05c980c7c064e0831041a8004c0dda06f3037183bbc0de206ad044a8386c096a07cd00f981b9402520c95082d8089415220a99037480b7409ea0445058f80d4c030a105680f9c210407e602d48009c221406da086705c98307c130a00bd019680054213207cf00098386c09c60723075c81c9c0d6602d5003e802341082096f038d8078402520a99038f80b74209900bd80f98374200271099043380db4110a032d060f82e4c064e02fb03e7820d41062031f041481e0c104a082704c280054213603ed0009801cc043a021103e48202c0e6e0733039c81b340e5e105100c281c6c088a0b1e8039c1f3c00ba0f0303a881db418a60cb8802ec1f3c18b20025003e840bc12de008d0361400960db60cb903684004e069607cf044280db410ce0401016a821ec0f2a0073039b81ce41c5206b5036681cbc00fa008d016e813d419720445058f840bc06a6001303d480eb4015a005d01bb8009200e707cf01b68219c0252064f035181c2c0daa0a1d03b081d8c0e9a06bd0611801f405ba04f5065c81114163e008d06bd840bc06a603ad0518802b400ba00bd000981ea4004b00730012828fa07db07cf000a80db4067203ed005d81c8c1a46072681f6c1f3c0e6e0733039c81b34112a102a805dc1f3c0175) (ReplayFast.packedGroup 2 0x16809ac225400d3047307894005e0cd20667032f82d44017a067900b9819740c6e06350516835841056066503e7828d4146e0a3b06b18282c14620a0d022581f6c0f520083011b8005c163602670135809c400d20a8f009f81f44026a0b388225c12bc096a00bd033d822540cf20669032e818dc10ce0047033e8025c040202450578823d40472))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x106100fe828aa008f067900b9819ec0cd2065d031b8011c089601b5033e4005e065606650020800ec0cf610a1032e818dc0cd2082b01b68073c03960121033780e241fce) (ReplayFast.packedGroup 0 0x39f067d04008201c16ee))))
def a8 : List (Nat × Nat) := [(8,0x1800b5054828413208804001f0090028), (9,0x1f00c005a82a4132091044021010007c0388120050020), (11,0x7c03a41a80cd064830016a0b10548288138099048022010808003e01c40c205702880bc042010), (18,0x5b02d415209903e015006c034), (35,0xf8074835019e0cd06482e016a0b1054828813c09c048021c10007c03881840ae05502080d005e010), (46,0xf8078033c1920c0057029813209004382000fe0710340154040010), (52,0x7e83341780b5050027413201c), (57,0xa003e01800b605a82b81520a704c821010007c0388150082020), (93,0x7c03a41c00cc064830016c0ae054829c10808003881540a004d0208098040006), (94,0xf807482a40e2069), (119,0x3f41920c005a82c4152099048022010a08003c81c4050020), (137,0x1fa0f807883341900c005a82a414e09e04c824411008504001c00d00610240104032010), (154,0x3f419a0b5050027413201c), (208,0x3e019a0c005a82c4152099048022010e08003e0120050020), (231,0xe0617007e83c01cc0e4067833415409004001f80e206d034014005e010), (249,0x3341920b00488238110010), (421,0x3e01e00e006683241800b805a82c01480a2048821810808003e01c40d0020), (443,0x5801c00d40430210100079030814009a020), (470,0x7e83901980c8062830816a0a904c8154090019), (502,0xf905a82c015209904401c0090028), (513,0x3f41e00e907003401920c606002e016a0a9053828813c09c04a024411008504001c40d00600270104040010), (514,0x12e05701c409e03001780a804c00e), (528,0x7e837419a0b3055827812408a), (534,0x7f83f41ec0ee06d833c17c07e), (536,0x1f00d704c825c0f0036), (537,0xf807802000f207403881b00d006102800e0060019), (539,0x58419805c0280134088031), (542,0x3f41f40f406682d41660b004f024410a07c), (545,0x5801c00d604802000f2061028013c040010), (550,0x7c030010007903401840ae04101c00dc05e020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60104058243c00860f21066f819f20483001304118207c10420011084c80db421360867012082214107a0ae105fb80cb405a608c1046380e6404e60725005e812f204e70ae10442820f405a603990394822541042081f041180b5c178a071d046080b6c103a036d05a58234c09be0acb019881acc12ca0a6d018282964075a071e8120c004c05b60823040f8208400220015084c80db4213608670332819d40cd6067b000f819e40f9e0e1b063b822540cda080b048780074130a032d025d831e4043a022500b68010c20b202ff0182819c402ee0de7000b405b6121e066503e7805b40ce9001d800a8426405b6081f04118208406da109b063b819b4121e080b044a8386c0cca07cf033c819d410f2087704378220c01de0bef05d28198400860041033880de4176a0b7b0182805cc1bce0191033980e6c1282095d04cd819bc0cfa024103318267c00fa008d000e8327a0483089501b68219c1d520dbf017180d7c06c603590548822ec121a03530475830440a6a030b042b4005e0f9e067904f4837a400fa035903314004e00220015084c80db421360867000983c94002e088504c280cb407da097f0256812cc0dc60723037c81ca41e3a0eb9085f81f3c183e0b930193820c4026206b30494830f40e560dcb08378010c0e42020d822080c02002f0013079280044002a109901b68426c0cca06750335818dc0cba0669033d8007c0f9e09d1025b82604182a04510415819841f32031f0193820c421020131033180c1c00860d010842840fc05ba01e103368337c153206708009c0044002a109901b68426c10ce0017044282614065a00cb046380834002600bd002a81b8c0e460683037c81ca41e3a0eb90393842fc0f9e0043044a8307c172603270418820d400fa04e30098830bc0d660929016b82e5c097a071f070a802341eee0841041f81154117e072b038d81024091a0a7507288202c08f210bd07ea8228c13e203d4802ac2214130a00bd084c8032c002a036d084d8219c1c360c8f012f8015417ea0c1f0503837dc1bf60e7f072683a6400fa07cf00218202c02520c9505af84164044a02770415837cc153e089d044c805cc03220f0f05ec80774087e01bd04bd401562132086701b68426c002a0e1b012f82214191e0985005e80cb4118e00cb0120837ec20220e7f072683ba40f9e0043001d8010410160129064a82d7c20b2021901108089410560df30320822641136031900b98064406460a7f00ee81c24036e01af00d981c0407d603dd016980f7c0592079501028015400a600f703e981ebc1b510241884c8219c06da109b000a8386c04be0885064782614017a00cb01968209c0f06082905c9820c4152a0905016b80e7c08020795018080c1c00860031001780b740dbe063d034a83bbc0de206e5035681b9c0dd2080b03e68064418b60bd901108092c04820d7e812fc2214191e00cb019681c340dda068903b081ccc1bea0dfd03e782a5410160c1f0193801f40e8206bd008d842e2041b086701b68005c110a032d0008800542132020d037181c8c0e520725078e83ae40e4e10bf04698370c16960c1f05c9801f4080e071b035980b5c0f96008d041f82d84185a004304d382aec20a1020d884c822140196086701b680cb4130a0015084d8386c191e04bb03af8194c0d16071106e281bbc0ed20d9903b381cd4152a0d7b060f82e4c063e083103a1828c40d7e0929048280b5c0dae011903e580e7c107e007d0180830b400860e5308284005e00220015084c80db421360867033a819ac0c6e065d03348007c0cf20e1b041581e0c183e00170068c0cb413ea0b93018f80c9c1062083503318034403db0cbf0338403460cc206650046819e400fa066703348197c0cba0637031a828b41ac20c2303ba81f3c0cd6017300e0834bc12de09a703e181ed40fba07d9001d82ed40ce6024d054f8409404ee026501398072c02420215002c807f4001a00d1072b835ca0383026b00558419404ba1029015e8097a002f10990333819a40cbe036d084d819740c6e0635051683584184607750433820ac183e0661033d822540cd60e1b000f819940f9e0679000a819d40022001703368202c121e004700218010420b20bb50338819cc02e6019104a0819bc0342099b018f80c9c106206630182801f4011a02df07ea8409403f20bd10114840a4026e0ca480d0c19740c6e0669041580e2406da10590338819b41016067903338197c065600bd063c83f9c0442027705a88016c05b20305077d80b9c20ca0662802dc19b40c6a065d031b82d4c146e00f506b182d32008f090f033281f3c0cf20675002d80702002f0879084c8199c0cd2065f01b68426c0cba0637031a828b41ac20c2303ba8219c10560c1f0330819ac1c36001f033281f3c0cf2067b000a819d4002210a10818805cc0342004305da819cc002e099b019280c7c064e082f041a8198c00fa008d01268011c03da01e9010680abc056e066f0101833441faa0cdd04d540ade10de0879044a80f8c07560373082f8418405c20e51051582004128102af8330841bc0cf9020d833081994011a07cf033c819ec0cd2066b01fa808340396012101d5819bc06e602e1033e82984055e07b5015b834ba05c3086f043c822541522105f02a18417414e90267843b821e418da0c6f024a4011e0cca008d033c801f40f9e067b0334819ac1ede1025013b809ac02420d2f033781f0c19d602150816819f2002f065d031b818d4145a0d61033a819940082067b009a828d406da0669002182ed40ce6003b08188428410ee0879041580cac017a0017002380b840602039501cf80e6c1fce0aef03378062e18d6093a8023c02f40cf61031043b821e40cce0669032f819d414760a0b05068283c14460a1105098011c0cde020305bb8089412760191023a8062c126a0a1b045580ed417ce01cf827583622008f04af025a802f40cf2017304378199c0cd2065f032e818dc0c6a0a2d06b08308c0eea066503e7819ec008e07db0041808dc16360a6b04f4809dc039d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe6c8008c00542132036d084d8219c0022001304108207c104602410792809cc110a083d057080cb407da097f016b80b4c0e46072905e2804c4112a04ed02048235c077e0acb015bc14fc06620a6c8139c09041e4a0013016d8208c103e08210008800542132036d084d819940cea066b033d8007c18ee0c15022882b940f9e066d033082bac0fb6) (ReplayFast.packedGroup 0 0x4e06da0867060f81f3c0cd2109b04cd826a41fce0af3003e8198c05ce))))
def a9 : List (Nat × Nat) := [(8,0xc005a82a413208804001f0090028), (9,0x7c03b01c00cf066832418c0c005a82a414c0a104c824011808804382000f2074038816009804101e00a0040010), (11,0x3e01e00bc05c02d414e0a404b825012008003a01c40d806802c0140082010), (14,0x3f41f00c906002d41620a9050026412008804282000e2028), (35,0xe060fd07c03c01c00c005a82b8152099048022010e0800388134040010), (42,0x1f00c906002d41520a004c824411008404001c4050021), (45,0x2d5053019809c04802100d805c02a8140038010), (104,0x7c03c01920c005c02d41600ae05482901440a004c824011008704001e40e206102400a0020006), (182,0x5802800fd070030016a0a904c82401000790388134040010), (197,0x78038010007103401840b805702a814009e02f), (208,0x7c03a419e0cc06482f016a0b10548288140099048022010808003881700b00500180070030010), (224,0x38185041f00ae04001e40e206802c015407c03801b80c005e026), (231,0xfd07a83a81d20c906102d41520a2), (246,0x1920b805a828013209604802200a8010), (262,0x7c835c1700a004c8258110018), (303,0x1f00f007003241800b805482901440a004882201080800388180050010), (307,0x1fc0f007303801ac0d0067833418c0b1057027811c07102f013809802f), (343,0xfe07802b812008003881840ae05001b80c004c010), (347,0x3f41e80ec06e02f01560a7051023c11407c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f0726808540e5e0b930418801f405ba0445063880c0c10f601850099405be0026088504c2812ec10ce097f00088426406da109b00f982e4c1be60e99016e82dcc088a089901c3820ac0d0e0ac700b78375a05ef07cf044280cb41e060e7f066582e4c043a01f30139c32540e6d0177800980c5c0232001100c9803440f9e07df0442826140976086704bf8386c10120015084c808bc02e60e25065e8392415e6007d00bb8247c18f10177844280db410ce032d010a807cc1726109b0090804c4154a017705b98111411320ac8810ac3934063e06cc80bbc2214154a03110433825fc130a036d084d8210403e60b9306fb83a6402ee082b045c822641d860d81043e8235c05ee0e5d0620405de06da086704298361c158e087d044a80e6c12710119806881f3c002207df000982214130a04bb0433825fc1c36080901b680cb4002a109903b0837d41bfa0c1f05c980c7c10620835003e8332c0d7a01f306d18087404d60d8f03998100402360339010a81d9405aa074103a68081410f603d7016e827dc091a0113858d81d5a01a3086701b68004c110a032d04c280044002a1099084d80fb401a206e303918191c0d0606f9039381c940fbe0dc30258805dc05b6083d05708044c05ae02d305a582f14080e071b038e8203c03320119038f82c8404e6018500428010c05c30b0703dd825e204e70b5d017f81e5c112604130185404660e360727037c81c8c045e0e33020c80bfc00860085055b4044e107a02db040e81c94096206e303ef81c9c0e460867002280c3406220b6100c2802140226071f069382c840e360199008c807540343043704bc404660e460199040781b8c0fbe0727037c81bdc144a0699032281a0c0c8e08c701b68219c080e0119038e826440d6607cb060382bcc1c9201e1013580a4413ee0b11065c8076c04ba087d043882244051202a105b58215c0e560d7b029682e3418220329019e82e2a02270727037180c4416c2008501868011415c20725037c8064c161a0e25014e81ef41332011301d6405de01a2072506e1800440dc607df00098221407da0727037c81a0c0c8e001503918219c06da032d084c8426c10560eb9060f801f40d660d2f0077c02b404d60b0d054f81c7c0e4202dd083d8010c1a5900d180098221407da09850008800542132036d084d8386c0976075f032a81a2c0e2206ef03b380344105602db063b820f415c20b17039a8278c06f6039903a78066405a602d500b98011406220b61071281eec0f960b07054e4034600220e1b037781f7c0026088501f681d9c002a075f04c2812ec10ce036d01968307c063e06bf036b801f41a5e026b0586841e40e9e004500218416200270011000a8426406da109b0332819d40cd60637032e819a4003e07df04048004c05b60c7703368243c0332001704e88114417de067105b38034415d61007002182cb4137500d1884c80b6c002e09d105f7819c40cba0637033480db421360c15033081144096e0015033a831dc0cda019904878207410120e1b033281f3c0fbe0045006883c840cfa0cbb05ac80a64052208f304998029c19960bff0339802640cc6085b01778257c1a890017884c800540cea02db031b819a40cba036d084d831dc0cda01990487820241c36066503e78219c0cf200ef04c280cb409760c79010e80894053601a100228010c20b20305017f819c402ee022f04cc82254002d01a1833a806641012066503e78306402da051c8077c42640cf20015033a80b6c0c6e0669032e80db421360c77033680664121e06650433821d417de0ba504fb819c406f6037900b980344008a0043000e82ed41a0a0e3f033980a64053a0297004182a8c17a900d1884c80b6c17de0671000a818dc0cd2065d01b68426c18ee066d0487819d40cca0a9900778017605320d048009c42640cd60e1b0008819940fbe001f0334819740c6e0015033a80db42136086704158307c0cc2001304e8812dc13020451084480c7c064e083507cc80ea40ce20663009880e140cda0a7d002e8011400861080802ec1f3c1996103f00f082a641975001381b68219c2132065d084d819a40c6e082b060f81e0c0cd60e1b000f800540cea06790009803442132065d01b68426c0cd2063704158004c0cf20867060f819840022001f0404819ac1c36066503e781f7c002a0675002e807a400860041082c82edc0ce2067301178064c02e6095d04a0819f40cde01a1018f809040cc501a1833c80db420b206710117821bc10ea065d084d819a40c6e082b04048386c0f9e099b04d4831e4034209e9014d801f413320663083080b9c1b360d88802ec004c2132067901b68219c183e0661000f819940f9e001103ef819ac002a06750487804840262066d033780e2415ea06710117805cc04e61099000a819d40cf20173011780db410ce0c1f03308386c0cca07cf03ef8426c133609a9002e8010c176e06730683819f40482066d043b821e40cd202e0802ec0db40cf209a90117819b410ee0879033281f3c0fbe0669002e8389415e6067d003e80b860cc6109d01738366c07360c1d06c44004e21320679000f819940f9e001103ef819ac002a067501b68219c008a01e9048780484026200130336819bc065a09f501c480c7c15ea06630338801f4165501e9884c819e406da0867060f819840cce0669032f8426c0cba0637031a828b41ac20c2303ba820241c36066503e781f7c002a0675017080c7c064e08310331801f4011a0d2f083b8368c1faa026b0338807a403f20445058f82f0417a20185047740e5607c60afa8170c42640cf2036d04338307c0cc20809070d819940f9e07df000a819d4133609a9063c8368c043a0277003e80214014e0663063f802640ce20bed0117805cc1e010013884c819e406da0867060f81984003e066503e7800440fbe066b000a819d4121e01210098819b40cde0389057a819c4045e01730009809ce0656031f057c8198c0ce60241803e802341f11001381c4842640cda0877043c81994002a067500228004c0cf1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xda3011280a6c00fa00850041805bc042a019905d480964050e0cb9019cc37cc063e06d080b7c004401a20809000982214130a0c7901128005406da0867084c80fcc03e60aa505c9805bc1be60df7054d80c2e1a1e0f0e8099c426410ce036d0009803441c36088504bf826140976001103ef80c5c023202f700bb81f3c065a01290090804c4154a) (ReplayFast.packedGroup 1 0x8cc03440f9e001103ef8004c110a0985025d8219c12fe0e1b040480db4065a0015084c80c5c023202f700bb804cc18f2))))
def a10 : List (Nat × Nat) := [(9,0xc005a82a41320900440200090028), (11,0xf8064830016a0a904c824011008504001f40e2028), (46,0x5841f807d03c815409a041), (104,0xc005a82a413208804001c0090028), (119,0x14107c03201800b805a82a414e099044021c10808003e81e40d00610240104070037), (137,0x2f00f8070035810007903a01a00c0038), (140,0x64830016a0a905082641100840400120082028), (208,0x5841c00cc06002000c205c02c014009a04402080f0070020), (244,0x3e01920c005a82a4132090044021c10007d0388140050020), (266,0x1980a90538210098036), (288,0x7c030010007903a01600ae04101e00dc06002f), (313,0x2e00f8078033010007803881a00c2030), (368,0x70033018008003601840b8058028013c09a04402080f0070020), (379,0x7c03c01920c005c02a4148091044021010007803881a00c204101e00a0040010), (389,0x1aa0b805b82d413208804302100ac018), (412,0x1a80a905382100a8036), (458,0x74035419e0cd0648264110048)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b000a80db410ce0c95010e804a4183e031f0039404a60f9e103b073f404860ec60df503a68046610620fd8805dc07d410ce08850196802ec02560171006c837ec0dca0c1f065e803be0f9a06ac806cc219c0f9e0cbd039b808540e720e4d044a8307c205500d184428219c06960b9300f9402ee110a032d0376837d40f060c1f05c980c7c064e01f3039980494017500b980098386c00220015084c80db4213608670332819d40cbe0637032e819a40cce0635033d819e40f9e012b0415828b4112a04c3060f83584184607750023819b4214208d70813801f4010a0663018f8266c065a03a3006c842a200270e1b0008800542132036d084d8219c0cee075f0329819540d160711037781d9c1b8a0db7044283fc41af60c1f05c982614065a0987051881afc03e603a1018f81f2c0e6a0905016a81b5c024600b103c880c5c10fe007d05b8830fc20a207688008c00542132036d084d8219c00220013044282614065a00d1008c81b8c0e460647034181be40172081d016d820f401de0f25009080114008602d7018282a34178a085f054482fd415250121825c81b8c0f9e07df0391804840e3e0447069381c6c02520199064a80874044a0f6706658240403aa0ad103658057c1d8d0121825c80b6c030e0131009081c6a026306e303e781f7c02d209ca8090c2b8406fe02db025c8061c1182083d040e81b8c0f9e072304638221402420131038e80b4c05aa0991016480c34062206b30737805d406f30b230365405d60e56071d069381c8c032602db037181f7c0df206830323820240a02016100ba8097c051e051705ac8244c1826029902678155405f70e3100ed40a3e05b6036d047f82d14067a087d043882bfc171d025f83e783204041e0259814883112041f01930640808f400ca0db880bac0b6c06da08670276837741ebe0bce80b0c058402ea0f4480c3c1b8c0f9e07df0391804a4192a0169810e8089419960f470365403be0026088504c2802e415c208c1041e80b6c103a00d1008c81b8c0f9e001103ef81a0c0c8e001503918202410ce036d01968231c2132109b005e81c9c097a04d902718138409ba02d3016a80c5c061a0311007781c7c1a4e0b21038d804a40332016905fa8392c0d660e49072383cb41ebe08ff0395805ce10ae035b01aa82e7a02d3071b039181b8c110a06cb04f6801f419960329056b80874020202c505de8042e1366010b038e403be002600b9041e82214213200d104c2802f410ce036d01968231c02320ae10460812f409c602d3018880c34062e02d5026e8138409b20727040e81b8c0f9e001103ef81be4002a07230117805cc15e6007d036582fd4152602c9007781c6c1c660129054c818c400b900ef835981c9c0dc607df03e781c8c02e6022f0579801f40d96032307128064c10120d270077805a408aa01870796807540e560299071681434091a0999031581532030f06e3039181c9c01de0d27035981f7c0f9e0173011782bcc00fa06cb07248064c0d060647040480db4041e012100c3826641d920bb1077980a3c11220e8b03958014c10ae009905cf4061e06da0867044a833941bb90169839381b8c00fa06cb0391805cc05b60683032380db406060e7901af8225411220ef3042b824f40e5500ef8317804a400ba0a98805cc0344023206e303e7800440fbe06f7034c819140df206830323800540e460809043380db4002608850196826142132109b078e83ae40f060c1f05c9820c40d6600ef0792812e402d200450021800ec008210bf016b82e5c185e013103ca8210408a6071f04e581c6c0326021d01108089401ee0523062f8364403ba07e9003b802e4030b0d6f06af805de0f5a0a4480b4c3c74064e0eb9037181f3c199602fb08234046e192a071a8077c3ae41e3a06e303e781f7c06da00bd0393801f401de0b82808cc03440026088504c280044002a109901b68426c10ce0e1b04bf812ec02320821040f8208c05b60c77041e82b84162e037b01cc80b4c062e011b037681bc40dca06e90094806641532017300f282af41979011b800980464107a0885084c8261415c20399016980c5c07360b17016d8207c1046082101b68426c18ee04bb0433825fc1c3600d10008800540fbe07cf008d805a40e6e0751009483254197a0cc5010e8058417fe0ccb021881d6202d3011b006881f3c002207df000980464107a0885084c8261415c20399016980c5c07360b17016d8207c1046082101b68426c18ee04bb070d8005402ee072f009480664192a0da307b38089400fa0bff05d481b4402d20e9280bbc046c01a207cf000881f7c00260119041e8221421320985057080e6405a60311018680c5c05aa039b058b80b6c103e0823041080db421360c77040e81e04097604b50433825fc1c36032d000a808bc02e60e25065e8392415e60bff06a78192400fa0d7b036682e4417ea0e7901af80d8c072e06b5044a8224409fa0d8f05c48159410ae08db039d80b3c09160550808dc03440f9e0013008c820f4110a109904c282b84073202d3018880c34062e039b01c982c5c05b6081f04118208406da109b063b812ec10ce097f070d800441012032d000a81d840e66074d071282ffc02ee011b063c8368c0536007d068281b54112a0e7880bbc221410ce097f03b082c5c0e9a022f04108322c1af6081f0411831dc0e66064f03e781f7c107a02d5040e812ec096a032d046381d04080609910164836941a0a06bd073780a44171a0765062c8029c06520397004c80d8c1cee090c808cc004c110a0985025d8219c12fe0e1b006880db4065a0011000a84264023206ed0378837ec183e0b93041881ab403e607cd0372804a4192a0225009980156062e00548099c1bb415320ba903748061c030a0b1e808cc004c110a0985025d8219c12fe0e1b006880db4065a0011000a84264213607df03e780464191e0055012f80bdc0266016f06d1801f4010a1059019c405be019601290090804c40dfa0685049581cb2026707cf03ef808bc02e60cbd0579801f40429) (ReplayFast.packedGroup 3 0x243019f00f98280c1a210119844280cb40dda076106fa837f40f9e0b93003e807cc1b46012503994034600aa00b9000980044002a109901b68426c0cea0637032e819a4025601e90415401560026005500098386c00220015084c80db4213608670332819d40c6e065d0334819e4008a00430095820ac09860bb5082c8307c0ce606710330802ec0cc6031f04f580e8c133500bb83e780234204900b980098386c00220015084c80db421360867005c82214130a032d00fa80e8c01a200bb0090804a40de60dfb008c81ba20253001100958005406da086703e7801cc0e6e0215039c83934183e10328039c1f3c0022))
def a11 : List (Nat × Nat) := [(8,0x6002d41520990440200090028), (9,0x3e01920c005a82a413208804202000e0028), (42,0x3e01920c005a82a41320880420200050021), (57,0x3e01e00c005a82a414e099044021010007c03881a00c20540268104050020), (92,0x7c03241800b5054826411008404001f0050020), (93,0xf8078030010007903881a00ae055028010406e02f), (104,0x3e01920c005a82a41320900440210100028), (108,0x1f00f007003301800b805a82a414e08804202000f807103401840b00550280104050020), (119,0xc005701c4080031), (133,0x53019c0cc06401bc0be05c0280134090044), (140,0x7c03c01c00c906002e01520a4048822010808003e81c40d006002480a0040010), (141,0x2e00f006603201000710340184090030), (144,0x34019a0c905c02c01520a4051024812208a04402100fa06102e8130050010), (148,0x3e01e00cc06002d41520a704c822010808003e01c40d006102a0104050020), (153,0x5801c00c005a82a413209604402000fa0790280134080020), (176,0x1f20c805b826412808803081640aa048), (183,0x1980b0051028012208803881840a2010), (185,0x8003fc1dc0ba05b82cc14e09e04e024811407e), (187,0xb881b007803b01800bc04800c), (194,0x2e20a403601900b404201e00d006002f014008803c01c006002800c004), (263,0x3f01a80b503e81c40c205802a8110072035), (300,0xbe83000fa06102080e0060020), (303,0xfc06a030016a07d03881840b0055022010406a020), (327,0x1fe0f907a03a419e0cd06102dc16a0a90510278138099049022810a034), (381,0x16007f83801be08003081700b0020), (444,0xe606402d815c0a9053828810c048)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c304338307c0cc207cb00098221c1962021d011180a6c1a5e0663018f80b9c13d6099b0182830bc08aa02df0338832741a2e019304cc83a34067601308005c4264002a067500088197406da109b0334818dc10560047002a804ac0cca0041001d8010c008a067900bf8130c10ce0c1f033081f2c0f060667032f818d4145a0d61061181dd40eee0013033d8225400160985019682e4c118e031f0193820c40cc603050180830bc011a007d016c80b7c08aa067100e0800841a5e067d03ec82d3c146e0d630518802d4014204e1026e812c401a30d1d000b83304014900a183e5827e4097a0cfd0668822bc045201f900fe8013e13620a288005c4264002a067500088197406da109b0334818dc10560047002a804ac0cca003b0021801140cf2017f02618219c183e066103e581e0c0cce065f031a828b41ac20c2303ba8004c110e004f03388002c1336031f0193820bc0cc6008d003e833f4206a01c1011a808a406660d2f0050833440222000d00fc807f41295004f833d819e40cca036d016e834b4197210310617819cc0106066d01738311c1efe06628005c0cac110e1099033d8197406da109b0334818dc10560047002a800540cea06650021801140022067902618219c183e0667032f818d4145a0d61061181dd40026000b033180b9c185e106900274002e0256067900bf819940cc207cb03c1818d40cce065f0046801f401760cfd081a819cc046a0229019980ba4071e09630068834bc014202cd0005819ba01a3007d004681f2c043a01c104c182ddc0ff20cd68050c01f40256017f03e581f0c0f6a0cb105ec8086404960d3704fe4013e21320015033a800440cf2017f01b68199400860045000982dbc05be02d90443819ec112a0055009580104007604c304338307c0cc207cb03c18199c0cd2065f084d819740c6e063505168358418460775033180b9c13d60e8d022a80d240676013104058311c032200af010c80874043e0223011280ccc027a01410484808d4045207e7005082f641d1607fb05f682dd4013202bd05478013c0fb20d768050c19d40cf2017f0332801140086066304f581154014200d08098c198c110e0877043c819740c6e0675033683144179e0cc10090819bc20da067d0286838aa024302cb04ff403460cc602e70443821e40cea012b033c805fc0f0606350333819740c6e065f03328202c188e019100578087c0446022500ee805040666013d00a680e3c04ae00d10286838c417da042f01b780466081a08568068c19ec0cba0637033a819f40ace0bd705b6819bc1fce0856802ac4264002a067503328010c008a0011033c8130c06da0867060f819840f060013084d819dc110e0985019682e4c063e03270418820d40cc603050180830bc00fa02d9016f819c400aa07df029982c3200ab0671033a819e402fe045503328198c00fa06610046819dc095604b10020800ec008606350333819a40cbe067b044a8234c00aa0021033e8005c0ab2025b068e809d404d602710660834bc027a013f00ee81f64016a07e706b74008600fa008d00bf81f2c048e025d01348099404d6026d07d7834bc0666015d03da8357400ae00590010802e60412000c8038c19ec112a0671033c8198c00fa067500bf818d4032200af00528005c09ee0237033e80d3c048e025d013a809a412120faf0038806d403620d5d002f835d2014b08f7012d401560cc606770443819e402fe0669032e818dc023a012d00e58048c0cde066d0553819f4048e08f5059f8097407ae03db015d809a40846042702438123c076202b100388215c1716094f040d80d0409d604e68023c4264002a06750008819e402fe04c3033280db410ce065d084d819a40c6e082b060f819840f960055033b804ac008e0e4904f08368c043a0225013b801f41956092f0331802640ce2031f05f680b74065a0e8b0624808cc04c50047884c800540cea0011032e80db421360669031b820ac00aa06770095819e402fe04c303328219c183e066103e581e0c0cce065f031a828b41ac20c2303ba8004c0cf608950023819b4206208d703388326c204e007d00428198c063e02e7074280cec1336032d064e821dc18a20cc105e780754044a01e305bb80ccc0406066f01c683f9a00ab1099000a819d40022067900bf8130c0cca036d04338307c0cc207cb0333819a40cbe109b032e818dc0c6a0a2d06b08308c0eea088704c280cb4096204ab018f820c4106a066300468326400fa067d0052809ac20ca0c4b012e819cc0496024f000b808bc1782067103f9810ec18760b8a800bc19a40cf60895027b8424a00270011000a8426406da109b00098274408a208770442819940cea0637032e819a4002e082b016d832b4174a0671002a801fe008a0043057540156110a02db031b819a40cba036d084d831dc0cda067500c8805c41c36067704058199c0cbe0635051683584184607750621804ac1106066103e281144197a092502618089403ca029901098246c040207c1033e8337c16ca0a14800bc4264002a001304e8822140cea066502288260406da0831000b8011400860300800bc004c13a20885084c8220c0cc2066504c080c7c0cc6008d0192820c4064e0e1b033b80044002a0675009581f1408a204b701b68426c207e00170844832ac0ce2001d80f0824ba002f08850334819740cea08790228812dc06da0867033d830f415ee04ed066f840e40fe204a9064b814841982107501b9811e200270e1b0008800542132036d084d8004c1042081f041180b6c18ee00550332819d40cee0679000b819b40f9e012b033d8202c1306021d0112805b4008a0043000e80bfc07460984802ac22141d020ae08009c386c0022001501b68219c21320013002a802e4101200d1044282614065a01f501d180e840232012b009083bbc0de20dfb0845805fc183e0b93041881ba40d5a02d5016e82c7c0f9a087b003f837b202430119009582214154a032d084d81f3c0fbe09cb017b80874044a017f06108332c175201d50563804840429) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66501b68219c0cba109b0334818dc10560c1f033081f2c0cce065f031a828b41ac20c2303ba800540cea0011033c8130c02fe004700228010c00aa000b03ef80284065a031f0193820c40cc60c2f0046801f40a4601c103384028621320665000581f7c0cba036d084d819a40c6e082b00238015410120015033a80044025600430022819e402fe) (ReplayFast.packedGroup 0 0x55806482fb41fae0ade8023c21dc10f20677033a832f403aa0e4503364002e2132))))
def a12 : List (Nat × Nat) := [(5,0x1f00c005a82a41320900440210100028), (9,0x64830016a0a904c8220100028), (11,0x1fe0f1073039016a0a204801f00ea010), (14,0x14107002000fa06102a8140092020), (16,0xf806b83201800b6057025811c08804001fc0f206803081540a0049021010406e02f014009804401e00c0040014006), (35,0xb003f41e00e0064031016209004001a00b005502800c0040010), (39,0x1c5c1e40ea07301c80d4066), (42,0xfe07b03001700b705702a414c09904b022010e057024811c07c036), (56,0x7c03c41cc0e407003501700b605a829014409604802000f8068028013409204101f009803c01c00c0050020006), (63,0xf906c02d41320880428184082021), (82,0x7c035010007903a01a00b805802a8110070014), (92,0x21c08e03f81bc05e01e008003c014006), (104,0x10007f83f41f00f107603981c80d406102f016a0a204802000f807903401840b005502200e0028010), (140,0x6b834c17409e04e0248114053), (144,0x35c19e0b7053027c110087)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4305b780c1409ea0f4e8023c219c06da088701968261411a6109903318011c0cca0bf5033081f2c00160895033c8379c002a06750008805fc098602db031b8004c21360c9b01a880d6406b6035500c58021404b60af3055b809d40cda01d504218330411020e0505368302203170663043380db4110e032d01918261411a60bf5033081f2c112a067906f38130c05b60781031a8199c0cd2065d031b8197c0cea109b00e5819b410860881061283b8c14da01e9004b8062a03d30cc3033e4072e02fe00af054c806c603c6013e80c5c05fc0f0200b7052f804fc0f6201e301368038c1c6e01d680c3c42640cf60047033282fd40cc207cb01b68002c112a067906f3800540cea001100bf8130c05b6081d00098219c030e0985019683ecc118e0c9b06f78011400860ee680c3c19dc0cca07cb033d819d40cf2017f03c0818d40cce065f043c82e94016e016d081380214027e021f00f1809b400aa0b7700eb8098c012e0099010283a2c0cfa0175871882e1202db0045002182dec02d3041905b7404fe1872060b006b40156043e00e507978260a008f1099033282fd40cc207cb01b68219c001602db06df800540cea0011033c805fc09860669031b8004c2136011d0095804b40246066f033b819b4110e08d306938210c130a0b0305c5829b411920dd9027283824193600450006c010c16dd000b884c818d40cce0669032e818dc0cbe0015033a819940026001101b68426c10ce082b03c18307c0cc207cb000583c940cee012b002382614065a0b9300fa80c7c064e0831041a8198c011a005503ef8272c043a021f011180894199609bf0022800ec00820917018280c041a6a0673016f8060c0ce202af000682e1c0666019304a3808140cde014d07188050416fe00618057819b200ab1099032e80db421360669031b820ac10ce0047019680c7c0cc6083101938002c130a04b30256800540cea00110792819dc02560665060f819840f9607830009819ec112a04ed002a819c405ba04470667841ac060e0b1f03ed801dc0cda09db002280604150e0978802ac42640cf604ed044a819dc03ea06750095819940cc207cb031a8199c0cd2065d031b8197c21360171002a8011400860917018280c040ce602df028d80abc184e0c3d066081f2411ae021103368087c0446022500578242406660c2f0488401560cee0665033081f2c0cea0cbd08218372c0cda01d50822819f2008f1099000a819d40022000b0792819dc0256066501b68219c0cba109b0334818dc10560c1f033081f2c0f060667032f818d4145a0d61061181dd4002608750023812e4098601ef00f58266c063e03270418820bc064a0663004680154101207df0844819c402e20193000e801140086003b00208245c060a0673016f80abc12ba000d00fc82dd404560137009f80a5c028e07f5014382d640a460557003b80184069d000d833a81984032606770404825040c6a094d0109806bc04320053002b800340f5a0d728030c064c02e2012b00fc8081416ea022b009b80184027e093f01a18079c111209470062c38c40a9d001d800e832aa00ab065d0334818dc10560831043a821e40cee012b0332819840f96067b0276801540ce202dd022380c1c19760045081f401560cc206650046819740cd206370415820d4105e0677009580314008600550088c17f4199d00c5833081994011a065d0334818dc105608350417820c40cee012b03e580314008a00550064c111c15a100c5833d813b4106206770334819740c6e09170182819cc05b2103d0157401560cf604ed033b819840cd2066506e58334c0cfa0203010282bdc1ea20c3d0337815241e6204a88023c21d421320015033a8004400160f25033b804ac0cca036d04338197421360669031b820ac183e066103e58011c0fbe09cb010e801540ce20ccf0062801dc0a4500c5833281f2c06da06630054826fc1a7d0055884c8002c1e4a0677000a819d40022012b033280db410ce065d084d819a40c6e082b060f819840f96004704e580a6c044a0223010f808740fbe0809043a81e0c0cce065f031a828b41ac20c2303ba8004c02e2019304978251c13920b590022800ec00820333069a80154011a0523003b8274c069e02df048b819cc035e014d0062804fc0282023b0115802d416ea0d6f03d781e6c00be027b05234015621320011032f8199c002a067500b88004c0cba036d084d819a40c6e082b03c1818d400160f25033b804ac0cca0867060f819840f96004704e58087c044a019304e480ccc125e00450437821e40cc6031f017383d8c13d60d4104cd80154060a0b8f0289819cc1cc602d905f680324170e036f04b1839c40cdd0047843a8426400160f25033b8199406da0867032e8426c0cd2063704158307c0cc207cb000a819d40cf6004703388333c0fb601110331841ac00ee066d00afc336c0a450111884c819ec002a067500088002c1e4a0677009580db410ce065d084d819a40c6e082b060f819840cca031f069f841c40086008101844011e00161099033d813b410ea0879000a819d400220f25033b804ac06da0867032e8426c0cd2063704158307c0cc20665002380b74088e0ccf01a9817f400c60d3f05a0824fc0cc6004504d284102008f1099000a819d4002201710005819ec09da0875043c83c940cee012b033280db410ce065d084d819a40c6e082b060f819840f96004704cd80c7c064e0831041780c94106a066300888011400860305018080b640882067301578155c187a0a75072882b3c0fe204a9052b80efc077a018b00984057618d2093a8098c19bc092603dc8088c21d410f206770332819840f96067506e58410c1eba067c8023c4264002a06750008805c40cf6000b0792819dc0256066501b68219c0cba109b0334818dc10560c1f033081f2c0f06063503338197c0026032b064e841c40cfa020105bb8087c044a02b900238011400860333002a80284122e06728050c06d4168500558332819840cfa0097033180b9c1a8209eb03398144c00a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f50439814f4065204d507e4407a60cf608d3033c8199400fa08950334819d41f56096f033e8024c156a05590548834740a9e0cc1017d4062e0cea067900bf80b6c0cca036d033b81f3c02560fad0623801140086066d069382dba030f1099033d82254002a06750008819e402fe000b016d819940026036d04338198c030e088701968011c008a) (ReplayFast.packedGroup 1 0x30f01870833801f404ee02750134809ac03160887046982614065a04b102558267c03d200450021805b4151a02ff05e582dbc060a0a850339810540c3e))))
def a13 : List (Nat × Nat) := [(5,0xc005a82a41320900440210100028), (6,0xf807003501900b805002641280880308160082021), (14,0x70030010007d03081540a004902080f8060020), (35,0x1fa0f8078830016a0a904c824011008002a80d8050020), (42,0xa483c018008003c81c40a004902080f8060020), (48,0x19809002a812408a010), (80,0x17e07f02000fe06e030815c082037), (98,0x8003fc1f40ee05f01f80c205f), (100,0x3e41aa0b504c8258110018), (136,0x7c83541780b505202640aa019), (152,0xff068032818c09f048023809c010), (159,0x52019008803401600a0049022010805002200c0040014004), (174,0x78038010007103701a00c205c02b81540a004f), (175,0xf006002000e2068030813408203c01c00dc06002f), (180,0xf807003641900c505c028013209404401600aa018), (182,0x1f00e0064031417009904a022010a06102c0154082021), (186,0x7f83f41ec0ee05f01f80c205f), (195,0xfd07c03801900c005e02e016a0a90520288132094049024011008604282000f807903401840b00550248104050010), (216,0x58419008803401600a0049022010805002200c0040014004), (229,0x38019008804001e40d006102a814009a04902100a004402000c0040014004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x130008800542132036d084d8219c0cca0675032f818dc0cba06690333818d400160781040e80b6c008e0f25033b81f3c02560091033180124101201eb00228010c00820917057580c141a6a067305378060c15160671042682f1c10c6019305068282c14720a3706b182e44018e01a9025c826141336099305d28267c1be20661019482504115a0c0f033782dfc1f8d01a9833b81e040c6a0667032f8272c043e013f047e802dc035101eb884c81994009207df00488198c002a067500088011c1e4a0677009581f3c0cd2065d031b80db421360ccb010e8078413c20b7d0497812e40ce2099b04c98111c09e2099f0330832ec074d0049884c802440cc60015033a80044008e0f25033b804ac001602db0334819740c6e066501b68426c10ce067b044a82b9409da07db003b80d4c00c6093f0024807ac0972098504cd8264c10f2099f033082694074d004981b68426c05b60867033d8225409da0353032e82b9400c6093f033183c940cee07cf040e81e040c6a06670334818dc0cbe067500228010c00820917057580c141a6a0673054582144109e084d05e380d0c141a08b304578282c14720a3706b182e4400920985028d8150c214a08d70695401260cf606770334821e411060c3d033080124055d01eb833d822540cea06770095819940f9e0ccb010e832540422066d03e48349c0a7e06710660805c412f10091884c8011c1e4a0677000580b6c0cce0669032f80db42136065d031b818d4145a0d61061181dd4002a067503328004410ce0bf507ac802440fbe0809011d812e4098601ef00f58261413360bdd05d283cf40ce2017100c982d9c016e024300228010c122e0305033980d6406a604ef027482d64144e029704d8804de026e01428121c20240fbe012b03e780b6c06da0f5507ab408ee0122109905fa81984002a067500088011c1e4a06770095819940f9e000b016d81e040c6a0667032f8004c10ce09cb010f808ec008a00430575834d403060671013c804fa04770677033a804ac0cca07cf04e58089405b6036d04338061c1e5a092f033e819c41a4e0d43033683d240332003500ea8315c0317016703394024621320bf50330800540cea0011002383c940cee012b000580b6c0cd2065d031b819940026036d0433819ec112a04ed01a98062c012204b902618266c0646035b06e583d440cf9018b81b680b6c10ce04ed07af8225406a600450021834d415d60305017180d641336032d02598146c174a0ca305e783f1a0123000b0023842640cf60ae5016d8219c06da04ed044a80d4c00c60bf5033083d64002a0675000883c940cee012b033281f3c0cd2065d031b8426c1e82067d0838840841e8605570280819b409660d3b065e83ccc0ce10047800580b6c0f021099031a8199c0cba065f000a819d40cca0013000880db410ce06790261805fc012207df0023801f403160045002180c1416de0a8d0693819cc0cda0c4b00918066404ea02690135809b403ba0d2f009f806d4036606610590819f40cde088305fa8134410e6032d04cf83f22031706790332801f40fbe067500bf80db410ce0c99033e8062c030e108b00f08079404ea0671005184194196a0d270689819b410f601990115c2c841579018b833c8062c110e066503ef805fc023a012b00968048c0cde066d05538349c0ce20193011782c3415e60223814e8084e0f7a099880c5c19940cee07cf00958368a008f10990332802440fbe0015033a800440cf2017f02618002c05b60781031a8199c0cbe001301b68219c0cc6018b044380cb4008e0045002180c1416de0359069382c440cda012304078066403f20287014e80a4c04b6013f004182c8410f60b1480fcc225409ea03528023c42640cca066305fa819840f96009103ef800540cea0011033c805fc0986000b016d81e040c6a0667032f8004c06da086707248011c0ce20d2703368048c03320ba90723825e403c60927004282c84027d00478048842640cca066305fa819840f960011033c8130c002a067500bf8392410ce036d00098002c03160887019680c8c0b1609850258816440b2e05d1016d81e040c6a06670334819740c6e065f02f88426c0b1a092d01178011c1c4a0ef302f6819f403f2018700e58078c0cda013f042182de4184901f982c2817ac0bb6059502c3838440cea067900bf8171c0bca02db02bf819a40cba063702d5815d40b9e036d02cd815ec0b42011d0095804b4024605b503378175c0b7605b103368131c1a4e084302ea8170416de0b5506128224c016e031b02d180b8c06de0493042e839540b060bff02cf817340af203d9022a80ecc0852042501c5810ac0b5a05e102de829a203170bf5033081f2c0cea067900bf8130c05b60781031a8199c0cbe036d0433819dc0256080904e58087c044a018700228010c060a0b6f009f80e0416420ba5043d8098406590187833a805fc125e0ba901724024621320015033a800440cf2017f02618002c05b6065d033280db421360867033d82254030e0671065c813d40106035300318062c0cc6093f00fc8221c11a6032d052c8267c0ab2067d0048807f6048e09b5012e407e62132018b0331800540cea001100058061c0ce20d2703368048c0cca0679033d832e40106017f026180b6c0f02001301b6819dc0c1e07cf04058011400860bd90546807d6049a067280c5c42640cca0679033d8061c0ce20cb9004181f6c09ea0895000a819d40022017f02618002c05b6066703348197c06da109b032e818dc0c6a0a2d06b08308c0eea086705fa836fc0cc207cb00c58221c130a04b1025582e2c212607f3033e8025c151e026b012d82e0403d30243066c4062e2132066505fa819840f960015033a800440016018703388349c0cda0123016d8219c06da067b044a813d406a6067900bf8130c0f02063503338197c00260677064a8183c043e00450021830bc027e0359005982e9406590187884c819ec112a0015033a800440cf2017f02618002c05b6081d032e819940026036d084d8219c030d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbcf002c81504012e009182ac81d92008f0763044a8234c159607b1035e82b84107a081d034481944080e02d3016a82e24061a031101678215c008e04f50024c11740a7d004783ce81af40f9607630469822540ec2070d03a683f1c02f20de7005b8117c078e05410079815640eca0097002c80994028a0bfd00a181d5c081a004582438115a0017) (ReplayFast.packedGroup 0 0x1c70689032881c340e9a0fc700bc82d2c07f21083018682e2401c6))))
def a14 : List (Nat × Nat) := [(5,0x6002d41520990480220100028), (34,0x7d03701b60d7069033c19405a), (35,0x1f40f807883901c00ca06402e81700b505802b8132091044021410007c03401800a20490208098020007), (36,0x7e83e81e80ec06d835417807c), (72,0x2020fd07883800fc060), (113,0xfd07d03c41d80e407003501900c505e02e816a0b005702a4132091046022010a07c03c81a00c0050024810406002f0150098020007), (155,0x15406a01d00e605c02c015c0aa044), (195,0x2c00e005a82a412008804282000fa0790280124040010), (197,0x1ac0900308164092010), (244,0x1c0c0fe07903b81d40d4035), (250,0x1ac09003c81dc06e010), (252,0x3f41aa0b805a82c8148094), (254,0x7c02d810007f03c81a00b003e01c00dc064026), (265,0xbe03f00fa07902e0154082031), (273,0xbc83f00fa07902e0154082031), (277,0xa603541980a404c823011008502e014009a031)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3df006680e4405d6058301b582ffc013205470215816740bda023582e1815b20453082304428261409620ae107e382d2c0622030d012b80dfc11aa03f9041e80b6c103a0781040f820840052086701b680cb4118e109b058180cc402aa0dbf009c82e2c0cae0c8d03a883b8410da08cd06bd82f3c172203c70103c048c124a01bf80f1830e202ab0edf076d835ea0273017f01b68426c103e082304428261409620ae107e382354107a0b03012b8219c065a0331053681ec4112a0b4b018880c3406fe03f9016d81e04104200290191836fc1716086d04668215c179e053f01e381504199a012302ac804e414320703032581a7c0d720755050881f2c012e0a2305b5835ec17220b890700830e20273012303ce805fc0f02036d00c882a64156e01e300f3809d4010a0e7906538037c18720143013181154000a07e300aa8205c081a013906ad4050601c6004700088002c110a098500148219c06da032d00098005421320f03007c809e404c20317002182d2c042a02b106fb803c405ba01f901ac830ba01e30ee903e58219c06da0885019680c8c21360b5f0469822541c5e082b044d82264113a0641034b8404402460b4b00bf826140052070505b780644015e02d9016f8033c047202350114808dc069e0a5701ac80d6c0ab204df0180839f405a60455004b81e5401d6090900ef8078c03ca01e7006f826cc01ea014103dc820140fd6015506ad8015c040e0a4a8075c2264113a01b500df810ba019f00af00c88048c02fe013d00f3809c40292014b00ee8098c027e00df061c826cc0fd207fb03c880564020e00f500678201401e200ea8158c048c169608d3044a805fc10ce036d044280cb4130a078305c980c7c106202d70482818ec0d2606c7061780c14107e03ef026f81b4405be06cf00d180644015e0ccd009e8079c0292014b00ee82ccc0665026181b6809e4008e001104338002c110a032d0781805fc01f2098500148005404c20897044e81ac40f9602b1016e832e409ea0c9b06508107c03c20cc1023780754024602148158c0db404f20261035881f2c2132109b04338002c110a032d04c28231c10520319032081a5c0f0a00e3007c8234c112a0047000883c0c02fe00290009800540e0a0c9b013d80854024601910492802bc16e201e100f18079403ce008506538072c14b60787077d808e401ea02d903e18295c014e0559004b839f204f70705035881f2c113608b7044b8234c112a0e2f00bf80fe410820ec301e482204024600af03d88256c06a20e21016f83baa04c3036d013c8219c00160885007180cb401f208d3044a838bc008e00110781805fc130a04b100148231c00260015084c8426c04c202dd065c813d403f20f1b04248018c1726031f049f8095c0d56053f02a1808540f960123071a409e610ce0bf5060f837da04c30867044280cb401f208d3044a838bc1e06017f012182e4c063e063b034981b1c0da206ab03e58095c042a012300c88249416e200af00f08078c03ca01e700428329c027e0a5b03c3808e401ea109303e1833b40db9025781fc82d5a0487082b06f983ba41216023b83e58326a01c7004700088002c110a098500148219c06da032d04638004c002a1099084d827e4097a08b1045e82304117e0ae10781803e4112a00e3071783c6c062e0043060f82e4c063e0831016b82414185e06ab036b81e541082012d036881f2c042a0219805780644192a018d84058324201f30df9018f81b6a01c7017f043382214065a0895071783c6c183e031f019381aac0dae07cb00958372c0dba0a75066080754044a01e106238084418b2021503dc80d3c108210548023c219c06da000b044280cb4130a00130008800542132109b032881a240ec60895002380c5c01c600f902588234c1696073300c680b6c107a0acb07f680b5c0f620cb900fc80cc400c6035d05b140636002a0763044a8011c2132001100098002c062e00e3007c8234c0d12070b038681a8c06da109b050e8308c1af60651032782214130a0029043380cb410560a31060f82e4c063e0831035e8241409be018d016e832e403f20e4f052c40636120a04df044280b5c107e0b4b0399802c40ec608d30344819440c9e0a2d06be822540ec20a1d038681c2c0d46036d03a6805e403460e0d00c64068e177601a5052b4063611a6007d044a8333409d61065005282e2c04d601a300c6806940a460a3302a081f6418f607990483403e6002a0761003e8002c062e0689038581c340d46109901b68426c143a0c2306bd819440c9e0a2d06be80044110a098500148219c065a08c70009812f40ebe08c1045f81f3c15c20f1b05188307c17260327035e80b5c120a008d00f581e541082083f009780864043a022103998148c0162080b03da81f740fb200f9007a80164146607e503d1831ea01c70763044a81c34110a098500148219c06da032d084d837f40daa02db041e82b841b8e0dbf01698230411a60b4b05c58137c15960fc7046582962008f0015034481c2c0e1a06a3084c80db421360a1d0611835ec0ec6089503b0819440c9e0011000582214130a0029043380cb4118e00130071808ec1bea0a2f057080134118204bd04698414c15960c9903b282a44212605590666813d409d60541083281d341f8e0b8b01368420c077a086b04368011a0477001503b08038c00fa0763044a81c340022000b0442826140052086701b680cb4118e1099084d8307c1726031f0193820c40d7a008d04b780874015a026b082781d9403d604b108498333409ea106500f7c05e40e9901eb83e581d7c188e0733042080b54025e03e700d4c2ddc028b020303a04038e002a0689038581c340d46109901b68426c143a0c2306bd81d8c112a076103288193c0022000b0442826140052086701968004c1bfa06d503c080b6c107a0ae105fa8371c06460dbf05c8823040d7a08d305c581f2c15960a6d043682334008e00e30590832e41e1a0c390079c0394194100e383b182254110a08d3056581ec40d7a07cb0570820f401c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe3d02dd817040b0e02db02bf8165c0bd205d102f2816ac0aea05cf02f88166c0b420347011c8176c09fa0af3046c802140bc2058501308139407a204c70266816a40bde077102e98025c1a2a059d015cc170c0ad5026182c2817840b9a05b502d7838440b7602db02bf8208c103a059702f2816ac0aea05cf02f880db40b3605a1026a815a40baa) (ReplayFast.packedGroup 0 0x130c16bc06da076d025881d4c0f960c9b071f81f1c0b2a05c7036d838440e2e))))
def a15 : List (Nat × Nat) := [(35,0x3e01800b5054826411008003e0180082028), (103,0x3e01c00d406603281900c604402000f207403401840aa04d024810805002200c005002000a), (113,0x7c03c01800b5054826411008003e010406c028), (117,0x3d81ae0c304b01fc0c205f), (120,0x1fa0f807883801a80c805b82d415c0a90500264122088043021010007c03c818409a04902080a0030010), (121,0xa4830010007902080d4060020), (124,0x1f80a905382100f8036), (156,0x1fa0f807883801a80c805b82d4152099048822010a08003e01e40c204902080a0040010), (160,0x7c030016a0a904c822010808003e010406c028), (162,0x1c00ce03881bc0c002f), (170,0xe606102d815c0a9053828813c09c049022810c036), (198,0xb883300e205c028013408800c), (209,0x10007e83d01d80e006a03301780a004e024411c08803e015409a010), (212,0x2e00f0070033810007103401800a002f), (223,0xb083200d00580280124088007), (245,0x5c01e00e0058024411c08804001e40d0060024810405e010), (247,0x1c00d403c81800b2049), (259,0x70032010006803081600aa04d0248110040007), (268,0x78033010007103401840aa050026812406000c), (276,0xfd07c03c41c00d406402d4152099048822010a08003e018409204101b00a0040010), (282,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d40e9074039c1cc0e507203881c00df06e036c1b40d906b83501a60d0066032c1940c80638310056), (285,0x3e018008003c81a00b005502080d405e020), (289,0x3e01a80c206002f01700b5057029014408a04302101000790340160082020), (299,0x3c419a0b00488238110010), (304,0x3f41f00ef07703a41ce0e6071035c1a80d3064031c0fc07c03d41e20ec07483981c00de06a034019e0ca064030016a0b0054826411e08804282000f8070034016009c04902080d805e020), (316,0x5c02d415e0a9044021006c028), (317,0x3f41e20e006a03341860c005c02dc16a0b0057029014409904882000f20610248104068020), (344,0x1fa0f1070032016a0a9050026412208804382000f8079034018409a04901b00a0030010), (348,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301940c80638310056)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x657035381c4c1cfe0751039b81e0c1726083100b880644015e02d7048280c140f2a083f01f78137c05be074500d1813dc027a01e700a48052c121203330083803ea0657000b013d80c5c06da0047002182d7c00e6109905a58221401960985043380cb4118e00130008800542136032b0726820ac01e203188195c011c04f60043000580c5c002a036d00098004402fe0b6f016f80b6401c6007d00398234c112a1099043380bfc1696003b0442826140962002901968231c21360783041482e4c063e0327041882414060203ef026f811540656031b034d819240df606b5039680084011a0265039d84194047210928195c01f4112a06b900ff81cf404ca1065012e813dc048e109303aa409960f9602650135834bc064b07b5068f4003e001e0058818dc05fc03460191005780c26199a00a4817fc2d2c110a040700918241417260e4c813dc01cc01c6004700088002c110a098500148004c002a109901b68426c10ce027b032d81a3c0e320717032c83dac1bc6076d06fc835ec02fe007d060f82e4c0d860257004681ce412de01230058809ac01ca0b71006b8312c0ea60c8307f781d6a04f7007300718011c0022000b0442826140052086701b680cb4002a1099084d8225411a6027b05fa8307c1cfe017f003e832641cfa0559017b83934040a0b7106f980b74197201f9052c821241c9d02f784208095c05d303310440409ee00e608d3044a8038c008e0011000582214130a0029043380db4065a0015084c8426c04f602dd065c813d403f207db003b8212400c6035d049f841ac14b2053f02ac833041556096f00f080b941cfe06c1039b820c40f96012304bc8272405cf0183058f40b9602fe0c9901028075204f7086700058221400e608d3044a838bc01c600470008800542132036d084d809ec0d1a0715032b81a9c0e260a09073f81d440d820c4305c981f2c0eea0257061181cdc1af6012300c8802bc124a0a3100f0807940f2202e3866580b360f8600f4813dc01cc01c6004700088002c110a098500148005402fe007d064c804a4040a027b038282dc40df9027b80088002c008e0073044282614005200e300bf8326402520205003e8219c11a608950717812c406da032d0463800542132109b0121809ec16e210510165c1f2c0d71027b864c801f40d6a073b00468424c12de0ccd0114c09ac20c90205808e804ac0246072d057181cea0253001100bf8219c001608850469822541c5e0985001480db4065a08c7000a842642136025705c9837cc1dd2024303e580c641936027a8039c038c008e0011000582214130a0029043380db4065a08c70009800542132109b025e822bc116208bd045f801cc062e0043001d8010401960b5f04158307c1726031f0418820d4028202d7048280c04185e0305043d81e541082083f00968102403060455016f806340252071706f181da40ea6073900588311c0407080b00c883242031b076703a8808640e6d013b840580644015e0c908094c2414025a0141003e804a40e6a069b050b819240df6072f035a83ddc14460a2d004681cec1afa0cfd053a8394414660237023c830cc069e0855002fc017c06850129803e82414025a0141009481d3c0d720f7706238202c0eaa027705ec829d4091a0c4b01278330408f208a10217404a600fa0905009680644015e01a300528159c046e0a7501a7811e40f3a085501a181e9c00be00d900c68311a01b3070f032982f84145a0775079f835f200e700e30023800440016088504c2800a410ce036d01968005401b2007303b6837e40ed2017f003e8307c17260327041a81f3c02561043070f81b0c1eda01d700ea802341c62013b0669804a4040a020300cbc2dfc0e8d0073806c8002c110a09850008800a410ce036d01968231c002604bd045f822f4116200e30023800542132109b044a840c41c5e0f1b01648307c0452014103b381cdc208609250039403660016088504c2800440052086701b680cb4118e0013025e82304117a00e30023800540596076d06fc81da40ea6017f060f80c9c0f9e012b0821832f401b206c300ea82104011a01970669824dc040607468165c002c110a09850008800a410ce036d01968231c002604bd045f822f4116200e30023800542132109b044a838bc1e360c1f0193805040452076703a881b040256104306e5805c403aa0e5103b7408a606da0867060f805040016088505c982254130a0011001480cb4118e0013025e822fc117a09f900718011c002a1099084d805fc00fa0229042080b2420a2102b05b881cd20593012b009181cd20453017f044a838bc110202d503d8829b4025a095b029f838840a85014183e782cc201c70047000582214130a001300088426406da109b0071812c402820821040f82074104602db041e82b8404520317002182d2c05ae030507e382f1410be026103a381c5c1c7a06db000482fd4059d022980058050415c2083d04118207c104200e3002380044110a098500148219c06da032d0009800542132109b01148349c16420261050a81c5c0d520659071e81db40db607390621828b402fe0bf5009181dd41afa06c3061c81f2c03c6026d007280754186a0ca100cd80aec0f8e0893074b40aee06da093106898105c1cf2025a8130c20f405b6081f041082214130a036d084d8219c112a08d30581832e409ea01f900318223404c20a6d05fa824fa04c308d3052c814fc09be045d02388319405a5022980058050415c2083d041182074103e082104428261401c604b10023800440052086701b680cb4118e0013000a842642136057b02c683f1c169603f9046a80dfc04ae030d01888168c04520717071e81db40db6075300bf82fd40646059103618162c0f960b89064d815dc059e0e3f04488215c075e0261061c8078c153201d500cb80f1a04c303af01b681db40962017f03a981f2c19360e3f036d8235405b60823008e804ac024605b101e3831bc08c208a504508172c0bce05bd0130823fc067a0b8b026282f6a04c305cd02eb816d404c1) (ReplayFast.packedGroup 2 0xaf016c80b7c014a0239052b8156409be0e7d04828091c058a025d074c809d403720908807dc002c04f6031701b68011c00860b5f084c82214019600e304c28219c065a08c7084d803ec05ba01f9061780d74106203190415403ee00e608d3044a8426410ce036d00088002c008e027b018b80bfc169600430442826140052032d0009800540656))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe304c2800a400260015084d803ec17ea0c1f073f820ac00fa08b9008380b74197201f9061782a3400c60967048c4041e1cfe017f05a58393411a6089506f982dbc0322) (ReplayFast.packedGroup 0 0x1f7004305af822140196))))
def a16 : List (Nat × Nat) := [(7,0x12e05701bc09e03e01800bc054026), (47,0x7902e816c0b30510248076037), (57,0x7c03c01800b5054826411008404001f0082028), (108,0x78030814409c04902280e005a01d008803c01c), (113,0x3e01800b5054826411008003e010406c028), (125,0x1fa0f807883001700b50548290140099048822010808003e01840a004902080a0042010), (131,0x1fa0f807883a41c00d406402e016a0af0500264122088043021010007c03401840a004901c00dc030010), (148,0x1fa0f8078835019a0c005a82b815209904402101000790308104050020), (157,0x17106601c40c2055028013409200c), (160,0x7802b8082031), (198,0x7c03c01a80cc04001e00d0061028012406000c), (203,0x7e03b81bc0cd06302380f804e), (257,0x17106601c40c2055028013408800c), (258,0x7e83c419809103f01840a2049), (276,0xa083e010007903a01a00b0037), (304,0x7e83c41aa0b5054826412208804281f0050010), (306,0x5e41800ae03c818409e04101f00dc05e026), (317,0x7c030016a0a904c822010808003e0104050020), (349,0x17807c035418a0bc05b82d41520a704c82141000790340160082034), (356,0xf006601840a2049), (357,0xd40570150082031), (358,0xa603300b8050026811007a00c), (369,0x298140066030010005c028013408804101b80c004000c), (370,0x16007e83e01e20e0066030012208003c81a00c205c024810406e020), (371,0x1aa0b5054826412c0880308164092018), (372,0x7602f01600af053829011e08c), (379,0x3c41d80cd05e02c015e0a70520244110010), (383,0xf105c02a41480a004882201080610288124050010), (388,0xfd07c03d41a808003c81a00b805802a8110070014), (397,0x8003f41f00ec07003501980bc050027012208e04402000f807903401840aa04d02480e0028010), (402,0x9702b809e03e01e80c005e026)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd2d0291842540ead000d844a800840022000b0442826140052086701b680cb400260015084c8024c183e027906fa839fc1be6007d00bf8064c045e09d9013b809d404e20195046980bdc1c9a02e5080d80c5c0019019586db804a60f9e0cb28049c225400420011000582214130a0029043380db4065a0013000a842642136004d0469838bc0126068d038a81d840cae06a70389828241cfe0f0303a881b041886078305c980c9c02e207cb004681dd404ae0c23039b835ec02460a31000e81e44062e004301ce8241403ca00ff008180fbc128e033303a280436021a010f80878014a01270867000582214112a004d0469838bc0042001104c2800a406da032d0009800542132004700bf8024c015e007d009480c5c00860b6f016f8064416be014b06f94064605fe007d04e7805fc0fbe088501968209c0f060b93018f80c9c05ae090503ca80fbc0296064b034f81ae403fe072f039e81f2c1706080f00cc8099402021065012e803d401ee024b00588039e01ce0d6480a5c05fc0326022f007180294027300b50714404a602fe07df064c80814211606b9083e81f2c03c20b828057c0044002a086701b68002c110a032d04c2800a40042004700bf8004c2132109b010a802bc20220df30117804a4062e004305b782d7c05be082b034b819041132089b0067404a61dd207cb06f98404402fe0243034b81904025100af801080664101e00110091805fc0016088504c2800a410ce036d01968004c002a109905c980c7c0c760693036381aac0da207cb0117802bc02520317002180b5c16de0795048e8406a0253022f0091824bc1e0e01e500e581e44212d0093800a8004410ce036d000582214065a0985001480084008e08950026842641696031700944013600420011000582214130a0029043380db4065a08c70009800542132109b04fc812f4028208b1045e822fc1c5e0f1b05c980c7c009a076103b381b640d82012b05be80234043a0cab018b80b5c0f2a084100c6401360282088501b68219c008e017f0026801f400f2084101648024c062e004305b780b7c01f6019306848038c0e6900fb80a081f7c0e9e06b905be80874170500e3811780276015e00a48049c1f7c06da086705798368c1f19007987178220405ae07b1018b8256c00e70e4901a74013602fe0885036b81b4402560b7d0684808940106092f04e280c5c093602d7042080852008f07df06fe81d340d7a007d06748148a00430011000582214130a0029043380db4065a08c70009800542132109b001081b840c7e063d033f81bb40de606f1044a805fc008e081d016d820f415c208c1025e8234c04c20b03037483f1c016e0b4b01fc80bdc062e030d03568355c1af60a2f05c680ca41b7e0b8b043682334179e03c70091806fc15310047800a800840dda00110378805fc0de60895033f81b840016088504c2800a410ce036d01968231c00261099084d83bbc1bf60c1f05c980c7c064e0831041a81ab4008e02dd065c813d403f2106b003c8018c0dca093f0026812c4212606f5004e807f2009b06ed009181bc402fe06f3025e81bbc117a07cd064a8202c1eee053f0112809dc17b206f50660807741896024f071882fa40dd500478379822540de206ed03708221406da086703748011c096208d3012b81b9402460191002682a6412120317016b8241410e6083f01f78137c09ae06e700d1806e409d606f505c582a441a3a07f3077b401360dd206ed04428219c06da0047012b81b94032200af009181bcc11a604b1035681bc402fe0895033f818fc0dc201df00f18079404ea00df04d982af420ca04f7077d808dc212602d901a781bd414ae009d026a8137c120a02d5018681e5414ca00f5029f81ee408f208a3044f8016407c2100c8023c1ab40dda06f100bf81bcc0c7e09f9025e81bbc117a08bf009581f34008e07950420808640dc90047844a8220405ae07b1053680c5c12b6053f01a783304046e10908010c00440016088504c2800a410ce036d01968231c00260015084c8426c008e00e3001082084103e081d041180b6c107a0ae10460812f400e60a15038b81aa40cb20e3d03b68310c145a004d00bf801f40eea0d7d007d8349c164207390091830e403c6026d00728312c20ca025d03ad813ec048e024f021d81dc402720bf502648024c062e004305bd4024e03aa01d7061a825bc03360e3100478024c0112006b02a5831ec127e0a33044980d4a027306c3019481f2c011a09a70687403ee0e2e0823050a8310c0eea077305098284414460821040f81964145a0d7d03b6801f402fe0e3d002681aa415c2083d016d820740ea60fc700b6802dc169603f9046a80c34062200fb017b8264411220747008e830e403c600e50576825bc032a0b950519403ee0eda007d036180ca4011a035d04b78380c0451007380088002c110a098500148219c06da032d04638004c00420ae10460812f4107a02db041182074103e082100718426421360895046982c0c04c207b107e382d2c04ae02f7018b801cc0cae0c8d0360835ec0f96008d0025828bc0652000701ae8016406a200ab0629401ce2132036d084d80084103e0011000582214130a0029043380cb4118e0013057082304097a08d3041e82c0c112a0823013083f1c05ee0a6d05a580c5c07f2081d04108038c008e001500bf804e4193203290025801341f2a06390362828bc20ce0559055a835ec04ea0aaf0272804ac1d61002180718011c0022000b0442826140052086701b680cb400260015084c8426c00e6027b018b8010c00760041006582d2c16be02ff007d828540e3207170354819641bc6076d06fc81ce418860a2d03bc802c40f22017f003e8307c1726031f0193820c40eea0d7d036180b5c120a0301061780c14011a087b041f80fbc09be04d7022a81d4c05be0a3303a3800840322026503b88029404ba0239011b8093c069e014b00f080794059a0d2e80a5c242412d601bd063d8318c0aa900fb884c8219c06da001100058011c00e6027b018b80bfc01f5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30503ac80c5c186101cb865c8219c06da02dd00fc8066c0c360603044a81f7c13ee00830049805fc196a027501358072c1dd2032903e580d64180e031701824072e02fe07df018f820c4060a0317057981f2c028206ab035a8066405c9019b803182124112a088504338210408de08d70310822041c5e0a0503d8834e41055009386fa837f40d7a) (ReplayFast.packedGroup 1 0x3970343021d80c5c109e0f0f0470830ba03370cb903018219c06da02dd00fc81f7c033601cb039b81d841cfe0f0303608048c033208310696801dc0f96))))
def a17 : List (Nat × Nat) := [(6,0x7e83e01a80c005a82a41320880420200082028), (16,0xf806002d415209904402000f8028), (35,0x3e01c00d406002b81520a704202000fa0790340180092041), (38,0x1f00f006a03001780b505702a41320880420200082028), (57,0xf807a03001780b805a82c814808003e81e40d006102c0104060020), (60,0x1f00f407603a81800bc05c02d41600ae0520288132091047023011008003e81e40d006102c0104060010), (73,0xf807003541800b805702a414e09904a022010808003c81a00c004902080f0070018), (78,0xf806a02000f207403401700b00550268124070014), (87,0xf806a03301800bc05a82b8152099045022010808003c810406c028), (113,0xf806a02000fa07903401700b00550268124070014), (115,0x3e81e40ea0660278134096042011002800c004), (125,0x7803501800ae03e81e40d006102a0140082037), (134,0x12e057017c09e04701f00c005e026), (135,0x25c0ae037017c09e04701f00c005e026), (148,0xb803c00fa0710340184092041), (156,0x66024811408402a8130092045), (165,0x3e01a80cc049022810808003e81e40d006102a8124070014), (200,0x1f00f106a03301800b805702a41480a0048822811008704202000fa079034018409204101b80a0028010), (202,0x170078021810807d0340184092041), (205,0x7e83e01cc0e006a830016a0ae054829c144099048822010808003e81a0092041), (229,0xf206c83541700b60598288132092048822010c08401b80c8042018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cb00918066403d600a700f08272405ce01d48049c0134008e02dd0006800840fbe0011000582214130a0029043380db4065a08c70009800542132109b0049805fc015e0e4d00918203c03320243018b8010c03d600cb054682d7c10560f0f045880c64097a0359058880a1c0532029d00ee8096c03660083074c82c54068303ef05734090e012600210026802bc1c9a019904078004402460ee903e5805fc008e02dd000681f7c0016088504c2800a410ce036d0196800542132109b01218391c17520e4904bc823fc138a022500f080a6400fa0085044982244032a00a70144837dc09620097004c80e5c06b6033d073e830bc061a02df041d8190c17160a830195c14ac17b502df873e8212416160857044b822740a5a041f044f803de0a9604d502a8402be0126004d002380b74001a002100088002c110a098500148219c06da032d000a842640f060b93018f820c403d600f7005780b5c060a087b04fb83c1a01ef017f03ef81eec0f7a07cb0348818e40d5e06ab035a801f40246019905d48078403ca0275014c82afc01ee1065012e80a24016207ff013bc092c1ac900af800580c44061a001500088219c06da0885019682614005200210023801340126031f016e820c403d600af05c9805fc0fbe0013084c8392405be0215035a801f41a5e0af300f0802b404d60233013b841fa05bf017f03ef8048c101e0199072382ea412f2092700f0801f405aa00a701f7836bc0d9e02d983c8802c4160d00af80a0802ba03d70317002180c12015f02c90057808540e6a007d06d1402be02fe07df00574024e009a0047016e800840fbe0011000582214130a0029043380db4065a0013000a842642136064f035181c2c0e1a06510344828741bea0dfd035e81ccc18460b93003e835ec012605230518806241906021d013580394016201eb04ea8419401ae0233013bc101c17d5004d801081f7c0022000b0442826140052086701b680cb4002a10990420801340ec20e7f078181b04172607cb012b80b5c05aa0767018b80fec00e70ce105be4013600160841002380034004207df000882214130a0029043380db4065a08c70009800542132109b0026801cc1dd207cb00c88032c169604bd007f822c400860e9e80c8c05fc108202dd03ef8221406da0317018680c441c9200ff01fc82a9403220123072380b9411fe09c5042482c2c11220857044b8227408b6041e80c8c23541d860f08807fc05fc1c9202dd01b6812f41b6e01950458822f4118208bf009583a84044a08ff00ea82c2c033e0079841d80f1200e7001100bf8002c108202dd0006800840fbe088504c2800a410ce036d01968231c00260015084c8426c104e0825041482e4c063e0257016b80b5413f204bd00a080c5c061a031101fd82f94117a08c1003c8224410ae045b00398107c115203c50057c066417520979003e83a9a00e7108b075240136110a032d06fa837f40d7a0b93003e8148c04ae021d00f54011e001a002103ef800440016088504c2800a4002a036d043384264008e0c1f013c837d41cfe0df3003e8064c045e09d9013b809ac053a01950143834140f7a0e4d060380c5c169500478010800440016088504c2800a410ce036d01968004c002a109900398011c0ec20657035381c4c1cfe0f0303a881b040e6e078305c980c9c011a017100c981f2c0246001d018b8010c05ae0905043d81e54009a109701f78079401fe010303a280774021a03328023c01cc001a002100088002c110a098500148219c06da032d000980054008e017f0057837cc1c9a022f0121836ec062e0043007dc0b7c16dd00af807d80044002a086701b68002c110a032d04c2800a40042004700bf801cc001a0013084c820941726031f016c80c5c00860b6f016b80b7c10f60191005740b66008e017f03ef8090c0d72072f0368834bc024601e105d44090e02fe07df011780b94042a06b5003e808de0f960af2807dc00540022086701b68002c110a032d04c2800a40042004700398003421320141002680b2405b2087b05c980c7c05ae0237018b803ea00e70021043380db400160885019680044002a10990420801cc0ec20e7f078181d440d820b93004681f2c05ae02d5018b80fec00390073800582104001a0021000882214130a0029043380db4065a0013000a84264213600470039821f41126024305a580fe404ae0317055282e4c1be60193017283b0c10560c9d042980c0e08ee03c28172c05fc0246080f05d480a6413c90243842082214028202d905c98090c062e02d6816cc37cc1b6e012b075b4090e02820841044280cb41726031f016a80fec046e00fb8845803ea046f0ea50368401ce00220015043380db400160885019682614005200210023805fc1082000d084c8426c009a04b1046a82d2c04ae0e2f044080c5c172607b10121837cc1dd208b7045c808bc0f96095b027e801ca001b002100088002c110a098500148219c06da032d04638004c002a1099084d82254001a0821040f8208c05b6083d057082304097a08d30581807f41f8e0cb9027a807e400c6088d011b82fd40662093f016b80b54061a0311026f809ee10ae0239822e81512046f01f904468018c0c360603027a81ec411a60895053682d8c12b60359046680c1406060317018680c440c4a041302088215c0a8a079d02ac8137c08ae02d50313817cc046e0761036081cdc1b2607cb071682ae2046f07df04fb8020c04b60af3013a81f2c0d7a0ab9035a407f6110a083d046982c0c15c202db041182074103e0821044a8231c06da0867017b82d2c07f2030d00cd8186c0c42032906df82e2c03af086d00e5c2334179e03c680cdc207c11a60b03053681ec405b60895049880d440a72053704ad8233411920ef101e340036112a002100088002c110a098500148219c06da032d0463800542132109b000680b74197204f500fc8180c0c46084900318066c17ea0c1f013c837d41cfe007d00bf832d404ee027500ca8234c05ee0e2f072683c6c024608b904ba8072c1751) (ReplayFast.packedGroup 2 0x7bd03e7836dc11aa03f9012b80bdc154a0991019a822441d32011d08458024c1d860fa305858279c108e084b05888419404ea0a9b0787802be08760a768049c39fc1bea019905d48391c04ea029908328097405120b11012780b7a009b0047016e800840fbe086701b68002c110a032d000880054009a009303b0839fc1e0606c1039b820c4011a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2d705af82a3417f20f0e807fc21041cfe0df504638064416960db703e7803fa03230e7f06fa805fc19320e7d0420801f405ba07df04638221406da0867018680c440322) (ReplayFast.packedGroup 0 0x93844982244107202bf0049403fe1bea02dd044280db4108200ff018b8010c03d6))))
def a18 : List (Nat × Nat) := [(6,0x1fa0f806002d41520990440200082028), (35,0x3e01a80c005a82a41320880420200082028), (38,0x3e01800b505702a41320880420200082028), (57,0xf006002000fa07103401840a004101e00dc060020), (60,0x3b01b80cd062023011604c), (73,0xfc07c03c41d20e006a82f817a0b805a82bc128091047821810808003f01f40d806802c01500a004d01e00e006e020), (87,0x7f835c1aa0d2063026412c056), (123,0x7f83e81ec0f1074837817c07e), (125,0x7c03801a80c805c02d41400990440160030015), (127,0x1f80f807483801aa0cd064030016c0b505782a414e0a204c824411008604202000fa068024810406e010), (205,0x7e83c41a00cd06282e016a0b0057029014409904602140fa034), (229,0x7e83b01d60d006682e815609e049023011404c), (235,0x3f41d80eb068033415609e049023011404c), (245,0xb804c82581280910440184082021), (254,0x1fa0f1074833416a0a9053828813209104402140fa010), (283,0x7c030010007903a01a00b004101e00e005e020), (284,0x8003f41f40f4076036c1aa0bc), (315,0x1f40f207703a81a8084037011002800c004), (317,0x8003f41f40f407603541780ba04f027012408a), (364,0x70033010006c03081700b004f0268124040005), (370,0x1f80e003e81e40c20550268124082020), (385,0x7e03b01c00da06a034019a0c404e02300b804c), (405,0x1fe0ee075832817a07b), (416,0x3c419e0bd0500244110010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb4b018b8161c07f205bb018880c3406fe05a306938170404ae08d502c880b6c0afe083d040e81e04103e082102f581f7c0ba205e502d5815d40b9e05f102cd815ec0b42058d00bf8171c009607bd03e781f2c0bae0f950348818e40d5e092d00c9808bc05ca099902ed82ec40b620299014e80a5c15da01db083282c34028605b5035b8165c0d56008500418027c102e07e700a7834a41c2203230745816140b2a0e3f02ce8170c0d76057702c581784112202eb02488215c0b0605cd01d7810340b5e03c702de8356c085e08a506b580f44019a05e702ea8169c0ae5004b884c80db42136001500088004c0016088504c28219c065a0029001080034008e004d00bf8231c15c208c1025e82d2c0622030d018b8208c103a081f041081f7c0132032900aa801f400960af3011783e5201331099000a800440026000b0442826140052002100068011c0f020d27057080dfc10ce036d01968231c118204bd05a580c5c2136004d00c8805fc1c860891043880c44061a0257041e80b6c1046081d040f820840fbe032300a9808bc0132007d05794054e10ae03f9046a8221414320703032581a7c0d720a11051182dac1af60a2f05c480b3c075e0c6f01e38067c114a014906498025c0eaa04c7057f8152c029b050905c5405260fbe00a7005580a4400a60059026681ee40ffa04bf014382e2c01ff033d0588402662132036d084d8005400220013000582214130a08670196800a40042000d00238013402fe08c7057082304097a0b4b018b80dfc1a4e078103ef8064c045e0e25004c8007403aa01e300f3809d4053200df061c8035c02860263014581fec000a081700a983a2c054602550129402660042000b000882214130a0029043380db4065a08c700098011c15c208c1025e8426416960317071281614045e05db04968165c0646058b070880054001a0781069380dfc2136004d00c8816c4103e031101868208402fe0e4304488215c0f3a0e4902ca8171c0b0e03f902dd8168c0b8208d502c880b6c0afe083d0411820740bd605d102f2816ac0aea05cf02f88166c0af605a102c680474025605b502eb802640d6e0d2901d7831bc0aee05af01e381734114a08a102f3816f401fe02eb017680d7c06c605c5035d816040b3e05e106f8816a407be05710263817ba01ff06af0712808bc03260e1100bf80b6c0afe078103ef816ac0aea05cf01b68166c17fe0455007f8396c03b601e7013a80a640286026304cc80a2c102e015706ad8200c0faa02a300a3c0a1404f900ff82c1816f40bce05cd0357818e40d220e2502c2808bc0bb601930496805fc1c92059502e38161c0b4605c102c8817ac0ba205e502f881684028e0c9302cf8052401fe06c480a4c0aac055202ad00da8174c0bbe05ef011a4051e0b0605bd02e6838940b0a022f02ed824b40b8e058702d1817040bd607df02e8817940be205a102ce8029c04d6014701488098c0286028b07458056c102a0d5b0150817840b86042f06b5817b40ae200ed80668169a01330011084c80db42136001500098002c110a0985043380cb40052002100068011c009a011d046382b84118204bd05a580c5c1c4a022f00c98165c06460e1103c08349c06fe0191040f80c44061a082100bf8390c1122085703ce8392407f202db02bf820f41046081d03ef8173c0b360ef3004c80bac05da035f01b180e5c0b02059f02f0813f40fea08db046e816f4038e0df102d4803b41cb601db00458078c03ce0275014c827340286026304cc80a2c02a6024904018203401b6027d013f829340efa00048076c179c0b8a05ed00958175c023a05b5071281614045e05db00c9824b40b1605b100bf839240b2a05c702c3816ec0b4605c102c8817ac0fbe05d102f2816ac0aea05f102bd816840b1a01c50045806dc0b9a0149013182ec404da0271014e8200c139a01430145809f4029a0283013f8036c000a077b05c4803b41b3d0149811781f7c029e024900ac8050c02920297006d82664051608030406809f404fe000503be81dfc149901c7846a81cfc0eba0c6f02638152a038b022f03ef8029c0486026b00a3834a404c6014300a781cfa01330b4b018b83bcc1c4a022f00c98207c0622030d041080db415c208c106938390c1122085703ce80dfc107a082303c081f7c17fe045500e28396c03b6009900458079c04ea029904e68050c04c6099901458205c02ae040d06ad83a2c1006028501b5809f4067a052f05c54071607f208d5044280b7c012a0099004580714078e03af01da81d24171609bd071c407160912022f00c981e74114a08a101a18200c038a0951014e80a5c05ce026280e2c08bc032603470131809c4139a0143040c805441ab601c700e240d1e02b60815049140d0e045e019303ef82664176202970173c056c139a014300e28205c038e0d5a816fc08bc0326079d03ef8029c0486026b00a380a440f1e0d2905c48098c139a0143014581a741ad6081500ad836ca0323017f03ef8048c033202e505d4825e40e06064b034f8078c0c19004d846382b84118204bd05a580c44061a031704428095c07f208d50693820f405b6081d040f8208406da064f03b081d340d7a0c8b0561805e4045e07cb06bd834a41e0e0e43064d82e3410e2089101948215c075e004d063780f1c08c208a501218025c0132019103b281154098e0bff0126c0d8c0a95024383e581f7c1c150191804b802640eca00ff82638024e0a1a054a8026c1f2c1a4e074d03b08235411820823040f820840fbe0867040780f0413ca029100538025c0eca0aff024582e2c067a0dfe8023c003400420011000582214130a0029043380db4065a08c70009800542132109b002380b74009a0bf5060f80c7404f20df5073f801f401fe0e4d004980c5c008601eb006582d7c151a09670178820ac1e1e02bf04588312c049a0971025e809a400de087307e64024e1bea019904078048c1cfe017f003e81f7c193202e505d4825e41cfa022500f0809d40f96019504b7841940992037104fb8024c1805) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4c500a9c229417b5014f83a88064c0d8208d5004f8364c192600970263838c4029e0f5f042b80ebc078e03df0452803340a96050d01c84053e09fa0e77046c8152a013f07cb03ef8029c01560291002c81ee4050d009980b88081a0097109901b68426c002a001100098002c110a0985043380cb40052002100068011c009a08c7057082304097a) (ReplayFast.packedGroup 0 0xabc207c1042036d0433808fc047a0f5f0498823fc10ae033d01d782e2c078e))))
def a19 : List (Nat × Nat) := [(35,0x1f00c005a82a41320880420200082028), (37,0x7c03341800b505702a413208804001e4082028), (38,0x3f01f00e907003341900c005a82b81520a7051026412208804282000fa0680300124082010), (73,0x7f83e81dc0de06b82f816e07e), (76,0x38019008003401840aa04d0248110040007), (79,0xfc06002b810007d03a017008203e017809804000e), (118,0xe3831c092007), (127,0x7982e016e0b504a01f40f2075), (163,0xa983e80fc07b03901a80b403a), (164,0x7e03e81e20ec074833c1940c206002e016e0b505702a81520a204a02000fa07902e010407c030017809804000e), (166,0xff07b83c41d40e906102dc1520a2), (167,0x3f01f00f107303901a80d006783341900c206002e016e0b5057029014409e04e025012408c045021810007d03c01d00c205f0270130092041013008001c007), (169,0x1dc0eb06e836c1940bd), (171,0xf107603a41a00cf066830816e0b5054828813c09c04c825011808503e81d40aa04c), (200,0x7e03801a80c8060022010007d03c81a00c204d02481100820300140080020004), (289,0x1f80c005702000fa07902e015408203e017809804000e), (294,0xff07d03b81bc0be05b829c12e07e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95042b8381c035a01ab0205825ec15b60a33011982e5415b90097841e8208c103e0821046380cc410d60869019780b54137a0e07026f82632012b080f04118207c1042004b042b8381c081604390283826f4168e07f3047c812fc114600e9056d826cc052a0b188025c208c11220acb046782d1c17ca09bd03fa8149c067e0d308020c0fbc1321003b82038045c0057099103a04001e0e160823050e81dcc14260a11051182084103e064f0516835f400fa06a303ef8221410ce0d27046a82d2c0e9a02f7018680c4402f2022f04ec8224415e6026b014e81ef412de099905ca8069c14650005800582214130a0047057082304107a02db041182074103e08210010800440052086701b680cb4118e0013000a842642136002b07e382c84000a0761032b832340d82073706bd8048c03320a2f05c680ca400460c3900f180754062e01eb016b8217c178a000701674008e02ce0181068781d62000b000b0023820f410ce0823000980044110a098505708230400560fc70590800a406da032d0463812f405b6081d03c08207c1042002103ef800542132109b000280c5c05ae02d305e28101c0046017f0021800ec008201eb05bd82a3410be0417020980b3c1402078f002581a440d5e06b5035b81aec027e01990042c06cc009b01e300ee4012e10be02cf03c7805fc12ca0007050f81bfc0d3a0a2f0511804fc1af600e505b5828d41a5e0f5f06a54008e062e081d040f820840c9e06bd064582b0c0e820d7b042f80b0c145e0b8d06178000401860189001183b3a000b000b0023820f410ce0823000980044110a098505708230400560fc7059081e0400420029000a84264009a017f000281a440c7206af035a8048c03320ba900ab8078403ca0085055f400160022004d00bf8002c008e083d04338208c0026088504c282b841182002b07e382c840052036d01968231c097a02db040e81e04103e08210006800840fbe0015084c8426c0f960e4900028285c0c9206fb06a78288c1af60a2f004b82e3406520c010025806740129009783248353c1af60a2f03e580b5c05a60bc5020381cb418720965007283084185d00958324828b41afa069b018680c4410ae0a3300458025c018600c7006681cb40e62043b017582aa2011700950045830ca012f07cb0053802ac01ca0c39006d807240f16078905218016600b2008783d6830ca00970047040e800ac2132001500088004c0016088504c2800a40042000d03c0820f410ce08230570823041f8e0b210026800140c92081f04108353c1af60a2f00bf80db4065a08c7025e8012c05a604070029c06fc03a9004b884c80db42136001500088002c110a0985043380cb40052002100068011c118e0013057082304097a002b041183f1c009a0781041e82c84000a0053004b817b41926059f00468165c162602db00bf81f2c1c920c010025816fc0646058b040e81924103e082106a7835ec145e059102bf817ac061a0311042b8021c13ee0b1101ad80cf417160a83047c8053a02b308a702a54021e0b960e11037d819240d36017f03e5839240b2a05c702c38168c0b6605d102f2816ac0aea05cf02f88166c2132057b02d0816340bb60f0702c28343c0b8a07310539837c402ae0407008e82e240e5a057702638122c010d015780d880752010f05cd02ea816ec0b52011d0095816d407be05d70455822a4077205e702de816b40ad500538191820740c92081f04108353c1af60a2f00bf81f2c1c920ae1041e80b6c104607df044280db4014e01e10135802ac052201d5057680aec080e012b0396821f410e20893044882b9c1712030d004f8014c00b208570588813340f72033d027280a2417160fcf02b4400160f96017f03ef8048c101e019905d4825e403c201e300f280a64010a00a7061c8035c01ea0d4904d980a24012a008b000281e4c0fde0d708026c002c008e083d04338208c0026001104428261415c208c1001583f1c1642002901b680cb4118e04bd016d82074103e08210006800840fbe0015084c8426c0c9e06a30385828740d7a07330645828b40f960d7b06be828bc171a0329078680134035a01ab00c78021c05a60a010203828cc18720e95009ec0394014d00878327828b41afa080f035e81f2c143a070b035181f7c110a036d043380c3406220a33074a8029c015600e5061c8101c024a011705c481d0400a60059026681ec40f6607fd0043808cc13ee0b1107af821f4067a0857027282e2c06ea05688043c0a4404d60263014682924053e07f7040a82cba009b036d000880054008e02db04118004c0016088504c282b841182002b07e38219c065a1099084d8231c103a06bd03278207c10420c8b06bd82e3406520f0d051781f2c0e66083d0590800a4097a000d001080134046609f7011882c441ebe0397044980d6c06aa033d00438215c061a02d306178101c1f360c208043c2e2c10e2087d040781af4010e013d004b81d941506014f82a580526114e0bda809ec1af4101e008703e581f7c110a00a70072830e4080e011705c481d04076e01488043c1f2c0fbe052f029480a240eca02910041c025c11bd004d81b680b6c1e1a081d03278207c10420c8b06bd828bc101e07cb041e8219c16420ae1041181f7c1e0e0af3014382ec41a1e0083014e80a4405260e8b03ab80aec014e0c3906f8834541126089106498101c022e0765057381d04098e030d059b8215a0097036d000880054008e02db07868002c15c2002104428261400520419020d8326c1c4a0397058f400ae0022000b0442826140052086701b680cb4118e0013002382b84118204bd041e80b6c1046081d040f82084001a002103ef800542132109b069380dfc169603f9012b80c5c061a031100268012c0cae0c8d03a881b041af6017100c981f2c145e0b8d05c480ca4059e009900ab8027c1b26009700458053c03c201e7014c83114027a0143014380a2c00560065040c8200c0fda0b49014080234010d014f83a88064c02e20aed00a78076a02af08d5016d8208c02ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b006f809b401ca01030832809741996096f055f8089c045a024b03dd8023c011201ab080c4012e107a0733001d8219c1642070b0411828740ee60a1305088288c1042081f0327828b41afa06d5003e801040e8206a3018e82b84118202db03ef8231c110a036d00c4805ac0892017903ab82c7c16f6085b017780c441f8a076502648025c0096) (ReplayFast.packedGroup 1 0x783a0820740c9e081f04108322c1af60a2f00618208c13ce06d5003e81c2c0d4607df04338001c1f8e073305908203c0076))))
def a20 : List (Nat × Nat) := [(2,0x1f00c005a82b81520990440200082028), (3,0x1f80f807883a41c80e0067032018a0c005b02d415e0a90538288132091046022010a08003e81e40d00600248104040010), (17,0x3e01aa0b805b82d413208803c01840b2049), (21,0xe006802bc12208c044018009c010), (32,0x3c419e0af0488230110010), (38,0xa4838010006102f01700b0050), (41,0x70032010006803081700b00500248110040007), (44,0x6602d384b81b60ae05100f806002f013008803c00e), (65,0xa003000fe07d02080c005e020), (66,0x14907002000c205c02c015c0a004f), (67,0x330169c1b60a201780ac04401e), (69,0x330169c1b60a202080fc05e022), (158,0xa4830010004101f00f0060020), (164,0x1f40ee075837c1b60bd), (171,0x38019008804001a00c205c02c014009204402100a004402000c0040014004), (172,0x7f83e81ec0ee06d832c17c07e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ed00bf819fc0c7a063f03708221406da086702bd81ba41f8e01930117802dc03fa0b4b01fc8095c061a031106ab835ec145e003b004c80474025606e7069480b140d5a0b8d01948011c20ca036501b380d8404ea026d013880a7403b6014304a8801940dd60455006382ffc000200da8032c23540922015100328215c075e040d01e3810bc114a03d10272815a4054e054a8032c215418020477030e80f1c0796042e8023c231c0dda0ae10374802dc103a063d031f819fc061a0d5706bd828bc0076011d037380b140d5a0b8d0194804ac013203110460812f40dc20fc701fc823540de2022f00c9820f402fe088501b68219c008e085701d7831bc00ca06eb06f88025407be04c7037a401960c7e030d0188819fc10ce036d044282b84118208c7025e81b841f8e06ed03748064c0de2022f040e818f41aae0d7b0517802dc0132003b0095804740dce02c5035682e3406520047042b80fe411aa083d01d780f1c114208a506378162c0b22057702da816c40b4605db0496817040b0e02db02bf805fc0b8e05d102d5815d405d600650044801dc012a06f5026380f7c08560bff000083b52012b01b5055882ff20113050d0285815a418c20b8a803bc170c05d6058302de8179c0b9a05af02cb838440bae05bb02f5817940b9e05f101b68166c0b4205e10217810d407a200cd017e8175409ca0bdb02d3816140ad20b8b03fa80cf409ce036b01a68151c1cd500658175808bc0326083d016d805fc110a036d043382b2c1e320ee304ca81f8409ca08b502b4813f40a1a035301aa8152c00ca0275014e8076c054e028a8032c08bc13b20263003280a941b790047816280fe411aa06e9041e80b6c0de206ed00bf818fc10aa089107af80cec08ee0acb027e80f1c14da088b046c80f3c079a036b027280bac05da056903758152c018e024500da800fe166a0bfc801cc00140de20011000a81bb402fe0695031e81b7c0042000b0442826140052086701b680cb4118e0013084c8426c1dde0dfb03c18307c1726031f0193820c40d5a000d002380c5c05ae087b03ca821040dca0199003781ba405ba0c2f0183827dc005e002d001c800fc087610650375809d404d2026d061b8254c03ba009b0058806bc1add006f81178423c212d0047844281bb4001a06f100bf819fc0c7a063f01b68219c211606e9016e8011c04ae06e5040780664026602750832827dc10f602d7016a80c3407de0d570373835ec05b20a308023c1ba405ba06f1037681b8413f204bd037782f94117a08c103e682df4044a0ba900ea81b94033e0841049b810740dce043b0021c2a6c0dd5000d80958048c0dde0007812b81b92000b000b04428005406da1099002382084103e081d016d820f4000a0bf5000381d840cae0c8d036c835ec145e000d018b8010c03d602d705468217c00330019017840036008e081d00038195c103e08210646835ec145e0823084c8002c107a00110442826140052086701b680cb4118e0013057082304097a0005002081d1413ce001503b08047417ea06d904ab81c4c0d4e031d016d81e04001a002103ef8426c00760751069381cdc101e0199003e801bc02ae007b0170401be0ec20751069381cdc0332080f03898208c14120c4303ba81dcc14260a11051182084103e06570516835f4023a06d905708255c05b607df01b68060c02ce0181058f81d6416f6085b017780c4410ae040b00378332c0f760abd059480a54037a01b9014380a240872076f027d826f40a5a0adb03f98233c11460ad28037c1d6408160761039b80664101e06d9035381f7c03c200ad008080a4403b20b0f0143806ec037a01b903c9813ec0872076f05198143c1866007505ca801ba00eb0077003a83fcc11fd007d84118224410d20acb046782d1c17ca0ff8801dc05c4037e092e8003c001417ea0011000582214130a0029043380db4065a08c700098011c15c208c1025e820f405b60823040e8207c1042000d0010800542132109b0003805fc007603170021807ac177e02d705b782a3416f6085f01788136c06620413052f828041122001b000c82fe40e0e06a105108193414220fb705174006e05e206d3000d8023a00770011084c80db42136001500098002c110a0985043380cb40052002100068011c000a0bf50003805fc107a08c7057082304097a0041016d8208c103a081f0410800ec1f8e0b21003580254177e02d7026d80afc06620a5f0449822440112019900ce81a6c142e0649037d8353c0d9a0a230516835ec00fa0d7d0517828cc18720b95004bc039412dd009580bf80c340622008900cc806740d360a17032481bec1a9e06cd0511828b41af6007d06be828bc14660c3901368039420ca096f04fb822441729008980bf8075403c201e300f2830e4011e007d055f819241ce9006b808e8048c0e59003b80088426406da109b000a8004c0016088504c28219c065a0029001080034008e000505fa8001c02fe083d046382b84118204bd002080b6c103a0781040f820841a4e037f046a82d2c07f20257017b80c3406220335019b8224410ae079d001d801ac0326019f00ce8192c0e7a06d101e383904023a007d064c822ac114e0d7b03aa8152c145e024f04ac830e200d7017f041182074103e082100448047415da01e100f1809d4187200df005f8023c00fa0c9908458419412de025d03aa81d2c1622006b01278381c127e054a8047c3b6c0c760db08044c1f7c0e7a06cf0117801f415e60223012d400ee02fe07df00918203c033202e500c882ea40e06064b034f81b440f7601e100f18079404ea029900ab801f4193200fd04b7830e420ca0289030981ffc01120d6d0113809f2000f083d046382b84118204bd00208208c103a081f04108221406da086703278322c0daa074106bd801f4145e00c3000380c5c16960bbf016b83f1c080e04db026f8135c057e0331019a82c8414be089304488215c007600df013680974048e024f0025c2e7c0ec9003b80c48112416f50007841e8231c15c208c1025e80104000d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8503754000600160039041e81e04000a06f10008800540dda017f034a818f40dbe00210442826140052086701b680cb400261099084d8163400020d27059081b940246080f00cc82ea402ae01e300f2809d405320c39006b8037c01ea09b304ea800cc0f820cb9012d80974051207fb03ff83592000308c7057082304097a083d016d820740de2) (ReplayFast.packedGroup 1 0xce03ba00f50198801f4037a01b903e082c0c14be06f502a780a2411260cfe8016c1bb4060a03070016810ec01ae))))
def a21 : List (Nat × Nat) := [(0,0xf806002d41520990440200050020), (2,0xf806002d41520990440200082028), (3,0xf106002c012208e0440130080010), (6,0x1800b004882381100610288124080010), (12,0x6b02d813c097049021806e007), (13,0x3581840b60510278138097049022810c036), (22,0x7003541900c005c028013209604a022010006802e01600a004f0248110080021), (25,0xbe058029810007883b81d80e607003541980c506002f81700b505802bc14e0a40510278128092048823c11808a04282000fa06c03081700b00500278134088040), (28,0xf806002d41520990440210100028), (29,0x70032010007d03401840aa0500248110040007), (31,0x1f00d604001fc0f207603a01a00bc05802b815408c016), (33,0x5801c00d606002000f2061028013c080020), (37,0x8003d81dc0e006d82f80fc060), (53,0xce06601840a2049), (55,0xf806602000fa07903401600aa050026812406e00c), (58,0x13607a02e016c0b504a01d808203b01c80dc04c016), (71,0x1840b60510278138092045021806c006), (74,0xf807002000fe07903a01a00c205c02c015c0aa020), (75,0x52418008002080f8070020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa3036a82fd41ebe039701ac81af410ae006700fc8022c050e01ab05194018e005a000b000482b84107a00010792800540ebe07cf0442826140972001101b6842641a4e074d003180c5c05a60f8101fd8405c21050063800a800241a4e074d000582b8406fe002d03ef8193c0ca20689038581c340d46109901b68426c143a0c2306bd81e041722083d016d8207400020f2503af81f3c110a0985025c8219c065a001300088018c17ea06d50665808741396012f008f800aa00c70689038581c340d460a1d0611835ec0ebe07cf03288193c097208c7035e82e341b1e032900318272c006a021f062b830e400cb016303ab4018e0eca05010344819440e1a04b304638221406da0867009780494023e02d303a080c340622003307af8215c075e048b001c80d4c10fa087101e382bfc114a08a105c78011e0fea04e6801cc140406aa033d05c7823e412410033828b8244c182608d1026782f8c1bb20cfb02aa400c608a6017b05ff400b6002a064f032881a240e16070d03518426406da109b050e8308c1af6000903c082e4400160ae1016d800041e4a075f03e782214130a04b3025c8219c065a0013000881d8c112a0ae5027680d4c005a073307e38202c01660125022380844043a021f061c800cc062e003105a0400ce0fb60ccb005181b5401020e228016c00240002001503b182b9405b6086701b6813b4112a035300318002c15c2083d0344819440e1a088504c2812cc09720f250009800442132109b06938235c2042074d058181d94005e0a6d0016814fc062e0ef50169400be110a083d046b82c0c05b6086701b68225406a6032d084d82fd40662093f016b80c340879002d83b1820f411ae0b03027681d7c0f9e0651035e829b41e820e6f021e80b0c00410009800a81a240e16070d03518426406da109b050e8308c1af60001079281d7c0f9e065103278002c110a0985025c8219c065a08c70008820ac1bfa0a31060f82e4c063e0327041881af4011a000903ef800841396021d01108029c137e0317016b834d40f2a084103a6836440e65002180978049405aa08410399400260d7a008d034481c2c0e1a06a3050e8308c1af606510327828c4105604b3025c8221406da086703b182254001202dd022382b4420d60ccf0183801ec0e6607a9018b8313c12dd000983b1813b4112a06bd03af81f3c0e1a074d000480c5c05ae0905049482104107e012f061e81ccc0eca080b00d1808040a360fd5001780c02001300b503b1822540d7a075f03e781c34000a07330405804940f22021106e5808840eca00f502ab80694184d000584208235c05ae02d5061e80fec1b960c728000c002c110a0985043380db4065a08c7000980044002a1099084d800a4004200050370818fc0c7a067f037681bc402fe0039040e80b6c107a0ae10460812f400020317016b80b4c16960bc502038136c09be04d7037283f1c0dce080f00cc802cc005a085f06ab835ec145e0c3900048078c020602930167832a40065) (ReplayFast.packedGroup 3 0x2d7016a80c34062203e7000281b0c0d5606b7044a813b411ae0acf0362841ac1eb60f528002c210405aa03e70414800140db602f903a34019e1e4a0141042082214130a04b3043380db4065a08c7084d836dc0d7e0769038881a2c1726031f01938225411ae02d5036b82204187a03e70555841ac0f62076b03a181d3c037202090031c23a400af01df002b400b6110a012b0096836dc172602d48004c002c110a09850000812cc09720f25043380db4065a00130008800542132109b032781a8c0e16070d032881a24143a075f051681dcc0f9e0d7d05098284414460009016d82b84005a07df04048018c0e660fc7005980494088e04f104e5800d417fe021d014d834d410b6031701888029c1996))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4ed046b838bc11020f1b053680c64134a0323078f4001600160841000482214130a00010259812e41e4a086701b680cb4118e0015084c8426c104e082505c980c7c064e) (ReplayFast.packedGroup 0 0x19e005a0005844282614065a08c7000a8426c00ce000506fc83ba4112a))))
def a22 : List (Nat × Nat) := [(0,0x7c030016a0a904c8220100028), (2,0x1f20f006683001700b505702a4148099048823011008404001f00c205002080a0040010), (4,0xc005a82a41320880400180082028), (16,0x1c00b004882381100710300144092010), (22,0xf005c02a414809104602201080610288124050010), (23,0x3f41e80cd05a82bc152099049024411008503e00c8050010), (24,0x1f20b5054826412c08804281640aa049), (25,0x3fc1f20f607a83a41cc0e4068033c19a0c205a828813c09c04902280fc04c), (28,0xff07c83a41bc0cf06102dc16a0b3054829c14409e04e024811407e), (35,0x1f40f607a03cc1a40b2), (43,0xb082b80dc03e01800bc054026), (49,0x1c00ae04001b80c205e02a814007c03001780a804c020), (50,0x1c00d603001640aa049), (51,0x1f20f006683001700b505702a4148099048823011008404001f00c204902080a0040010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2156 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2156 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2156 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2156 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 58, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2156 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<314) : outRef i%2≠0 ∧ outRef i/2<2156 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<314 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<314 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<314 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<314 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<314 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<314 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<314 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<314 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<314 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<314 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<314 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<314 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<314 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<314 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<314 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<314 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<314 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<314 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<314 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<314 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<314 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<314 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<314 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<314 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<314 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<314 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<314 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<314 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<314 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<314 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<314 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<314 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<314 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 44, newAt (2112+i.val)<314 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2156) : newAt i<314 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_17 : i<1088
  · by_cases he0_8 : i<512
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
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases he12_14 : i<896
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · by_cases he15_16 : i<1024
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases he17_25 : i<1600
    · by_cases he17_21 : i<1344
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases he19_20 : i<1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
    · by_cases he25_29 : i<1856
      · by_cases he25_27 : i<1728
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
        · by_cases he27_28 : i<1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
      · by_cases he29_31 : i<1984
        · by_cases he29_30 : i<1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
        · by_cases he31_32 : i<2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · by_cases he32_33 : i<2112
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
