import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2ea4a60220884d2bfca61297ca5e2960a555bfc2ed21542f90bd08770ccc3370cc8874050487621d413e1fb044b110843e19003de0f743fc0fec3fe0ff4201190858d168c5a404e813802cc15c0574160098416b0c641f407c8326036433a0c903200c783170c5812104801f501fc113 else 0x5ce170334fc1ce07481dd07602050810d58354cd88081cd8403a80ec053414b361c149361814836000cf35740ce0334d57032cd520324d51354172e5c657021d489fc1d687e61fa09b426cc9b026fcba82e8c70d26c8b9919e0af819c8b9719c4ae52b90b9815b086215d456d15c4888) else (if page < 3 then 0x3f78d4614d454814dc53b359cf8d3e30f8a3e24f883e18f70142850814104ea139c4e63b604f813dced513684ff13f8f3313944f63b397515c70f420c0c30c0c2434d36403460d14d8e0d2c34a3990344362cd8a5d157395cc171b5c1029e0ad429f0a9d6fb08e823d3980e5e3974e5c else (if page < 4 then 0x3cf10423cdd0ae1c60f413cfd0441c550433ce10703ced0413b986ec3fc4edd3b7108e1bc46eb3b8c6ee3fa0edb3b88fe13b6906e3b84fe01724e361a5905e1aace301a54e2e3f7c6a63888e201a94fdc387ce2b38a86a94100e293f60e1e3f5d7535cf103f35e058015ec5ac3645752 else 0x5cf97335c7d7082888a322890a2c2899156456115727509d327789d127749e02790f4d274918a278cf4b2771141277cf4945d91652308e45390515f38fce3b38e913438f4e3c45017655d817545d2173d5cc971e5c1c7c43d647da1f587cd1f207f241607023d110471c58f3941c8f3d))) else (if page < 7 then (if page < 6 then 0x30f8c4d3130c48310d09245f8c1c30c507630c107841d0c2d41d528630bd2025dbd76c5d9d7625d5974a5cfd7345c817094150c043008bf72ff8bfa30411634584bbe2f3cbbd2eecbce2ef0bc42f2d04a2f252002c78b1d2cacff24854b353fed1383fe4ff847f976b5d8575a5d55749 else 0x50194bc532d4c8501058316d54ca16c93d04f3d4c74f394bd15954be4e2d4bb4fa83b314685170c4c3534f293c84f1d3c5082d40b500d37a4eeccfd342911533ccd1033dcd034444cfa4448d0d4458cfc4450d0f5dcd7715db97695d6174131acc6931a0c6642c97705db57685d5d740) else (if page < 8 then 0x542959b573cc1553b94e953acbdd2f614d02f78bd9534cbdb533d4d252ccac62b74ac72b2d4c22930a7f56c55af262156d51f894b2480937504541055a940f21ac87021b88944f748934f6c8974f6889655a55681f787fc52414dc52354e052394e74fcc6011808603184860b50306c1 else (if page < 9 then 0x3aa4eb23aa8ead3bc8ef451b96143bcd46d584964039d0e735910e7239c163f58f93fe37acdec37b4df337bce5639516353945610583960d394d62558256083670d9b4f913e34f893e13520d4a352cd7135c0d6f4e68d744e6561735b939835cd397583cd72583160b31bcc7331c8c71 else 0x53c54f553bd4f441914f753c14f653cd03a4099034409d02e40a54d753590525a2967a3efcfca3f00fc7402561e401d61b5868f8359e16773d9cf6b3da4f79528149a3df149958d949d5271650525d63258c549e597549858d1633526d64d58c166551c8f293c54f173c84f1f3c65642)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x58e157a55fd63b55f963a44f912f54810fc441910143f952754a552654a967054a16a55a550a742f151242e151442e55105985663430551642ed51159910be5a3566059896a6421150142755034261500594d0a0541509a595909c540968759496555945685415906641894f241954f8 else 0x4a555e35a8d6d95ba55d949b526c499d26949f16995b4922048852305a496cb5a4121a48715c6572121b57155c757315ca47ed5a747851db477d1f647e95ac59cd1f95b3918546551995681669466119c569166a599966845c1150459916845ad57b459d16a560163c55e557d58e557c) else (if page < 13 then 0x5734ae356b9593265893f559c87354847e018b54c516294b8153148c51cc3144ffc1ea5e157874d113434d453525ad53545add6e14d4d6b65ae56e35bbd3354cc93304cbd32c57bd6af57c56b15b795ed57c16b057c96df57912f54bcd2f24bbd2f14c2d6ab4c1d2814a455e04a4d5e1 else (if page < 14 then 0x12a84a511543f90fc83f00fb83ed0fb03eb0f8c3e10f503285bd13475bcd3385bc92fd5bc12835bb92255ba920e5b811ea5b756cc45496b3443d6ac42a56a44229694415d68840f96833f596763e1166b3db565b3cb164b3b2d63d396d62f380562235f960735355f357a8c745768c05 else 0xf383640f3425a4ad425948f425846c025743502563edc2533a8825137f024f097cca9093497b092492f091d44e0f202443b40b172c48b102bc4ae729d0a6d220487f21f46b11a8c6a11a8069d1a4467619d466e19b4666198c662196850e143450c13c84ef13b84e4135c4b612d44ae))) else (if page < 17 then (if page < 16 then 0x25c096f25b896c25ac96a25a0964258c960257c908241890424008ee23a88e423748d5232493922ec8b622b089f493c83a46fd10720d883437f88312100ccd20c082b24d08294add23e46ed0d93ee0eb837f4cad24c54a90e503910e3c38e0e1c3840e0c3820e003cf0dd83750dc036c else 0x5e997a55e8529848d51a846850c8431d0c54311012404100c3eb0faa3ea0fa33e80f9c3c14f043c0cefe3bd8e933a44e903a3ce8a3a10e80370cdc236fcdbc36e0db536c4dac369526f34dd1e44424d343f48d323800d2b3294ca4327cc9e3274c9c3268c99325cc953358c922d24971) else (if page < 18 then 0x44fd135481117a44e513339b0f9341c4e6b3e48e6a31446e62bf8afc30889532540951128ca3a128848626a918031602d3315c2d0214084e25602cd2550959253494c030433141e8c321c642d400002c20238243050813b04a4125048c116045011103080b902d8083020808005400d4 else (if page < 19 then 0x5591392557d555543d4ce5335508541d47a53314fc50b15df545550d52a14fe529d4fa52b54aa52994a551993874e15464518d383515d44d4f7d3d24f453cb4f253c64ef13b84df13574f813d84f353c14e553904e253814d8ca7b4804ee93ba117c44d8ee745d51742554e6f45dcd99 else 0x2efc80d1094ec456dd5ba5a095b95a056e859696c159656db5b556d755d557358b561f5af55495b296c755656c2592567f5919648591d67d5a7160258015ff57014fd56f95b656295b55259578524d5955251576517d46f57a146b559946856b546a56a556251a5561562558c5621587))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x1e2cf1a50050f325e09a22904a514fb0fce4d84f2e0ffceac3ac07b71ef14252ac91711ea4ab51e1c97a4e743bb2af87a81ead1e843d82b854f105a2afca4b50c87df26143ba1ed0ad15000d750ac1313500862217e8ba12f8463d2fc94355604ede28a87c12e78b9324d4adb510d0fb else 0x1b6d1c8218cd4447f54b224c093627e915e1a052da2b803654bd092528310dc4dc84d4439943b51252d046c91b44724984245494e4dc52ea44c091d18413c20ad8a0e06a89232484dff10c075505b8fbe1e64c2916988714e84a081d7c9a32528d5a06513a607594420c28a1e3c4ce15) else (if page < 23 then 0x5e797995e617955e517935e3978d5e2d78a49c002b3e00f3206a4ea84368eb743ac2f845442f70e71210457488402b45e9280c2b33b4c299338117f283c9183830beb136cbe905a0d773740acd37e0b90261c92740bca2819f50db1278ac25e750fd09a0d79373c7c734c154718f8eb1 else (if page < 24 then 0x401037e49d08543188d7a378cddd2ec52c54bad0814ac4c913484e4011bc2372054814204881129148662508941251c9430a442930a5028103fc06001846fa2094824208c6df1b786dd00f80e1090512c44acc18305ccd8335cc20265093e24f493c349cd26443510e41ad06d5e917a2 else 0x18552b02e49388226c600185136717912c20e194471e751dc4a103073be479f4af901a2fe47a036a82f04b853484d24ba640448ad01f11d8471d07e30013a72e447b11efd2aa2e5554a552d5430db460a3b9136423191c0271095e3b7cfda55750284bc104d1789693369c84a5065542))) else (if page < 27 then (if page < 26 then 0x17592ed05f07cb3f350011c855fe312c8c734a14210ac481b090139b376154f464579f5e8cfab25b53763795212374c5c846d47d535b46130a8cbf5311936d48442a22fc53590aa52d44dd13820d814b7507516d3788dcb4b88ddf1d602e23fa47ba177953f2ad0da9207d1b94db13ad else 0x28b80a604748a1240cb2623d05f818904804e8016f056cc3c37780980b5536b0add5a6191818e4ca41e1066c15a46387b238111860d2034c120536f3780e9b0f051ca13b492e0550f4630f53d5188d0f953e4911446d1da2ec8024221552f54b87054cb4b233c6ca213d89128376879e) else (if page < 28 then 0x2bc670262886c1770fd92fb84d6055821907b4210171498c2f007dd0ab4368137479424981980a693704f00fb33ec8a7d40808874b492ce246417345655391be11b33d1545d43dca04282d38d41cca301b28f5644f45cf290d15337e9440216c6c8170893b4ec47f94b78d2423e913a else (if page < 29 then 0x5992dd37392e302307ac274021612f0165508c73f02b92e539f532537492604c902022e1c10445f543a1da57a8435d2bd37c1025051843b02a464507ac7c31d84754184451b4b9159d034938049152c84df419c20706e8086090f10801db24b158604b092b55452d955413231db00bb else 0x2cb513c43c44963ee471d2b5cad9485874a4b052414bb92ca4731090499878449a0ad81d00a10269887222fd36910912c31dd426e0790c3706a0e271d047930bd49755708a1a4b00efa287523a432c15f05a41b211dc5ef123c5fb13f06f428bd37f06bc28917d93102738e034f9c1d4)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x4dd419132ece98083c1b309909793b20298439432e4b982af17c44e21f60e2f36b8df918785e5358d3771f50d093c7153d4c852ba4aec1611510aa12a802670701318487d12e440d0ea37901c918cc49a125c4a128049a82a0c16243e04a011002b951150e90b2512a3111251286479a else 0x48f11ab32582db23100e012404c82351015236923b00d076656a0b6e00b4a0646a85b81da05f912e01fb1ce8b4416f873046a408d1cd933654b48c837a114a1bf8de9037400c528d4a408cc22200182200040015008401f007001b00500110f303cb002400f000422300cc224010c801) else (if page < 33 then 0x1b60aa8111840136c841e1e050b1141c1b8514c7d2069004c287c41110d07dc1d948f324cd033408905d4c008d94e3817a329929c43281bd3ec0e2d124c0f63ff00a43688e8838088b74ec016d11ac18826ed3f6516515b1c7d0d506b8da31cdd1be2d708f83dd94b609c441337a88f9 else (if page < 34 then 0x4380b4851482d90b6003823dc4021c7911e24a12e848155853c58ea01378f0a2334c9332b1228025c02c48e530e302120613e82e95058b7024353f122f851604c446a02842761c908b4173472804b411a046c0bf3fac1e01df419f3a584331418ea31d082ac3c78ec63c9c0db3178e79 else 0x537491e2450441242472e37153582ae047522944720418e7804bc132084d0c6229130423f08fd2274092379827b3a38094132409e39095c1235cdcc09e80a80cd827922e840d2304b5b16dd018059c1a6032153a18d44ab4018ffd43d0e2438a04d9026c97343d446712285d80c60461))) else (if page < 37 then (if page < 36 then 0x43790df1e492cb4ae445846e8438433d3ee54c847902241521ca4407127c09f01bc0b03f407b809b0d133444d1521a486f10c803a11a44161c8c42b4c052562cec42a4fe443710404273ea447d110c418099817b4c3d2a41e981ac1f641b111c441913c07ad13c49a032800951dc81ab else 0x19dc8ae1ce085a27244392eb4e4c15a4bec2a7cbd018c876f02ac40e2ae876215ccda61d8c7913ec4fbb2e1042f2bd00391ce4e7f32609b703c004d16884b3266c58408789693e6d19d5500b8e27d101b3e9449121a0b9f24289af38d443113541d524392bc23c085e22bc74d2e34e87) else (if page < 38 then 0x62d180060098a05f6189862598715f358ee60d58a8606d843610987b629180b626983061657d764798c360cd8996481892627d867611583e5fd98e763a185861018ce60dd9425fe57b7645993361e981364ac5f338388b02f493b44a8d1d90bf8588161c6742f540a50b851e0069402f else (if page < 39 then 0x62d97d4621588360e192263e583964b9808614583f642982a620581763a97d560518c4625d88860698b55efd90960d9849624584a61557e85f4193064a17c65f1584f647d84d64417f55fc189561bd7df5f8d7e25fa58f5611188061f187d60d17d35ff98a35fd17c460a57d25fed818 else 0x19445f7187861217c061a57c76119902612d8f764b584c))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3e8102021c11404a0055019412200200b0017803e01a80600368045055804401280ea008402f03cc047045409701ac06e03300a30054106033410701bc10401740cf02140d301b0067001c11905180f4046011d04f409900b415503880ed01680720164049018803501b40d0036407f else 0x5a816a02bc16a01e8001005802a01dc0b400c014a00181530404084022802800e4058040c069016c0df00f4092038c09800a405f00481330338110022008f00f00c205a812305300c9023407e01a0061034412503ec15105a40630428000030008200ec105038413901200ec00640ca) else (if page < 3 then 0x5a816a04bc08901ec0db00c816a040016305a807905a815705880e005a00b805a805405a802c04a416a05a80b302a816a042408105a816a014c16a05a808c05a810e059c026009c07d03f00dd00340cb017015b019816a03b80f8019014800ac04b00fc0b200b8033052c07802c416a else (if page < 4 then 0x5a816a05a816a020c0a405a807405a816a03600a9010016a05a816a05a816a05a816a05a804305a816a01f016a05a816a05a816a050816a03d411602e411702f400f035016a03dc16a009016a049c152057808e05a804e01cc0de05a8071027c16a05a804c05a816a05a816a0278050 else 0x5a816a05a816a039816a03fc16a05a815a015815805a80bf051c0a605a80f005a816a05a816a05a816a05a816a05a816a05a809c053416a05a816a05a816a035c16a05a809b05a816a05a816a05a816a010405105a816a02e80a005a816a05a816a0498005015c16a03c416a05a816a))) else (if page < 7 then (if page < 6 then 0x5a80e705a816a050016a05a80f905a816a05a816a00d00ac043416a05a816a05a816a05a816a05a816a05a816a044c16a031816a05a816a05a816a04e00bb037016a03540c4013c16a05a80eb05a816a05a816a044816a024c16a05a816a05a816a029c16a05a816a053812a05a816a else 0x3f811b05a816a04d016a007c16a05a816a05a816a05a816a05a816a05a816a05a816a05a80d205a816a05a816a05a816a00080e4030410b004416a04ac16105a816a05a816a02b816a043016a027416a049016a05a816a042016a05a816a05a816a05a816a006c16a028416a05a816a) else (if page < 8 then 0x5a816a05a816a05a816a05a816a05a816a05a813105a813705a816a05a816a025016a05a816a05a816a05a816a05a803a020016405a807502f0096022c14f05a816a04b416a05a816a05a816a05a804d00e000e035816a05a816a05a816a05a816a05a816a05a816a02ac16a05a816a else (if page < 9 then 0x4d816a008c16a05a816a05a816a03200e805a816a05a816a028816a05a816a05a80be05a816a05a816a05a800403d814100280c705a816a059816a05a816a05a816a05a816a05a816a05a801005a816a007416a05a816a05a816a05a816a05a816a05a816a059416a007804605a816a else 0x5a816a05a816a043c16a000c16a05a80b505a813b05a816a051416a05a8121046816a003016a04f816a050c16a05a816a05a816a05a808605a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a80e5047816a044416a05a816a0510042)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a025416a05a816a05a816a05a816a05a816a05a816a05a813c05a816a05a8132008016a05a816a else 0x5a816a05a816a05a816a03a416a05a816a05a816a05a816a05a816a05a80b705a816a05a816a05a80b605a813f05a816a048016a05a816a05a811c056416a05a80ad05a816a05a816a05a802505a816a05a816a05a816a05a816a05a816a05a816a05a816a047c16a05a816a05a816a) else (if page < 13 then 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a057c16a05a801305a816a058016a05a816a05a816a05a816a05a816a055016a05a816a05a80c505a8052024016a05a816a05a816a05a816a05a816a05a816a05a816a05a816a else (if page < 14 then 0x5a816a02a016a05a816a05a816a05a816a05a816a008816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a030c16a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a057416a05a816a else 0x5a816a05a809a05a803105a816a05a816a05a816a05a816a05a816a05a816a054016a05a816a052416a05a816a05a816a05a816a05a816a05a816a05a816a05a801805a816a05a816a05a816a002c16a05a816a05a816a05a816a05a816a05a801405a816a05a816a05a816a05a8036))) else (if page < 17 then (if page < 16 then 0x6816a05a816a05a816a007016a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a005c16a05a80fd05a816a05a816a05a816a05a816a05a816a05a80ef05a816a05a816a05a816a05a816a05a816a05a816a05a816a else 0x5a816a05a807605a816a05a816a05a816a05a816a05a816a05a813505a816a05a816a04b016a05a816a05a816a024416a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a) else (if page < 18 then 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a01c016a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a else (if page < 19 then 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a803705a816a05a816a else 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a else 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a) else (if page < 23 then 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a else (if page < 24 then 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a else 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a))) else (if page < 27 then (if page < 26 then 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a else 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a) else (if page < 28 then 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a else (if page < 29 then 0x5a816a05a816a05a816a05a816a057016a05a816a05a816a05a816a05a816a029416a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a else 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a813a05a816a05a816a)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a else 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a) else (if page < 33 then 0x5a816a05a816a05a812e05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a else (if page < 34 then 0x5a816a05a816a05a813005a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a8009 else 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a))) else (if page < 37 then (if page < 36 then 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a else 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a) else (if page < 38 then 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a else (if page < 39 then 0x5a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a05a816a else 0xf205a816a05a816a05a816a05a816a05a816a05a816a))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x5b81dc07e037ee03f01b80cfb80e406e027b503a80d404b6a07501e80d6cc0e6037019d980ec06e033e603b01b80cecc06e035019f603701a80ce5e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00eaf03780bc04fbc05e027007ef01780ac01f780ac04e00ffc06e02f013d380dc04e007a701b80bc04f9c06e02f013ee02f013801e040c2041010d08184042011a1020808402384082021008e1020808403384042019008c101080640238404201d008c101080740238404201f008c1010807c0233205900c8026640b202100ccc8084032017ee05701b805e5c0ae03700bcb80dc02e007ae03700b801ea806402a005880140060020008803801800888024006002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a00300100044018008a2021008803e4402200f004c201100780264411e011007c3811c04e017007801e00a00347813c05e00f8f027804401f1e02f008803e780bc02200f9e01f008803ef00f804401f3c02200f003de011007801e4806402200992011004801648044012007,0xd930d640d360d080cd90caa0c7b0c4c0c1e0bef0bc20bac0b480ae40a800a1c09ed09bf099109640937090808d908ab087e084f082007f107c3079507670739070b06dd06af06810652062305f405c605970568053a050c04a8044403e0037c031802ea02bb028e025f01fb01cc019d016e0140011200e500b7008a005c002e0000) else (0x52428349088d2019006802c0140092046022520190058028012408c044004520190068028012408c04400452019006802c014009204600452019006802c014009204400469024811401364092045004e902c812408ba40a2049022e481a4092047d2049023802748144092047a303180cc04e024011c084006a303180cc056027011c084006c7027811c00f8e049023801f1c0ae049023d7024811c00f9c0ae049023cf024811c00f5c09e049023e2813408a005c502a813408b5409a045002e2812408a005c502a812408b54092045002e281340920459a049022801728134092045aa04d024811682137a084be82111a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101e00e00600208102080f40430204101f8086fc07e037017ff01f80dc05ff80ec06e02ffe04101f80befc08203f01bff02080fc06f0407e03700fc101f80dc05f0407e03b01bf902080e4033e408203901af901c80dc033e408203901bc101c80dc033e407203701ac101c80dc06be40ee03901bcd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00e006e02600b5b81dc06e027,0xe3f0e290e130daf0d4b0ce70c830c1f0bf10bc30b950b670b380b0a0adc0a780a1409e509b609870959092b08fd08cf08a008710843081407e507b70788075a072c06fe06e806d206bc065805f4059005610532050304d504a8047a044b041d03ef03c1039303650337030902db02ad027f0251022301bf015b00f70093002f0000)) else (if page < 3 then (0xf207502c8156a80d403a01700b00550290112a80d402e01600aa0520220052a80d403a01700b00550290052a80d403a01700aa0520220052a80d403a01700b00550220053a81740aa045d302d815c0a7a607302a814f4c0b6055029f302d81540a7a605702a814ed815c0aa0538103881840a3a20710288047440c2051008f10308144023a2051024804788144092011c20510248047440e2051026f10288134023840a204d008f1030814409b4409a049008f1028813c023840a204f008f1030814409f4409e049008d10278134023c40a204f026d3c29b4f097ff037817c09f4e06701780a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801dbc0be04f007e781bc09e047de04f023803ef813c08e00fde05f027811f7813c09600fbe04f025803f7817c09e04b9e04b023803f7813c096047be04f025811e9a149a685069a137a684be9a111a603300d8050026812808800ca603300d805c028013409400ca603300d805c026812808800ca603300d805c028013408800ca5843e9406a02d013809804b021002a940ca035016809c04b021002b2c0b604d025e5813c09a04bd604f026812ed813c09a04b,0xdc00d920d2e0cca0c660c020b9e0b700b410b120ae30ab50a860a580a2909fa09cb099d096e0940091208e308b508870859082b07fd07cf07a1077307450717070106eb06bd065905f5059105630534050604d804aa047c044e042003f203c403960380036a0354033e032802c4026001fc01980182011e00ba008b005c002e0000) else (if page < 4 then (0x1fc0be05b027ff02f816c0af7c0b6057027ef81fc0c205ffe06102f807f7c0c205f027ff030817c09fbe06102f815f0817c0ae01ffe06102f815f0817c0ae04ffe06102f816f0817c0b604fc205f02d815f740fa05d026fd02e813403bba07d02e8157740ba055026fd02e815409bba07d0308177e81840ba01dc205d0268077e81840ba04dc205d02a8077e81840ba055c205d02a8137e81740b604dfa05d02d8156e816c0aa04dfa06102e816f081740b604dc205d02d8156b00d803001640ac0540240063640f2059024f902c8124033b20790308167c81840b2019d90308164093840b204900cf90308164093b207902c8157c81640aa019d902c8154093e40b2055024e102c8154033e40c205902ae102c8154093b205902b8127c81640ae049c205902b8067c81840b2057c205902b8127c81640ae055b205702a8127081640ae055ab8536ae141c205f02c815eac0d603b01780b0057029011aac0d603b01780b0057029005aac0d603b01780b0057023005af815c0a6017be057029811eaa14d,0xc1d0bef0bc10b930b640b360b070ad90aaa0a7c0a4e0a2009f209c4099609670939090a08db08ad087e0850082207f407c60798076a073c070e06e006b20684065605f205c3059505660538050904db04ad047e0450042103f303c503970369033a030c02de02b002820254022601f801e201cc019e013a00d60072004400160000) else (0x5c42837109bdc425f71088dc010007103701b00d00500185c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b00d00500187881c40da069f103881bc0d30207103781a7bc0de04f017ff037813c05fde06f03380bf7819c09e02ffe06f03380bff81bc0d602fef03881bc05fde071037813f881bc09e02fef03f81c40dffc0e206f017ff03881bc09fc40de067017ff03881bc0cfc40de06b017f103781ac09ffc0e206f035fc83a40f2069b403a00e00690330190090028e903c81a4093d20710348127a40f2071034f903881a4093e40d2065024f10348194093e40e2069032f9034819c093c40d2067024f903881a40cf610abd842ab610a6d84293610a0d8426f61097d842236004001840bc05c02c01400416007002000c205e02e01600a16007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041c206102880870817c0ba059af03780fc05f02d015809c01edf03f817c09fbe07f02f815ff817c0ae01ffe05f02b813f7c0fe05f02def817c0b604f,0xd2f0d190d030ced0cd70c730c0f0bab0b470ae30ab40a850a560a2709f909ca099c096e0940091108e208b408850857082907fb07cd079f07710743071406b006810652062305f505c70599056b053d050f04e104cb04b5049f04890473045d0447043103cd0369030502a1023d01d901aa017c011800e900ba008c005e002f0000)))) else (if page < 7 then (if page < 6 then (0x2f808003e81e80e806c02e00f2f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3e81ec0ea05dfa07b03a81b6f40fa03e01ec0e406a02d00ebec0fe07b01dff03d81cc0b7f607d03d80efec0fa07b02dfd03d81ac0b7f40f607301dfd03d81cc0b7f607f03e81eff81f40f603bfe07d03d81cef2171bc8586f2157bc8556f214dbc8526f2141bc84def212fbc8446f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f206901cfc81e40ee069f207703a81a7dc0ee05701bfb81fc0ee037fe07702b80dfb81cc0ae037f703c81dc06fe40ee05701bf903b819c06ffc0f207701bff03c81dc0afe40ee07301bff03c81dc0e7f40ea05501af903a815406be40ea06501af903a81940abea07d03c81d7e81e40ea035fa07903a8157e81e40ea065fa0750398157c81d40e6055fa07903a81cee2161b88556e214fb88536e2149,0xcaa0c460be20b7e0b1a0ab60a880a5a09f609c70999096a093b090d08df08b1088208540826081007fa07e407ce07b807a2078c07760760074a06e60682061e05ba055604f204c3049404660437040803da03ac037d034f032102f302c502970269023b020d01df01b101820154012600f800ca009c006e00580042002c00160000) else (0xd904c8254113b20a104c82576417209904bdc82841320979904b8254113ac0b604f025c12408600b6b826412e017d705b826412f32097043805f5c132097043db826412e087d704f826412f3e09904b821ee416a09904ada826412a015d505a826412b6a09904a8216d413a09904ae802c01400910470230111a00b00500244118088008688284122011a104882340239c0ae04f024011e08a00767823c10e00fcf057823c10f9e09f047821ebc13e08f043e7824411e087a904c8224013920a904c8226a4132091044d48264112085a904c822410f0104081840830104081c40830104081c40c30207103081060208103c8106040f2061020c081e40e20418103c81c40c30207d0308106040fa071030c081f40f20418103e81e40c30207f0308106040fe071030c081fc0f2041bf85e6fe171bf8586fe157bf8536fe141bf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe077037817efa171be8586fa157be8536fa141,0xc200bf10bc20b930b640b350adf0ab00a810a520a2309f409c5099609670938090908da08ab085507ff07d007a1074b071c06ed06be068f06600631060205d305a405750545051504e504b604860457042803f903ca039b036c033d030e02df02b0029a0284026e02580242022c01c801640100009c006e00580042002c00160000)) else (if page < 8 then (0xff05f82bc13ffe0bf05d82bffc17e0bb05bdc82d4132039f905c82d4133720b50548266e416e0b504cfb82dc14e037b7053825c06f7e0b7053825fdc16e0b301bdb82cc12e037f705b82cc12f6e0b305380dedc1660a704bdf82dc166097f405e02e016a0b20520252f01700b50590290128034f405e02e016a0b205200d3d01780b50590290128034f405e02e016a0a404a00d3d416a0b304af902e816c0b30510248065760b505980cfcc1760b5059dd82dc16a0b3ee05f02c015e0aa04700bbbc15e0ab053d782ac14e08fea05d02b81560a204500aae01600a90530290110028e805c02c01520a605200a3a41620a9044f482a414e089e905882a414f620a90538226d815c0a8053828810c026e605b02b81500a7051009b9816c0ae053828810c026af053821c04fce0af053821ea414e087013f382a414e087b7054829c04f6e0a9053821ebc1520a7013f382bc1520a7b705782a414fc00c00508278138090010708284132021e10508264123c20a104e82668413a099048f0828413e099a104f8264123c20d90508267601700a004c8258128088b8050026412c09404400636014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c0280132094044006364172099044dc8284132019,0xecc0e9d0e6e0e3f0e100de10db20d830d540d250cf60cc70c980c690c3a0c0b0bdc0b860b300ada0a840a2e09ff09a9097a094b091c08c608970868081207bc07660737070806d906aa065405fe05a80579054a051b04ec04bd048e045f0430040103ab037c034d031e02ef02c002910262020c01b60160010a00b4005e002f0000) else (if page < 9 then (0x76034019a0ca0620230099d80dc068033419408c02676037019a0ca0620230099d80dc068033418808c0266e833418a04ddd068833409bba0d10668237741a20cd062ee833419604ddd066832c11bba0cd0658317741a20cd065f5833c19604bdb067832c097d60db067832fac19a0cb025e7833419604beb0678334197b60cf066832fa01b00d00648318188088d8068032418c0c40440123a01a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c40440123a41b20c9024ec8344192049e906c8344193b20c90628127a41b20c9062f483441920c5d9068832418bd20c90638127a41a20c9063f4832418e0c5d9064831c18bae0c7043811f3c18e087023eb833c18e087e7064831c10fae0c9063821f3c1920c7043ea03301900c50610210089c80d406403141840840227203501980c50610210089ca0c504281175418a085022e6831410a045e5066831410baa0cd06281175419a0c5042f2835419a0c5c9062821408bca0c90628217541920c5022ea832418a085e506a832418b9a0c906281179419a0c9062ea83341920c5c005f82e816c0ae04f00fbf81800bf05d02d815c03efe06002fc1740b604f00fbf81800bf05b02b813c03e,0xe570e010dab0d550cff0cd00ca10c720c430c140be50bb60b870b580b290afa0acb0a9c0a6d0a3e09e80992093c08e60890083a080b07dc07ad077e074f072006f106c2069306640635060605d705a80579054a051b04c5046f041903ea03bb038c035d032e02ff02d002a102720243021401e501b601870158010200ac00560000) else (0x708364192099f906c8354133b20d50648267841b20d504cec835c132059f906c835c133b20d70648267841b20d704cec835c1aa099f606f03601ae0d2063015b781b00d7069031812c056f606f03601ae0d204b015bd81b00d7069031812c056f606f03601ae0c604b015bd81bc0d7069031812c056f706b831c12fbe0d7063825fdc1b20d702bfb837c1b20d7f706c835c1a7b80d806a834818809402a7a03701b00d506902500a9e80d806a834818809402a7a03701b00d506202500a9ea0d50628157d41ba0d5062ec835418a055f506a834c18bba0d50698317c81b40d60698308124052f306b83541a7b60d706a834f801a20ce0660320120050f0070034419c0cc0480143c01c00d10660320120050e106882440a3e20e10688247c41a20c9048f08344192051e10688324123e20e10688327c41a20cd048f0834419a091f1070834419ba20cd0648247c41a20cd064f0834419a0c9e1068833c123e20e1068833f4419e0c9048f8834419e0c9e1068833c193a20cf0668247c41a20cf066e8833c19a0c9ff077837c19fdc0de068033c1940c60477703781a00cf065031809dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809ddc0de067832818c08e0276f834419e0cb,0xef30ec40e950e660e370e080dd90daa0d7b0d4c0cf60ca00c4a0bf40b9e0b480b190aea0abb0a8c0a5d0a0709b1095b090508d608a708780849081a07c407950766071006ba06640635060605d705a80579054a051b04ec04bd048e045f0430040103d203a303740345031602e702b80289023301dd0187013100db0085002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0xf10748394193d20e706482a7e41d20e7054fc83a41ce0c9f1074839c153e20e90738327d81dc0e8073831814c066f407603a01ca0c40520192000e106f03701b00d00507083781b80d806802800c10007083781b80d80500182000e106f03601a00a00304001c20dc06c03401400608083841a20a18083841ba0a1e106e834414301070837c14301070837c1a3c20df06e8286020e106f8377841be0dd06cff03801be0da06b02780bdfe0df067817ffc1be0cf04fef835c13e05fff06f835c13fbe0d7067817f7c1ae0cf04fff837c1ae0cfff06f836c19ffe0e106f817ffc1c20df04ff0837c19e05fe106f833c13ffe0e106f833f841be0d702fff83841be0d7e106f835c19fc20df06d833e020fd0708377801ba0da06a033013805cfd06e833413bfa0dd06a8177f41ba0d504eee835419a05ddd06a833413bfa0dd06a8337f41c20dd02efe83841ba09de106e83340bbfa0e106e8337841ba0d502ef083741aa09dfd07083741abc20dd06a8337f41ba0db066ee836c1aa0cde106e836c1abf00e006c83581a80c802c7c8364132059d906482640b3f20d90648267841b209902cfc83841b2099,0xd500d210cf20cc30c940c650c360be00b8a0b330add0a860a2f09d809a809780949091908e908ba088a085b080507d607a707780749071a06eb06bc068d065e062f060005d105a205730544051504e604b604600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000) else (0x7f83f41f607bff07e83ec177fe0fd07d836ffc1fa0fb075ff83f41f60f38003e41ec0f407403601710007c83d81e80e805c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d01d00d805c01e2020f907481e6020f90748366020f907b83a7e01ee0f2073035816c076fe07b83c81cc0d605b01dbe41ee0d703bff83e41ee0d7ff07c83dc1cff20f7079835fd41aa0b503afe83d416a075fd07a835416bfa0f507282d7e41ea0b503afc83d41aa0b5f907a839416bfa0f907a82d7f41ea0f305afd03d81e80f306902c80e50007883b81d80e806802c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c3c41d20d1038c041e20e9038c041e20e9058c041e20e9068f883bc1d20718083c41de0e9fe07803bc1d40e605701bbfc1de0af037ff83bc19e06fff077833c15ffe0ef075833fc41de0cf037ff83c41de06fff07883bc15ffe0f1077833fc41de0e7067f883bc1d60cffa07703b01d60ca05501abe01e00e90730390190068e906482a40d3f20e905481a7e41d20c9034fc83a41920a9f107482a40d3e20e906481a7e41e20e9054fc83c41d20c9e90728324153f20e907282a7e41d20e5064f883a41ca0a9,0xe170de80db90d8a0d5b0d2c0cd50c7e0c270bd10b7a0b4a0b1a0aea0a940a3e0a0f09e009b109820953092408f508c6089708680839080a07db0785072e06d70681062a05fb05cb059b056b053c050c04b604870458042903fa03cb039c036d033e030f02e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 13 then (0x1b705b6d4069b30596bc15daf0176a4051a705369c04da10506840419900c65c12d9700b6541299500a6441218f04763c01d890446240110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06b83501a60d0066032c1940c806383110007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca06383110107f03f01e00e00600202020fe07c03c01c00c00404041f20f1040c041fa0f1040c041fa0f1070c041fa0f9040c041fa0f9070c041fa0f9078c041fe0f1040c041fe0f1070c041fe0fd070c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07d03b81bc0be03f7f83e81ec0ee06f02f80fdfe0fb07782fffc1f60ef06fff83ec1ee0bfff07d83dc1bffe0fb07b83be020ff06f82fe020ff07782fe020ff077837e020ff07b82fe020ff07b83be000fd07d03d01d80dc05e4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f90107e83d40fb0107e83d41bbfa0fb06e81f7f81f60f2075036817407afd07d83ac0f7fa0fb07582eff41f60f303dfe83ec1e60bb,0xf9d0f870f710f5b0f450f2f0f190f030eed0ed70ec10eab0e950e7f0e690e530e3d0e270e110dfb0de50bed09f5099e0947091708e708b708870857082707f707c707970767073706e00689063205db05850556052704f804c9049a046a043a040a03da03aa035302fc02a5024e01f801a101710141011200bc008d005e002f0000) else (if page < 14 then (0xb705a824406e035008e482cc1220490198046d414e09101a809c023f609904881ec032011df04c82440be019008ea826412205500c804734132091026806402396099048812c032011c904c8244092019008e2826412204500c8046d413209101a80640236609904880cc032011b504b824406a017008db826411e03700c803e01080402080ff83fbfe07efe83f3fa07cfd83ebf607afc83e3ee076fa83d3ea074f883c3e2070f783bbd20e8f481a3c20e0f08183be0deef817bba0dcee8173b20d8ec8163ae0d6eb815baa0d4ea8153a60d2e9814ba20d0e881439e0cee7813b9a0cce68133960cae5812b920c8e481238e0c6e3811b8a0c4e28113820c0df82fb7e03edc82e372038,0x84c080307ba0771072806df0696064d060405bb0572052904e00497044e04370420040a03f403de03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x28c1200109001180424c120010fe03f002ff011607cfc03e002fe0116078f803c002fc0116070f0038002f80116060e0030002f50116054d402a002f3011604ccc026002f20116048c8024002f0c0178008b0206001000175c08b0175700b80175008b0145400a00172608b9004580424002000bf106783340e204f026fe833416a07d02680d7541960b502a812c06bf20c905a81e4092035fd05b82d40fa03701ae482dc16a04901b80d7ec1a60b303d814c067f20c905981e4092033fd05a829c0fa035013e482d414e04901a809f4c1660a702980cc04ffa0e104c81f40c2019fb06682640f604d00cf0833413206102680677c19a09902f8134033f20c904c81e4092019d306482640a604900cfc82dc13207901b80678416e09903080dc033fa0b504c81f406a019f905a82640f203500cea82d413205501a80673416a09902680d4033920b504c812406a019b705a826406e03500cfe838412207d0308047c41c20910388184023e20df04881c40be011f106482440e2049008f0832412206102480477c19209102f81240239a0c90488134092011e106282440c2045008f882dc12207101b80472416e09102480dc0238a0b5048811406a011,0xde20dc00d9e0d7c0d5a0d380d160cf40cd20cb00c8e0c6c0c4a0c280c060be40bc20ba00b7e0b690b470b250b030ae10abf0a9d0a880a660a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 17 then (if page < 16 then (0x1f80ae03e00bbe015c0780177802b80e002ee0057018005dac0ae02b00bb5015c0540176702b809c02ecc057013005d900ae02400bab808602ec0057010005dfc0a803f00a3f015007c0147c02a00f0028f005401c0051c00a803000a3581500560146a02a00a8028ce0540138051980a802600a3201500480146182a0051500430146002a0080028b605400d80515c0a801700a3e0146078f803c008fc0146070e00518183800c0023d402a008f20146048c8024008f0c047800a30206001000475c02e011d4028c05150028011fe024c0f9f009303c78024c0e1c00930306a024c0a99809302664024c0918009302054024c05146093fe04801f8021f809003e0043e01200780087802400e0010d60480158021a809002a00433812004e008660240098010c804801200218609000848010c021800900200042d812003600857024005c010,0xa2d09fe09cf09a009710942091308e408b5088608640835080607d707a80779074a071b06ec06bd068e065f063d061b05ec05bd058e056c054a0528050604e404c204a0047e046904470425040303e103bf039d037b03590337031502f302d102af028d02780249021a01eb01bc018d015e012f010000d100af008d005e002f0000) else (0xe046efddc6dbd886b1fe07e01f80f9f80f803e01e3f81e007e0387c03c00f0070fe07001f80c1f80e003e0183e01c00780307803800e0060f806b01e00ade00d6038015b801ac06002b7f03500fc054fc06a01f00a9f00d403c0153c01a807002a7003500c0054d606a01580a9f80ce03e013be019c0780277803380e004ee0067018009da80ce02a013bf819807e0267e03300f804cf806601e0099e00cc0380133801980600266b03300ac04cd40660150099fc0c803f0123f019007c0247c03200f0048f006401c0091c00c80300123581900560246a03200a8048ce0640138091980c80260123e0186078f803c010fc0186070e00618183800c0043d40618153500a8043c8061812320090043fe06001f8081f80c003e0103e01800780207803000e0040e00600180081ac0c002b01035018005402067030009c040cc0600130081900c002401030c180040c002181032016c04801b7f02b80fc02e,0xaec0ad40abc0aa40a750a460a1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756072706f806c9069a066b063c060d05de05af05800551052204f304c4049504660437040803d903aa0388036603440322030002de02bc029a02780249021a01eb01bc018d015e012f010000d100a20080005e002f0000)) else (if page < 18 then (0xde069033f50348197cc0e7d606be5032e7032fb02d812fd816c0a7ec0be05bbe05b025df02d814ee816c097f408203d8203d00ec101e80d7d01d80d6080f4077ec07602bec06602bfc07602be2031008f102080c6080c4023880bc0230406202fed036de80f768037680f7d006ed012fa025da02bac01be80aeac057ac05e02bec05e02bd404a005be01f007ed816eec0773e01f8d006cd0088037a011006c401a005f005c7013801e3805c00f1c01e0079c01e007b803c00f3802400f7004801fc0120078a025002c500a8016500a80162802400b2802400b500480161c00f0a005,0x71006ef06ce06b906a4068f067b065a0639061805f705d605b50594057305520532051104f004d004b0048f046e044d042d040c03f703e203ce03ba03a703930380036c035903460331031002f002d002af029a02850270025b023a021b01fc01eb01ca01a90188016801490129010a00ec00cb00aa008a00690049002a00150000) else (if page < 19 then (0x39416a0a5b50528216d41520a5a7051ef82fc13fbe09f04bdf827c12fbe0a104fdf828413f4209f047d0827c12fba0a104eed02e813c09c049022b6c177b609fbb04fcf824eec13b3a0939f04ee9824ecc1272e09395049e6827411b9a08d042ce823410b9a091046ce824411b2208d042e5822e3c1178e0a7043e3825c10f4e097043e3823c10f4e08f043cb823c10f4e089043c7822410f8a089042e1028812408a04302130c10f4608793043c5821f0c10b4608593042c582161c10bec0e6033f6077039fd0368137881b409bf40e206de206d032ed0358137e81b40d7c40da06bd604b015fb035812fd81bc0d7bc0ce047,0x796077407520730071b06f906d706b506930671064f062d060b05c205ad05980583056e05590544052f051a050504f004db04b90497047504530431040f03fa03e503c303a1037f035d033b031902f702d502b3026a02550240022b0216020101ec01d701c201ad018c016b014a0129010800e700c600a500840063004200210000) else (0x1ac0b604f025c12408602b80de6607203501980c804201144012004f02680bc040011dc06803341940c402679834c167f60f3059fd83cc1a7ee0f3059fb83cc1a7f60f7079fe83b419bfa0ed072f883b419bfa0f1076fe83b41d7f60ef075fb839c14fd20e7053f4839c18fd20e5062fa83a41cbe40ea07303901840a2f3073f5839f94147e60e5fb06d832fec1b60d3db069832f7c1b60cbdd06d832f741b60d3df06e836f4c1878e0c3c5061fe82f416b7a0b504ede82ec16bf60bb059dd82cc1577e0bb059f882c4123e20b1054d882a4123e20b1057d882bc123620af054f602f01600aa0520233b411bda0bdbd046f682969411bda0b1b1046de82c6c414b5608dab052d882afac1760abeb05782aeec15e0ab,0x8a9084607ef0798074f072d070b06e906c706a506830661063f061d05fb05d905b7059505730551052f050d04c404af049a04850470044e042c040a03e803c603a40382036d03580343032102ff02dd02bb0299027702550233021101ef01cd01ab0162014d01380123010e00f900e400cf00ba00a50090007b0066004400220000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0x3c81c00c005b02cc1440a10490240064020ee075834019e0cd063023809d840a9051026412408a044c001c20de06c0334140060ee06382f815e08701778038010007103601840b805802b814009e030017c001fa0f407602f01700b605a829014409203e00d0065f60b60598288124032d006782c015e0a00488230111f20dc06c035419a0c905a82640a98e0c2053828812408a0425801c008003081700ae055028013fc015c09004001c40d805002780c005e0260100047b01b80cf066831011804cec06e03341940c90460132c00e003081700ae055028013c0416007002000fa06102b81540a0020cf066832c17409e04e0248115e80bc05c02d413208501a7d03b81d80eb067833415406ab0038010007d03081540a00490107a03541780b805a8214069e00e004001fc0e206c030817009e03001077033c1840be05a82c015e0a5051024811402ec2051024812208d045021bb41400910470220021e80b805a825011a034b0038010006102a814009a0490105801c008003081700ae0500248082000f107703a01a00708003841b00d7068033c140060a6032418a08503601700aa0500268033e41ea0ea073030816a0a2f806c82640f006102cde02e016a0a404980d34c17a0b605a82cc1440920197e83ec1d609e04e0248115c00c005d828413c0900107702f815e0a604700bb4014009104702200216007001f40e206102f014009a020f405c02d416409401a61028813209204882281134806401a00ae0550280134092046a603a01b00c906302200d805c02a814009a0480064001fe0eb06f02f815e09e04e024811407ec906102881320920450227601ae0c205c02d41440a004c824812208a00c6c035c1840b805a82881400990490228110018ff06002fc08003f01bff03e010007f03c81d80dc06802f016007c038b0038010006102a814009a02000cde01f008003c81d80ea06802a80e3fc1fa0fb04f027012408afa05f02f01760b20557203501980c506102100aa04db803c010007f03881ac0a0030b0038010006102f01540a0020bf03f810007f03d01840ae03e01bde01f008003f81e40d005801c00dfa01700b005180a3f41f20bc05c028c069fa0e106e82e813c0920454001c20db06c0340140060,0x19a6191c18b91863180c17c3171f166d162415c1155114fb148a13e61390133a12c9125811f5119f113c10cb10750feb0f540efe0eb50e6c0dfb0d8a0d400cdc0c5e0c080bbf0b760b130abd0a670a1e09d50964091b08c5085407af072406ce063705a0055704c0044f03de0388033f02dc0278021401a3013200f600ad00570000) else (0xfd070828013a0940460073fc1e20ec07403841600af0385e416c07601f00e006e03201353019805c0280134094044e860f20397e83e41780b805a828c129700a304c8244051f20f105c028c051f00c004001e40ec07402c010407c03c01c00c2e01520a604401e40e2069bc03e010007903b01d00aa04100cff83f41f40f907602f016a07cfd07982f016e0b505480d2a414e09001b809c021fa0fa07a03b01c20bc03e7402e01520a604400a3f81e008003f81d80e206e03601780a003e0184001fe0e106e035c1400990306a83241560990440216980cc036017009a0490220046000fd070836019a0c90500183fc1c20df05d027012408aea05d02b81560a20454001fa0f707982ac0f9e20ec074033c1600af04881c3c41dc0ec074033c1600910387f83f41e20e805802bc0e1fe0cf05f02bc14c08e0177403081700af054828812408a04400a2e00f004001c40dc05001800af341920b505202641100858003f41f40e106682f00f9fa0f407403941880a40327402d41600a904c8220051b00b5050026412c08800c7f837816e0a004f823810f4c06601b00c205b028013c09a00cb803c00f207103601400920410185e418009004001400820380100044011f20c905a82a414c0880147c832416a0b00548290110028d8068032418c0c40548123801a20c004001840b805802080f0070020008f0030010006102e01600a004101e00e00600208803841a20c9018008002200c0047a036018609402a50018008002080f8070020be03f010007d03601ac0b803b97045021006e017ef05b02b81500a7051009b1814c096047022010ff00f004001e40ec07403881b00d005001c00c3801980c004001c40c205c02c013408804101c00c0041e00e004001fc0e206c03081700b005702800c005fd40b305702ac14408a0157c031410a078024811720120068030815409a0490180080022008d7064829813208e044021e900c8034015c0a00490220023841ba0d505d027812408ab083380dc05e028013c08c00ef007002000fa07103701840bc05802a8140061bc0dd068033c19a0c6062823809d6007002000fa06102f01540a0049,0x1894183e17db1777172016fb16a51669162d1596154014cf146c141613cd1377132e1297123311ea1186112210cc108310390fd60f730f1d0ec70e4a0de60d900d390ce30c8d0c370be10b700aff0a810a2b09c8097208db084407d30797074006dc06a0064a0601056a04b9041503bf037602ec0296023201dc017800e100710000)) else (if page < 23 then (0xd6468bcc0639cbc637c70611c6c60fc6860dc1c5d3c185d1b4c57fb4857ded60f803c554043021000c004de06d03601ae0d4063030812c09202b014ae20e004001fc0c205c02c014009f8009004001b40a004101c0080022008ec06e033418608c0267083701ae0cf0668280132060e506e03541a00cd0460133841b80d706a833c19a0a00304b815c06e01b80c005e02a0077c03c01d60e906401a25c0ae03f813c06e03001780a801d3a08d0430042f01700b505202500fa07903adc02c01520a404381e40e2069c8054829c090037013d2019006802c01540a004900880176016e0a9050026411008700c7c03c010007903a01c40d806802c0140070030a603300fa06c02a814009a04900672c09e04dfc06601f40f206c02a814009a0440208032f80fc03e81e40d80550268107c019807d036dc01e007d03c81c40a004902080c3a01700a90468220051c80cc06403141840840268126f00f804001f40f206802a81240714c06601b00b805502681240237807c032410007903a01440920388803c41c20b0050024411808802800c00400110060022920d603b01780b0057029011ba01ae0d506483101100870247c83d01780b50548250069f20e806783341920c2051026412408a0245e01f008003c81d00b005701c00dfb81da0af053023805df20c905a82c01520880147f83e41bc0d806b831812c056b803c010007d03881a00a0030b0038010006102e014009204100cff83c41c20dc06b8280132060b803c010007103601a0092030008fa02f016a0a904c8250069ac0d13fe0e106e03601a00a003044013209002c81400820190088032f20d603b01780b0057029011b601a00cf06483101100870245341c008003081700b005001053019807d0308140087fe0f707503901ae0c20515801c008003e81840aa0500100067c41b80d5066832411804c,0x154815301518150014e814d014b814a0148814701458143313f4136a12f9127c123311d0117a111710b3106a0ff90fca0f670f040ebb0e4a0de70d500cdf0cbc0c320bce0b9f0b2e0ae50a820a1109ad093c088a082607c3076d06e30672062905d30570050c049b043803c70371035903030292022e01cb0167011d00c700560000) else (if page < 24 then (0x2000fd076035418a0bc03e01566411204800870030010207f03cff02b810007f03b01b80bc03e01800bc054026bf03f81f608003f81d80bc05b01f5581ac07603981780b005702a811ba01ae0d006783241320880246b834019e0c90620264110048bf03f810007f03c81b80bc04101bc001fa0ef07603981c80dc06102f014407c8003f41f40ec06a82f00f90007e83d01d80e006a033017809c03e0173fc1fa0f407882f013c09c04902280f969c18009d021010330836818405a0217c02a00e2069024d301a80cc05401f40d80490140046a80e406a033019008403a01700ac04400ab481c80d406603201080455903901a80cc064021008a9607203501980c804201151c0e406a0330190084022aa83c80f407603a01cc0a4032b083980ec06e034019c08c026a482e80f403e01e00ec06402aa082e80f403e01e00ec06402abf82e80f403e01e00ec06402ab082e80f403e01e00ec06402aa081b007803001500900196103600f006002a0120032e206c01e00c005402400650413805c01e008003a0140065e410c046013005801c008003d541080440120050018008002d841080440120050018008002dd22d3828813c02200f5d22d48288045740b4e0a20115ce2d282880456a8b0209c00e5a82bf8270039698afa09c00e5540450210014004aa808a043002800d54811400ae8470307503900d4064e8470307303900cc064cc463706002e808003acc063506002e808003acc063706001032f18d4180040cc063705d00eb08174c15c02ec205d305400a3071744150028c185cf05400a3451984184042d1065f061010b811bb41c0060dde0e00306ee36283680b5b6c1b405add86c5db46b3,0x135212ee12bf128311ec117b110a10a710440fd30f480ef10e660de90daa0d6b0d2f0cbe0c340bdd0b860b2f0ad80a740a1009ac094808e40880082907d2077b071706b3064f05eb059f056d053b050904d704a50473043403f503d00384033802ec02a0026e023c020a01d801a601740142011000de00ac00870055003000180000) else (0x7c83601aa0b504c8258110018ff07e83e41e80ec05e027813809204501f2f008003f81e40e806802c00e006fd80bc05a82c0154091042f702c01540a8053023805c028d805c026412608800c6c03541700b504c8258110018d5064829013208c04402175c1920b804c825011008700c7f83f41ea0f1077830816a0a203e7b0378192099048021c0ac010ea05982b81560a20455302800cc06002000b805002681100820380107f83c41d80e806802c00e1fa0f307603701aa0bc03e01ee820ce03701780a004f023003bb81a00cf06302380c205f02b813be01c008003c81d00d006102a814009a0380107f83f41e20ef07303901840b505101f3d81bc0d7064826410e056b083e010007903a01a00b0038f807002000fe07903401840ae04d01c00835c1a80d00660324184099044021c0aa04d0247f02b810007f03b01b80bc04f01f00dc06002f013003a000fd07d03cc1d80b503e7c03801800a3040ff03e01c00c0040ff02b808203f01bff03e01cc0de06c035c18c0b604b01d80adfc0a802080fc06e028a603300d805c0280134018009002ff83f41e20d006782c00e1fe0fd07883401600af0387f83f41e80ec07003501980cb05e02700f805cbc03f41f00f505a82000f206802c00e31816e0a904c8238110087bc03e010007903401840ae03801bd801c008003c81840aa0500268082c00e004001e40c205c02a81400410007f83f41e80d505d027813809204501f2f00f807b82000f207403400e006ffe0fd07d83981c80c20517f83e41ee0ea0720308145f20f207503a41920c20516702c015c0a004b824411808a044021809e02f0086b82e014009904a0220031fa0f406c0354188094030817409b880a404a0230110085c805c02dc1600a4044021c0900288003fc1e20ec07382c0152070bf03f810007f03b017809e041017ff03b81800b605802bc14c09e04700f805dea0d4066031418408402a8137a605702afa03b01d00e50620293fc1b00d7069031812c056ff07e83d01d80dc05e01f3ee07902beb832414009904a022010e018ef83fc1afe20e906c03501a00cc0648318184088042015409a048a0030010004101f00e0060025fd07d83c41d20c9061028813c09c049022bc81e20ea07483241840a2,0x19af194c18c2185117fb1798174f16ec1696163315c315601517147f142913c6136212f2125b11de11881124109a10030f520efb0ebf0e830e470dbd0d740d030cad0c570bc00b420aec0a7b0a0a0999090e089d084707f1079b06f706a1063105e80578051404a3041903b60393034a02f4029e027b021801f5014400e000560000)))) else (if page < 27 then (if page < 26 then (0xf807003501900b8050026412808802c0062000fd07a03b01b60bc03e440120050010004401c008b003800fa06102f01600a0020f906e03541880b504c8153e41700b505882500fa07502adb02000ec04101f00f007003701900c004c020cc60c2be03e41ea0b504001f40d805c01e7403201700b50580220090028d64661061010b6817e0b304f027012408ab083a01b00c906302200d805c02a814009a0480065ab061028813c04201155404502100aa04d022802b8a0c9042f4035419e0c905102641240910450220091e40f107683981840a2f107781fc0dfc08d17bb8d670107e83601aa0c404a01f40a9e20ee074034015e0a604701c005dda0d50648264110085f1074035c19e0c904c8220091b00d5069031012807d03c81d7c41d00d806783241100870247c03541920c0050026412208804280e0031fa0f107403841920910385341c008003081780b80500106a829013208c044021408bb00d505a82a41320960440062980cc03e818409e04d0220032f00f804001e40e806802b80e2f80f506a82d410007d03c81b00b803cd506482d4122088042dc02d416409403e81e40eb4c06601b00b804f02681100197807c02000fa07903401840aa038c2059822810c084b083300d805c028013408800c8003f41d80d506682f016a07ccd06482d4132088042fe83b016a0b0055023010bb00d005a8280132091044021c030010fd07982e016e0b50588253fc1d80eb067833415409e04e0248115fe0ec075833c19a0aa04f027012408a0357403541a00cd0648264110048e806b8340192099044021c091fe0fd07d03e41d80b503e6a834019a0c90630264110048f806002000f2074034016008203c01c00c0041800ae04001b808203e01c00c005e026010003bf41d80d0066831011806102e8156c00e004001840b80580278083e41b00b5050026411008500c7e83ec1de0e607203081760a2fd07c82d413208501a6c03501a00cc064830811e088043815409a048ba057d0510278138022ff07e83c419e0910386202d413209104402175c19e0a604b0244110087,0x17d4174a16f3169c163815e2157f14e814d0145f13fc13ca137412cf1283122a1207117d1134110510ed10d5107110010fb80f550ef20e8f0e050daf0d4b0cf50c920c2e0bca0b4c0b030aad0a4909d8099c093808d4088b083507b8076206e5065b05f80595053f04dc044503ae033e02da0277021401cb013400e8009f00560000) else (0x17008003c41dc0ec06802c010006e0360140061980c803601a00b80580280134092011002c4012005002480c005e011006001efc0fe05402000ec07102f00f805e028f506a82a00ea028be03f010007d03c81b00b8035e906482a00e20690146b83241700b5050026410e018d706483081700b5051028013209204500625c0ae038813c07c03001780a8023a00af0500244118088043c400c2050027810406002f00880300115502900c804501a00b0050027813409200a0047e03e010007d03c81d80e806c03401700b003cf907883401920c404c8220091100480140092030010004400b2e08802b812005001f00c005e026010004401daa0c40548264122088042d3019807d036016c0a004f0268032000ff07e83c41d00d006782c26c0b603f815c07c03801b8098033e00c004802000e2068028010407003001000440110007f83e81ec0e106b82f80fd4803401600ae055028013c09a0490047002400fa07903081600a004d0180080022008aa814806402280d0058028013c09a0490088028011e20ef05701f80df6007001f40f206102c014009a020a403200d005702a814009e04d024fd83dc1e00ef07302b80dd5e06f01f80be056027012c01f5e06f01f80be05a02b013801fdc0d105802bc1540a6043013c05c011c40588250110085e106a83341920c604c8220091c20d0067833417a0b504f027012408c04501338419a0b005002441100108003c41d80e106782bc0e16007002000f206102f0170092011f9064830817a0b8054828812408a014554088024011405001800bc04001100500238181c80e206f032013ef80fc04001f40e806c02d80f37817c0a7050027c10fb00c205c029c1440a004c825812408a00c4001c20de06a8340140060d665a82bf8368139700b0054829011e0870144001fa0fa07603801980bb03e0186000f1076039c1a00b00385f81fc07f03d01e40dc04101bd54045002800c004cc054829c098037013fc83c81d40e906102a4145e40f107503a41840a90517f838417c0a004f825811c01eff07e83d81dc0de05f01faf00f804001e40ec06802c00d7b81bc0cf066831811c04eb803c00fa07103401840a0030b803c010007103701a00a1c0c0e406a03301935419a0c9063026412208802470033018007903081540a004d0248104070020,0x1a6919d1194718d61858181c17b8176f170c1682161115bb153d14a3140c13a9134512ad125711e611821111106d10090f8b0ef40e4d0e110da00d2f0cd90c750c110b940b580af50a5e0a0809b1094008c3083607ea0786073d06b3065c061d05c7055604ff049b045c041303bd0367030402ae024a01f40190013900fa00970000)) else (if page < 28 then (0x52019007903401540a00490088016f00f804001e40d005701c00dc033fe0ee05d82c015e08e0176382d81500a7051021804db00b5054826412c0880428062f00f804001fc0f2074034015c0ab7807c02000fa07903b015c0aa038a603c019807d0308134088011aa8110057027812008f04500c005e0200088028011550220090045013c09203001000440155501140490088028013550114086017804401e00ad806102f01700b705a82a414e0a204c824811403400c7703b417c0af04700bb5816c097049023c0ae037e006002841380970480082980f006601f40c20500268110019d00c205c02a41440a004902441140880140042980cc03601840aa04d0248047e018008003f81e40e805802080dc0416e0b505782a411002888024009a0490180080022008fc06601f40f206c02a814009a0490208033541920b104a022010b9e0cd06102a41440a00490244114087f406e03601aa0cd05a82140a9e80dc06c03541920b50428153e817c0bc05d82d4154033f606f035c1aa0c604c82580ade00a905381c006e027fd07d03d01b80b103e7e83e81e80dc05281f3a016a0a904c82441100288802400c204902080c002200c0047803a40f2070034fa83a81cc0d506102d4145978b4e0a201d008803dfe0f1076038415e0910385c01e008003f81c40d0061027f083701aa0bc04e82641190007083701b00cf0500183e01e008003c81d80e206c03401600a00380187f03c010007f03b01c40d806102780f8061c20dc05e0274132085e0607d03d81e40e206902df030b803c010007f03c81c80e205001866005400e805001e00e5801c008003e81e40c205e02a81438181f40e406d0337a03701b00d506102e01440a004c825012408a02a00626c0b6037819c07c03801b80cb8181e40e407103501a7a01ae0d006683241840a204c8248114048fd06e833417409e049022a5c0ae03f81c4076030017809aa00b403a0140078039fa0f807003201780b805a82801320880428160068018afe0a80146783341600a0048822010fc00a104881840430007e83b01c20d505a81f31c830813e042f107482a00d2028e0607d03c81d40d4066,0x189b182a17b91763170d16aa163915c8156414bd143d13f1139812e7129e124811f2118110ea108610090fc00f5c0ed20e890e0c0da90d460cf00c8d0c440bfb0bb20b5c0aeb0aaf0a590a0d09b7095308fd08a6080f0785073c06e30663061705a6056704b604520406037c032602c2027901c801a3014d011100ba0088004c0000) else (if page < 29 then (0xcc04801b00b805002681100600200088030011fa0f9070833416a07cd806783341920c4044021c0910007e83e81f20ec05a81f2980cc03e81840a004d024803000b6007001f40c205e02b8140092020b803c0100071036014009e02faa80f0060024011408003881a00a004902080e0060020008802a220f006002000e2068030814008203e008d701c40a004f01f00c005e0260100044018008da05e82d413c09c049022a800c0040010406e0350180082900c803401840aa050024804400b0007e83d01aa0cd05e01f3c01d80e006e03341900c404802300a004cfe06a82c40fdd00e106c033c1920880438122000f907a03a01b00b703c7f035416a0b103f7f02c40fc019004de01f008003c81a00ae04901c00de900c80340140092044007802000ffc0dd06a81f80e206de106f833c17409c049022a800c003e81840820380180083b51c0f841b80d8068033c13e0910307f83f41f20ec07303901840b505101f3601aa0cf066832418c0880247f83e41b00d7067831812c056a403200d00580280124088007b00380100079030815c09e020008d2019006802c0134092011002cd816c07902b80f80700370130066aa02280320110050026c00e004001840b605802800838018007d03081600aa05002080e0060020e006002000c205c02b814008203c01c00c0041aa0b8050026412c08800c7603441780b00550290122011fd07d03d01aa0cd05e01f3fc1f40ec075832815fe00d506281c008a005cd064830816a0a204c82481140858003f41f20f606a82e01320788003fc1fa0f907303701840bc05101f3101840a90510264128092046022810b10048018409a0300100044011bb8afe0c20510108045bb8c6a0c204f810803b55019809004501b00b80550268124060020008802ae015e0a9052022010e028cc04801b00b804f026811005e020008d2019006802a81400920460047c83241840af054828813209204500a3fc1f40ec075836c19e0aa88024009e04d0180080022007ef07382e01520880147e83c81da0e6061028bf41f40e507082f016a07cfd07a83c81da0e6061028a000ff07d03d81bc0af03f50018007d03c81040700300106c02e0132096044015402a005,0x193818a1185817f5179e172d16bc1658158a14ff1468141213ae133d12e6125c122d11ca1173113710fb108a10190fd00f7a0f160efe0e9b0e1e0dbb0d580cf40c830c1f0bae0b620afe0a7409dd0987092408ce0885083c07cc076806ea066d060905bd057104ca047403f70393031602c0025c021301ca0174011e00c700630000) else (0x38181e40ea06a03300d78181c80e206d0337f83f41c20cf06682800c1e00c004001c40d8068024810407c03c01c00c0023e80dc06c024c0a9e00c005702000e206e028010407c02f0130083e41aa0bc05a8290132034f906a82d416409901a7e83d40f2075a0030010004101e00dc060020ff07e83e41ee0e6072030816a0a203e4001f20e806a82d4132078fd07c83d01e20ec06e02f00f90007f83f41e80ec07303901840bc05101f3fc1fa0f107402bc0e1fa0dd0308177f41f20f407883a01b00b803c78038010007103401840b005502680c0041fe0f907a03a01b00b803c7e835416a0a904c80d2e20c0040010406e0350180082e00f003c81c40d806102481040617007802000fe071036014006002fc705b02b814e0a20137e83841b00cd06483101700a9052022010e04c02400a3541920a904c8230110085f004802000e2050027813405e020008c001fe0fd07603981c80d506102f014407ca003000fa06102080f8060020b804401e009004001c40d805001f80c005e0200088032900c803401840aa04d0248022f80fc04001f40e806c0308134079f00c004802000f207403401600a004101c0080022008e906a032018a0c20420154093f00c004001e40d005802a810406a0300107c030010007f03c81a00b004101b80826e0ae03700f806002f013003bfc1ce0be057823810e02efd07a03a01ca0d506482d6e00f004001c40d006102680c3fc1fa0f907903981c80c205a82880f9a00cf06302380fe07103781840be04eb803c00fe071036018409e030afe0f804281e2bf838010a060880184092041018004401c00c0044401a00b00500230110050018008002200c00444012006102681040600110047f02e01520a403f01840a2028008ea832416e0b504c822010e018b803c0100071034013c05e011e106b83081700b5051028013209204502200317007483241520800388134023bb8b4e0c2051016808403a011007ae00e906482a410007103601400619a0c906102a4144094049022810b1004801c409a02000880235019807d03c81c40b005502801340880140066c02e014009904a021c031fc0f9050821c0fdfc0f007303781a00cf066831815c08e038813805fd80e906e033419208c0260127c81e20ef072033c10f4806401600ae0500278124088008,0x1a5e1a1219d3197d18d9189d180617b01767173816d416571600159d151214c9149a143713ad1357130e12aa123911c8117f10ce10780ffb0f700f0c0e5a0df60d850cd40c710be70b6a0b060ab00a5a09f6097908fc08980866083407c3072b06c7065705f4059004f90495042203b1034102ea025301fd01c1011d00ba00710000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0x6a833416a0990440217301920c5060024010a07d02801000600200088022bf830013c040ec06e034019a0890428132aa03b817c0af045022409e02e008803c01541078033012008003881b00a004f026811006001100453019806f036014009e04d022003c019fe0e106a830816a0af051028013a09904b824811402eafe0cc0265f02980fc06602000fa06c02d814009a03c0067f83841b00d50668324140060ff07082bc14009f04b007801f0007e83e41aa0cd05e01f2980e806c033c1920c404401b00b8055028013409000cf906a82dc16a099044021c0314c06a8330148099046022010a06c02e0134092011b004001f20f607a038017009904001e00c205c0280082000f907a03a01700990308164093f20f007403801b00cd06483181840a204c824812008a0440140091f20f106783341920c2051026412408a0247c835416a0a004c8220031ae0d505c02641280880438063d01b80d706a833413209402a01175419a0b5054822010b6007e83801ba08003081600a0020ff07c839c1b00b805482040e2041ff078837819e0cd063023809dfa0f507683981840b50514001fe0fa078837817c0af03f4001fe0fd07603981b80c205e02d414407cff07e83c41de0e907303241840b505101f28209002800c002200e0060022a80d403e81e40b00550268124029aa0bc05c02d410a07501a7e82f01700b504c82140f207501a44013209002c81400600190088032f20c803401600aa04d02480440110007f83f41dc0de05f027813809204501fa000ff07c03b81cc0de06b02f816c07e03b7e83a01ca0c905a829010a064ff07e83841bc0d806a82800c1fe0f107083781b00c90500183a01c20d706783241320880247c0320100079034015c0a004f02480e006e008a0030010004101b80bc040019a003e41b00d506002f01700b505202641100790388104060011f006002000fa071034012408203e01c00c00237007802000e206e02680c00234006001f40e204101f00e00617007801fc0f207103601a006002fbc035416e0b505882641000790340160070034a482400a00300088038018008ff07883841b00cf0500182e00f004001c40d004d01800476017009904a0220082021008d301980c503e81c40aa0500268033fc1fa0fb070837413c0920454001fe0e106c033c1920a003050018008002080dc060020006f0303f81f40f60660325f01f20f607403601700b504001f40f006c02e00f3fc1fa0f906c032416a0a903c5041e008003881a00c204d0185c418008002080f8070020,0x1cfb1cb21c0e1bdc1b861af91a4719c9191818f3185b17f81795173e168c1629158414d21461138912ff12a9124611d6118d111c10ac10490ff30f8f0f040e7a0e160da50d4f0cdf0c6e0bfd0b720ae70a840a2109be095b08c40860079406fd0699063505c4052c04c80472040e03ab033a02d70273020f01c3011e00bb00570000) else (0x1f00a904c82240f1e008604201c3e01e00c003481240811004801c409a030010004401db00d006482e0152092045022010806902400a2bf0248114086005001af20f004001c40d004f0178047f01e008003e81e40e206802a8134082011f106e03401880a80460130051bc0d80618258114086042015bb81c20d7068032415008e02700a3e015209904502240f15f812408a017804401e00a00278030010007d03c81c40d005002080e0060020ff07d02ec16e0b5058ff83cc16e0b5053026412c036880240110050024010806002801100800300110060028012004fd07c03d41e00b504001e40e206c03401600a003801878022810c0840384041fa0e106c03241840c005c02dc16a0a9051028413208a044021c0fe07c01b00bc050018b883f41f00c005c02d413208504001e40e206802b81040700300106c03081700b705a82a41440a004c824811408800c7f03e01e00e106e036014008003f81e40e206e03401800ae05501f00e0023fc09204501f8092011004f8030010007f03881a00a004101c00bc041700b7059029812c04101f80da020fd07083601920c206002e016e0b50548288142099045022010e07c01f00d8050018f006002000fe07903881b00d004101e00c005e020f0049022810c08403853019807d03881540a004d0060017c018008003f81f40e206802080c005e020afe0fe03f7903a81d20c906102a41453208902400a3841b00cd0618220091f00f0074839818a0a803454016808203d014007b601a00c30440123901a80cc0550268114084022005001bc81d40d406602100d404400a0030012be154c1255f8aaa092af816807401e00e002b901a80cc06402d010807402200f00700156808403a011007803800a0030012a80d405a01d00b805602200f0070015c80d4066032010804400a00300122a042011002800c004bd810804400a0030012be042011002800c004a5810804400a00300128e042011002800c00487810804400a0030013e81e40ea06a033010804400a0030012c0155412409000857e2a98248120010a4032010806802801280880140060026201900a804c022810804400a003001220090042014008803000a0048018009f607f03d81c80cc06402100e804401e00e002ad010807402f011007002200f0050013f81f40f6066032010804401e00e002a2809401a00700300150024c816407201d00d0066022,0x1b4d1b111ae21a991a35199e195218ee18641801179e172e16e5167f15e8159f153c147013bf1383125c118310df0fed0f970f0d0eaa0d900cec0ca30c320ba80b830b2d0afe0ab50a5f0a1609da095e08e208bd0898084e07c5075606d9066a062005d6058c054204f804ae043203f303b4033702ba023d01a6012a00ae00570000)) else (if page < 33 then (0x57f06a02f416a08502d0150039f80f807203501780b805a82a413208503c80d3e01c00d406402e013209404401840b0021008f802b812008003881a00a004f0178098040011e406a03301900c5061015409161078030012008003881a00a00410178080023e00e907283501800bc05c02d415209904282000f206803081500820300107f837c0c205ff006401840a2011e004802000c205502681240820110047602f01600a4045d801fa0e006a03401900a2049021810808003081600a0020b083c012008003881a00a00300100044011980920450210098004f807802000fa07903b01c40d005802a8140061e00e006603241700a904c825010a08003c81c40c205802a8134050020008f0033010007903881840aa04d0220080023c00d806002e013c09c04c82581280900440083e01e00c004001e40e807103401600a004101c00c0041e00d806482e016e0a9049022811008403c81c40d2028f106482d41520990147f83d81b00d7067832412c056ff06c035c18609602b6a03200f206102cfec0fe07dee06f034018c0a80470138051fe0df06b82e814209c042e401a00b005502681240600200088038011800860420103f010c08403e700218108060f006402000e206802c015409a04900880235010c08402a6b032018e0c205382180ae049ae04b824011e08a04300bc0239008602c0140092046022009802c00e004001ff41780b805a826410a07903a8157c019007903881a00b004d0248104022005e005a82641100850300130091c00c905a82641100850300133b01d20dc06a033c19a0c806102301080550260126f80fc07403601a00b5054026411008503c8120082028f1070833c19a099048822010f10067823c10e0300100044018008e806c02a01100870388144090028008f803841920b5054026411008504001a00600280100044011c0c2f817807e03e010007f03e81e40de06c03400f007002fe106c02e016e09f04c82501115fc117f00e905481e00e2069f006002b810007f038814008202f0130083841b80d8068027c13208f03078024010007103401340400110047e02d413208804281f0098048fe07e83e01e40e907203841840c005e02e016e0ae053028813c09604001fc0f807903881a008203801b00bc0415fc1e00c205101c3f41e60ec06e02dc16a0a604c82580f8036f105a82a413208803480a3c41d80e806782bc0e0051fd07982e016e0b50520253c012008003881b009e030017808002200cfe06002b815008003b015c09e0280100047a01b00c30440123e01e00a904c82240d2028,0x1d571cf11c5a1bc31b2c1ac91a31193f191018d41857181b175c16d1168815f114ff147513de132d127c123311d01187114b112810c5106f0fe50fb60f870f580ece0e9f0e3c0dd90d420cd20c480be50b820ade0a2c09c9095808db081d075c06f906e10698060e05ab053b04d80371033202a8025201fc01a6011c009200560000) else (if page < 34 then (0x4001c20de06e0340132060c8054829c10804801b7602f015e0a9052022fe01920b805a82a413208804282000f007103080c0050020008803b241700b5054826411008504001c40c20550280134060028010004401de00c005702000fe07103401840b404202080bc04401c0088028009aa0c905c02a413208804281a4051e00ae04802000e205002780bc04c020008ff03c01900c005702000e2050024010405e0260104001fe0fd07303901c20d805e02e016e0b505882a414e09e04c82140c3ce0c905c02dc1520880147f83f41e80ec070833417807cff07c03d41e40ec07303901a80cf06683081540a203a7f83e81d80eb0678334155fe0df068033c1940c6047013bb01b80cd064822c0997106601b00c205502681240239c086042013be01e00c505c02d41600a9052026411006802480a30015209904a02140aa0490228102aa830013c0920207b82dc0f2077c804801e40d005502801240600200088016481160840030013e010c08403c7f021810807ed805e02e016e0b5054829c13208503c8104073fe0fb07c03d41cc0e406a0308144074a6032418a08503881700aa04d008f8030015c08003f81c40d004101800bc04000ee106d02e8142099049022bfc1760b805b82d41620a604b00db441920b805b82a413208e044021c051b00b80500264126088fd07083341920b805b82a4148099047022010e04c02400a33815c09e048023c114011a404401d80dc067832015009003081600aa04902080a0022007f106a82a013208804381840a20480140046c00e006a034019e0c906002a013209604382000fe06102c012407c0280088016200e706482bc12c08804381400600200088033e01e20cd06002e015009904a022010e08003f81840be05802400f80600280105401fc0c205f02080f4051dc0d8068033c18c0b804f826412c0880270062c010107e83d01e20e006e033c19a0bc054027013208704001840b0055028013809002801070032416a099044021410007903881840aa04d018008002200788031016a09904402140a003001000440180078802400a00300100044018007e006603000f206102a814009a04101c008000bfe0fd07a03b017806102e8156900ec06e03541a00cd06402300d005802801300920088083f41f00ec07003541800b805b02d41520a204c82480f206803081600a00410180083c41da0e0048021810807903081600a003001000440119808604201338019807d03c81840a004d0248110040011cc06401840a2011ec06a834011604cf806002000fa07903401840b004101a80c00414c07f83f41e80ec06602f00f806c030814009a0440067f83b81ae0d0067831811c04eff07d03ac1b80cf0668324099dc0e906f033c19a0ca064831409de009004402000e2068028013c09004201800bc050022010006002200a0037f03c010007f03b01c40dc068030815c0a003efd07803b01c00cd064031012008c03081740a004c,0x217f212820df20961fbe1ed91e011d911d071c631b7d1b271ac41a1319bd195a191118ad187e17da176a172b16fc16721636160715d8154114c4145313bc136612f6127912301172111c10500fc60ec60e2e0d2f0cd90c420b1b0a5009b8095408bd085a07a8068e05dd05ae052404e804ac041503630300029d022d013b00a40000) else (0xe106682d413a099f907882d415209904400a3e41e20b5054821c051c20d805a826412c0880208084023e80e806102e016a0a404a024811408604200a3c018008003f81c40d805002080f006002f010640218108048f406102f01700b505202881140860427e83541700b504280d2000f107603ac1a00b0054014409a028008dc01e00a803e81e40a004902080c00510007c03801a80c005c02dc16a0a804c82140f80490140046900c803401600a0049007802000fe00ec07003341900c404802300c205d02a81400990007c03c41d80e106402a012007002a8134092041014004400ffa0f807803841900c405402401180550248104050011003d540640240114058028012408c04401800bc0400110054001fa0ec07083601a00bc05d027813209204502140f8060b803c015007902681240820300147e83841ba0b805b82d414809e04a024811407de106f82e815009c03881bc051fc0ce05401c40de028ff07882f81500a604700b8051c00cc05401f40f20490140080022005f1072834019a0c906302d41100488003e01e20ec070032015009102e016009204402080a002200c8003f41ea0f1068033c19a0c906102d41440870380133801980a804001e40e20550140080022005fc07001f40f20710308154082011e006a024010007403081700b005502800c0040011002c001f00f107603401600a803c81a4093e80f1076039419a0c905af903c41c80de068031815008e0438138051e40f107503901b00d006483081440880438123f01980a803e81e40aa04902201040500110067c03301900a803881700b004d024804400b9c0a8037812c05000f8003f41f60f107083701a20c805a82c41500a004c81e40c0058028012408804101400440190007083701ae0a8050026410207902080a2000fd07d83e01e40f107203841a80cd06402a013208402480c0050020008f883a01b00c9054022010e04e02400a2000fd073038419a0c205c02dc16a0a6051027813809604902280f8036e006c03001700990498240040018d604302100ad10078838413208804281400600200088030011f80f806a83201800b805a82b8148099044021410007c03c81a00b004d02481040700200088023b01b80d006682300980490228017d41e20ed07303541840b50517c03000fa07903a01a009204101800800330007e83e01e80ec0700300178079034018409204101a8046000fd076035416a0a904c8258110055bc05a82a413209403c81d40ab0007e83c41c20d806682800c10007e83b01d60e406a032016a0b0054828813a09904281f00aa049e406e83501a20c806283080aa0498003fc1e20ec06402c00c20510240047f41e20e0066832018808003c81a00c205802a81240600200088016b810c0840174001fa0f1070837819a0a00304001f00f106a03001700b705a82a413208804281e40c00410140046000fd07c03c41d60e006a03201800b805a82a414409904402140f8079034018008202f008c001fa0ec07583841700b705a82a81520a704e026411008503e0062900c80340160092044010804401f0007e83e01e20d406002e016e0b5054826411008403c81c00c00500248104050011,0x243023f4239e235522e5224e21b72188210b20c220371fb91efa1e891de51d191c5b1ba71ae81a7719e0197d193418d1185417e41718166615dc156c14bb143d13e7135d12c6122f11a5115c10350faa0eb70e3a0d540ce40cb50c1d0aea0a7a0a17098d08ce085007ed078906b0064005c204ea04bb0457037e0257017e010d0000)))) else (if page < 37 then (if page < 36 then (0xff07e83841b80d006782640c10007f83841b80d006782640c17807c030010007f03c81a00aa04101b8082bf83f01840a203e7f83f41e80e607203841840b105101f3001700b504c80d80500118003c41dc0ec07082440e1c00cc04001f40c205502681240400118003c41c20da06c033c17409c04c8248114060f1070834019a09904882381110007903c41d80e807203401840af0515a82a013208804281c40a2028008c4012005002280c00400110060016aa032016a09904a82280d0058028012408802400600280116007e83d01d80e005e02a010006102f81600ae05502800a0041f20f0074832416a0a804c822010a08003080d40600280100046820f004001c40d004d01800478019008003401840b80550248080022005f006402000e2068030815409203000a0044010005f006402000e206e03401840aa0490088017f41f20d806a83341920b504c8153c01c008003f81c40d006102a814009e020f0066030015c0a804001fc0aa044014008002200cf007002040fa041fc078038010207c020ff03c01c0081020ff83f41f20e805c02d816a0ae053828810c0780137b82d815c0a7051021804df20f0074038018a0c005c02dc16a0b105702a414e09904282000fa0400100046f811007e03e41c00b805a82c412809004001f40e806c03081700aa053028012408403001780880400110050013e41d00e006002e016e0b5054826410a08003e8104050011f0070030012008003e81c40c205802801340820300178080023fc0f006a030015c08003881500a00410130083c01c00d406102b8144092048022810007d03801840920300100047f41f20e806c02f01700b705a829c14809904281f7fc1fa0f907b03a01700b503c7c83d81e80e806c02e016a0a904c825810a035f007002000e206e030815409a0490180080023f20e806a82f01700b705a829c14809904a02238019808003881840aa04d0248080023f20e807003001700b705a82a413208504001f00900280100047e41e00e807003241800bc05c02dc16a0ae054829c132090046021410007c03881840900410180080023fa0fa07a03981b80d806a83081780b305102500f8054f907483801800b805b82d41520990428200050011e00640300090021008d302200f0066024812008a03e81b00c2050024811006002f0100046200b504c814009203501800800320110065241e008003881a009202000880380110007f83d81cc0e407082f816e0b5059827813808503f7e83e41cc0e106102e016e0b5052028813c09404902280f96007c83801aa0cd05a826410007d03081600a80500228082c20c004802000a004101f0080022008b003f41f20f407483801b20cd05e026410007c0308140041e00c004801fc0e2068030810405e0110047c83c01d00e006002e016e0b5054826411008604201f0092028008c4012008b04201400920300178080023f20f007303901c00c806002e016e0b505802b81520a704c822010c08403e01a0092011b003fc1f20f607603801780b805a826410c08404001f00a00490107c83c01c00c806002f01700b5057029013209004302100fe0680248046e00f907803b01cc0e4061030016a0a204001c40d0061028010006002ffd07c83b01cc0e4061030016a0a203f01f0081e00c004802000e2068030814009204101f00c0040011002fc838018008003c81a40c205c02801040780300105002200c004802000a004101f0080022008,0x272c26c9266525da259b251e24c8247123f4235c22f9227b220b219a20d9200d1f421ede1e541db01d261cb61c2c1b881b4c1b031ac71a2319cd18ce176616a815dd1546146e13ca136712d0123911a21125105a0f0d0e5c0db80d6f0c960c0b0b8d0adb0a1d095e08e00821079706bf06410528044f036a028401ed012f008b0000) else (0xbc05c02dc16a0a7052026412803700cf803501980c805c02d415209904402180f206902400dc05111060020008203801b80bc041e00c005702000e206e036014008203e01c00c005e026ec07303841b20c806302f016a08e04381f00e206f02400bfc01a80ce05702400f20540280134040011e606002d815c0a7043010006fc80d4066032018a0c2024e002d810007f03c810406e026010005af00f805e02d415209904a02000f206802a8124071f00e406a02f01700b5054826410a07903a80d2000ff07e83e01dc0ec07303901c20c205f02d816a0a203f01f00f20379b03e01800b604c82000fe079034010406e0260100066800d5064030016a0a904c82000f204801c00c00414c06601b00b804d024804400bf00f006603201800b805a82a413208804302000f207103401240820280100047d01840bc05c02d41480a204c822810c034f807803001780b5054826412808003c81c40d005802a814008203801800826c0b603f81e4082037013005b841ae0d406783301920a904c82201080550268123f41f00f006002e016a09904282000f207103401840aa05002080e0060020f806002000fe07903401540820370107e83841b00d506482d412808502a7e83841b00d506202d4128054bc03e01c80e106c03581a80cc064831815208704001e40d0055027013409003801bff03c01980c005702000e206802801040700370100047ec16c0b3051024806e03597044015c09003901a80cc064028010807c03001780980440200088028009fc0f006002b814e08604202000e205002080dc05e020ec068030814409204302100a804cee06f033418c0c00470138081f00f004001fc0f207403881a00b005001b80bff010c07c0037e021c0f8004c004c825c08003700bfc03c018008003e81e40d0055024810006e011f807802000fe07903a01c40d806801c00dc06002fff070837c16c09e04b824810c016afc148064024811406802c0140092044008802b3416a0ae054822010c05401770836413205602a7802f01700b505202640fa07903a81c3c81d40e606a833418a0c20515e01f008003e81e40ae05501c00dfe018008003f81e40e806802080f006e030ff07b03841ae0c904c821c0adb80d806a831012807d03c81d40a97007802000e206c02780bc0237107301d80dc068033815c092026bf03f810007f03d01e40bc03e01bfe83a01aa0c205c02d4148099049022810c0840147c03c010007f03c81c40d005802800e006e02fd606a01e40b2049f006002a413208904302000d004902080e0040011a403f81a80c804902280fc0790340140092044008d2019007903401540a004902200238419a0b80548290132091044021c051fe0fd073038419a0c205a82880f9f00f007203201840b805782a41480a204902281100680147f03c015c08003f81e40ec071034017807c030017809ba01b00d006482e016c0b5054828813208402400dc0514006002000da04101b80c00417807c02000f206802b8154070037fd074838419e0cd064830816a0b1054828813209204501f00c004c,0x22fc227f21c1215d20ac1fee1f641f011eab1e2e1d891cf21c0c1b5a1ab51a51195218c817d6177216ce15dc155f14ef148c137f12ce1278118510d4106410010f6a0f3b0f0c0ec30e2c0d880d180c7e0c1b0bdf0b620aff0a8e0a0409a1093108cd085c07eb074706b0067405d0052b04ba043d03cd030f025e01ad014900d80000)) else (if page < 38 then (0xf806002000fe07903a016008203c01b80c3e01e20e106c83441900b505402000f807602c015c0a004902200e0050008f806402000f207603a01600a00490230110070008ff07883841b00cd05a82a013207c0147c032010007903b01a00aa05002480e0022005e106c032415008804381fc0e206f0348120051d00e106c03241500880438138090028a803f81f40f602800f0072e20cc03601700aa050026803000bd00e106a83341920990440123f81d00e106a830016a0a804c822010e079038812006e0280100047fc1fa0ee070832418e0c205a82bc144092045021c0f802eb883301800a804001b00aa05002200e006e0300140080019fe0f8074038419a0c005a82a013208804382000aa04801b80a0023fc0f007403841800b5054026411008403c81c40aa04801b80a00234006002a010005a02080e006e0300140083fc1f20f107482d415007c0145540880338150090045012406002801000440150007f83e01a00c405a82a00f80700348124051f00cc06002a010007903b01d00b0055026812408203e01c00c005001e008d3019806c02d815409a049008fc032010007903401600ae04d02480e006e011002c001e20ee076032414a070a683e010007d03c815c0aa03801be6030015009004202000aa05002480e006e0280100046000fe07603a01c20d806a033015008804201c0090028ff078838419a0af0385e01f00f107403601a00cd054026410e08003e81200700370144001fe0e106c034019a0b505402640f8028d505c02a0132094044021c0ac02800c7c03c41c20d8066830016a0a804c81fc0f80370140046000e106e03601a009902080840238009004001c409a04101e00dc040011004430210087c80d40640314108044a403e41b00c806282e016a0a004c822010a06802a8140092044008d301a80cc06282b81520a703e81c406e027008c001fa0f907303841700b5052026410a07c03c00dfe41e00cc064030016a09904282000f807103401200820370100046000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1ae0d406983401980cb065032018e0c403cc16be00ae04802000e206c028013c06e02f00880233103081800a204e0248114084021010004401c0050012000ff070836019a09f04c8183fc1fa0f907b83981c80b504381f3dc16c0b304001fc08203e01e00e006e03501800980415f812408a042015409a0450057e83e41c20d806482e016a0a903c6c03081700a70510280132092045021c031c80d4066032016a0a404c82301100850268126000fd07c83601920b805a82b815209904402180f20370144001fa0f907403601700b5057029c13208603c80df3c18c0a604f82641100878003fc1fa0ec07082e816a0a004f026412408c04501f3fc1fa0f1070833c1600709702b80dc06d01b80c005e00eff070837c16c097049021802dfe0e106f835816c097049021802d7807c01e40ec074034015406e019e105e02e016e0b5054829c13208804280de000ff07883841ae0c805a828013209604401e40d006002a81400920410088016220c0057020008203e01b80c005e026010003bf41e20ee0740384160070c0048020009a04902080f80700200088023c01980c005b02b814e09904802000f207103301900a004d022010406e02f00c8044012004,0x263c25b224c0241c239f2308227121f4219e212d20ca1ff21f341e751d9d1cc51c3a1bd71b3d1aa519b3194f18ab185417e3173216801637156b14e0146313b2134112b71295124c117310db10360f5e0d590cc20c0e0baa0b3a0a890a2309b30929089207d3072e06d8062605d0056c050904990428039e029e020601b001260000) else (if page < 39 then (0x1490780300100079038814009204101f00e0061e00c806002000e2068030815409204101b8080022005b805001e00c004001c40d005002080dc060020fd07c03c01c00c005a82b815209904001f00f207103081500a004902080dc060020fd07c03c01c00c906002d415c0a904c82000f8079038815009204101b8080023fa0f807803b01c00dc06002f010007c03c81d7f41c00c905a82640c00540267c038019808003c01c40c20550248080023fa0f807803801aa0cd06002d410007caa80d806a82d415209904b02281100110050026e012e07802b810007102780f806002f008d801fa0f0066832418c0c005c02d4152099048023810e08404001c40d206102a01200820280130047f41aa0cd06482d4132054ee06a03341920ae047021c0fc05602a013802200fa003f41800b505702a413208002a01040700370180082200cf047821c0a00300100044019fe0fd07703b01d00e606783341920c606102d414408e04401f009c048a083c01800ae04802000e206903081040780370178098022005a083c01800ae04001c40d205002080f006e03001780980480200078032f00f804001e40e605802a80e006fe00e006c03341920c605c02a412008804382100d205002400a3f41f00f007603801800bc04001f00f207103401840aa05002080e0060020d406601b00b605802b81540a004d0220050019f00f006002000f2071034015c0aa05002080f806e030ae042011007c03d01800bc04c0140070030010005fd06c035419a0c905a82640a9f00c005e02e016a0a904c821010007103001540a204802080a0040011f006002e016a0a904c81f00e00410140047fc1fa0f906683081700b5054828813209204502140f80320147e83e01e00c005c02d415209904281c0082028008f803801920c005a82a413208503c81c0082038008f003241800b504c822010a079030815409a04101c00800220078884001fe0fd07c83641800b805a82a4132092045022010e07c03c01600aa050024810405e028010004400bfe0fd07c83dc1e80ec05e02d414e0a004e024811408703e4001f20f406482d415209903c7a03001780b805a829013209004202000a0049022010406e020008802000bf20d806483001700b5054826411008704202000aa0500248104050020008802000bc20c005c02d4132028008ff83f41e20c905781c2000ff07e838415009904a024010a0700300138090028008c001fe0fd078838419a0b504c824811407c0307883841840c0051026412408a042820009a04902080f006e0200088022200f10708308144099049022810a050026812406002000880300110007c83c41b00b805a82a013208503e00dc0515005a02080fc06e02800f0073c41c20c2060028813209204502140fa07902801040700200088030010007c004801f40f205002080e0040011006001e8209002800c0040011006001fe01e20e1066830015008003e81c00aa04901b80a00220078003e01e20ec07083201840b50540288132092048822810a0790380127e01e20e106002a010007d02a81440920370140046220c0040010406e0350180082800d506002e016a0a804282000f203701800a0041f80c005401e40aa04d01c00c00500208883c01b00cc06002a011008504001e40aa05002400dc050020008e0024010007d0280124082037010004400be00c804001e40e20550268124022008f1070835416a0a803e00a2000ff07e83e01e20ec07083641a20c806102f016a0a8051028013207c03c81d80e006002c015c0a0049022010407002800880300110007f83e01c20c806202d415009003e01c00ae05502801240600280100044010005ff07082a014009f04b013c05001e008803f00120080028012408203c01b8080022005e10600284132080026812408203c01b8044011f00e1066830015008003e81c00aa04901b80a002200c,0x2bf12b592aa82a1029042805276e270b26812604256a24df239e234822a421f22181209c1fd01eea1e791dae1cbc1c251b741ad01a6d198818fe1833178f16eb162014c5140713a312b111a5114f110610470faf0eca0df10d590cf60c040b7a0b160a58097208ce086a07c50748066f05e5056805120369025c01d2014800b10000) else (0x3d01920c005e02e016c0b50520264100076024810407c0370130080033fc0f707a03981c00d806483181840c005e02e016c0b50548288132096049024011008003b01840aa050024810808203e01b8098044018008802800dfc0f907803601800b805882b814e099048022010e080038814008203701800bc04c020f006002e016a0a904c821c10808003e0180082028008f802b810808003881b80a004401f00c005e02600a0030010005e006c03081700b5051028013209204502200c005600c7a03001780b805a829013209004202000aa050024810406e020008802000be00c005c02d4152099043821010007c0240104050011ff077033c19a0c604f823809de00c005c02d415209904202000f807902080a0023fa0f906e03241700b605a82c41480a204901f00f2049f906c03541780b5054826412c08803cfc03c01800b805a82a413208403e0104050011,0xa76099107b5069c05eb0520046f037d02cc026901c5011400970000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2509 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (6469+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6469 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6469 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6469 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6469 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6469 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6469 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6469 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6469 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6469 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6469 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6469 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6469 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6469 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6469 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6469 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6469 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6469 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6469 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6469 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6469 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6469 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6469 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6469 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6469 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6469 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6469 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<6469 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<6469 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<6469 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<6469 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<6469 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<6469 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<6469 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<6469 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<6469 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<6469 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<6469 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<6469 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val)<6469 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 13, refAt (2496+i.val)<6469 ∧ rawSeed (2496+i.val)=rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2509) : refAt i<6469 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
    · by_cases he0_5 : i<320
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
          · by_cases he3_4 : i<256
            · have h := seedPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases he8_9 : i<576
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := seedPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases he10_15 : i<960
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases he13_14 : i<896
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := seedPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases he18_19 : i<1216
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := seedPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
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
          · by_cases he28_29 : i<1856
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_37 : i<2368
        · by_cases he35_36 : i<2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases he37_38 : i<2432
          · have h := seedPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<6469, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2509) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6469, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2509
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7b04bd838640ff205cb099d820dc136e007b055e80e860b2a057b02c2838941c9212a90466827ac0be208450284807741af9007b853d8172c136e08d304c98269c15d20d6102fb817e41a2a0edb028484cfa00e3138109a48234c266a11f509c3801c42086104500248057c136e05cb003d83ef40686034701df825e4077203bd01e080e84074a05270866818ec1db60ee901bf840fc165205d10112839a20a4f05cb04db8410c009208d304bd8028c0a4e103f01b083b6409fa03df00478238c254e05ee8293c410c0092034301a38028c233205cb04db8234c12f601a30836828340426109700fc807b41dc209eb0894841ac09ea117105b083fb41152037706de84c64165103c182e5826dc2086015f002484434013e005508cc8406c0a4d03bf803d83ef400e2104504db84d24266a104300af80124270e13810469825ec23ea03bf04d080f040b2a057b02c2807a4242a008f050283bcc0bba103f027684332077f007b01a380d0c1f7a00710822826dc2692133508218057c0092138709c0825ec23ea110d004f84664077e03c102ca815ec0b0a121508ca8023c219a0a0502ee40efe266a104300248057c0686034708fa84434013e119901a283ef40b9609b704c982644077e03a30293c43340c7605d10774840fa0747133508218012402be11f508868027c233208d304bd8406c04a6005101d1840fc1db2008f047182d8c22e903a384db84cd42086015f00248234c23ea01a3099e846d4212e00e7010983b841cc60b610064845c4139e079d090d84aea01cf074d0868401ee2702007108228172c136e1349099a8410c02be004909c38234c12f611f5003d845cc01ce097902938268407460abd02ca8161403d205dd08668028c09da103f01b083b6409fa0aa500478238c22e20ef903a9c233420d504ed88228172c136e104300d1828341492021300fc807b4212e0ee10894827ac232e061108358179c22e209bd04dd813b20bbb104502e5826dc0c7605d1081f80d8409fa0e27055283baa0ba3104300d1829240426109702e6c27ac213d05278073825e400e211f509a484e04270e1045099a8410c0092015f003d845cc221a0055080d843340a4e059502bd816140776118f01d94149e23ea110d002a825e4208a133508c98472a06ab05dd01d94039e00e211f509a484e04270e1045099a8410c0092015f003d845cc0b9609b70469825ec15c203c302ca8264c134209a700f48462c219a118d06078177c1dc20a470894401ee16420ab10282826841e0a12470886401c6270e138109a48234c12f6133508fa80cfc1c32138b00ad84e4c009213370038848f40ffe0003004f801ec075a093b080d821e401ce086101b08173c09fa0c7f01c783b6c012601b307938165404fe0225007f835541d62026f0109803cc06ae03550425823340853052708914039e27160071091e8000c266e1393002484d2402b6033f049584e0411a6097b099a847d40346137d006381654157a0b3904c98263c134e133d0836817340ba205cf0425810a422ca1144803dc012402b608d3057080f0c0b2a09a708c2401c62726004909a484e2c02b6033f04bd8386411061381046984cd423ea007b049d824dc1ebe07b503a981fb400e207f5076c813f418fe008f0471839a4000a06eb00d982d8c260a027f0112802e419f6027107cb8085411620135000b401c61ebe007b049f824dc127603ab01d380eb4270205cb04db84cdc2726004909a484e2c02b6033f04bd838641256088304928249c12521387046984cd423ea01a306df801c4157a059500f484df41dba11d505068084c20ca07f300fc807b41dc209eb08cb8342c0fee0613012a8493200e300a300d181fb40ea607b502e5826dc0092015b0469825ec134e03bb099c808dc0462133d068c83eb400e204f503fb807b40562021501448087c044a022d0507846041f4600e705fa401c6014607ed03a981ed4009208d302f780acc172e00930551809fc044a00bd05078283404260e39004483e8c03ee01d1003883e9a172f07ed03da8012411a60389055d80d7406c6039f06c282de4172e0bb705d78229411ca01d105e083bb2267b000309c644ce60346004900ad8234c03d2137d076e84754141a0213083281fcc03f201ed07708342c0fee0dc3012a813d4249b0d45027243d7e00f6093f049b824ec075603ad09c08172c136e133709c9801242692138b00ad80cfc12f60e190495824a4270e08d3099a847d4013e101b077a8095c04b60dbf0744818ec1c4a0ee1092682af40b2a058500f484aa41ebd124d831d826dc132609a701dd82ba423720ee903148213c21eb0d0b083ac12ec09090e8987448218c1cdf0361027e80e3a1b7f007b01d584e040b9609b7099b84e4c0092134909c58056c067e092b04928249c12521387046984cd423ea01a306df818ec1c4a0ee101098089403d20e6902ca82c54157a0edb08dc80d741326037d099e436fe0b9609b700248056c12f611f507e081de41fa20fad05d584df4018e059506df84ce200f7138102e5826dc266e1393002484d242716015b019f825ec1c32092b04928249c125208d3099a847d415c203c302ca815ec0b0a099304c88269c1c920c4907378358400f6080100f4841d40fea0361076c80f7c011e006f06aa84934000a0e2f07b1829c220eb033f049582494124e0a0d0840807b406c20ed9038e83d540fed01e981448089426f5007b84d38012402b608d30624839bc1ac2099104c9841d41cb6108108df8218c1042076503e08094c1f9e0d07003d809fc063a030d0776807a411ca10f48840c068c14920ebd01098420420c90e5b876c8396c011e0fce899bc4e4c0092134909c58056c067e097b070c824ac124a0927049484e1c2702133508fa82c841562050506988269c272e123d000184c14266e08e309ccc3bcc10c11397849f824ec075603a701d68269c0a0a059100248056c067e092b04418249c125208d304bd8172c1e0a05ef062484e540f6a075303f68200405661399066084e5c237d) (ReplayFast.packedGroup 2 0x11cd032480cc4066e09b702e584cec0ed207c304128209c0ed607a903e28410c17120837053d8387c02b60fad05d580ef410b6007b00258010c07420abd0570846e41326093b057480e340c56062901ae834a418f903a182e584cec106e07c50413826dc074103bd81988192409fa0ee9071383d34077305850954401ee266a07c503b58209c0f52))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe97082d809e404fe028307eb806b421460eed0551821941ade0c8301cb8239411be00a1086382eb4038e0e94803dc056c02aa015f0819401c62692133509c0801c4239e) (ReplayFast.packedGroup 0 0x77b09b7043684464012a0b89041281f0c00f6092304908234c0b2e))))
def a0 : List (Nat × Nat) := [(56,0x3c01800b805a82a413208403e0104050011), (61,0x7002d413208804281c40a2011), (115,0x45821000c004), (244,0x5841e00c004001c40d005002080dc060020), (426,0xff07c83dc16c0ae053828810c026), (464,0x2000ff07e83e41d20e005c02d415209904381f00f006002a8140022005), (465,0x7e83d01e00ec07403201800b805a82b8152099048023010c08404001fc0e204902080a0022008), (476,0x1fe0fd07c83dc1d20e605a82a410e07c), (478,0x2be83f41f00f007483801920c005c02d415209904a024811408804282000e206002a81340820370100044018007), (532,0x1d80d5068033411805d026012408a005), (630,0x5801f20e907002e016a0b0052028813208604202000fe07c02a8140092020), (742,0x7f83f41e80cd05e01840ba055), (744,0x16007f83f41e80e005e021810808002a8140092020), (750,0x2c00ff07c83981c80e005c02d4144099043021010007c03c0140092020), (937,0xbc058029011606d), (1837,0xfe07e83c01aa0c005a82c415209904001c40d005002080dc05e020), (1847,0x7c83541700b5050026412c088), (1860,0x1fc0f905c02d4132096044021c0fc054), (2106,0x7803b81c00de06783301900c604802380a004e), (2112,0x16007e83c01d80e907003501900c2049024011808a04202000c20550280124040004), (2170,0x3c01dc0e006f033c1900c604802380a004e), (2508,0xfc07c82f016a0a404c81f00a8034)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e300478141412360ba9006c8248c124200f50820803fc108a00b509a38028c10e103bf848d81da4123a091f075383eb4175200d9043680254047602ab072b836b405a209130818803d2077b09b700d384cd42692007101a0801ec06be092304908234c12f611f501de8322c0b96008f0471839a407be027f0112802f400de092901df83b8416360aa902848068c191e038904b4825ac07d2039f04d38320c0dce0abd01e1827640b2a057b037d82c5c011608cd0051839241ca6086281dfc47d4191605cb01df8234c1cd2011d007f802e404fe08e301a082474123e133503b483a9c0e7a0fad042d837ac1efe052b04228244c257e0ad903808320a125311f50645825ec06be09b702e580f7c00de0341048f8248412520abd05708370c07ca0a708494c47d41916097b01af826dc0b9603df00378247c1242133502ca846a4162e0a7104668184a0e7b0341003d8248c1236091d048f824840ed20ea707d682ea41bd6073502ca82af4158e09a7069781fe20e6b0b17070a823240c93089b001440efe06820923048d82474123e092103a0814141c260591055881cf40bde073508e440ef6136e01a7003880d04123a091f09a48234c23ea064901de80efc1252077107548217c1f5a0ed907bf837ac11c60e690424809fc257e0eb104d3840741579092989a4801c4034e064904db80ef4077e133501a0801ec1246091b048e8247c124208d304bd847d426f2023b05638498424160f51083940efe0682091b099a821b410b6023b07bf84982077b133501a0801ec06be0923048d82474123e09210469825ec23ea03bd01df81dc410da0ea904a68068c1f5a0e2305d4837ac1522041f049484074157a0ae105638269c00ae07fd04ddc34bc013e00070943424a61c86120b08d081fce000e07fc8324c26dc034e133509a4801c40682007b01af8246c123a091f0469847d4195603bf03f9819240ee20ea9042f821241f5a037305d44192623ea133509a4801c40682007b00d380d7c136e0cab01df81fcc1246091d048f8248426ee0649056341fce123a091f046981da41d4e086d042d83eb4012a023b065c839c2077f08d301de84dc410d903bd804a806a40476125c80d3c4cd42692007101a0801ec1246091b048e8247c124208d300d3821bc247e1015041e8012406e608610853843dc10ee0007070981ffa06e708a701a0843cc19720eb10185c09e4214501a7803880d7c0682133501de8069c234e050507894069e00e203bd06458238c0b96133509a480d0400f60923044082474123e09210469847d41cd200b900d380c2c0eba07bd040e820cc1efe04fd041784acc114e0595055e82b8416720ac704d382d34077e07ef095f8428c1db6101b072c83e2a061701a701de84cd42692007101a0801ec06be0923048e8247c1242097b08fa81414155e0e130558826441ba207f501df801541e0a11be80d3c47d400e203bd0645825ec06be09b702e580f7c00de133509a480d0400f60923048e8247c124207f300d382af415c211af05638264c169a0a7103f78326c21dd01a783f984cd42692007101a0801ec11a611f501de8322c1cd20225005c81fb4141a00bd013f825ec06be09b702e580f7c00de008f049182474123e092102ca846a41a0e026f0959829c4119a119709a38184c107e0ee10051807b406160213041a8021c034e037301c441fce266a08d3003884d240682007b01de847d419160e69005c81fb4023a097b01af826dc0b9603df00378248c1236091d048f824841956050505578384c0b220ab104c88269c1a7a11ad01e0829c40bde0dc304ef83b84076610c7068b41fb60682091b048e8247c12f607690753820dc1f5a0cab055782ea4108a09a70283c229c214503bd84db84cd42692007101a0801ec06be0923048d82474123e09210469847d4077a004900258469c00860f1303b483a9c10da0d6f01c6832ac09f6050707d68025410ca003104228216c175202ab04898446405860dad016682bb40b2e03ef002b82b1c010607b5804f81fe2077b007101af80d041246091d048f82484269203bd03da82af415c20b39056380efc10760dd1042f40efe134e099309a4801c4077e09b7099a80d0400f608d304bd847d4012a1363008e8149c10660b4d03f783dfc0baa0cc3080d820bc1cc208a70489842320a4f00b901af834f4266a007b04408234c23ea0cab06e88105c0a4e07f5041081d940f820841011a808bc114e0ea1085183e2c24fe128083dac0ef4077e133501a0801ec11a611f503da820ec203a085f065583b640a4e0e6883dac0ef4077e03410469847d4012a023d0324820cc1efe126503cec3c0c105d0649811e847d4012a09b7099a80d0400f6035f04918247c124208d304bd832ac0b0e057d029383bb41cd2136305518231c22de0a5b01ee826841bae0e930935817241fae105b054c8381c1f7e085900dc806dc00fa0983061280e2407a60c7904b5828d20a4f091b048e8247c04fe00b90758809bc1ede07610420823241f5a0cb9085182ea2077f0341046984cd423ea0837042d84dcc21e60ed9076b83c52077b034104918246c123a091f04908234c077a03bf05638149c0ee20ea9041d81ff41f5a0de9087c4149e068203bf055e8269c1242091d048f8248c158e0ae101de84cd400f608810469847d4012a125700d2808d4045e03c103ae81ef4103a07ef05a68027c15460ef50167802ec0172024b09ac84922078301a508fa80254266a0341003d80d7c1236091d048f8234c1956106103f883dbc0ec20d17004f83eb415460ba9005d802e4000e0d5e81dfc0ef4266a0341003d8246c123a091f0469847d4077e07710754820ec203a0fad0655843e4175208490448807341d62101701418431c190503bf804a808f424ad03bd899a80d0400f60923048d82474123e09210469847d40ed20ea7041b821b41f5a0cab004a82ea4108a08a701de82af4158e09a703fc849ec214503bd81a0832ac108a08a7048d81da4123a091f075383eb417520ba707d780d7c0779) (ReplayFast.packedGroup 2 0x4900258010c1e260769075380e34184a0fad043282ea41bd6002d00d080efc191605cb01ef801bc07d2037504b080f4c13a6052b02ca82b84158e06e7802b80eca0a5711f5003884cd411a6134901a0801ec034e03bd00248010c06be004b061282194123a0769048f83a9c1f5a0deb078980684077e0c8b04bd826dc0b9603df003783d5c10b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4909a480d0400f608d304bd847d410ee0095011d83554134e10db064140686034e133509a4801c40682007b01af8248c1236091d048f8248411a6097b08fa826dc077a) (ReplayFast.packedGroup 0 0x3bd800084cd410de))))
def a1 : List (Nat × Nat) := [(208,0x7e83c01800b805a82a413208003e0104050011), (211,0x7803001700b5054826410007c0240104050011), (389,0xb882400a00300100044018007), (441,0x1e00d506482e016a0a904c8214100071030814009a0300140080022007), (478,0x7e03e01e00c005c02d415209904282000f804902080a0022007), (480,0x7803241800b805a82b81520a704c824010a08003c81c40c205502080a0040011), (643,0x8802400a004d0180080022007), (659,0x14107803241800bc05c02d41620ae0538290132090044021410007903881840a804802080a0040011), (804,0x110028011c0600200088030010007), (883,0x7302d815c0a7051021806e007), (922,0xb805202200f006402000e206802a81400920300100044010007), (974,0x2820f006603201000710340184090030), (986,0x1c00ae030010407e037), (1014,0x2200f907002d415209904281800a004801800a0040011), (1017,0x1f00ae03c004401e007), (1245,0x55406002b812008a040014008203701800bc04c0200088028010007)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91b03b482474123e0ea707d682ea400ae09e504db80d041246092100de806ec03520df7042d800bc07de126f0438818f41d9103778436826a402b6014f00a380574108a085107a88310410b612550438400ce06aa0071046984cd423ea003308bd845f40b161043082280d0c068e004900ac826dc0c8a09e502e583d740c220ee101098087c044a0f0b06de400ce06aa0071082b826a411a6097b099a847d40066086f0822848f410ee004900ac80cfc1c320d2104518000c012a01b1080680f0c0ffe0eb9049f8027c10f20aa30112802e401fe021506b4838fc20e2085707a58212a006703550038826a411a6097b099a847d4136e09e50835800cc06860347019f83fa42086009500d88012402b2037702c7808ec140e037f0551846640172021306de83b84115205b5094182d84212d05b584bd826dc135209e50835845c40bae0dd90866818f4183a0f4481bfc028c013e10cd05658443206ef104300248025402b20ab300d882794136e0eb9075f8395c219a0eef0894818f4223a03d701ed80ddc06fe10530658400ce12f609b70038826a413ca106b01aa8415c11a6133508fa84034078609790019801240096004303b481f0c104a082703d48410c1712086d070c80eb412760e1f004a81fe4070e0e3301c683eb4013e01bd042d80d8c17560deb00638228c0b6a0b4b08f2803fc180905b58451801240ff2009f04368025411a6015b00a380574003e085109a783104016a0871003fc0b3c1411003384bd801c4135203c304bc82af4201a09b704f2841ac06aa1057046984cd423ea003302dd816d40b7a015b03ad801fc0f5a082d05b58433c0ee207c90415839341c320d2101d680e9c127e087f03fe8387c013e0fad05d5837ac11460e6d042a812140e22085f01b083b640baa0beb039ec492c07bd071180ad8068c1cce0227007f803f4042a071108c0401fe00e209a901aa825ec136e09e508358403400660abd02da816f40eb6015b02dd80f0c11a6133508fa806c400fe077903dd840fa00ff03550038826a412f609b704f2841ac201a0033055e816d40b7a075b00d8847d4012a015b02dd80f0c12f2057702c08415c11a61335039e83aec14760ed908348089405b20aa3015f801fc00f9075b80ad825ec07860979046984cd423ea076903e182094104e07a9082182e2410da0e19069080eb4074e093b049f8387c012a07f907d68027c17560deb05518228c017a02cf073680ef41cae0851043880fa6211608648019c25ec00e209a901e1825e4136e09e5083580d5411a611f501f4805640eb607bf03d6820b416d610cf042f81dc40f92082b072683864075a03a701b083b640baa087f03fe80f7c011e08e307348387c013e006f005e802e41f5a008b0679837ac1a5e0033037583d5410d107bf83ad80d5407d2015904bd801c4135203c3080682794136e08d3099a847d403620eb903bc84334207e063d03ddc3b640baa111c83bcc3ae4012a097904db825ec124e0e1901d384d8c044a02cf010980af41dc20eef0607818442136086283adc0d5407d2015904bd801c4135203c304bc82af40aee05810806826dc13ca106b082b8234c266a11f503ad81eb4105a0b6b086781dc40f92082b07268386410fe07fd070f8027c1f5a0bab06f58228c1cce11dd007f803f41dc201cd0734846041ad20849076c82524205e085483adc068c02b209b7004a849540e7a10cd03ad80894059e0c3b02e841d6e24aa10cd031e826dc12f601a3046983aec147609a904f2841ac07860979049681d6c0f7609b9095e8025402b20eed05518231411ca08df00508027c221a0dd7061f801f405b202c90524838e4212e01a300ac812b4221e10a307d3401f6136e0a3b015e80afc1dde007d053941cf6136e097b00d18234c1d760a3b092a8025402b209a901e1825e413ca106b0495838640e7a0775831e83d14185a0ee1030c8084c0bae0c56839ec056418920fc103bc82a8c1f5a00ff0380c399c175503e984bd801c4135203c304bc82af40aee05810806826dc13ca106b01aa8415c266a11f503b481f0c104a082703d48410c1712086d070c80eb4074e093b070f802540ff20fad004f82eac154600bd007f80ef410e2063d062d830b40b7e0beb00ae837fc10b503bd843683ae424aa126700de8330410b5035580388415c135208d304bd84cd423ea0fbd041b833b4107a11a708be8403407860577041d80d5422e6035f037d820cc07d2015f01de41bee012a0b4d041e82794136e07bf03d1825ec1db205d5047180f7c00de03e5053882fac0c7a083f0051814ae054e0cf281f4c20ec012a083d04f2826dc0f7e081f041b80694206e1255015e820fc05b2063d01dfc3d3c1e8903bd841d826a412f6016100a58424c10620f510620820cc24aa0e9e81aac47d400e2105707de845f41076009504bd826a407860b4d041e82794136e0ced02bb81604201a133508d381efc103e0837070c8307c127607ef004f82a8c044a00bd019d820fc0c7a0f450616844441dc20beb08288084a06770eb90933806e403430cc10828401c612f6133508fa84d2400e20921048f824741236092301a080d7c034211cf08e680cc40676033704db821b40ed20ea706458172c1f5a133b01ef82ea4106e006f09a382114034e0ae10563846e400ae03e501aa4069e12f6035f04db8172c07be133b01a08248c1242057b02c283abc1c9209f104ce8389c253d01a1899a84d2400e20341003d80d7c123608d304bd847d4034e01a10437848fc0092000101de80efc0a56059501f4821841efe084b04538405c1d620945013c80a0419860e55075240fa6009201a301f4414ae00e2091f049182484034211f907d68069c1236123f000084cd410de004903ba84d240682007b048e8234c23ea0abd057082b1c134e005704dd81ffa07d3091b091f800041246091d048f8248411a610410425825341c4600c9007980a0401fe1205058b40efe10de035f01a0825ec19560aaf0425837442362086081dec069c00e2091b00d080ef4247d) (ReplayFast.packedGroup 2 0xee1038881d6e0c7a0f448388c0b44123a091f07e88484c109a0ab302dec108419050377803882794136e09a9001980d04157a057702c0825ec0786100d08be8248c1236091d048f8248406aa133508fa81da41d4e086d07d68025417520deb002b80ddc0b6a0eb90438818f4185a0beb030c8313c221205d7068980ecc1d7e05bb84c1831e20b6b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7bb03ba8218a0f7701b100ac826dc11a6097b076c8175407be111d01f28426a0e2301b100ac82794136e035f01a08248c124208d3075d849b42232116f016c831740426) (ReplayFast.packedGroup 0 0x1c461242009500d883ae40e22))))
def a2 : List (Nat × Nat) := [(25,0x3001700b5054826410808003e0104050011), (56,0x1e00c005c02d415209903e0104050011), (62,0x5e02000fd07c03b01700b605a829014408003e01e40d005801f80e006e034), (63,0x14107c02000fe0790340160070037), (208,0x3601900b5054826412c08803c81840b2018), (211,0x4001fe0fd07c83a41980b805a82a413208503e01e009a049), (413,0x4d81f00c806002d816a0a904c825811008003f81e40d006102080dc04c020), (426,0x3001700b5054826410007c0240104050011), (443,0xfd06002e016a0a904c82000f806002080a0040011), (447,0x1fa0f107402c010c084038010407e037), (478,0x4d81f00e006002d816a0a904c825811008003f81a00c004902080dc04c020), (479,0x16008003fc1fa0ec07303801840bc05a828810007c03081600a0020), (500,0x1fe0ee070034019e0c604701800ac04e), (661,0xb604001fc0f204101f00f007003701900c004c020), (730,0x7e83c41cc0e4070030016a0a9053826410a08003e01e40c0059024810406e020), (733,0x7603ac1780b505802bc122085), (734,0x33416a099048822010a045), (893,0xf106a83201700b5054829c13209404001f00f204802080dc060020), (896,0x2aa052019008a04201a00c2055028012402200a), (904,0x1fa0f807883b01cc0e407003201840c005e02e016a0a9053826412809204282000f807903401840a004902080dc040011), (926,0x7d83d01780b805b02d41480a204a024806e035), (941,0x3fc1fa0f107603981b80c205e02d414407c), (956,0xfd07c03b01c00c005c02d41520a704c822010e08003e01e40d006102c01500a004101b80c0050020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61f827d80e120b17099308fa800cc266a0813040a8057c100e075903dc81e8414f6097b0823838640fd60809007180114009a0d7104088205c0556060d00cd82064136e075700b482b8407560937049d824fc071a0e3301ae8162c05060289016d80b1c1dde0c0f084f821bc0436080d08388171c1016052f04538244c12c6010f07bd84a920b8f04930541811520b170809040a8057c11ae0819040381ee41d620e9b06838202c101a05ad09af405a613260813040a8057c102e02ab03068066c208e08d7040c826dc100e075903dc81e8414f6075701dd8162c213e086f0406810b425320f7b07d682eac02d208a3040583c54122612ee80b4c29ec0776042d094c826dc1326057d02c3830b40c320c0f04c3825ec26de052d02888212c07b603df06518259c053a0d0d01b183efc142602d5047d8187c02f2016902e3421be02be0e9b0430c0a2414d1084b81dd8261c13260a7b021684a641946064e8237c204c102e019b040a8057c11ae07a103ac8201c0f72097b023a811bc1e2a0913014480b6c14ea021b06868203420e203db021681234091605a901a68193e1f7e064381e78259a0c1b0815040d802ac0be7025308414162e130e0993040a8057c11ae0817040381ee40bae05c9092080b1c1f7e081b016d823e40bf20eb1074d8341c1016080d02d68296201c7003304048201c0eb207b903d0829ec12f60e19099a8204c102a015f046b8205c103209b708fa8038c157a03c30690815f4074e093b049f801c4101e0361076c8175409f61367066080f7c101601b7003783c5414e2028900aec3d3c2355007183f58204c102a015f046b8205c103209b703ac81ee412f601a5076e8202c13d60071002780244011a015d01ed8303c213e0213014483a6c04de0d070406822fc0b5a04930244811b408ba049185498267a02bb07b902be8201c0b0e0c2d04058204c102a015f040b8175c0b9202c707df80b6c05b20e9b0109820341dc210888071c00cc1012080703ac81ee40f420a7b04bd838640fd6133504098205402be08d7040b82064136e11f504d38038c101e0361076c8175426ce03df00488202c00de0f150765809e4051202db040683fe4186e042d01a88204418720f550538806dc1e9e0dc28071c269c1326003304048201c0eb207b903d0829ec12f60e1903f584cd41026081500af8235c102e081904db847d4034a0edd04058013c01c60ae101d5824dc075a093f083c820340926135f022a816a40922040b04ea8122c0b92046b06074038e23ea1335001982064136e0813040a8057c100e075903dc81e8414f6097b070c81fac1326081700d28013c11ae0edd040584dbc134e0809044181edc0eae080502be801c4012e00e308428419c101a015d0109401c60afa081904db8204c102a015f040b80694009e08d7076e8201c0f72058b010983b84213e007107a24162e102a0817014480b641d3602bf090182034055a08110267c151c18b10071840582054102e080703dc8175c00e202bd07f98203201c703bb0019820240afa1335040980694102a08d7076e8202c134e0993040381d640f7207a1053d825ec1c3207eb04418057c103209b703db81d5c100a11f500468025c1f16108504068038c02bb0ee1084f801c41e8900e3840482034085a08a3040980694102a08d7076e8202c1106015f03db820140426114501448087c045a028d014c809bc1a0e00230484816b4049e035105ea8342c151a0a9b0071841c41022123b00c3401c60b0e057d0616817240c1a108907df4013e102a0817040c8204c0ca2081b09208094c1dde0d07030880a241e9d0033899a801c4135200330027845ec22fa058b032780d0420861045019b80ccc064a09b704f28172c0b8605f308668189c15d1004f899a801c400660355082b826a411a6097b06268312c0c86015d019b8013c0666077303d6820b41ffe0877080682af4136e09e502c0815dc18b60c2d07a2816fc17d6085f08898133c06be0e2304c5821e2099f077303b881eb41056082d03e482dac1c9a087f070f83eb41bd601590469824b417560e1904518399c0ffa00fd06b4834bc06ef0c85042a4057600e20033099a8312c0c860c4d01aa8415c1352082703b581ea410de086d053d826dc13ca033105fd84034157a0c1d02c08316c185a0f4502df82fac0c320c4f042d8175c1a26111300ae80d7c220e1115071181fe4129a0e2d04228270c03ba052e80aec4cd410da085b00d482794135205bf00ae8209c0ed607a9053d82af40b020c1d061681da4104a07c305c48387c1f5a0deb0806847d4012a09b7082b8234c12f6092d05d5844041c3208a305a581fe405a200fd004f80b04055602ad0432818e40c6e054702a682144080e000f04c2838c400490355882b83ef4106e117d00dec0ccc1075003380388415c135208d304bd84cd423ea035500198246c0682035f08be84034157a03c302c0815dc003e03770437848fc10ee0159000080254036201bd043083dfc109608a7089281ffc1dda0e6904658248c12420a5508908133a0fff0001005c803fc0e23116700144133e12460921079e829541d7e05bb06dc406f60362009500ac8234c1d7601bd046583bb415520c97007f805ce02e600f280dec0d7c0682126d052d841f4156604cf06414007e1236091d048f8012400960043078981da41d4e086d0612806f41f5a0095043282ea41bd600d900168395c00ae02d105df8007c01e90377803882794136e09a9001980d04157a057702c0825ec0786100d08be80d7c1246091b048e8247c12420355082b8234c266a11f501bb805640e220ea903b883eb41752005703ff8217c0346087904c58388c01920e43007f839a414b603dd02e480f941a26098301d9421e6123a0771048f83aa41f5a0deb04db831e419520a8f042bc2534109107ff848e81dc4123e0ea907d6837ac12360ba901a08234c12f60ed907bf839a4109200b9007f8229c1baa07bf8014825140f77089b03bac330c01ed071180ac82794136e035f04918247c0e21) (ReplayFast.packedGroup 2 0x689043b81b3c181e109f030c814440d6e086f0237820340d360dcf0330818941a0e0289016d8086c1a1a107101ed8122c08da045d0343c31a4133d0625834f81a440cbe05ad012981b1c090a0489036e8189420e2045f022e81a1c0d760697095883efa10ef0815040b8201c0f7205d702e480b1c1f7e02db074d8341c101a05ad053e4212e06c2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7b90404815f4100e081902c3830b40dae0c1504098205c033606b30606819bc0d86069303f5819e4102a015f035181b2c0da606e104db81e840eb206d904bd81b040d06) (ReplayFast.packedGroup 0 0x189610de021b01638203420e20eef061e8122a08df))))
def a3 : List (Nat × Nat) := [(15,0x7c03801900b8053826412808804282000d004902080dc042011), (25,0xc005c02d415209903e0104050011), (39,0x7f03e01e00ec070030017808003e01a00b005002000dc05e020), (56,0x3e01e00e9070032418c0c005c02d41600ae054826411c08704001f00d005502000dc040011), (113,0x3e01e00c005c02d415209904382000f806802400a0040011), (174,0xb003f41f40f407303801b00d506102f01660a204a02000f806102c01500a0020), (180,0xf807803a41c00c906002e016a0b1054826410808003e01a00ae05502000dc05e011), (185,0x2900c803a81a00ba05802a8140092008), (222,0x1f00c80408184090041), (426,0xf107002d41520990408120082028), (443,0x7f83f41f00f104881e00e004e), (567,0x3ac1d40e206d83501a60cc065832818807f83e01e00ec07483801a00cd06303001700b505802b81520a004e023810e08003e01d80d005702a8120080011), (584,0x3b01d40bc05982c015c0a4051023011402a), (615,0x7f83d81ae0cf064826410e056), (709,0x7c03c01800b805a82c415209904202000f806802a8120050011), (739,0x3a01bc0dd06783341920c6047022009c048), (761,0x7f03c010007f03b01c40d006102b814007c02f), (774,0x7f03c018008003b01a00c2057028010006e02f), (783,0x6a83241700a004c8250110018), (786,0x5e02c00ff07e83e01e00ec07003501a00cc063030017809c04702000f807903b01c40d006102e01600ae055028010005e011), (801,0x79836816a0b304f027012408a), (807,0xea07483681920c205a82cc1520a204f027012408a), (835,0x1d80ea05e02cc1600ae052028811808a), (904,0x14808803200d005802801240600200088030010007), (954,0x14806a8320148099046022010a068028012408c008), (989,0x2900d5064029013208c04402140d0050024803c010007), (991,0x29011006a8320148099048822010a06802801240600200088030010007), (1023,0x50419006802c01400920300100044018007), (1061,0x6a83241700b50500264110018), (1067,0xf804682140f004c), (1072,0x17107002000c205c02b81540a004f), (1079,0x78038010007103401840b805702a813c05e011), (1084,0x7e83e01d80c805a82c015408503c01a00c205502480c0040011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75903dc81e8414f60e1903f58038c00e20ffb05ab805a41032136f0407827ac1026081500af8205c136e07b703ab820140e320811015581164075603bb049b80eb4127e059904eb8303c213e086f02888267c117203c505498258407b60f7b004883eb425ee0baa8288c11b408e610e302884116623ea0033040b84cd4100e075903dc81e8414f6097b08238386401c60071038c820440556081909b78204c0362050b044181fac1ff60b5700b48203c13d6081504db81edc0eae080501e18261c134e090907d683dec06ce129904ed8102c213e0387022c424260362015f046b837ac175610d308ed8230e06c6107a838cc25ec208e088303f583fec16ae0169040c84dbc101e09eb040a8235c102e09b7040381d640f7207a1053d8204c0f6e07570402810cc0a8e044b01d580eec126e03ad02cc8275c181e109f02888267c117203c505498258407be0f7b01b183eb41bd605a988ed82eaa0a23015f046b8252408da0473024583a6c001e0257083c809ec0512006308ec800f400820d330054813ce03ce0fa68225c411c0866036d00af8235c0f42075703ac8320415361299000883dec1f5a0deb05d58228c088f0f190733405a61032136f0407827ac102e081300d883fec102a015f04db81edc0eae080503288206c009e00ab092080a9c04a6003d002083bbc053a0d0708ec8186419fa03db018e826c413ea06090186823bc05de0fa68038c00cc01c60ffb08238205411ae0817040381d640f7207a1053d82064266a081308fa801c410160f15048980a0c05b60ddb040780d841db20091038c830dc02730f550408401c6006600e307fd8201c0eb207b903d0829ec12f61047070c81fac266a0813040a8057c103211f504f584dbc101e0071055e82b841672098704d380eac075a093b009c8203420f2004d0022835bc1a4e081102238112c1926086e809cc411c127e093b07fd8205c102601b1040c827ac0272136f04078220c102a09b703ac81d5c174e07a107d781edc100a080703dc805a40556040b06078427c0a5a043f022c80134008a004101c68349c175a0363022382ed416e20b7505cd82e341626087b0609830b413aa0619043781444136e09eb084f80aac127e093700d88220c02be08fb02798230c119209090487816a40436028906838093c1f4600030393c031c177505a98838807941a160b8702d6821fc1a0e121f077e413ce127e093700d88057c11ae09b70137836b405120091069980f6c20e203cf0685836540c460d28822cc06c402be08d7010980a24043e02d9058b8341c1ac202c704848243c049e044d814683e8a087f09eb02fc84392081709eb02eb817240ba610e680b4c124c13d6080703dc8204409e604590205830b40b510071801984cd41032136f04078038c1ff6080703ac81ee40f420a7b04bd8411c1c32081308fa810fc089a016901e18348400e2093b01c3c0134008a038680b4c1ee40afa0807040c81fac1ff608170409806c413d6013902c3830b4089a043f09b78203c208e075903d0829ec130e09a700b480eec1022036d0546830440b5210b904b1825b40a9a0b670393835c20b5310e50241c2c1420a9013984098205402be0817040c826dc0f420759040381ee41036004f015380134008a060d06b78204201c70033040381d640f7207a1053d825ec208e0e19099a8204c102a015f046b8205c103209b708fa8202401c60b4f02cb82bb4132603ab01d680e9c1276093f0237804e4101e05d5027d84d9c19820c0f02298202c036e004507708104c114e09130240c32bc0425013988fa800cc266a0813040a8235c02be080703ac81ee40f420a7b04bd8411c1c320809040b8038c15da03ab01d680e9c1276093f0237819c4169e09a70330824dc130e099104c9808bc046a059703f5819e40cea01a5009c8202c039a091302308204414ea080d04098205410160913046b8057c102e01a500e68411c101204610408829d40d3e0a9504538197c1106081904db81e840f6e075703ac82014100e07b9036c81204181e05a9049080134008a038d042580d740a5e096302a28270c1ef6048307d6816b4175612ef079042486122601cd00d28057c11ae105f01098033c05120abf013882754049608fb07d9416a6039a08a7047c817e40b520e1102cd8119c02260229061a80134008a038d042580d740a5d0481836e8204c102e081500af8411c1012080b04898118410220c15060680aac0d6201cd035b8229c0d3a01a5035981a440cd2067f036281a4c0d4606cb036981b840cb6080703dc81b040d06068902ea8175c0b9205d3086481ab4182e06cd04ea817940dae068d022a823e40b5206c702cd8119c09020697008981af41a1e0229016982874186a02c3034280134008a0091033780e340cd60877833e80d8c0cc606568230c0734114e04f30513808a4186a004d0022835c20273003304048165c100e075903dc81e8414f6097b0823838640fd6133504098205402be08d7040c826dc23ea135702798204410ee080d00078095c03d6062107708073414c6013f084f804e40b9205d30142c118413a9013f8142804fc25260270843bc057c11ae09b702498115408160c2d0872827540b920c4f06078427c0b16000f0310c095c14ea0a69045f8088604420b5882c5c171c0c42135e8237c1fac102a0817040d802ac054e044500fc807b41022044982798311a088b0253018682fe4063a0ac48071c00cc1012080703ac81ee40f420a7b04bd8411c1c3207eb044184cd41026081500af8235c102e065b040c81edc0eae080508fa819d401c6004d0022800f400820d71033581ac41022019b0155818341096080f02c582af407860d2101d680e9c1276093f0693819c40cfe066901c681124088a035d01b181a340cc6046f0466827ac04de080b013d80a0c051208a700e68086c021e086f00f2841c4019a080d024283e9c0b5a06bb805481896116a00668237c203c0d5a0813040b8066c0fd6081500af8235c103209b702378202c1e2a01cd014480b6c0c49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x40584b081fac1026081500af8235c102e081b0027802ac054e004d09048101403f20d288288c1fac102a08d70403833c40f4207b703ab81d64100a07b9074d8003c04ae027b08ec82d64175608b507d682dbc1ef60be505da8258c12c20b7105d082dd408b30b7705cf82dcc171e0bb701e2c348c16fd016988fa84cd412f6003308238220c100e) (ReplayFast.packedGroup 1 0x169840781444101a0169055e82b84130e09a701d5824dc075a03a7049f824241f5a0f7b02028102c0aa2109f0685816b41a0e02890109801341a5206230317c18bc0c31))))
def a4 : List (Nat × Nat) := [(56,0xf807803241800b805a82a413208404001f0050011), (113,0xf807803001700b5054826410808003e0120050011), (156,0x1aa0c005c02641280880438158080018), (159,0x53c1e00ae04001c40dc05001b80c005e00e), (180,0x7e83e01e00ec070035019a0c806103001780b805a82b81520a204c8248114088043821010007c03c81c40d006102c014009204001b80a002200a), (272,0xb082b80dc03701800bc05400e), (322,0x7903981c80cd065830814404b), (451,0x6c02e01320960440184042011), (482,0x68b2d415fc1b409c), (517,0x7f83f41f00f5073035019e0cd06102d41540a2), (543,0x1fe0fd075833c19a0aa), (546,0xfe07802b810007f03b01c40bc05001f00c005e026), (547,0xc804801a00c205502801240600110070030010005), (548,0x7f03e01cc0de06b832418c0b604c82580ec056), (549,0x6b833c1900c0053026411008403881a00c2055024810005e011), (550,0x1e40ea06a03301900aa042011002800c004), (556,0x63631a95fc1b40c206002e814409c0210100074022), (560,0x3a01c00d706483181700b504c822010e08003c81b00c20550280134090011), (567,0x1fc0f807803981920c606002d815c09904b02000c205002000dc060026), (576,0x70033010006c03081700b0050026811004000c), (577,0x3fc1d40e406c035c19e0c9061028812c056), (633,0x1840be04f02100e804401e00e002800c004), (648,0x1e00c806002b810808003401840aa04f024810006e011), (709,0x4041fe0fd07603a01cc0dd06783341920c606102d414408e04401f009c048), (724,0x2aa03c019008a04202000e2068030815409203000a0044014008), (784,0x78038015c08003881840b805802b81540a004f01b80c005e00e), (786,0x9702b80dc03e01d80c005e026), (791,0x10007f83f41e80ef07602fc17807c), (861,0x9702b80dc03b01b80c005e026), (915,0x161042015409202400a0030010005), (1083,0x2000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1ae0d406983401980cb064031c18805a826412a034), (1121,0xf807003501900b805a826411006102c008402a011), (1156,0xaa80f807803801a80c805c02d4132090045022010808003c81c40d006102a812402200a)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x813040a8057c11ae080703ac81ee40f420a7b00908411c06be0cab069e8202c114e0f15048980734074b02830520404860b22050504098205402be08d7040381d640f7207a1053d824fc0242080b045383c54122601cd01418376c144d012181d5824fc127603a7049b81fac00aa09a702c8814141026081500af8235c103205cb040381d640f7207a1053d825ec00e201210163c3c140bde081b0159802ac020a0445040680aa603f200848090c1fac1326050504098205402be081902e5826dc0f420759040381ee4270a07410394814b407b60d27039c80134073e0a71083c825c41936080d0042c124c1d0d0071828283d6a00030033040c826dc100e075903dc81e8414f613350409825ec23ea08170000826a420ae09e5080682af40786080902bb8056403620071048d80d7c0242080f076c81754012203df003780f9414e2127305f58184c074a063d07708206c054e0d0d016c80b340426008500268011424760e328090c0aa41016035f04408205c1026080900d880564136e080703ac81ee40f420a7b03db81d5c100a10d900718073405b202d101698086c04260e43007d8376c15f208ed00268011420f60f9b0486804840212074306c740aa606be091b040b8204c101201b100ac8201c0eb207b903d0829ec0f6e07570402825341ea20e230407841ec019200e3016c80b4404260e3907218074417520fad05b783dec17ca0963014dc2ebc04cb0b8505db801e617020b7305bf82ddc171e0b9c8038c00cc102e133504098000420ae080900d8825ec100e075903dc81e8414f609a901e182af4201a081904f2826dc23ea1047070c83484075a03a7049d824fc0fd60071003c8203c06c20ed902ea80f7c0122006f053882fac0c7a081b005580a9c015b0afb0686401e6101608170409820240362015902bb81604103209e504db8201c0eb207b903d0829ec017e01cd003c818f4185a111b030c8175c011a02d9016a8084c11860174803cc202c102601cd0404802fc0fd6104704418205c0362081904f2826dc100e075903dc81e8414f607b703ab820141036029b005580a9c101a00ad016383434057e0eef088c83b64012e035d05f4816dc0b6604850244807e400f209c50285842ac0aa900ad84688056405b202cb01688086c04260e670881803ec03da0f9900318240401c1007183f582344102e08130404806c402b2057702c08206413ca09a904db81e84100e07b904bd80c6c101e0ebd0038818f418b60c2d07a2818641dc205d7013282034001e02a900468095c05b600ad013bc22fc04ed0265840381ee41032063d04f2815dc0b020c2d06278344c18b6049501328439408ba098b024481d1c08fd0071840b8204c05360070818dc26dc12f60361076c817540e7a0e2e8038c20341012080703ac81ee40f420a7b040c801dc00e102a983f582344103209e5040b826dc1026080703dc8003c0536063d062d830b41e8a05bf030c83b8408e605d704cf822e4011a00ad816c80b2c04360b550034841c4015a0632814dc1fac02d2081a8132c1fac13520817040c8204c092a0c41040d801c402d302a70082401de1d7a04cb076c81c741981007183f58206c0156057702c08206413ca081704db81d640eae0ba703d083ebc102607b704028201c0f72097b024a801c403820ee100e680744192609f904a7801dc08b6045d05d6807e4170a0d1305da82e040b920b7105bf8184c16ea0b8f04fa818040c060b9f01ed8487411c208b5003682f2a00e30817040d80a9c0fd600ab08238220c1026080900d8805640aee058104d482064136e07b703ab81d64100a080703dc825ec00e2016900fc801e404360811011380b6406360df507338282c061a028d014c8240c04be0fa280b4c125413ca007702428267c0b66059d030c8323415a50105805582344001e026500f98314200f308130404805640f42075703ac8152c0a92021b07bd8089c1f5a0700803bc125413ca04850245816cc08da0bec8038c12540b0205d702e480b1c1a260e83016c81174043601f902474000600660817040381d640f7207a1053d82064266a081308fa8205411ae015f00388246c06be0001011d808f415da0809055e82b1c195610f3069e81fac1016080f04538244c034a106100e680134008a0a4101c6835bc0506123b01f78204406ea0271093982a5412e60975012d8277c009f0d0f040d4000600e2035f044084cd400660813040a8057c11ae0817040c826dc100e075903dc81e8414f607b703ab8201412f611f50082820240362004f04058229c1e2a0913013c80a0c05b60ddb040783b640baa0091068680f7c186e02bd015480a8c00de0811014d801e400ee04ef05e1822e4000207eb06eb82b1c241609cd04ec80f4c184608ad00898036e120e0bdc8000c22dc1f62000106bd8001c00520d89037582882009f0033040b84cd4102601050404806c400e2035f048d82204102a015f040c826dc100e075903dc81e8414f607b703ab8201412f611f504a683d4413d60e230407841ec0192041f081b8038c241602db016c80b440fd60e9b0683838e4141a0e430079803ec2482004f0406816b420e20ba907ce800141f5a0cff07bd825b411560d0b006d80832020b007101af8246c266a003304098205402be08d7040b82064136e080703ac81ee40f420a7b04bd847d41956080b045383c5412260283016d8038c101e0ecd076c8175419a20dd10208813ec09a60b3901ef80f0c184609f702be801bc07ca011307df849cc14e20beb0328838b4020a046704064038e136e01a5081b80236057a008d0163401c600660815046b8205c100e075903dc81e8414f60819099a8204c0f6e07570402825ec23ea10470441838640fd600e307fd806c400e2016904058229c1e2a0913014080a0c05b60e3f06ed8203c1db20091068680af405520079003b83ec4080b08b705e1405a600e20033040b84cd4102600e300d883fec100e075903dc81e8414f6097b082383864102a015f040c826dc0eae11f504f584dbc02d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x31b038b83d52089707eb0404820540a22044b0406411b6103602b1030640486266a003304098201c0eb207b903d0829ec0002117d040a8057c11ae081902e5826dc12f611f5028282abc1c26059105588264c132209a700908203c23ae0361076683b642366080b08bb80f7c114e0f15049d801bc04f2028901c4829c41e72004507a78184a0243) (ReplayFast.packedGroup 1 0x225c00cc103209eb040381d640f7207a1053d825ec208e0e1903f580484266a08130000845f4102a015f08fa82b840af605850724811b41022044b040780d841db2))))
def a5 : List (Nat × Nat) := [(0,0x1f00c005c02d415209904001f0050011), (39,0x7e83d81dc0de06002f80fc040), (56,0x7c83c01d00e0066832418c0c2051026412409004502200a0048), (59,0xfd074832018a0c205a82a413209604402100aa049), (60,0xdb45d30610300084040), (66,0xfe07803981bc0cf066832418c0ae04701c409c02f), (70,0xbc03e010007903a01a00b0037), (86,0xf805b02000f2076034016007c03801b80d4064026), (109,0x2a80e4066032012c08403a01700ac04400a), (113,0x17807e83e01700b504c821410007903401840aa037), (130,0x3f815c08003f81d80c204f01b80bc04c011), (144,0x3241800b805a82a413208003e01a0050011), (180,0x3f815c08003f81e40c204f01b80bc04c011), (306,0x5a906d03081800a202d0108080022), (315,0xb802000e206e034014006002b), (333,0x15fc1b40c2060028813805a021010004401c), (340,0x3f81e00e606783341920c605702380fe071030817c09c02f), (355,0x3f41f20f407803a01cc0d8066832418c0c005c02d415c0a904702000f0071030814008003701800bc04c011), (397,0x7e835419a0b805b02d41520a204c82480f8037), (466,0x2e20c906282140d805c02a814009a00c), (514,0xb881b00d603c01800bc04800c), (549,0xcd06002e016a0a9053026410808003e01a0050011), (566,0x3f81e00c004001a00c2057028010006e02f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xee105fd806c412f603c3080681b6423ea0675070c824dc075a03a7049d824fc0cbe06690348802441a3e02730297825640242016f0285818cc09b606368139c258c02de026984df818ca02df0a1d02034048606ba096901c7402460fd608d1033f819c40cf208f903668203c0d5a0813077081adc0dae06dd03638205c101201b10359805640d4606e3036181b4c0d2a09e5032d81e840eb206c1034181a2408d20475024a812b40d32059b034d81a84101a0661045c82614001e0d9500b280ab40da205e506048153402420633026e81364143a096f035781aa40d0a0069033780b2c0582128d0048819ac10ee0cfe80b6c0d8c0cc50165831b825dc0c71012183f58205c0f420759040381ee40a9a0633050e825bc00d20a1f016584a3201570001001982064136e080703ac81ee40f420a7b099a8204c12f611f5040a80c8c065e033900b28206c102e05cb099d820240116016d0823802ac1c320937049f80eac0b2a0269011b81fac1c4a0abd0774817b423720ee104c98203c09ea12a9073c820440ae205fd0313818ac0c5200c90215811c408d60d950247834a4101a004d00078048202db07b90403820640eb207a1053d8205c011605cb099d82024136e097b01af8322c07be006f01f2829c4268e0c9b04058069c13260abc8055c00cc0f720807040c81d640f420a7b000084cd41026081501918206c065e0817004580ce40b96133b040480594136e097b082383864126e093f01d581fac1c4a0ee10055823dc0b0a09e902b883ba40bda11b9073c8203c09ea062902fe8189c0c5600c90408810ac08e2046b06ca8123c1a52080d00268003c04ae012180f58034c150e0a608055c20640f7209b704038205c10360e2507708411c101205cb040a8235c0f42075703ac8392425520c2d0466827ac0be20e270405813d4036a080f0408835f416660bab01418047c1f5a027306a383dec04b6080d02a8818e20117097b057080f0c0af6058504c98392200030033040c826dc100e075903dc81e8414f61335040981d5c12f611f50000845f40b960815046b8057c02420595055e82b84158e099303f58015402da091b01af8322c07be006f01f2829c424e60c9b04e98277c103603d30129802ac05620961040883dec09ea0fad08db817bc1752123b015d8001c1d6e008a80b6c269c0b2a081902e5826dc100e075903dc81e8414f6081304bd8411c074e093b00b68203c06c20ed9027e84e0c18fe03df02f780e3c008a006f04f8829fa02db104701d5824fc127607eb04c981654102a08d7040c8172c100e075903dc81e8414f6081304bd805b41016091300b782024046e00bf08d88376c009a0045014183d5c1e42042b012982afc230d016f840582054100e075903dc81e8414f608130282805bc070e11b080b7c14141026080b00e682054122608a700af8235c103205cb04db8201c0eb207b903d0829ec08a60a27006780a0c1e420253040d818ec1e0a111b05f48417c06ba004501c4405b6208e03ab049f824ec074e093703f580154134e099302ca8204c102a015f040c8172c136e080703ac81ee40f420a7b04bd80c6c02da0809011d808dc0462016f031d8389419360e4908dc814b4142a06270315815c40c520d290238811ac091e004d08788203202df07eb040a8057c11ae081b01588204409ea05ef01598041402de080c8158c02ac056202c780f68111202df07eb040d802ac102a025308238220c02be08d7040c81e840f6e075704028201c0bde02b30222807e403da0d0b0408816c41a8a04eb047c8370c13820b6700b783e8c114600030063838042721016d83f5816541026081500af8235c0b96080703ac81ee40f420a7b0282801c4047602c68090c4cd400660813040381d640f7207a1053d8000422fa081500af8235c1032075704bd804841012016d048d8322c0776080f07bf813f4101608a7078a809e4050202f107ab831fc009a096b07bd83eb41bd60ba903df8405a07770033009082024100e075903dc81e8414f6000108be8205411ae1335040980eec101603c7878a8244c21bd03bb899a800cc1026012104048068c23ea08190000805b41916097b02e5826dc06be03df00378201c0eb207b903d0829ec22fa081500af825341ea209eb09a38388c1036041f01dd80f9414e20e79030983b842226046b023982684158e0ca902f4826bc078e03c906ca811fc101a048704ba825c4071d047f85b2836ca08e7097b02e5826dc06be03df01f28206c1916091b040a81fac24e6046d0129815ec13be08110683813d405b605ef081b8112e01220c7a81ddc05b4006607a103dc81d64100e035f04a68388c083e081904f580484101210d9099a8204c034611f500008322c12f605cb04db80f7c00de0a7b08be8205402be08d7057080f0c0af611a904d0829c40fd60e790309846240bd20ee1014080a240426004d095c405b600660121040484cd41026080703ac81ee40f420a7b0000845f4102a015f046b820640b9609b704bd847d4208e0e1903f5805b4101608a7078a8244c04f2028306ed8203c06c20ed9027e80f7c00de02f107b1831fc1eaa0a71049d820440786046d04c98326a05e3015f046b801142345016d80198201c0eb207b903d0829ec12f61047070c804841012081900008172c22fa09b7099a8204c23ea09eb0225824dc075a03a7049d824fc0756031b040781444101a03bb00b6818ec1c4a0c9b0724814b4142a08f702b88154408e20a8280b6c2024101e0511040681fac208e0883040a8057c11ae07a103db81d5c0eb2080504038206c08da02530055820441a0e11d9027a809ec063a0bab07cf8364c00ce0fad045b83dec12c60549027582d9c1a1604e500b7805b41a8a02b3017880c4a07770809028882034208e03ab049f824ec075a0937040c827ac0fd6081500af8235c136e07a103ab81d64100e07b904bd8161407760e4908c48206c08da027b01408094c0156081107338019c09ea0bab045c83eb4133e0f7b02a483a1c1a1604e502398179c17d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x159062d83d14065e0c2d0770816fc17d60c4f04078344c222608f900488411c06be111506418388c1316094d02cd814bc05770463025f402460066080700558415c101207b9040c827940002064d04db81d640f420a7b04d482af40aee133508be8312c1e8a0581062d8204c102e032f02df830b417d6080f088981a34189e0d13030c8175c0d92) (ReplayFast.packedGroup 0 0x9184d48415c13ca117d032682af410120c4b040b816040aee))))
def a6 : List (Nat × Nat) := [(0,0xc005c02d415209904001f0050011), (69,0x7f83f41f20c205c02d41520a605102200f8028), (72,0x7e83c41c00c206002f01700b50548288132092045022010207c0308100050011), (85,0xf006002e016a0a904c81f0050011), (144,0x6e83601700b504e826412c088), (178,0x4001fe0fa07b03b813e07e), (182,0xca82d4132095), (183,0xff06002fc1740b60570278080037), (308,0x8003fc1f40ee06e836c17c07e), (313,0x10007f83e81dc0dd06d83001740b605701f8080037), (344,0xfe07802b810007f03881840ae05001b80c005e026), (349,0xeb070036c1a20cc0658320120050), (355,0x1fc0f005702000fe07603881840ae05001f00c005e026), (483,0x3c019808003881a00c20550268124060011), (549,0x17804001fc0f2074034016006e035), (575,0x3c01c008003f81c40d006102e01600a004f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23d055e8263c134209a7017280bf406c20b51017b8074c105e076303d28345c0fe210f309ae8419205fb023d055e8269c1342098f057680004122208e7046984cd423a211f5002483bb404fe0ed504bd820cc0a4e041e8172c0cbc08e6023d055e8269c1342098f04c982ce4046a0aed00008244411ce08d3099a8474423ea00f1002483bb404fe0ed500198451c02be0271047f80c04017200bb04bd8123c06c20f7f05a880bdc05fa0d2b00e98075c03b2090305b0812fc22e6075d03de82074169a07ef044184d74013e0fa306af80b941f0d04bf84bc813ec081210e1026b8114c12ae0a6a8247c0cbc08e6023d055e8269c13420aed04bc80004122208e7046984cd423a211f50078801241dda027f076a802540066114700af809c411fe00b9005d80b3c1066082103b281f040ece082303d381fd41c52009f0910845d40496025b002a824b426ba0d5f0441824dc127e135709b283e5403720b248197c11cc000208e7046984cd423a211f50078801241dda03010019825ec10e60dbb055e8263c245a032f042e811d409170b3d07608211a08eb0abd04d382b840f56082903e3840441f5a076f03b680124266a000108e88239c23ea0f7f07e382eac127e04750982820e409f61356823ac056402c20c9f0837411ce000208e7046984cd423a211f50078801241dda02cf0112809fc0122076f03d5821cc012a0cb3042e8118c1f8e0f5109a18211c20de083900d88352208c70873004a832cc10ba0c370433813bc06c207ab03b7825ec06da0f5500db83ae4011a02bf043a848b4055a098f04da826cc0786093f060880eee09ca033982608058e0a9a09668078c00cc266a000108e88234c23ea076903e182094104e076b03d481f1410d60b890436824441c3e009507d6803c415da023b011e820dc157a0ac704d381fe4013e0f1f013f80b3c01720301091082144035e0845059f8055410b603610879813ec20860f13049d84db41a5d00f188fa84cd410da00950435800cc000211d10469803c4108a0ff100aa83c5410b60fe5016d80d840096004306128212c10ca0e57041b403c623ea133504368025410d607c503d481dac104e000108e88234c12f600f101e18058c0ff20e19049680d7c00f60cab07f28007c106d016384368025410d6091103e281ea40ed6082708e88234c013e0f1f0791809fc059e0837058e83a6c04ea0f1d07148058c10a2025b04388410c085a0937064c8121410b605470178c480c10c900f188fa84cd410da0095043581f140f52076b04138000423a208d304c7826840ff2009f078f83c8c04fe02cf041b82c741d360e2900b1821442086042d064c8216c2696120300258010c01570d6f0432400ce266a003304bc81f1c0f9607c50576802aa0067133500008474411ce08d308fa800cc05e200490776808940172011d019c80eec02be0b07023181dcc0f5a082d03b881f24203a0849056382af415c208a700e9837c40ffa09a70851800840426005509ae803c408d3003907c54118e02be000104738234c266a11d108fa801241dda011d04db825ec012a023b0576808f4070e0abd04d08269c08c6091b01af8149c1a7a082f093e8108c1be10463811e82af4134e09a10576808ec000208e7046984cd423a211f5002483bb4023a015f0583802e4083e0ed9039f81c840e6e0ed10231845cc105e075d03de81fbc11060ea109ae83e2a08c704fb06608114c1276041306f88425a083f08d300248057c012a03870473847441dda011d058382cf4017200bb0112809fc0eca07c103fa840fc1082009f002a84dac26ba117504418229c03a60a2f07fc849d4237e0f9d071a8044c0aa60d4281ddc0ce4000208e7046984cd423a211f50178801241dda011d005c800cc0eda076f03d5820a4202213450439836ec108e0fad055e8229c02a60ddf05d58269c23cd033980008239c11a6133508e8847d405e200490776802e401760033019c8057c077603c983b981eb4105a0b6b03b881f241056101d056383934157a0ae103fe821fc134e009f002a84d741c3e0fe706af40eee02be000104738234c266a11d108fa801241dda09b704bd80254047602350576808f4157a0b3904c382684134e038701dd8149c1ea2083281ddc000411ce08d3099a8474423ea00490776809fc1222015f0138823fc13d603bb08b98207c0eba07bd040e82d34106607ef044180eac20360a67076c8148c26ba024b07d1820fc106207450731823ec087e122a81ddc000411ce08d3099a8474423ea004907768089426ce07f5081f80154126e093f09b440e1e034a0e36819cc0bc40092003304db84cd4000211d10473825ec23ea076d03b781eac1052101109a2821cc245a0dbb07d682eac157a09a701978217426ce106f0982820e2065f0873004a8239c11a611d1002483bb4059e022500e78069415560c91071b80b0c10a60159083780aac06470bf3043340bc60066133500008474411a611f503e182094104e076b03d4821ac1712086d04888387c012a023b0576808f41f5a0837055e82b1c0ff2009f078f809fc059e011d091082144035e084504538055405e2035f069e843cc1e22085a8178c21140ed60769082182eac12760fc5042d83b6409f607210660406be106e086d024982fcc193e086509148216a006709b7099a8000423a208d304bd847d40156082703b581ea410d6086d04888025400660e19049680d7c00f60b5107f282a64168e0f130155813dc10c9003388fa84cd40156086d004a821ac000211d1046981fe40066009f04228477c1e3d00ab84db84cd4000211d104738234c12f611f5002483bb404fe02cf004881dbc10e6122d004a8325c197a0cb300dc806dc10ce085d09a283f6c06da0cc08048c057c1639003384db84cd4000211d10469847d4104e076b03d4821ac10da07f9048880254013e0f1f0791809fc059e0837013783c5419561373014984d2c2406008d00258010c10ca01af050f40006266a003303dc8201c0eb207a104098206414f609b70000802440155) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2bf0608826d4136602ad01dd400ce11a60001099a847d423a2003301a180d1c0682033f07ff840041ffa1043004a8057c01e3004906aa400ce266a000108e88239c11a611f50078801241dda00bb005c811cc065e015f001981f2c07910033800080cbc1222047304738234c266a11d108fa803c400920eed0180809fc0066097b08a383b5415da) (ReplayFast.packedGroup 1 0x37703c308068239c11a60e1901d3824ec127e03ad03fc8027c016a00bd01678395c166a0865042d813bc06c20f13066080ef4223e01bb043880b9616a2))))
def a7 : List (Nat × Nat) := [(0,0x6002e016a0a904c81f0050011), (25,0x1f00f006002e016a0a904c8104050011), (72,0x17007802000fa0710340184060011), (85,0xe006483081700b5051028013209204501800ac018), (120,0xf0060024010007103401840a004101c00c0022008), (177,0x7f837c1b40d705d027012408a), (215,0x2f00f8074038019e0cd04c822010007d0300120070037), (221,0x7c03c41c00c005c02d41600a9052026412408a044021c10007d03c818009204101c00dc050011), (370,0x5e01fe0f806c035c1aa0c605c02d414809604a024811408003e81e40ea06802c0158070037), (376,0x5e01f00e006b02000f20680300154070037), (401,0x1e00e8068033c19209904401c00ac048), (412,0xff06f835c1aa0d305d027012408a), (451,0x38018007d03c81840aa05002080e0060020), (527,0xf007003501980c0057029c12008403e81e40e2069030810406e011), (561,0x5e01f00f006002e016a0a904c822010e08003e81c00d006102080dc050020), (564,0x2641100590240108050022005002400c004), (570,0x7803a01aa0cd06002e016a0a904c82200e00690308104050011), (581,0x2f80fc078033010007d03a01c00c203c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7c7080883eb41bd600ff04bd83f6c1756130504d382c840786093b01c4806cc163604d78079807641c560cf68265c45f4098207ab041481f1c20220fad03b781db411ce08d3002483bb4023a00b904bd820e4155e0e1302c882ac4134e07fb06e2834bc097e089100078346410a608890593837c4108d04c1841481eac0ede07c700ac8054c20de014b042381644091f0b27042940536266a0001000e845f423a208e708fa81da40f860825041381dac0f5207c5043582e241c3e0fad00198123c0b2a0abd057082b1c134e07f9002a805341102091b01af834f41a320007025f8012c00860f1307ab80e34184a050902828216c005e0865041b8032401b20deb081c412fe013e08d3077680abe017600b906af40536003a048f02ca82b8423ea133503e281ea40ed60827056381fe400aa009f055e8269c130e098f04c9845f410d60033041281f0c17120e1f07d6800041222076905d383ebc23a208d304bd8410c17560937049d824fc075608a300a68012c0086003f001d83d5c1a4e03bb01c68216c09ea0509041b80d7406c6086506f58031c046e023105d684abc2722085101258096c04a608710157812ec108a048509a9815140aa203db874a80b8e115a09668157c214410b6076b03b481ea4104a082703e181f1417120e1f07d682eac1a16054502a88259c194208ad051f83a541b6e01c900b382e3402f60b1305de821ec11660b8301ed82e2c079e03d1068280a3c055e02e305e94053611461335000e821ac0066000108e88239c11a611f5077684c140299048f899a8007422fa086b001981ea4104a082703e181f1417120e1f07d681dac0ed2000108e88239c11a611f5058e809fc05020eed00258010c1eae085b00ca8220406be0c8f068c830940a1203e5028282194108a0837023dc0364145103e583b481dac0f520825041381f0c0f8a0b89070f83eb411020d1901af832ac129a0e23041b806ae01920e4280cac3d5c10b6117d0435800cc0f520825041381f0c0f8a0b89070f83eb40ed60769082182eac0776083705a5806ac032a138e81ddc141425420ab080a6c02e4017611f5099a81fe4013e001d0435800cc0f520825041381f0c0f8a0b89070f83eb40ed6076900008474411ce08d303f6834bc1abe135b044382eaa00670155042281f140f52076b04138056c029a0837042881644164d001d80008239c11a6133508fa800cc13521057000e83ef40686034701a080cfc1ffe1043004a80ca40092015900d88393c070e0ab3098282aa41a9e10990112802e401fe103f00ec8425c042a0021067d80d8411520b6101dd8163c140e03e50848811ce01ce0423824a8101e001210dc81f2c0d84065200950473824b41962095304ab832dc058612ff015580ab4219a11290838813bc09d103bb881f8395c011a00f3089480a5c1ea5001f827781342003b0033082b826a4000208e70469825ec266a11f501e1825e4003e032d002483bb4044a00b9008e800740ee607ad041682dac0ee207c90415820ec1c9a0159043f8295c1c3e085f07d6837ac07760849048a8074c1baa0ad901e4c030c018a0d5d05d540eee003a077303b8800cc20ae083b03d6820ac105a07c904bd826a40786097905b58393410fe0e1f07d6837ac0002001f01968239c11a611f5002483bb4044a133500ac8295c10be0361007f802e4201a09e707bf8433c17560e19049d8228c260a07fd0256825241ad2085501dd806cc163606f30079807640dda047881ddc20ec02b20a57042f83d5407120869051e82a2c04260e3f01bec1074067701d9053240076000208e704698007c065a11f5002483bb4023a00ff0167802f4044a097b0019826a40786100d082b84cd4012a0cb3061b80074212601bb01b080cbc123e091d019d806c4011a108f06a480a5c14960f6f03b08330c2465033b8849820d4105e04ef04538245403a60d490087806dc08460cc301c480e141aba094b06f040cbe065a00950659806ec186e02e500d883ae4057e0d49010a82134055a10970421841c41276093f06e3406ee20a20d490420400760002001f0196847d4012a08e70469801241dda02cf001984034196600ff0112825ec135203c304bc8415c266a001d048f824741236092301af83d44129a083303b2841441c46015900468108404260e3905a88390c03ae107f07fa40076006609e70806847d40002001f01968239c11a60049077680b3c012a0c370659803fc017a022504bd826a407860979082b84cd40376036101728056403620d49010a8084c1c720eb9004680afc211e01d700ec80bd4052e0b51065b80ab4149609b504d98255416c2001d0496849141286101f0256811ec1f5a1305020e8390c16d1001d84d480f0c07ca095500ac8279c11a600490776803fc124a0883070c824dc1276093f01d680bf4013e032f025680d6c08fa047901c98107412ce04070079827141396001d07e8832541a9606308197c056411a60049077684c14041902fd840081fdc05ef107106e34083612aa00b9005d8012411a6009f06af82284001e08b1068c83eb41f821071010683eac116a007305e640b9606c2032d004a830dc12f6117303af81e8c169a083501d3824ec127e04ef07aa80cec036e083f0172802320377003304f38403423ea0001000f80cb411ce08d3002483bb4059e0095061b832cc044a097b04d480f0c20ae13350419820840eca07c103b381e9c20a2103f042c805641d72008d015f8220c1c320937049d824fc075a0d49010a8084c1c720863015681fd420e201d902728138c037604ad04a480d6c08fa037d01c980e5c138e0e6b05a8406ee013e08d30776802e40176130506af83e74001e0d40800fc25ec006609a901e1825e4201a105700008239c11a6133508fa81da40f860825041381dac0f520b890436820dc1c3e0095019483eb41bd601bb082182ea406be001f077680b3c017200ff059a8216c1efe0845045383754029e07be80ddc0004266a086d0194847d4012a0033082b820dc0f52076b04bd826a40375) (ReplayFast.packedGroup 2 0x15f026041366000208e7046984cd4003a117d08e8847d4029a004907768047401720225013f802440eda07c703b781eac1052101107d68130409960deb052b8217409b20f510423837c41baa04db80628320a09b3001d00008234c22fa133508e88239c23ea014d002483bb404fe009101128130409960a57042e813f406c2076f03b681eac1052))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x101b012d824dc1276093f0418820fc1a1605470838820d419f20a0d02848067418fe08328271c141409ba095f04ad8254412a6105c826ec1414200609790535801c20983) (ReplayFast.packedGroup 0 0x33b))))
def a8 : List (Nat × Nat) := [(14,0xf806002e016a0a904c8104050011), (15,0x7a03701ae0d50620264128054), (25,0x7c838015209903881800a2011), (166,0x1800b805a82a41320880300104050011), (202,0x5201f20e005c02d41520a004c822010806803000a0030011), (206,0x16007c83c01c00cd064030016a0ae053826411008704001f40e206f030814009c04802080bc04c020), (213,0x14806403140d005802a8140092007), (221,0x5801c00d406603200fa07903081500a0020), (262,0x2820ba05982b812008a03f01e80c205f02d01580a004101e00dc05e02600e004400c004), (343,0x50415c09002800f806002f013008002200e), (369,0x1b409e04e024811403b), (370,0x17809b03e01aa0c806002e016a0a9053826411008403e81e40d0061024010406e020), (379,0x1fe0f606b835418c09904b01840be056), (382,0x3d81aa0c6057026412c07e030817c0ac02e), (407,0x5e02c013607c03801980c806002e016a0a9053826411008403e81e40d0061028010406e020), (413,0xec067833418808c03e81840ba04c), (446,0x1d80d5067833411807d0308174098045), (477,0x3e41920c205c02d41520a2050026412408a044021c050018), (484,0x15501aa0a904c8244114088026812408a00a), (493,0x6ee2d383681840a204f027012408a02d010804401e), (498,0x148070033416a0a904c822010a06803001600aa050), (515,0x19c086042004401e007), (529,0x78834419a086042004401e007), (569,0xf10688334116086042004401e004), (573,0x14806401a00ae0550280134092007), (583,0xf907803a019a0c9061028813209204501c009c048), (607,0xc0057024010005002080f006e02f013008002200e), (608,0x3e41e00a904c81840a2011), (613,0x3e41800b5054826411008003e81c00c204802080dc050011), (619,0x2900f907803541900b504c81f40e006803081740b00540280124010005), (620,0x1800b805a82a41320880340104050011), (621,0x5a82641220880428134092045), (622,0x3e41e00e807003341920a704c824812008a04402100a0048), (625,0xf907803a01c00cd06483001700a704c82401140880420140090020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xab102c881414266a0813040a8057c11ae00010823813741276093f04058229c037200390026801141a4d01b984098202c03a6080902c881414102a0911019581d640f72080703d0829ec12f601b902e7811d20373080902298202c102a080704078305c144e0edb014183b4c1035014d800e8202400020815048884cd41026015f01958235c0eb207b9040381e8414f611f5040b800e4009a00450020835bc1096081104078064c055601cf0831808f415da0abd05638269c0fd60a750406805341236035f069e80e14071a0441021c848ec07de103b01ba849cc12ea0e0d0242405361026080904258203c039e081501958235c0f4207b903ac8201c1ade081100c98244402be0a95040d829d4101a0cf103db81d5c100a1047049b824ec127e038d01ae80d8c029a080b045383a34019a12ac80a6c0a4c039e091101958124c08aa040d00ba80a1c0456027106d08016604b60508801cc00741012133504098205402be000101958235c0eb207b9040381e8414f607b703ab820140072035f07488202c00b2080f06e880dcc157a0cb9019f40166034a1060801cc007410120001040a82444266a081300af80cac11ae075903dc8201c0f420a7b04bd8411c00b2080b001c8269c157a03c30749824ec05120c3506a48203c037201b70639400e600021335000e8204c00b2080b00e98229c0eb207b9040381e8414f6097b0823838640fd608830404820541222015f01958235c0f6e0757040283b2c101a042d00a680d8409f6033f05708114c1276041301c4837c41cfe0039058440cfe1222015f01958235c0b2e0e93080b80a0c05120df106a482224036e0f8a8111c06941dba0c35011e8339a029b001d082382024266a08130000820540656015f002c8202c0eb207b9040381e8414f6097b070c81fac1d96080d02168074c114e088304888235c0f6e07570402847d4101e01a5014983b74186a0d4f08a2808f415da0289010f8088c1f16046101d380eb41d8a0097071e8204200b3001d03ac81ee4100e07a1053d825ec208e0e19040480004102a0911099a8204c02be032b046b847d400b209a7055e80f0c1d26093f01448340c101e01cf0619401660fd610470404820541222081300af80cac11ae075903dc8201c0f420a7b00a68102409f60e7b0406843c424421007002c809ec033b08bd06b640536208e081504888204c02be032b046b81e840eae075904078073c034a029301098451405120bab0048809c424420fad05768096c04a6080d07bd83f04126e093f09c4400760002133508fa8234c11ce001d00a683ef40686034701a080cfc2086032d0024805641dda13050112802e414ae0dd5067d840fc212e036102e7813f4154a019d05788279c068a0a7b023984912068b032d052b844ac1dee01d9058d40676029a0341019f80004266a1043019683ef40092015904738234c23ea0eed01128295c207e0361000e8173c09fa0aa501a380d0c01720dbd0464822a41baa1097013f80d1412f60ffd004883b540b2a0ee9076d8194c219a09b704f582bd4074610fb08b840536003a000104738234c266a11f508be84744029a00490776802e409b20595055e82684134e04c100ce80ecc0783091d08c881d520767133500008007422fa11d104738234c23ea014d002483bb4044a04c100ce8295c09b205950570825e4157a09a704d082ce4023a00b904bd8132c123e035f069e80f04167a041f01d98109419860df108d281fc2084b0b3d04918247c24e207f5021284692083f0b3d04918247c0ff611bd0661846920783001d026c81654266a000108be84744099611c3048d8239c11a611f500a6801241dda022502608067414ae0ae104bc82af4134e09a1013f80f041ea21231002a812fc00220ed1020f4132e23ea00010473805340092001d026c81654157a09a708be81304266a11d100ce84c1411a60eed01128295c15c2097904c78047412f6051104938132c20ca01d306f8803b601da02128265c0674003a04d902ca82af41342098f05708000411ce08d3099a845f423a211f500a6801241dda0225013f8132c07810511881f80d840b9e04fd0274c45c409a709b904de8134a09970911046983b54098211d104bd824dc1276093f01d68107c0b9e04fd023ac3bcc19820469827483ba2083f091108e88234c04e20049052b81fd4237e1221012d8213c1a1605470838839d410b103c180ce8007409b205950570825e4157a09a704d080534009213350000845f423a208d303d5820a408ea11bc80cec007422fa014d0260813640b2a0abd04d38268415c2000104738234c266a11d108fa801241dda04cb00ce81d34123a0925080f81d541f5a005509ae812fc000e0b6880cec47d40002001d099a845f423a2014d02658130409b20595055e8269c13420ae104738234c00920eed008e802e4033a0b07020f822040766075d03de820bc0fde08a70750847042146046881d9c0d7c003a04d902ca82af41a7a13350000845f423a211c3048d8244415c2097904d38268411ce08d308fa8053400920eed0180804740a0a10f3020b84adc1be203b304208277c039e03c107834107e134209a700ce8239c11a611d1002483bb404fe09110260809c401720225020f812ec169a082f03f7845cc203609fb05178096c126e093f041f820c40a13107102424107e134209a700ce8244412f2098f02ca8239c11a611d1002483bb40602097b02828400c083e1171027b8425a083f050502608269c1342098f02ca8474412f6093b049f80eb408a6041f02e783bcc19821383099d813a61db6072103294107e122208e704698474400920eed01808107c09d211bf042083b6c09ef01d30677413a6122208e70469801241dda0301008e8073c19de0edb09ca81fc4114e0f1080cec24440982059504738234c23a20049077680c04044a019d07a8832ac10660b4d03f78073c20360cef01098460c107e04e3828483b6a033b08e704698474400920eed013f824440982027101128138c169a07ef08b9843c40339) (ReplayFast.packedGroup 2 0x6e901c6400e6003a081503ac81ee4100e07a1053d84cd41026000104bd82024029a050505578269c0072035f0748834f41ba2080b020b8203c1be20229008b806e4009a00450647406e6101608a70440820241026015f01958235c0f6e0757040283df416060fde801cc00740f4207590403820240f72014d070981fac12f60a7b05578269c1a62))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9dd01d3824ec029a004d002280e32029b0815046b8204c06560ffb004880a24102e01b100af81e840f72021306a48076410160e8502cc8273413b20b5d01e98398c06ae) (ReplayFast.packedGroup 0 0x14d84d982af40786))))
def a9 : List (Nat × Nat) := [(14,0x6002e016a0a904c8104050011), (28,0xf006002e016a0a904c8120050011), (44,0x3fc1a00cf06302380e206f030817c09c02f), (118,0x2c00e004001a40c205c028012408a020), (166,0x7c03c01d80e006a830017a0b805a82cc1600a9052026412808c044021c0fa0610248100050011), (206,0x12e05701c409e03e01800bc02200d), (273,0x3c01c00d8064831811008003c81c40d806102e01540a004d02400c004000c), (415,0xf007483801980c9054824011007d03c81c40c204d02401080500220100044014006), (480,0x110057024011605002480c0040011), (564,0x7c83d01e00e807003601aa0c005c02d413208003e81e006a019), (617,0x1e80d806a830c128054), (625,0x7f83e41e80e805c02640f0059), (628,0xf406c03541780b805a82901440940450218108054), (635,0x2f80f907a82d410007d036018409a03c), (644,0xff077034019e0c604701840be04e), (648,0x3e41780b805a82901440990450218108054)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x45083d830941c660f7f0408840f4247603ef040580aac06ea0de3048a8074c12e60975009a8086c045202d9056c802341a1a0cc3014b8292a026b081100f5807b4101a081b02d0812140b6e0f328070c245405260b33006bc0b4c011900a981af8204c102e01b101938056401f6080f07bf8202c212a0d49066180b6400830999001ec2d4401190005800e8000c20ae0809099a8204c0eb207b9040381e8414f6117d040b806c40002032700ac825ec135203c3080681edc0eae080508fa8411c11060e190690824ec127e03ad03f582344000a004d0022800f400820e3301c68349c101e036302858073c0526008d016c80b2c05a202d5054082d2c1e7e0179047582eac10160fa707d6822d401520f7b0033801a40a9e01350406803060b4e0d0a8002c00740eb207b9040381e8414f6097b0823838640fd608d104418000c20ae0809099a8204c22fa081700d880004064e0159080681edc0eae080508fa803ec101e036100028202c212a08a7048a8030c1a9200c105d5808a405b2030707d68023416de0f7b014a82d44176a096304b083b641f1e08cb05b883db4178a0b7505c2822d4012f0b81067582e7a000b001d08fa84cd40002081303ac81ee4100e07a1053d8000c22fa100d082b82024102e0159007d8203c06c2097b0823838640fd609a901e180eb4127e093b01d38348403620327055e815dc01c20227016c80234052e0295065b82d441db20a4b0465826d4136600d700028025c01e60c37015f81074102202a70156813bc103604e702728134413820162806bc089c043e08d108238220c1012081300d8805640f6e07570402838cc1eaa08110155805341ac2039f006b822ac03ae01c5017a83e9c116a00a9003982f22029b09e7040481e840eae0759025680e4c1ef6096707d68143c17560deb071f8427201af029501488087c11a2104704418204c064e015903d081edc0eae075904028201c0f720d6101cf82eac1f1e08ab04b883eb41c3e087f00a68035c17a2026101318490a029b028b0183823441f2a0d9f045b80be415420bc50173803d6114a0fa68070c279c10260809040b8056401f6080f01b08220c0362032703ac81ee4100e07a1053d81edc0eae080504bd8084c1c72021506a48075c03b2014d0408813bc1eaa038f000280384095a094901c980e5c0dd606f7023e811e409d609c702648259c13660b148070c234402ea00f3007a8107409a205d9004680b241ac20cfb07cc83e34001e08f50070405d611a202d1007e802341ac20cfb014b832dc16a20f87026a801cc1471014d84098390403e201ed040683d2c103500fb80d880c9c14ae0293001cc0b6401190003800e81d640f72080703d0829ec266a081303db81d5c100a000104bd847d4102a08d701958057c122200390001822041236035f00a6805d4009a00450020830941eae0c8f01c682044101e01b50282848ec039e10d9007d81654157a0ae105638269c207a03ef03f5849cc06ea0de3053a8383412ea10f50406405ee1a1604ba807dc073c02be032b046b80244050202870144803ec1c860a8107d08060c02f6017d014f83e0a02eb11f504bd80004003a1335040981d640f72080703d0829ec0072000300a68246c102a017504078173c09fa0f7f0405803bc0b2a023b057082b1c0bde03f104ef849ca01df01d304888057c065608d7004880a0c05120ad901098031401de0d5d080b405d623ea097b000080074266a081303ac81ee4100e07a1053d800e40006014d01af8246c1102081504888057c065608d703db81d5c100a01cf052b8068c21b20289010f808a4045603070048809c40b2a023b055e82b84158e09a7069e833d40fd611c708d28094c24e60f51040d8277c02fa11b908e24053606be0815048880cac11ae081707fd806c401221239014180b6c101e008d07bf80a5c052a080b05258074c1ec10003801c80004003a0815048884cd41026015f01958235c0eb207b9040381e8414f6097b08fa8411c1c3207eb00a6806e4009a0045002083d5c0776080f00e78068c06820595011b808c4157a0ae104d3824dc1276093f01d680e341576035d01b1813d410220a7504068000c0976080b059980a0c04520271010d8096c18bd000384098203c03460815046b80cac0fd6015f04888073c14ea080d054a8206c0082003d08238220c0f4207b703ab81d64100a0003054082a140456024b012d8342c0a8a055107bd8259c1f5a08ad05d58031c02ea017b014780e8e02ce0fa88001c068c0082003d00af8235c03e201e50685816b404e2027b014080a1c0006001b006380d1e0d760fa681a1c02a400cd001b80bd8060c01f1000380018006c1f4e0063046c82d620683081307ab8203c034601cf08238205402be032b046b81e840f6e075703ac82014100e07b9004880a0405120b4b010d82eac1f5a0b6f07bd82f9412c6036705d782aec176e04f505b98204416ee01e505f182e720373001d0823805340072133504098205402be000101958235c0eb207b9040381e8414f601b904058074c23e2080f01b080d140b2a009101448084c033201b3009c406e6003a104700a6800e4266a0813040a8057c0002032b046b81d640f72080703d0829ec12f601b9052b8203c06c204fd01a2816540b22034300488269c050203c3049d80d02068b04fd02e780d8412f60abd05708263c12760ef309c1811a4071103438409820540656015f052b8203c09fa036108238235c0eb207b9040381e8414f6075702ca816440122027901408358417560fad07bd80d9c068303890002806cc233600f280dcc0074208e014d03ac81ee4100e07a1053d825ec1c3207eb001c80004102a0911099a8204c02be032b046b81d5c0512021f0048809c424420595012d8094c101a0abd05708206c134e0937049f835841a160bab02a88435a029b0039099a8007410260001040a80cac11ae075903dc8201c0f420a7b04bd847d4102e0ffb00d880244247202db04078023406c20297014a832dc16a20a4b04cd8263c0299) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d83f081f94034a07e703e880ccc012a0a0d0109838e41dc2001d016784dd4008b07d103f280ccc012a0dd9016181fa420e20004800ec4b840fa10005815580ab400070c5903ef40006266a11f504bd80004003a07b9040381d640f420813053d8000c1352105708be84034157a03c304048205c0aee01590193806c4000a091b01af802a4009a) (ReplayFast.packedGroup 1 0xa9816c83bb41546135904638239411be00a100528028c013e027106d181fa40f9a05af05c7829dc16fe0b81043e821fc1a5a07db01a783ad426bd))))
def a10 : List (Nat × Nat) := [(0,0x3001700b50548264050011), (1,0x7b03781920a804c821c0ac028), (2,0xde06482a013208703c81dc06e028), (13,0x2a814806a03200be05c02c015c0aa0500248110028008), (14,0x2800c005402000b403801b80c0050020), (28,0xb083e010007903a01a00b0037), (30,0x17807c02f01700b5052025010007d03c81a00b0037), (32,0x17807c02e016a0a404a023410007d03c81a00b0037), (34,0x2f00f8064830015009904381d00c205f02c00dc050020), (38,0x2c00f807803b01c00c906002f015009904381f00aa05001b80c0050020), (75,0x36d18d41840c005d010808003a), (84,0x1700b085001fa0f807803b01d00cd06483081800b5054028811008704001f00f207103201600aa050024010808203801b80c0050020), (96,0x78837819e0cd06302380de04e), (107,0xa683e010007903a01a00b0037), (112,0xf806602000fa07903401700b0055026812406e011), (119,0x7803801aa0cc054826411008503e81c40d00610268124040011), (122,0xb404201d008803c011006802800c004), (125,0x3e01c007d03c81a00c2055028012406e020), (189,0x7803b81c00de068833c1900c604802380a004e), (417,0x12e05701b807603701800bc054026), (418,0x3e41e00e807003541800b805a82a413208804382000fa028), (419,0x4b815c06e02d010806e030017809804401e00e002800c004), (465,0x7203501980c805702a814c08403a011007803800a)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92d01af8296c071211e10734817bc023a04e10513409160002079f03d981d440faa133503f0802a4039e07d903e880124143207d700e68084c032607df06b7828340fc609130453814141f7a08d306c683eb40e9e11f50441831bc06da042f068c80d84019a0c53008780d5c023a04bd077683914215a07e88118c1f5c0a0a07e702e58090c046e023100fa4090e0b120ede8118c1f8c0fae050503e881e7c0ea207d503d980a24044a01e90776835cc118e0edb05938455404e101f583f3827ac0b9609b703f08283403ea019308f1407d60f3e075103d981f541f7a07d70655824b40a0a07df01b6810bc046201f300fa408c60f3e075103d981f541f7a07d70655824b40fbe042f01b681f9c13d605cb04db814140fb60b27073d8152c09ca05e702ed839e40c220c29023582784210d018383f0828340fc607e703eb814141f7a079f03a881f540f66091300e68084c032607df01b6810bc030607db010cc294c03eb01f5058f81fa20307042f01b6827ac0a0a0b27073d8152c08ee04e502f381842029b00a9000081f9c0b9609b7099a81f84039e07d7028283ef40fa20049046981e7c1b1a0fad03a781d440faa07b308fa802540666014d02c4827940c8a1329073c818440bea092d05d583b84055a0ccb045181f6c030607d9085081f7406c20175010982aa4044a0229046382adc00390183800081f5c1f7a00a9028281624199607db02e5819140bea09ed04f281f44266a07e1002481f540f66114102528327423d6113d03ef817e42009014d800081f44266a07e10199847d4012a07e704db802a4039e07d7028283ef4009208d303ea81ecc0fc6021903ec8229c1226023103ee8053403060225011482a8c003a0f2500528028c013e0ab704cb825fc0fd207cd03ed83924069e0eb480c1c00040e9e075103cf836341f5a11f503e884cd40fc2004907de81f5c066600a900e781f64114e07e3011881f74029a0883068c8246c06c201750489802540b960505046981ecc04260e39010a807541846001d0209809fc017a00b9008e804541e2a0f21012280ae4024e07db066f83a3c1ff20e3b0443822c41ec60183063f408c6000207d903e884cd40fc2033308fa802540fae0fbd002481e7c1b1a0fad03a781d4422920bab09a083462043307d103f080ccc0fce05cb04db81f5c0a0a0fbd03cf81d440faa07b30655824b404620219011bc4d340fb9023183f181f440fc20333004a81f5c0a0a0fbd03cf81d440faa07b301448089403d20eed055180914118e00a5004f82c9c04e207cd03ed8096414ee0451010dc129c00e1021983f0806940fce09eb03eb81e7c0ea207d503d98283404260ee1084f818440fd205eb00f982c9c0fb501cf83eb81e7c0ea207d503d98054c02be014b03ec81f8c1eb207da8054c00040fae0fbd03e884cd40fc20049046981e7c0ea207d503d9847d40fca00950199802a411ce0e4f011280b3c039e038703ee80d8409f6021903ec832ac0812092d00ba833e41552004500ec8488a04330001099a847d40fa207e5004a8234c0fc200a900248073c070e07dd01b08393c044a033303eb83ef4114e0d4900ba8053203e307d707de81f840f3e075103ea81ecc19560409064f824b41656049303ef839040fb501cf899a800040fc207d10469847d40fca00950024802a41c9e02cf011280ccc0fae0fbd03cf81d440faa07b300a98057c0fb207e30655824b4216a07dd009ac073c052601a50022808620153000103e884cd40fc207e50199847d4012a07d707de8012411a6079f03a881f540f6607e704db802a403e2013503ee80d8409f6136702ea81f64114e014d00ba8086c044a02290776839a41546001d046380f5c014a00a3004f82adc131a07e903e681f6c0b460a50810dc1f9c13ca07d103f081f94066607d70109808541dc20c0f03f483ae403e60d830897404d603e200a908fa800040fa207e5004a81f5c1f7a133503f08012411a6079f06c683eb40e9e075103ea81ecc026a07d103f2802540f3e0d8d07d681f840e9e075103ea81ecc125a0bab010d808ae214207d8810dc1f840fca01a503f3827940fa20333004a81f5c0faa07b302528086c05120225016c83bb4154608c700528028c013e07e903e6818f4134a133302d1835fc0b8a026b02ba815fc057e0c2d0156818da043707e103f2806940fce09e504db81f440666009503eb83ef4141a0213071c83b84003a02cf002283bbc213e061103f48028c03e610af03ed80d74215101f18054800040fce07d1099a81f840fca033308fa802540fae0fbd002481e7c0f62075103e981f540f66016100a98057c029607d903ed832ac125a10b5021681f74229e01a500da81fa401460eb906ec82a8c1b0608fd014680c54193a07df00f68282c17de01b98481823fc036f0bdb0121406d613ca09b7031e8168422960a45030c815d4185900a9800081f9c136e07d1099a81f840fca033308fa80254009208d303cf81d440faa07b303f18057c015207dd01b084dbc0baa07d904538244c036a02890112808a41e420e6905518007407ae00a500518027c156e098d03f481f340fb605ad0528406d60002133503f083ef40fca036108fa81f44009207d7019981f8c02be07d904538053402ea074f03a881e7c1b1a0fad0441834641236091302ea813ec012a08d303d98084c1c72021500ea8308c003a0413013f802f4059e00b9008e8045404de0f2100228049c1ae602b703ed8337c1c420023071d8221c11620389074e8060e1f6e0d91054f82f1c013a0179846d8021a02eb019b00db84b12029b07d1046981e7c1b1a0fad03a781d440faa07b3049682ea419721321098b402a623ea000103e881f94012a07d707de84cd40fc2004903cf836341f5a074f03a881f540f6600a9009ac22041c520d1909a081f6201531335000081f840fca01a503f18057c0fce09b703e880ccc23ea009503eb83ef4009208d303cf836341f5a074f03a881f4c0faa07b3049682eac229209eb09aa835cc046a004d0144808940151) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa9028281f9c0b96014d012181f8c23ea133503e88234c0fc2004900e7808c40fb20913045381e7c1b1a0fad03a781d44039a01930112808a41cd2010f06458338a0327000108fa84cd40fa208d303f080124015201cf00a6808c40fb201cd03eb814140fce05cb012181f8c122608a704db83ef40f3e075103ea81ecc1432021300c981f7c048a) (ReplayFast.packedGroup 1 0x122c39240fd200a3085682a8c042e0093077083d8c1eaa04d5030981f7c13ee09c905388282c0e7604c480c9c00040fae))))
def a11 : List (Nat × Nat) := [(84,0x7c03001700b504c8120050011), (154,0x1780b003e01c00c906002a013208704001f40f206102a80dc050020), (166,0xc005c02d413207c03c8120050011), (186,0x3541700a804c825011008703c81840b2028), (188,0x13605b01d807c03b01c00dc056016), (193,0x5801f20f4078038019a0bc054026410e08003e01540a004d02400c0050020), (201,0x1800b805a826410007c02a8120050011), (218,0x3fc1fa0f1072034019e0cd064830816a0a204381f00e004c), (219,0x3a00e407003501a40cc0640240108050022), (220,0x3a00f607203801bc0d20640240108050022), (231,0x7c82a01320610288120050011), (248,0x2c00e8070035419a0b5054026410007902400a0040011), (250,0x2c00f9070033416a0a804c82000f80550280120050020), (268,0x3e41e00e006c035c18c0a804b02000e206c030817c0b805602780c0050020), (269,0x7c83c01d00e006883341920c6061028813209204502200a0048), (277,0xe0066030015007903081540a004101c00a0040005), (280,0xf907003341800b805a82a013208003e01e00a004801b80c0050020), (283,0xfd06c03341920b505402640a8028), (289,0x7e83e41e80f106c0324170078), (290,0x5f82c014007e83e41e80ec07303901c00d806a83081800bc05c02d41660a80510264128092044021c10007c03081500a004101e80dc050020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbab001581ecc0faa092d00d18141418de00e9070083b6c0bde07df054f81fa4056a10ad00c3401b6266a000103f0802a4034607e704f5801f40b9609b700ac81f44009208d303cf836341f5a074f03a881f540f6611f50109838e4042a0ee100e88427c0c22061303f481914014610ad00f9807e403ee01ed03f183bb40fb60d9103ef80c54017200ff045680bbc076e03eb044080d7c12fa0c8b068c80f7c00da10b704fa81bfc07a503eb827a837ac125a0bab021980db411460d610272840a4092e05e1024280954062503b7803e80004266a07e100548068c0fa2004900ac8085403da07df027a8234c23ea10ad0776802e403e607db005181e7c1b1a0fad03a781d440faa07b30511832ac0926092d05d580db41ac210b3037a831fa00fb1335000081f840152015903e88012411a6079f06c683eb40e9e075103ea81ecc23ea07e5004a80ccc0362007d04738393c070e0aa9013f80894017200ff03ee8074c03ae01d900e2845ac042a07d904f380eb414560d6106f682eac0fb603b3824a83de2075b07b303ea81d440e9e079f06c683eb40fb2018d04f3837ac1efe0bab0451835840052094904d5812b411620fef0751811f41b22041d01c980e5c115a00f904b3804bc073f045b03ed4063614460cab058082eac12920d60803ec00040fa2133503f081f94066611f5004a802a402b20049046981e7c1b1a0fad03a781d440fce09b7003e81f641a0207dd02ea80374044a0229077680074262e08c700e18498c175500dd845381f9c0fc207e500d881f440666009503a881d3c0f3e0d8d07d6837ac02b2004904698084c1c720215077080754003a027f018a802e422b60e21001482794135608b106078184c1b2207e9004e80bbc1d7202a700f980c4c17c2024103ed8336c1599007d800081f9c136e00a9099a81f840fca01b103e880ccc23ea009503a881d3c0f3e0d8d07d6837ac02b20049046981f540f66007d03ee80d840baa0e6509b78148c0c7a07e9005182a8c044a00b9010a807cc03f201ed03ed81f7c092a04ef06e68135409a2092d05d58130c083204330451840a4227d007d800081f9c13d609b7005484cd40fc207e500d881f44066611f5004a81d440e9e079f06c683eb41bd6015900248234c0f660327006e8087c044a02d90776839a4154608c500528028c013e0dbd001481fa40f9a09ab0256800640c7a05a3061f8450c0796070504c4801f201bb018d000081f9c13d600a9099a81f840fca01b103e880ccc23ea009500ac8012411a6079f06c683eb40e9e075103ea81ecc04260e39077080074017200ff006e828ac1ac20ded068c80e36216e07da806ec47d4000207d1046984cd40fc2004903f280254066600a900d8805641c72001d007f802e4059e021300e881f9c1dc202150524826dc13d6032700c681d440e9e079f06c683eb41bd607d503d980d5c17560d19048d80d7c12fa103704a683dfc01c60dd901618308417c20241011981fa4055a0421084f818f401f20c6d08b483d1401ba089f02e1815cc134a03b681abc1d440e9e079f06c683eb41bd608a3006383584005200f904a4826ac095a08b10097811f41d460d9103ed80d06072603970195c22b414b9032783f381f440fc207e5019981f8c17c2135480c6c00040fce09b7005484cd40fc207e500d881f44066611f5004a81d440e9e079f06c683eb41bd6015900248234c0faa07b30511832ac125a0bab04518031c029a021f0112808b405b20d610776800740dde08c105dd80d8c18de07df061b80aac03ca016700748062a029b08a303a881f540f3e07b3051181f9c13d607e103f2806c40fa20333004a81d3c1b1a0fad06f580564009208d305248013404260e39010a812941dc201d1000e80b3c0172004506b0800a41dde09ab04a4822c40c260ea3023e836440726039704e580b8a0153000103e884cd40fc20049046981e7c1b1a0fad03a781d4423ea0fbd03eb802a4039e014d047380cb41dda027f0112802e4023a030100c981f64114e091500e9833bc042602170087806340fbe02e703ee8104c060e058906678358c165607db025a8383c1751030783ee80d840fc207d101968239c0a0a07e30684835cc23060ee9076d833540ca502e7845380334019e0bab085283462032707d7028283ef40fc2079f03a881f540f660cab04968064c0fbe0a5f03ee829b403b202b981098086e031a021680c9c1f5c0f3e075103ea81ecc085e019302c48083e094a0d9680c9c1f5c1f7a07e103cf81d440faa07b303f1834241ae6021b06cb40536000207d7005481414266a07e103e881f9c0b96014d012181f8c066e000103eb802a40a0a07e702e580534048607e304db84cd40fc201cf07de81f44009208d303cf836341f5a074f03a881f540f6611f5011881f64114e091300c981f740572020f01448089403d20f210734835cc1de60ef102f783b6c131a03eb03f48028c1d560255012982a8c0fb607cd00498294418fe09730165c26b4080502b98469824b417520a5b065c84c841cd1020f80008064c0fba036103eb802a40a0a07e702e580534048607e308fa84cd40fa208d303f080124039e023103ec8244c114e0fbd03cf836341f5a074f03a881f540f66024502f783b6c0fd200a30159836ac0fb60cdf02168114c08260263077081354051e027f018a802e41e420e8f012a8083c1c76021507aa80ade03da07de8107c0004266a07e103eb802a40a0a07e702e580534048607d1046981f8c23ea004900e7808c40fb2091303f48028c1b5607db07fc80d441dc2019303ee80d84114e0fbd03cf81d440faa07b30107835e4161e07cd06ce83d8c18fe096b049d80e7c1466029f84ae8100a051f09ef01b08172c136e0e69055183bcc1de2009306e080fac1eaa09c904d8829c40bc604c5039d80a1e13a206088131c1f640fc207d1010b8043c215a0261808e83bb2048b07dd01b081f8c0fce05cb04db814140fc207d103cf81f540f66058302bc8164c1d62027f018e83bb41cd20ef307788265c0489) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36301eb828b4131a002b0322812b41cf206110751826c40347039306ca400ae131a036303cf836341f5a075103a782eac018e07b303ea828ac125a08c700d181f9c13d605cb04db81f8c04de0ab50138808fc005600f9009881f6c092e0d8b021a80e4c072e0c7d03f48095404a60485024481f34138a0ce90528400ae0f3e0d8d07d681d440e9e) (ReplayFast.packedGroup 0 0xae1dda0e6904608231419160dbd001482eac14560949000c8031c1776))))
def a12 : List (Nat × Nat) := [(21,0x2aa05c02c21560a405002200fd07c83d01d80cd06103001780b805a82a0144099049022810007c03081540a004902080dc0600280100044014008), (54,0x58019a0c005c02d413208003e0154050011), (62,0x3e01800b805a8264050011), (84,0x3001700b504c8120050011), (110,0x16007c03d01c00c005e02a00f804d02480dc050011), (166,0x16007c038019a0c906002f015009904381f00aa04901b80a0022005), (198,0x2aa04401e20dc06a83341920c205a82881320920450140098049018008002200a), (201,0x5c02c00f9070033416a0a804c82000fa05002400c0050020), (209,0xfd06e83341740a104c824812208a), (263,0x3c41d00d706683241840a204c8248114048), (269,0x16007002000c205c02c815c0a0020), (290,0x2c00f907803a41c00c906002e016a0a804c822010e08003e01500a004d01b80c0050020), (304,0xa6830010004101e00dc060020), (305,0xb003801980c005402000fe06c02e014008803701800a004000c), (323,0x3f81f60f2073836817407a), (327,0x14007f03f41f20f706e03541a60c206002e016a0a204c824811008704001f00ec04101f00dc060020), (335,0x3f81800bf05b027813a03e), (347,0x1ac0a803f81840be028), (348,0xb0038010006102e015c0a0020), (357,0x3f81800bf05b02cc13c03e), (371,0xaa811005a826411408802a814009a045018008002200a), (387,0x5c01f20f407803801920c406002e016a0a804c81f40b805402800c0050020), (403,0x3e01e00ec07003001780a803e01540a004901c00c0050020), (405,0x67833419609e04e024811403b), (416,0xcf066832c142099049024411403b), (427,0x5202200f1076037019a0c8054026411005f02d01600aa05002601240600280100070022005), (454,0xa404401d80dc06402a012006102c015409c04902080a0022007), (463,0x1b60cd06582a009c028), (470,0xa404401e20dc06a82d4150099044017c0b405802801300920300140080038011), (473,0x7883b01b80cf066822410a04c), (501,0x2aa05f82200fe07c83781ae0cf0668308144099049022810808003f81e80e2056028013809203e018008002200a)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cf01fb81f9407f207e3048980554262602e7085184b9c073604b104a283c541e42023d022880804023a010f029082c440fd2025108e980ace0fb6026d84d1829ba040307d9045381f840fa208d3055180074014601c703f48043c0c7e0f0d00a0815a40fb6020100048037c04d70101009d405de000203f503f3826dc0fc2006d03ec8229c0fae04ff07de81e7c1b1a0fad01f981f3c0e9e075103ea81ecc07ee07e501b280fe4125a0bab0066805dc059e011d011d84c34095e09e503258314c0fbe120300cb80aac1b0602c3072f8113c1dde029d03ed8109c15c60611067e825fc0a4203d9065a826c404da10c3050184b3404c705410796408ee000203f507de81f5c09fe006d011d805dc023a00b9013f81f640f3e0d8d07d681d440e9e0bab006681ecc0faa092d03f38229c0fa208d301f981f3c07ee07e503f183c541e420913011e804541cbe12e3011fc1f6c1ce60259009581f3425d20ff90258811420477079f03a881ecc0faa092d03ec81f5c0966015500a281f8c0fb6130d00c0c397c085a0c0680bbc000407ea006d03ec81e7c1b1a0fad03a881d3c175600cd03d981f54125a07e704db8229c0fae04ff07de81f4411a603f303e781f4c07ee07e501fc83bb41546001d04638239411be00a100528028c013e01c706d181fa40f9a0b8f031f82dfc1702087d043f8066402aa010f097380b4c0302011700bb84c34095e09e502d18269418a60d7f03ef809ac2405017783eb81f9c0f9a019900aa818fc038e079f06c683eb40ea2074f05d5803340f6607d504968229c1e2a0f21011e808d40b5e0e5f053b81f6c08a204530696812c4154e028d00b58008c110a001300bb8379417fd0199899981f8a00db000101fa81f5c09fe0fbd03e88234c07e607cf03cf81d440faa07b301fb81f9406ca03f90251832ac125a006d070180b3c0332023b03f1807e4047a12ed03ee408ee1b0612c880fcc000407ea079f03a881ecc0faa0fbd03eb832ac125a03f303e780fdc0fca07e3011e84b9425c5019983eb813fc1f7a07e5008681f741a7605130204810bc09a207df06bb832f2021b07e5014980432025b023d0813404360fa207e5092a8480c058a07e90054c1f7c00fb02ad0912401b61f7a000101fa81f5c195604a3027f80fcc0f9e07d101fb81f940fce0237000b81fa42586125503f1808f425c5001783f3818fc258d000188fa84cd4000207b303ea81d440e9e079f06c681f440fc20fad0469801240152015906f5801f4002e08e7019683bb404fe0225005c803fc023a0301003681f64114e091500e9837540213010f05158023e018a00c30037c320c1755006d83f080cb400920159052b81f7409fa05cf047381d440e9e079f06c683eb41bd608d303ea81ecc00da088106e683dfc1a3201d902878148c0a4a0a2b08518084c042e0ded067d834bc119208a500cc822c40fb607cd017c81f7c25e208ef02a581fa41b2205ab02ef822b405d6096701ff818c200db07e101968012402b20a5703ee813f40b9e036103a881d3c0f3e0d8d07d6837ac11a607d503d9824b4175608a306b0800a41456001900d98084c1c72021500e98075c03b203ad0536833dc0fc60b3b06848032c12220271011f803e4025a0edb03ed81fa4092e043507564005e00fa1335000081f840152015903e88012411a6079f06c683eb40e9e075103ea81ecc0fce09b702e58005c066e033d019980c940fc607e904f282ba425be0c0f02fc846e41db60ee907ae8177c0c4e0c2b028281f740fbe05c30522823dc12fe057104d2826ac0192047103e6810ac22be08810015c03641a310017803e800040fce05cb04db81d440e9e079f06c683eb401520deb03e884cd40fc20049046981f540f6611f5001581f64114e01f703ee80d8409fa0017010f8089404520dbd0776839a4118e0c8b077983bc41756099704bf8030c15b20ee106118184c166e0703037e829c2002f007d0000847d4266a07d103f0802a4005607d900fb81f7409fa0361045381f9c0b9609b703a881d3c0f3e0d8d07d6837ac02b20049046981f540f66006d013f802f40172011d06de800a41456001704f2819140c2213290770824b403660212800bc13f406c207d902e5826dc0fc2015900248234c0f3e0d8d07d681d3c0ea207e308ad83c5412260f21011f817bc1db607e900518283c1d56025301598005c1102097d06458346407be008f037f8225c00de0086800bc00640f66075103ea81e7c145607d9045381f8402b20d8d07d681d3c0fa6092d05d58220c036600c3071c80854022a08b100f68005c0fbe010d07aa81bc40211006d8000847d4266a07d103f0802a4005607d900fb81f74114e007d03f38172c136e075103a781e7c1b1a0fad06f580564009208d303ea81ecc1dda0e6904638322c1de6092d05d58265c018601f903f48098c00da0ee10773407e609fa036104538172c136e015900248234c15d2063b0607817f41dc20529061882c6c1cfe03930745407de02b20049046982924044a022907768231c1bb5002b803e800040fce05cb04db81d440e9e079f06c683eb401520deb099a81f8402b207d100248234c0faa07b308fa800ac0fba0361027e8475c1ece0523067b838bc1b9a04d5031d81914083a092d03f481f8c014601f70112807a42332023f011d828ac0bde02b30147407de000207d108fa81fa40146079f06c683eb40ea2074f05d58228c0fc607b303ea824b406c2007d0054837ac266a07e100ac8012411a6006d018a802e401fe0d610014828ac03660215007c807b4025e01f903ef81f6c07d606f907aa406ce033201b30962401b6000207d108fa8028c0fc60361003e84cd40fc200a900ac8012411a6079f03a881f540f660eed073482a8c118e10ad07798024c042a098d04c4806640fbe0f550515824cc12620d61013c809c404aa0253063b400ae000207e704f5801f40b9609b703a881d3c0f3e0d8d07d6802a41bd6133503f0805640fa20049046981f540f6611f5003680a24043e02250113808b40055) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1268815ac000407ea07e101008192c13ca07d7025781d3c0ea2079f06c683eb411020d19003681f641f7a07d1046980fcc0f9e03f703f280d9407f211e900a281f6c1a6a07cd004f8001c00a20c9502d3847cc148a133102c6849540fd10201800080fd40e9e075103cf836341f5a0881068c81f8400da07d9045381f5c09fe0fbd03e88234c07e6) (ReplayFast.packedGroup 1 0xbae0c9609e5025781f3c0faa07b303f2802940146009f03f481f340b4609a502e2815fc0aea))))
def a13 : List (Nat × Nat) := [(0,0x1800b805a8264050011), (11,0x1fe0e106c034019a0b505402640f8028), (21,0x1550114057024811c014004), (54,0x1c20cd06002d413208002400a0040011), (55,0x55406202d41320910450220014004), (62,0x1fe0e106b832413208703c81dc0ac037), (71,0xaa80b504c8244114088026812408a00a), (84,0x3fc1c20c9054026410e07903b815806e028), (132,0x5540a603301840b5051026412409104501b00b8050026812401800a), (134,0xbc03e01c20c906002a013208704001f40d005501c00dc050020), (150,0x36015008804381e40e20690288120050011), (187,0x6002d413208404001f00c005502400a0040011), (192,0x3c41c20d806a034019e0cc0648308110087042015409a048), (204,0x3fc1fa0c905782a00e0028), (217,0x3541700a804c82501100870308164092028), (251,0x3801980c004001840aa04d024810406e011), (252,0x78038419a0c005a826410006902a8120050011), (256,0xfd078030016a09904282000c005502400a0040011), (285,0xf0070830016a09904202000f805502400a0040011), (287,0x5c02200ff07e83c01d00e106c03381920c205a82a0144092045022010e08003e01c40de06c028013409604801800a0040011), (305,0x7f83c41c20d8064828013e060), (309,0x14e06701780b6050027813408c00e), (310,0x34019e0af0500244118088), (345,0xd005782a0140091046022009c028), (346,0xfd06002d413208504001800aa05102400a0040011), (373,0x7e83e01e20e106482d816a0a803e010407e028)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b103a781d440faa07b301b2824b4175600110030812bc00420641009381f6c1ab6010300f180784162210ff01cd80e6415aa002304568082e001a0d908081c0474122a08a706ad80c0401720cbb00878044c0826088d04478222402061251026882f1c005202f9028b822e411ba000d000782f041f490127827f810b40a760457087f8104c02230519008740086000203f503f081f5c00c204af000881e7c1b1a0fad03a881d3c175607b303ea824b4056a07dd01fb81f940fa203f90469805dc1c0603150473801b409fe0fbd01f981f3c06ca07e9005180a9c0042122706c18397c25d60451064e81f6c127e093903ef80814200a030d060d8336c19a5002183f48028c0fc207d7025781f74023a00b9018a8239c0fb204ff07de8234c052e011103ed800840736012700f180bd40ada012b810584872024f07dd018080474017207d9048a8229c021e041304468222424a204d1001480be40a2e000d05e084bc2004309150453800840046088900878045405ea0129090e40446014604af048a8229c11a6042d022b8104c021e0115017a848741a36053f00938336c26c204848030c0044000203f503cf836341f5a075103a782eac0f6607d5049680ad40fba03f703f281f4407f208d300bb8380c023a00b9013f81f8400da07d9048a8229c0fae04ff07de80fcc0f9e07e3078a83c84047a0e5f097581f6c00c204b105538008c11120f728030c2454114e04ff02278104c021e011500f1804ac1622039b07fc40046000203f503cf81d440f6607d5049680ad40fba03f703f281f4407f208d300bb8380c0602011d03f0801b40fb20915045381f5c09fe0fbd01b2812cc02aa014503f181f6c1cbe042d02bf8115c0826032d0008819041e1a053b02d080e5421fe048d054481464099a09b306ba8044408ce113d01e780f64132e12d28008c000407ea07b303ea81d440f3e07d703f080ad40fba006d03ec805540fc6014503ed824b41f7a04ff072f80cb40966042d022b8104c0aea058d01fb81f940fa203f90469805dc1c0600b90167802f411ce08a706c683eb407e607cf03a780d940fd200a301538489c052e02950008816e40b660061019b80e6c06920e4b02b683fac06b6053303ef82664132a094704b3837f407b2038b01e880976153e00868008c000407e603f503e780fdc0fa208e7046981f940fd21227005180fe41c06031503ec81f84002201e3017a843fc0a7e121c8008c000407ea03f703f280fcc0f9e07d104738234c0fd21227014580a5405220297005181f8c07f20e03018080474059e00bd018a81f64122a08a703f081d440e9e0ba703cf83ebc0f6207d303ea81ecc06ca0111017c823cc120a025d028b8143423de096104d98321c17260b7705bd82e341626087b05c3821fc1a0a0011069a8265c19ba005381e780f62002307d103e78028c11a607b303e68097c00a6126f01da8325406de0011054d4097607ea03f703f280fcc0f9e07e9015381f8c0fc2075103a782e9c0f3e0faf03d881f4c0faa07b301b280fe41b5e10ff01ca80e640a66053f07288321c061a09b305c982ddc16f60b8d0589821ec170e087f0811834140f9a0d9b069a8081e07a201bf84cb80f6200c30177000080fd407ee07e501f981f3c0fa208e7046981f8400da07d900aa81f8c0fae079f03a881ecc0faa092d07de813fc028a07db072f816340fd21227014580a44052e0eb90051810b4096602b503ee80fe41c0600b9018a8229c1b1a0fad03d881d3c0fa6036502d980cdc09aa006100f08072c05ea121d068d814fc090a056d024680d3c069a038101cc8271c0f9a0967012e8097c115a0bd907d48081c037d033782b181564090a09350814838ec07150061800080fd40fc2006d03ec805dc122a08a701fb81f940fa203f904698380c023a02b503ee81f5c09fe0fbd025981e7c0ea207b303ea824b4028a07db02168115c0826011100aa81f8c1cbe05b302dc80fcc0f9e08e702c681fa4244e0297016780c5406ca04d5019b81f7c1bfa0061019e826d413660e5102b68123408ca10c28030c0a9c0146034f02428157c0a7a053f01c580c34153e093b0937801841831033d800080fcc07ea07cf01fc80fdc0fca07d10469805dc1c0602cf03f0801b40fb2015503f181f5c0f3e075103d981f54125a0fbd027f805140fb60e5f02c680ad40fba04b302d982454114e011d02168115c08260111047381fa4244e029701b281354066e07df06fe80cb4060202f9016f80b84120a028b014a80a44054e00a302bf802f4062a0d8d07d681ec40e9e07d303e680cf40abe053f01c580c34153e0935012f8021c091209fd023383e0413ee113c819ec24b409fe0e5f02bf810b4175600b90242815b4091a034d06f780e6408ca046704b381004110e113d05e380f3c11720a12819bc397c0afe042d029a8130c091a0467089e40cb609fe09b7028a8175413ca064b06d78186c072a0399060140ad6000203f501fb81f940fa203f90469805dc1c06011d005c81f8400da07d9048a8229c1f7a079f06c683eb407e607cf03a781d4403b61315008680ad4064b02e70087404360fb201db03f281f4411a60e03008e80b3c122a08a703eb813fc1f7a079f06c683eb40e9e075103ea81ecc125a0bab008680334021e0cb500aa81f6c0fc60d83072f405de000203f503f0801b40fb208a703eb813fc1f7a07d1046980fcc0f9e079f03a881f540f6603f703f280d9407f207e704db805dc0fba130d028a849440baa040f03f18372c0826091300aa824b4047f02010551809fc0172011d078a83c84022a023d072f808fc25d5020183f3814540f3e075103ea81ecc014a00a3004f81fa40f9a063f06078185c133a0c2d02fe836c41d6a034b0618405de000203f503f381f8400da07d9045381f5c09fe0fbd03e88234c0f3e0d8d07d680fcc0f9e074f03a880fdc0fca036501fc805dc1102091b068c80804095e064b015a80bac154600b908518449c07360895071d8224c0ad2038b0937825d4246a07e88175c0bac0fcd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc71070784c8c133207db08f4812cc17e207e3022781f7c0b1a02ab0016832f41bfa0297014a8333409a203d904e0827dc180204c508b6816740c82056303f480e2c0146126f06f18021c00a20733063b40046000203f5015a81f7407ee07e503e880fe411a60177070180474017207e1003681f64122a08e7045381f5c09fe0fbd03cf836341f5a) (ReplayFast.packedGroup 0 0x10c32e41ba20adb0208833441a32))))
def a14 : List (Nat × Nat) := [(8,0x1800b504c821010006002400a0040011), (16,0xaa817809b04401f00e106c03541920c206002d816a0a80520288132094049022811008504001f40f2054026812008203801b80c00500200088030014004), (41,0x7a03cc1780bb05a8290128034), (129,0x5041c20d806a83301920b504a02000fa07902e01500a004f02680f00600220100044014005), (134,0x7c03841980c0054026410808003e815409003801b80a0040011), (136,0x2980e106e835419806c028013408800c), (149,0x2fc0fe06f82000fe07a03c813c07c037), (187,0x1800b504c82000f806002400a0040011), (223,0x3d01da0bc05a82c8128034), (256,0xf407203841aa0bc054026410e07c02080fc06e028), (259,0x7a03b41780bb05a8250068033), (261,0x54016809e03a014007002200f), (287,0xfd07a03c01c80e106c03541980c906103001780b50540288132092045022010e08003e01e40e206c028013409004402080e006e030014008002200c), (302,0x26c0b604b822810807601f00e006e032), (346,0x1800b504c82000c005502400a0040011), (373,0x3e01e20e106482d816a0a803e010407e028), (402,0xaa814c088033016a09904502200d805c02a814009a030010004401800a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88905f8812741d41005d809a81f920047000101fa81e7c1b1a0fad03a881d3c175608a303d981f54125a0021000881f5c1f7a07d1046980fcc0f9e03f703f280d9407f207e704db8008c00c207dd027d84d9c0baa07d9002e81f6c03ca09e500f380894062a00b9072081f7c06da042f00f7818f4181e0c11030c8131c098605f906008114a03df07e703cf836341f5a075103a782eac114607b303ea824b411a607e9005180a9c03e6021701888306c1dc20c23063181f340c26040f08588181c13a901e783ec81f441dda001d04638075203cb07d903eb813ec0fce079f06c683eb40ea2074f05d58228c0f6607d5049683ef40fa208d303f18244c03aa001d013f8089401720f15073983aac1c820d7303e681fa40fbe0b2b01b6810bc182210b102638130c1c160c0e80eac070c156e01e7066240176000203f5003081f5c0fce07dd09b381f640baa04fb03cf81d440f6607d504968008c136e0021000883ef407e607cf03e880fdc0fca03f9021680174093609e50665815fc0b1a057500d281fa4014602a7062a82a8c0fbe0225018a80db4188e054b010b80c441dc20c6303098181c227901a584f2818f41dc9005d800080fd40f3e075103d981f54125a07d70216801840fce07dd09b381f640baa04fb0011826dc1b1a0fad03a782eac11460021000883ef40fa208d301f981f3c07ee07e501b280fe40fc6091300d2809fc044a00b9008e83c5404e20d73066f8114c1d660e8f07fc8104c110e0351008783b84038601d5026a807940b5a0c0f04f1807ac033602ab010a807bc1f6e0d9105e38027400ba08db03e682c8c07620cf280f5c1f540f6607df01b68120a03cb07e303f381f540f6607e903288094c04aa0611030b81f3413c60b2304f980ebc13a901a583f181e7c0ea207b303ea824b40fae042d03ec81f9c1b1a0fad03a782eac0fa208d303f282a8c003a00a500518027c038607e903e680d3c0b560de5075a828cc181e093b005081274034a0d7302298104c098e0a9700cd830440fbd01a584898228c11a6026f06aa8049e05060c428050c114408ae023d07dc40186000203f503cf81d440f6607d504968008c0fce09b706c683eb40e9e0bab0010800440fae0fbd03e88234c07e607cf01fb81f9407f201a500da827ac00c207db0026802841546022501678084c042a0ee10022807cc02ed00a183eb812940fce09eb03e8802940146009f03f481f340c7a09a502d1829dc0b8a114f0093401360fca01a503f381f440fa607d503f18013426aa023501448089405b20eed055184d64118e08e5046f8028404e20da30696806e619b20b8e80afc335c16fd0061800080fe407ea03f703f2800440042079f06c683eb40ea2074f05d581ecc0faa092d0011806d40fae042d00af80182036b022b03e84057e07ea07e704f281f5c093603f703f280694136e0fbd01f981f3c0fa2079f03a881f540f6603f908a78049c1b2e07df01558057c1546022501678084c042a02c30770807b402ef0eef00b0c303c0fd1015f80518027c0fd207cd0099c18f4134a0d588093c1f9c13ca07e500d2826dc0fa207d503d9816340aea125503f4818f4185a0f45030c804361dc2010382eb801b6007202128030c000407ea079f03a881ecc0faa092d03eb810b4002203f703f280694004607e704db836341f5a074f05d58228c00420fbd03e88234c07e607cf01fc81f8c229209eb02498013426aa0289010f80894045a0d73077682a8c003a0d9702288231c0146009f03ef80dec04e207e903e680aac03ca01670858816b4069e018b009984d7a0047000101fa81f9c002207d707de80fcc0f9e07d103cf81ec40ea207d303ea81ecc07ee07e501fc8058402a6015f00a581f640fc607db085a810b40fba114f00d2806d40fd200a3092a80a9c1bb20aa306c180a340532031506cb81f7c03da0a0b00dc80c320043001107de8000407ea07d1046981e7c1b1a0fad03a781d4407ee07e501fc801b40fb208a700a98008411020d1900118393c122a01d3099180474021e070706414008e000203f503a781d440f3e0d8d07d68008411020d190008801b40fb20153045381f5c09fe0fbd03e88234c0faa07b301fb81f9406ca03f301fc81f9c005a01a500e68008c0fb60061025780bac13ca064b0551808940172021d0851807cc0e2609ab064181fa423e60d1d020a8316a00c3000101fc80fd407e607cf03e88234c0022006d03ec8054c07ee07e501b281f5c09fe002103f3800b4034a01cd001181f6c00c208a707de81e7c1b1a0fad03a781d440fc61313048980c9200c30229008e8087403ce001c8011c000407ea036503eb813fc004207e7001681d3c0ea2079f06c683eb411020d190008801b40fb20153045383ef40fa208d301f981f3c07ee07e501fc8008c05d60aa3005c8449c21460895044981c4c190a126f03f4400b624a607dc8011c000407ea006d03ec81f8c1226002100088054c114e07d7027f83ef40fa208d303cf836341f5a03f303e781d3c0ea203f703f280fe4034a01cd098980b9c25ce010f078a808a4023a0d73010e800741e5601e503ef400860022000101fa801b40fb20153045381f5c09fe0fbd03e88234c0f3e0d8d07d680fcc0f9e07b103a781d440faa07b301fb81f9406ca03f9049682eac004208e707278245403a6010d005c804740fba010f00818104c111207db055382c2a0043000101fa81e7c0ea207b303ea824b40022006d03ec8054c0fae04ff07de80fcc0f9e07d101fb81f9407f200210986812bc05d607dd062982a8c034a01cd03ef80894059e021d061b807ac1b0612f28010c000407ea07e704db81e7c0ea207b303ea824b40022006d03ec8054c114e07d7027f83ef40fa208d301f981f3c07ee07e501b280fe40fc6023b048981f7424a205d502098103c047d0011800080fd40fae0fbd03e88234c0f3e0d8d07d680fcc0f9e074f03a881f540f6603f703f280d9407f207e1027f801b40fb208a700bb8380c017a02cf005c80ad40fba00110440825f40041) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xfad01f981f3c0e9e075103ea81ecc07ee07e501fc824b4175608a300118393c04fe02250167802e4023a005d03ee801840fb6014b072081f7c085e013503ec832fc122a01d304448044c042e01290014404d60fae0fbd064c807c4094a07e3011e8342200c307d7027d8228c1f7a08d302168391c0fb2015306a48245403a6019b008781f7c0826) (ReplayFast.packedGroup 1 0x4d60fba0cb908518087c01720117077680074118e006180e180176022608ed010b4008e00420011000080fd40fae07d1046981e7c1b1a))))
def a15 : List (Nat × Nat) := [(8,0xc005a826410006002400a0040011), (16,0xe106002d413208002400a0040011), (17,0xc005a826410808002400a0040011), (22,0x1fa0e106c032416a0a804a02140a8028), (38,0xf807803b01c00c906002f015009904382000f806102a814009e03801b80c0050020), (46,0x1600a6038019808003601840b805b028013404000c), (48,0xb005301c00cc04001b00c205b028013404000c), (54,0x7c038010007903a01a00c205c02c014006e020), (80,0x7c03c01cc0d8068032418c0a804401e40e2048), (129,0x1fa0f807a838016a08003c81a00c205c02c014006e020), (134,0x1fa0f807a83801ba0b504001e40d006102c014006e020), (147,0x17106601b00b80500268030012005), (153,0x3fc1fa0f1074034019e0af), (154,0x1c00cc064830016a0a8044021410006102a014009a04101c00dc0600280100044018007), (175,0xddc68b), (176,0xfd07a03b01b80bc05401f80f8028), (187,0x1fa0ec06e02f015007e03e01e40ea028), (210,0x1fe0fd07a03c41cc0e406102f014407c), (218,0x7003301800a803c81840aa05001c00a0040005), (220,0x3811984184042), (234,0x38019808003601840b6050027813404000c), (243,0x5001c00cc06002a0100061028013c07003701800a004000c), (245,0x3fc1d40e406c033c1920a804c821c0ac028)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b078483e1413320d39043f8387202170295033e80a5c0d9e028b015381b4401460685082781b7c0cbe069f034d81ae4095206a5035a81afc0dc2066d033f81a040d12090b017982f5c243a0d1b029f807f40b4e005f035e815b4021606c70685819c424de0d5701bc81a5c086601850335819a40d62008983538195a00b7030103e88239c05f207d303ea81fa41e12087f043e82e0416fe0b8f017080b7c0fa207cf0051802f411ce08a303d981ec40ea2074f05d381e7c1f5e0b6d05d982e4416ea08d303e68002c1f0a0e1d05e08321c0802088b05c982f1c16ee08b9002d82e641b92008880e6c1f940f9e07e9015381f6c0fbe036d029a810cc1a1601c382cf8311a031f07e102898279c095209b703258175423fe061b087f834d40fd202e1029f8312424390177846981f8c02b6116a8065c000407ea00c703ee813e40f3e0d8d07d681d440e9e0bab045181ecc0faa092d0003837ac0fa208d301f981f3c07ee07e501b280fe40fce130d04db849440baa051503f18032c02b60be106aa828ac0736017703ec8456c1226027f014180454003a08e90633405de0fc607e703e8827ac095609490607835ac0fd20fcf03e64031e0022000101fa81e7c1b1a0fad03a881d3c175608a3000381f4411a603f303e780fdc0fca03f90063805dc02b2018f00e18239c070e1305038a81c4c2602113a80e1c000407ee03f501f981f3c000e079f06c683eb40ea2074f05d58004402ee018f00ac8031c0fca01a90451837ac0fa208d303ea81ecc07f207e704f28070c036a01cd00e080894017200ff071c8084c141a0dbd0770807441456035680e0c279402b207e500d481d440e9e079f06c683eb41bd607d1046982a8c003a00a300e0838e40fd2021f031e845341b7901cd84f2805640fca01a903a881d3c0f3e0d8d07d6837ac0fa2106d052480734044a114d0551818f4188901c3800080fd40fce03f701f981f3c000e079f06c683eb40ea2074f05d58004402ee018f04f2805640fca01a906f581f4411a603f903258066c0fb212cf00e6812dc135611430761835f401fe120480cdc1f9c0c96130d04f2826dc0a360ac10308817240ba6113080c7c1f440fc60be109be405de000e000101fa80fdc0fca01a903cf836341f5a075103a782eac114607d1046980fcc0f9e03f903f0805dc11ce0e03014980474192e0be103f184c04263607d900c6c245416890177800080fd40fc2000701fb81f940352001103cf836341f5a075103a782eac0f6607d5049680fcc0f9e07d101fc81f9c01d207d900a7802a4259e09e50325828ac073604b704d58450c25aa125503ef81fa406da12888074c000407ea07e704db81f84000e03f703f2806a40fa208d301f981f3c07f209eb028d803a40fc6015b05f08495402ee105a8074c0fd40fce07e1028d827ac136e03f303e781f440f3e075101fb81f940c96061109978175c1bb207e88054c1d440e9e079f06c683eb41bd6130f03f140046000203f503cf836341f5a075103a782eac000e07d1046981f540f6603f703f280fe4002207dd007480564036200a900c78239c1c9e11510554809fc017201d300ec8063422d5018f800380564000203f503ee813ec0fa208d301f981f3c07ee03f903f3826dc046e05d500a9c1f6401ba00c30112808a4003a014d80e18319a015300070074805640022000101fa81e7c1b1a0fad03a881d3c175607b303ea824b407e607cf03e881c34262200a88074c000407ea001103ee813ec0ea207d503cf81ecc14460d8d07d681d3c175608a304968001c1bd607d1046980fcc0f9e03f703f280d9407f207e100548239c1c0602cf005c80474031e0aa700a681f640186091509818375415b206ef00f180e2c1816056d054f81f7c0e1602ab00cf8395c01d2018680a6c000407ea03f703f281f4407f208d30701802e4059e027f047381f7409f6000703cf836341f5a03f303e781d3c0ea207d503d980d940a2604090268835dc1662116b098281c24031900a9800080fd40fba04fb000381f4411a603f303e780fdc0fca036501fc81f9c261a09b7011b8175424a207d902078456c04020f008008c000407ea079f06c683eb40ea2074f05d58228c0f6607d504968001c1bd607d1046980fcc0f9e03f703f280fe4002207e100ac80e1c036a07e704f5826dc064e014d010f808941b7a0aa303878028c013e07e900cc81f3200230007000080fd407ee07e500d481e7c0ea207b303ea824b40fa208d301f981f3c07f2001104738380c052602cf097f80b0c0fd202ab00544018e0a6e07de8008c001c000203f503cf836341f5a075103a782eac018e07d503d98288c1146092d03e88234c07e607cf01fb81f9406ca03f903f3800440fb2014f096780e6c096206ef060581f7c00c602eb04f28192c13560aa308a180466059e0e568031c1f640fa207e308ad8244c25cd0011827f8001c000203f301fa81f3c0fa203f703f28128c002e07e909618495417c207e28003c000407ea07d1046981e7c1b1a0fad01f981f3c0e9e075101fb81f9406ca03f907de81f5c00220333019480cc40642033503f081f9c0fc607e9027f84c34095e02eb04f284be4033207dd03ec81f34114e0153044083464000e005100cd81f6c028a0069005b802ec0172006308518099c23e5006980038229c118e08bb0034801ac023210a301738043c0736052105884066e0fae019903e681d3c0ea2079f06c683eb411020d19000381f640fc207e3025783ef423fe12950642814841a7a13310067827ec1c2e006b00c0c22fc00d1015383eb81f9c033207cd03ec81f8c261a07dd04f2812bc136e07d1046981e7c1b1a0fad03a781d440faa07b3049682eac019a002103ed8008c08620f450290804d413f60e1700a5c02e4118e00b6809ac279423e60f4306634008e08ae045102bf8109a004304af00c040046000203f503eb83ef40fa208d303cf836341f5a03f303e781d3c0ea207d503d980fdc0fca03f9000880084004608810714834640fb2134104538054c0269) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19f072b84bfc047202330120803ac01ca0297014a81b140d16068f0367819f42016067903e68042c001602f5090e8346c0a7e05a7002f81af40ada06c706858121c0ce2126f06ab80de40866045f00c2819ac0cd206b1034b80222001707cd000581fa4060207d1047381ecc0f62075103a782e9c0f3e0faf05b682ecc17220b7503e981f5405f2) (ReplayFast.packedGroup 1 0x2e0d6a06bf0355800440d2a06e1032c819b406ca066503d881f4c0cfe06d3034081a240cea06df03f48028c209e02a7034281b44039a))))
def a16 : List (Nat × Nat) := [(3,0x30016a09902400a0040011), (5,0x7f03e01dc0e807383981900c705f82f014109b03f81f80f807883b01c20dc06c034019e0cd06002e416c0b5054027013208e043821010007d03c81c00c0054028813809804902080f007003701800a00400110078028010005), (8,0xc906002d413208404000a0040011), (16,0x1e20e106c035019e0cc0648308110087042015409a048), (17,0x7883601a80d0066032418c0c20440210090044), (49,0x1fe0e106f82a00ac028), (52,0x55407f83f41c20d8068033016a0ae04c822811006002a814009a03e01e80c005e0260100044014007), (68,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea074039c1cc0e5072038c1c40e006f83701b60da06b83501a60d0066032c1940c80638310052), (84,0x1e00c805402000f20550268124050011), (99,0xc005a826410808002a80a0040011), (101,0x1c20c005a826410808003e00a0040011), (116,0x3341800b504c82000f806002a80a0040011), (140,0x14107c02000f206802b8124070037), (154,0x10007f83f41e20e607083241840b505102440f8070), (165,0x8883000da04101f00e0060020), (166,0x14c0a00330180080030816c0a004d0220104070020), (169,0x7c03d01c00cc06002f015008003e01840a004902080e006e0300140080022005), (187,0x17007802a00fa0790248104050011), (192,0x9702b80da03e01800bc04c00e), (198,0xa603300fa055028013409200c), (199,0x17e07e83c41aa0cf06682d415009904001f40f2070030010406e028), (205,0x3e01e20e1066832016a0a804c82100f804901800a0040011), (224,0x5001fa0f807883801900c005402000c20550248110070037014008002200c), (225,0xfe07c03c41de0de06c035c19e0c605b02580ec056)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f105c24001e000203f503e88234c0f3e0d8d07d680fcc0f9e074f03a881f540f6603f703f280fe4000e0deb000580ccc06520331019080cd40fc207e703f181fa413ca130d099781f740fb2014f006e837540172002904408346422c60a23027f812bc05d61333005b81f3400a20068806ec1f940fc6130d03ee806a40fce09e503a881d3c0f3e0d8d07d6837ac0faa07b3025b826ac190a0db508a1834740fb607cd009a8003c20910029800080fd40f3e0d8d07d681d440e9e0bab03e880fdc0fca000b019480ccc0fc2033103f184c340fba000703f380cd4064207e9099781f64017e014f04f2837ac11a603f303e780fe41baa00fd008b800440a420ad90463802dc013e02eb03e6837fc134a0241057e400460fc2075103cf81f8c0fce132f03ec81d3c1b1a0fad06f58375405920bab00a781f94261a07dd00d482794136e07d50308818540bae0c1702fe817ec21860b1903ef80aac261202c1025784b6a0017000101fa81d440e9e079f06c683eb4000e0deb01f981f3c0fa207d503d980fdc0fca000b044083464002207e100ac806c4005207d900fb81f74028e0d4903f3826dc0baa00dc80a3c229c02b2097d04698087c044e0e210752828ac128a0cb90079c226c01d70cc3007c403260fc2027f0144838e400390029800080fd407ee07e50003800440fc201b100ac8002c0fa208d303cf836341f5a03f303e781d3c0ea207d503d980fe4129a002904f3803240fce08e7072780e1c155200b903ee8074c03b20f7f020d82994145612dc8064c000407f203f701fa80fcc0f9e07d104698001c002207e100ac800a40f3e000b03a881f540f660e2904be80d94019207dd07bf8148c0baa038306e64032613ce094d03f281f840362015903a781d440f3e0d8d07d6822041a320deb03e781f440faa07b3006480894017200ff010983b8401d60a2b04d5812b418420421007c803cc113a089f05f08090424de0129863281fa201d708d303cf836341f5a074f03a8837b4071900c983f281f840362015903a881d3c0f3e0d8d07d6837ac0fa208d303ea81ecc1dda001d0462838e40382021f0064836f414560c208014c1f940fc201b103e881f8c17c201e907f283ae420b6021303f381fa41dde0ee104db8006613d60c0e8008c000407ea074f03a881e7c1b1a0fad0005822041a32000706f581f4411a603f303e781f540f6603f703f280fe40052001100ac806c401d604a904f3804a411ce0e4f099680b3c0031012984f38253407ea079f03a881f540f660e2903a7836341f5a0881068c825f407e607cf03e880fdc0fca036501fc81f9c136e051b0325818440bae0dd903f484be4070604f1061081f7c084202ab006c84bea021702d1007c403ae0fa207e503f182f841fca0eb9082d81f9c0fd200e9877780396136e005f84f5843a20053000101fa81d3c0ea2079f06c683eb400160881068c8001c1bd607d1046980fcc0f9e07d503d980fdc0fca03f903ec8229c029e0029006384c940172130d002f81f72018f014f045384caa00bf07d9005f81ecc0faa075103cf81f440e9e0d8d07d6837ac265a08c700a78229c11a60aa3000e8027c038e07cd056c8386c134a0117051580e6c128a0b2e8014c001c029e08a7000080fd40e9e075103cf836341f5a000b0440834641bd607d1046981f540f6603f703f280fe40fc6115b05f0809e405020d550014828ac1906089b081280156018a00f68008c000407ea074f03a881e7c1b1a0fad0005822041a32000706f581f4411a603f303e781f540f6603f703f280fe4002208e70701809fc059e017702548279c265a0019800c81f741efe051307bc400660fca131f05f082cd20023000b000080d9407ea07e7007481f7409f2041b09284002e000e000101fa81f4411a6079f06c683eb407e607cf03a781d4407ee03f905d58031c0fba000b00ac8006401ca07e704db8175402a600e5000080fe407ee03f5000381e7c1b1a0fad03a881d3c17560011006381f740016015903f2806c40032005f045181ecc0faa092d01f980154019607e88072c000407f203f701fa8001c0f3e0d8d07d681d440e9e0bab00088031c0fba000b00ac81f9403620019002f81f4411a603f303e781f540f6608e7072782aa4260a0225005c803fc03a601d700ec80714145603ad010a4032e13ce07e704db818f41959005584f381f940362015903a881d3c0f3e0d8d07d6837ac0fa208d303e781f540f6600a3075c82a8c17c202410112802e4042a0dbd00f6807cc145609ab025681f7c0fb605c1056780db4190207cd002a82a7200bf07d1046981f940fc60be107f2840d40fce136f03ec40066000e000b00ac8000407ea079f06c683eb40ea2074f05d58228c1bd607d1046980fcc0f9e07d503d980fdc0fca03f900658239c1c9e1305013f802e4023a0a2b00bb83a94096e001908f6839dc0fb1005b848a8003603a6010e8005c000407ea00c703ee81e7c1b1a0fad03a881d3c175608a30003837ac0fa208d301f981f3c07ee07e501fc81f8409f200cb04738380c04fe0315005c8047402ee000b03ec8053c01860915098183754005201150087812dc03c601e10588815b40fd200a301538016c0fb6000d009484bc40621005b83f281fa4054e07d100518239c0a6a053f03ef80c44033e02f5097f4002e000203f501fb81f940fa2000703f08032c07f208d30701809fc02ee00b9047381e7c1b1a0fad03a881d3c175608a306f580fcc0f9e07d503d9812a4001613050014828ac003211ec8005c000407ea00c703ee81f840a2603f703f281f44000e00cb01fc8234c1c06027f00bb812a40f3e075103d981f54125a014703ed8009c00160a2b08154009e0c8211fc8005c000407ea075103a781e7c1b1a0fad0003837ac0fa208d305d58228c07ee07e501fc81f8401960e03005c8009c0cc203f303e78031c0fba0315013f805dc02b6014703ed8063c0db607b303ea824b42052065f036481a7c029e069b028981ae4095206a504f3845fc059e00bd0473813e40015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7001d81ec4007e075103a782e9c0f3e0faf002481f8422fe0bad03d983ef400960365002181f5c09fe038b0714824b406ce0bb905ca82de416fa0b8f05bf82e04181607df01fb81f94127a0d3b03ee8065c07e607cf015582a7c094603f903f38005c15ae051b03f48192c0ada00a303f1807e404120fd309018455c063e02d704b280c440312) (ReplayFast.packedGroup 1 0x17003f046980fe4001608e706f980a4c05aa12ff057781fa4013a0b1106c88077c0053016700be4002e000203f503e981f540fa2))))
def a17 : List (Nat × Nat) := [(3,0x1800b504c80a0040011), (5,0x3e01c20d806a034019a0c005c82d41500a004c82000f207603001600ae0550240110082037014008403c011), (6,0x14c06601f40d8061028013408800c), (8,0x4001fe0f806e02d415009904802100f8070030012407003701800a0040011), (12,0x3fc1fa0f406e033417807c), (19,0x7f83c41c20dc068033c132060), (20,0x15406a01d00b805b02c015c0aa044), (42,0x14806403140d0050026812408c008), (45,0xa603300fa061028013408800c), (47,0x3fc1fa0f4070833417807c), (99,0x4401e20e10610288132092045021409a0490180080022008), (100,0xb883801800a804001600a003801b80c0050020), (101,0x7f83c41aa0cd05a82a00f8028), (114,0x3fc1fa0f4070833416a07c), (116,0x7f83f41c20cd05a81f00f2075), (117,0x14806a8320148099046022010a058028012408c008), (121,0x2900d5064029013208c04402140b0050024803c010007), (133,0xbc83200b00500248118088008), (148,0xf107603a01a00b005401f80e0028)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb81043e821fc017a07db06ad80a0c06060f1506d380be2017b07cd03eb83ef40f9e079f024c82fc40b5607df06f180f2a010708d3005180a9c1e3e00bd005c8020c1132089500124021e000203f501fc80fdc07e6036503e88001c0092004b0021800fc0076000b003a803340fba07d903f180554122a08e7045383ef40fc207d7027f80e2c11a6079f06c683eb40f9e074f03a881f540f6607e5049682eac153e0c0b049d824f4126a07df01558033c026e07e9006e83c7c04fe00bd008e80c041e2a008707b6835cc1b220e5f02298114411b607db0209812c4178e088707ba40376014a009f006e81f34159207da809bc1f8c0fae07d104698028c028e0f1e8067c3ef4000203f503e88001c009603650021801240fc207d7027f80e2c126a093d049d8302c07f203f701f9800fc0076000b003a803340fba07d903f180554122a08a7046981f3c0f3e075103ea81ecc24a2051502ea8104c09aa00cf03f4818fc1e1a0f2f03ed803741e3e027f008e839cc1ab607cd07b883644026b08ad056a403760fb207e300aa82454114e08d3004e80294013e0d9103e68356c1466028300a24033e0fa200a3009a403360fb207e300aa824540fa208e7045383ef40fc207d7027f80e2c11a607cf03f28076c019a00dd05a082cfc1fe200cf018080c0c1ae60f1f07b280274026e07da806ec1f3c0e9e075103cf836341f5a0881068c800bc123607d900ed81f8c02aa07d104738229c0fc207d7027f8234c0fca00dd031f83c3401be07db028f8182c021e013704568027414060ad5078f825cc0c66027f00a2c09641e41013783ec8076c052607e300aa82454114e07d303ea8368c1b220b8f06ad82dfc0506030305c083c5405fe087d06d3821fa019b07d903cf836341f5a074f03a881f540f6607e5049682eac18160fc5096881f7a00eb000101fa8002c0fb20fbd03e88001c009603650021801240fc207d7027f80e2c0076003f03cf836341f5a03f303e781d3c0ea207d503d980fdc0fca03f903f3826dc00ea130d0257827940c9607dd02b3815a41402051f0290825d412ce08ad06c8802dc1102091b068c800bc06ea0537026f814d40fd20457022881f6c054e041702c68300c028a0101057182be40bae02d30162402de125a0bab049e8033400450075800080fd40fce000b03ec8229c1f7a07d100038012c06ca0043002481f840fae04ff01c58196c0d26066b033781afc0076003f046981e7c1b1a0fad033280fcc0f9e074f03a881ecc07ee03f903f180554122600b704408246c12fa0ce1001683464005e00dd031f83c340d4207db00048037c0a2a051f029081ab400ea027f005c804741e2a0f2107398431c1ae6025903e6834f418420c8305138113c131600250089c34fc112a0df8803ac1f3c0fa208d303ec8229c0fc60155008781adc1226069d003a8044c02020d9107db8046e013a00b4803ac1b740012065d05a181f9c0c7e07cf001781f8c02aa06a3048981b2c0db204ff035a81f4411a6079f03a881f4c0faa07e501418046c05a60f150790839cc1ae60249012c819dc0d8a06c7002b80274014a0da305c782dfc1702087d043f8366426b2019703ef814dc06d20f34802bc199c0dc207cf03e881f4c0faa067f03f281b4c0d020689033a81a14016a08e3046f83edc0cfa0da305c782dfc1702087d043f83664051a02a309ac805ac0d9a06d100438020c032e06a7003a8246400ae089f035781f7c0cf606d5033981a3c181206548087c1f640fc6091303e88028c04a20271013f80a0c016a0113008083eda01bf0add0947815aa01bb074f03a881e7c1b1a0fad044083464123607d903f18244c02aa08a703f081f5c09fe0fbd03e88234c0f9e07e9009b814c40a4200dd013f804741e2a0f210863835cc04a20f6503ed403760fca07e9015381f44014607d903f18244c02aa08a703f081f5c09fe0fbd046981f4c0faa00b5046f83edc1b460b8f05bf82e0410fa087f006f81f440fd200a3005a83edc0fb207e3048981f8400d2010f03ed80a0c062e049906d2803740ad1013783f481f3c005e07d903f180554114e07e103eb813fc1f7a07d1046981e7c0fca0137013f802f401720f1507908496c1ae60251044c822540fb60025024c83cac1c960374809bc1f940fd202a703e88028c0fb207e3048980554114e07e103eb813fc1f7a08d303e981f54016a08df07db8368c038e0b8f05bf82e0410fa087f00a98037e019e00df06d6835cc089e049903ed8094403fe0ade806fc1f64038e07e3048980554114e07d7027f83ef40fca017f00cb82a640fbe0d7307958114c0fb600df00048094403fe0101009b805040225015383e881fa4014600b507db81f640fc6091303f0801a4021e07db014180c5c09320da502b68037605da0203090e402de000203f503f3826dc00160fbd03e88001c009603650021801240fc207d7027f80e2c0076003f01f981f3c0f3e075103ea81ecc07ee03f904968302c06ce093d005b81f7424a2051502ea8103c08260201026a804d40fd2063f006e8303a026b07d903f180554114e07d703e88234c026a0147813f83c5425ea0f20809ac1f7c0fc607d703e881e7c0faa07e50034802d40fb60fb7024c822bc02e200a104e981312016f000101f980fd40f9e03f703f281f5c0fa20007002183ef406ca004b03cf81d440f6607d504968302c0fbe02ab002481f8409fe038b049e80d9c1b1a0fad03a782eac001607d903f18244c02aa07e704db800fc11a603f900cb803341b5a0d7309718114c0c7e00b705ff814540baa00dd84ce8185c15fe0a14805bc26dc084e0c1704f4838241e1e0c0e8034c1f640fc6091303e88028c04a200b5013883edc050600518080804520017000101fa81f44000e004903f081f5c09fe03f703f28128c0016032901908005c0fd1000b800080fd40fae07d100038010c1f7a0365002581e7c0ea207b303ea838a4125a0c0b03ef80fdc0fca004903f0813fc0716093d069d81f74032e04a3022b8103407e607cf0155800ec0015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x79f06c683eb407e607cf03a781d440f6603f703f280fe40fc60155006681f74010e0881048d800b419920dd1056d810441a32002f004181fa4017a0f1f013f802e406020f150790835cc205a0453024c81f6c00120e73012c80094022607cc805ec1f640fc60155048a8239c114e08d303e781f4c0faa009d00528027c1b460d9105c78072c16fe) (ReplayFast.packedGroup 1 0x5b0915045383ef40fa20007002580d940086004903f081f5c09fe038b001d800fc11a6))))
def a18 : List (Nat × Nat) := [(5,0x3341800b504c8120050011), (22,0xf006603001720b5054026410007d0268120050011), (40,0x14c06601b00b6050027813408800c), (43,0x3fc1fc0f807b83d01e00ee07603a81d00e707303941c80e206b83401980ca06383101780a004d81fe0f806002d815008003881a80d205501f00e006002800f007002c007), (52,0xa003c01980c005402000fe050027811007003701800a003c00c), (58,0x6002d413208003e0120050011), (65,0x30016c09003f81f40f2071028010407003700b0044018007), (91,0xaa80f106c03501a00cc0648308144097049022811008402a813409000a), (111,0x10007f83841b80d805b028013209704902180c0016), (135,0x3c01980c005402000fe05c028013c07003701800a003c00c), (141,0x140060020008203c01d80e006e030), (154,0x3fc1c20df04e024811403b), (162,0x17007803bc1000710278134060011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5007b80b3c1236120302158090422860a4504c68167c0b3a0c1301ec827d413a9013783f2806a40fb207d1046984b6201ab000101fa800bc0fb2000b001681f44000e004903f084c340fba00bf01fb81f94035207e7032582794136e014f045381d440e9e079f06c683eb41bd6003b001f8012c11a603f303e781f540f66036501fc803541e2e07db009b81f7c055600d300a983ca401f20be10168803f401ee02c3048d83bbc08560c0f057184b6c0a3e0a15025b80d9c260e002480a9c0aac0c9609b700218012c00920a23025783cb4071612c102a08150c0062051f05f38061c0bae0147816b80b0a026f07e1078b81f6c0fb200bf03f2806a40c96014f03a881d3c0f3e0d8d07d6837ac0fa208d3058c814dc03ba0f2d02b4812dc02260117059982be4118e01010993802d2022f014f045381d440e9e079f06c683eb41bd607e5008f8045c1a9a002505f080904001e0125877181f320227014f0453802e401fe011d00128037601f200d9809282be201ab07d9005f81f94035207d1002481f840fce064b00a7800ec007e004b046981e7c1b1a0fad03a781d440fd200a3015380354022607db024f836bc022a056900ee8147c0fbe0e51029f822b41b220167006e8062c01b20d19097b844e404820a45066d82fbc062a0317005a8231c25ad011383f281fa4054e01a903f081f9c0c9609e503ec8053c0ea2074f03cf836341f5a0deb0089812dc135611430098c0afc05a20d668089c1fa40fb200bf03f2806a4029e08a703a881d3c0f3e0d8d07d6837ac0fa208d300898071c020201ff057c80c5c023e011705f7803e4025f0131001240456093e0a428089c1f940fd202a703e88028c0fc207e70325827940fb208a7046981e7c0ea20d9107db822b425fe00b5077780c540172011d030882b8c19fa002500ee8147c05de11ef057c844dc062500f7898681f740fce064b04f281e7c1b1a0fad03a781d440faa07b303f2824b41752131d08b1403560fd200a303ec802fc009207e103258053c0076003f00218012c0f3e075103ea81ecc144604af01c584b040ad20a0100ee8147c12ea0967045683644040600d503ef800c402ce0189006ec0c6403220311047982be201ab075103ea81e7c0f660a2303ec8053c1b1a0fad03a78302c0a6a0ba903ed8002401aa0101057c801d60282013a8017c00b4000203f503a881d3c0f3e0d8d07d68002c1bd607d10003801240fc2003b001f8012c11a603f303e780fdc0fca03f908bf800bc11ce00dd027f813c409f2050303ef81f7405560293098d84bfc15de07e9004e8027c1b2207cd00e484b2c17c20911003a8359201bb07e1025481e7c0ea207e5006e83c5c0c820b1103ed84aac0ad20a0102898259c0a6e054303ee822b40fbe121706c880aac1be600d300b382c3201bb07d1047381f84095207e9005180a9c25e200b5018a80c040626121d009e81f6c0a7e0a7902b68192c0a3a0513017d80346052607dc8017c00b413ce000b000080fd40fa20007002481f840076004b046980fcc0f9e079f03a880fdc0fca03f903f384c34136e064b028d81f74265e0ac1088b8442c0c2201a903f4813c40bae00a3015381f7c25fe02c3010483edc063e0bf68016c002c000203f503e88001c009207e1001d800fc009608d301f981f3c07ee07e501b280fe40fc6015b05f0800b411ce0177048883c8c04f20281014180b6c0612002f00528028c013e0e57059a81fa40fbe07dd0917814dc1e5e0d2b014b803440fb208a707b640346009207e103ef814dc245e07dd03e681d440e9e079f06c683eb41bd6004b046981f540f660f6b0289829e41b9a0b5b058881344125a0bab03ed812ac083a036d04518009401ee117907bb810dc0c3a04e48016c002c000203f501fb81f8c17c2015b03e88001c009207e1001d800fc11a603f303e781f9406ca03f903f3800b40fb208a708ad8244c050602db072b81f7c09e2002f096b81f7424a200c50067c2b64010f08e9008a400be0fc607d10469836441f6e009d077c400b6000203f503f38002c07ee07e305f08056c0ea2074f03cf836341f5a0deb03e88001c009207e100258234c07e607cf03f280fe4005a007503f4800bc014604f1027c81f7c26a207dc803ac1f840a3607e5077d818fc15ba07db079481f7a005f000b000080fd407ee07e305f08056c0ea2074f03cf836341f5a0deb03e88001c009207e1046980fcc0f9e07d503d981f9406ca03f903f48028c26fe002f0440825341a3200750515824bc22c2125103ee401d6129a097d07bf830840fba04210908400be0fca07e90153801240fc2051b03f182f8402b6075103a781e7c1b1a0fad06f58012c11a607d503d9824b4175608a3097b81f7424a2041d0545803dc0fbe0b5f01b681f6c22f2025105158341c04f2031d0012804bc17dd002d800080fd40fce000b01fb81f8c17c2015b03e88001c009207e100218012c11a603f303e781e7c0ea207d503d981f9406ca0a23027f838a40946023704968005c181607e903ef8028c26a1000b800080fd40fa20007002481f840086004b03cf836341f5a03f303e781d3c0ea207d503d980fdc0fca036507de81f5c09fe038b000581f64005a0329019880c840fc607e90986812bc1e5a07dd04ba814dc016e07df048d827fa005b000101fa8002c0fb208a707de81f44000e004b01b28010c009207e103eb813fc0716003b001f8234c0f3e0d8d07d680fcc0f9e074f03a880fdc0fca03f9003a800b4095e008704408246c1a32002f006684a441e5900cd848a81f4411ce07e103f48028c054e12f1005a80c54060203110189804f40fb6053f02b4815b40c9600bd80f180be2010f07e103eb812bc0fb2091503e88239c1f7a04ff01c581e7c1b1a0fad03a781d440faa07b3049682eac1816093b049e824d40fbe045701558034400460087078b82c440fb60519065a80474016a00a5004f8454a010f07d1047381fa4014612f1005a80c540622031301028082419b6104c8016c000407ea000b03ec800b400e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa303d881d3c0fa607e5018b80b4c023a1203005a808cc11be0fb707c4807f424390153800080fd40fce07d10003801240fc209b700168279407ee07e501fc800ec0016002f098681f7407e607cf006a813c40fbe02ab009b83bbc15c6029d027f81d440e9e079f06c683eb41bd601a903ec802fc029e12fd03258234c0faa07b301b28231c1226) (ReplayFast.packedGroup 1 0x4de07f207e90051804dc1dde028d014c8184415c601dd00aa82ccc118e0153005a81f6c01fe0e8080aac1f440fd2))))
def a19 : List (Nat × Nat) := [(5,0x1800b504c8120050011), (22,0x3c01800b504c8200050011), (23,0x3341800b504c8200050011), (58,0xa683380bc050027812808c00e), (67,0x14c06601b00ba05b028013408800c), (94,0x17c07e037410007d03d01b009a03c), (102,0x1fc0f106c03401800a805002000fa079030013407003701800a003c01c), (103,0x2980cc036016c0a004d024811002200c), (104,0x1a80a803e81e40ea028), (106,0x6c030016a09904001f0050011), (108,0x14c06601700a004f026811c08800f), (110,0x14c0a4033019005c02c014009e04d024811001e008), (123,0x3e01e20e106402d415009904301f00e004d0248104050011), (137,0x141066032012005c02c013c09a04902200c0022008), (138,0x8003c41c20d806b833c140060), (139,0x5341fe0fd07c03c41900a8048016009e04d02480c0050011), (146,0x7f83f41e20e805401c005c028), (151,0x220090037814009e0470180044018008), (152,0x2aa03e019008a04001e40ec06802c014009e04d02480e0014008), (155,0x10007f03f41f00ec07083301900c005e02e416a0a804c82000f807903b01600ae055028013409204402080dc06002800f0070022008), (163,0xab83e010007903b01d00b0038)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b076c8379c1fb207910576824b41e3a0df7081b80b6c06e20df503c9400c600020bfd01fa8002c12f6004903cc81e2c0e96077b03c482b0c125a0031090680eac0afa0ae08018c000407ea000b001682ff40092077b04bd81e2c158604ff03a583fdc008e07890496838640f02009f003580e740f32004b073e81e5c012a105703ca8146c0f3602a70129800c41d9e009d0903815f4087600a503c983a6406da01ad0623814e4143500a5815382354012a019709a88286c0422020902b64027607ea097b0561824b41c3204ff028d80e9c169210bb057080f0c0e4606e5080c8480406a5003185fe801240f36079903c58012c07ea097b03a58002c0ef607890561824b41c320781082b81e5411aa0e7d03cb80254005a04ff07fb8244c00620f1d06b880b6c00e7120303c9401ae17fa004903cc81e2c00960e7d03cb802540f12077b03a5800b4154602cf08fd8480c0f3607930906815f41b2d004b89b381e42008f000105fe801240e9603f5000581dec0f12097b03c582b0c125a105703ca81e641cfa07970016813fc1fee051b04f581e0c1bae10eb03c084834119e036b01d381e6c15c203c3080783efc1322004b00098026c00620a63085d811740f1e0015086280d4c008e10188025c0fd40002004903c181d2c0016077b03c4825ec1586092d01d382b840b0e0dd703c081e6421d6120d03cd8029c06d6051b04f58403c20ae0795073e81e5c09fe09b708bf80e74072a101308968026c1f95004984d380e6c1a6d003f85fe8002c0736039503c181e2c0e96077b051b843ac13a90031838d83b6417fa003b03c8806b407ea002d04db825ec1476078b05618001c1fee0795046a8244c0f36051b0396815b40e5609eb073e81e0400620253005383c74168e031d077780c3c0e5e0ae2801dc269c1a6d0031801681cb40ada072b05fe8001c1f7603f50005825ec15860ff704968483c0f2a079b03c881e04028601ad01298029c0f1e0a1b05af800be054a07928016c128c0956078a8009c0fd4070a035f063a8001c125a0ca70007c2d240f05000b857981dfa000f0941051881d2a0003000101fc80fdc07e603f501b281f940f6607d503a881d3c0f3e0d8d03e881f3c1f5a000700248012c007e003b03f08002c1bd6002d019480cc4064203350058802bc0fce07e303f4826dc13ca132f098681f640fba08a700a7806a4017e000f027f813c401ee07df015584c2c0fb207e3098681f74017e07d5048d810ac0e9e075103cf836341f5a0883068c81f940352014f03f382794136e0ba707d781f3c0f6207d303d984b6c1c7e02d1008f80b041dde029d014680a64181e0ae3067e807740a3e055702fb817e40bfa05ff050a82ccc15f20bad057b822fc121a0bb505c982ddc16f60b8d0589821ec0026010106c882e1c179e087f003982e94004b097f01ec4004e136e07e303e781e7c0f6607db02d084a54069a098d024380f64020e0a71003983642001f004903f081d440f3e07e5019881f8c0652032103f480cd40fce132f03ec84c340fba00bf00d48053c114e09e504db81d3c1b1a0fad06f5800ec009608d3078b81f6c005e07df01558034c006204af025b803dc01f202d1007e800940026000f03e6826940b460acb06fd8090405820eef06078280c06ce0f688018c01240fc2004b078b81f6c0fbe00d303f284c340fba01a903a881e7c0fce132f03ec8053c136e074f06c683eb41bd6003b001f81f540f6612c102b48147c0a820543056a82f9c115a0c6d06c88054c02ce0b2d06a8400be009207e103f280c840fd2004b019881f8c1e2e07db03a881e7c0652033503f384cbc0fb2130d03ee802fc0352014f0453802bc0e9e0d8d07d6837ac0076003f0469844cc0a6e01dd0796815a401ee04b701b68045c22f20b33057c824c4117e010106c8822b414060d1101ff81f34001e00250035803f400ca0123007c400b6000203f503a881d3c0f3e0d8d07d68002c1bd607d10003801240fc2003b001f8012c11a603f303e780fdc0fca036501fc800b4005e07d904538053c01aa08e7048a804dc0c82013d03ee813e41e2e07db0062800c4023a07df00cf8034c1e520be101208056c096e0009005a80274014a009f06c881f34020201fb06ad826940b460141057e804ec00260de48004c053c114e0deb005c803fc004a00f900048030e01860d1880adc1f841e2e07db032081f4411a607e502b48054c0a8605a502d181f34013e000f00acc31840169011d83f0813e41e2e07db032081f64122a07d104738234c1632053700f183494096e0159008e80c0c016a02f9004e802940146009f06c881f3405d20f4680acc1f64122a07d104738053c114e075103a781e7c1b1a0fad06f58234c1ab60cb506c88030c013a0d190021c02d400120f408018c01240fc2004b027c83c5c0fb6064103ec8245411ce014f0453800ec007e004303cf81d440faa07b30511812bc1e5a038b0960814dc0a82054303ef82a240556019f0069800c4115a018706c880644060a0f6c8062c1f840fba04f9078b81f6c0c82014f045381d440e9e079f06c683eb41bd607e504db827941e5e051502ea849440a6e0b11030d803140fbe04af03168067c1e52113505f0809042509013d83ec824540fa208e703f2806a41ba6029300ed8063425fe02d3008e80c0c058600b5017f80aac055a00a502ff8354c0fbd013783ec824540fa208e703f08234c0fd200a3015384bc4016a0315008e8487406260bdf009e813e40fb6049f0066403560016000101fa800bc0fb2014f001681d440e9e079f06c683eb41bd607d10003801240fc203f303e781f5407ee07e501fc81f9c261a064b03ee806a4017e00d5027f813c40fbe02ab097e804dc02aa0be1007b84b6c1236042a80aac06a41e6e0e5680a9c2f8404820a44809bc000407e603f503e780fdc0fca07d10003801240fc200d5027881f7c055604ff001781f640016002d098681f74017e01a903f38192c13ca09b700a781d440e9e079f06c683eb41bd6003b001f8234c026d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb03bd81d2c0e920ba707c88387c10fe003103c68244c119e10eb01ce826dc12f60647002382a8c04fe00bb078e809c40b2e0aed082c808d4045e0143055e83cc40752035f087982e8c0f1e0ca5003381e4415ee0f2b045d840dc0542079300cb82bba008f064701cd800040f060dd703c08233c20ae079503c481dec0e9609b701fa8002c0132) (ReplayFast.packedGroup 1 0x13b0df505d48314c0f25006b81cd8000417fa078306eb81e04014e078b082b81e5404a6078703c481df407ea))))
def a20 : List (Nat × Nat) := [(0,0xc005a8264050011), (3,0xd0050022c110010), (4,0x5540a0832012008a02c013c09a04902300c002200a), (5,0xb80518264050010), (7,0x1b00a9050026412008804380d8030010), (9,0x6c03401840b5054828814009904400d8030010), (18,0x3d01ca0bc05a82c8128034), (22,0xe10688334090010), (23,0x1ac09003f81e40ee010), (24,0x38419a0c005a82a413208003e0120082028), (29,0x38419a0a90500244110010), (31,0x3f41f60f207203841840b8054828413809902400d8050010), (33,0x180090040014009e04101f00f00700300088030010007), (35,0x8083f41c20d8064830016a0a9050826411008003f81f00f206c02080e406c028), (36,0x38419a0a904c8244110010), (37,0x7e83341920b504c82400a8010), (53,0x10107e83841b00c005a82a414209904001fc0f8079024010406c028), (57,0x5e01f00d604802000f206802a80e006e010), (78,0x15502f00f806a03401980c9061026412008a04402000fe07903a01a00aa04d0240040014006), (97,0x155011404d0248114014006), (169,0x10007c03c41dc0d005401e40d2049), (170,0xf806402000f206802b815409a04901c00dc022008), (172,0x19c0c004001b80bc050027811808203e01e00e006000e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78e801ac0fd40002078b03c381e240efa000b03bd81d2c0e920ba707c88387c10fe0e4d0083802540f1a0bfd04bd80a9c02760067048d80d7c070a0037001a8028c014e078104d082b1c078605970572802ee057e02cd092d4029e0002078d009d800d4006e009503c58415c0f2a0913046a82ff407ea025300538055c243202710576809f415ca125a8053c00040f16105703ca82ff407ea000b0091802ea014703f503238164415620e13094d4019e054e00a3004a800040f16105703ca8244c11aa078903bd81d2c17fa03f50005825ec125a0e1903c08094c0202027b013f80b6c016a08bb04718019c1db20ae503c882ac415da0a17091b4020607ea000103c581e1c0f12077d000581dec0e96074905d383e441c3e087f07268041c01fa006b004a800c40f1a105703ca8244c11aa0bfd04bd8375c21d600b9005f81e040e460725038b8027c014e0ed903cd81e4401aa0f0d00d680d7c0f1e105900a18095c1b5a0081093c4041e25460b6a807ec0e64072a039d0000800c40f1a078b082b81e541226078903bd81d2c00d60bfd01fa8002c012a00fd0083804ec0f36014103c08027c1546027f008e804f6073a013b000081e2c20ae079505fe80fd400160123009e40506142a063f04db82b1c0afa009d02ad8280c1c0a03fd04c082894142609f107df404f60002077b01ca80e640e96079b050a818fc1236009501ce8415c0f2a0913046a826dc07ea009f0551809fc059e026f013a83ac40286025b03c7847fc0a7605150501818cc0c72079101fe80ab4206e129d0162404ee0002078b082b81e541226078903bd81d2c17fa03f50005804dc0b2e0aed009182b1c15ca0157080d81e02026f0095005182a8c059e027f0153800040f0e078903be80fd40016077b03a581d24174e0f91070f821fc20ae0795046a83c7404ea078101268091c1c2611fb016281e441dfe0ed88091c1e240ef6074b03c58165c15da0ac702288047e15ca0ed08083c000417fa006b03c5800c40f1a105703ca8244c01fa009501cc80e54073a08d503c481dec0e9603f50005825ec125a0e1903c08027c1546027f0167803fc0202079b050a8041c023b0157024c8045e1ce6078e8083c26dc1c12074b01fa8002c0ef60789049681e340f16105703ca8244c17fa120707fb816440afa0e93004e8050c0a2a078f03c884964085a124e8080c244c04a60f1d01388055c1fed00ff83ca81dec0e96078b031f815940f360ff7078e403f6012a039d00008415c0f2a08d503bd81d2c136e03f506eb802940f0200a30551809fc1e3a0aed09458416200d70031000082ff407ea000b04bd801ac09fe04f901c881e2c0ebe07a3040f820cc134e0ddd01e1843f401f30c830058c276420ed006b84db8000417fa097b0035802c4134e00d304a08293420d500d384bd82ff407ea09a701e1842f4001600c50250812c410620803060f843f41bae035f04a281fbc184e038e8062c269c1f6a0a3101ac83484149d00b1800081e2c000203f5000581e0c0efa074b03bd81e240f0e074905d383e441c3e087f0726802c4000203f5000582ff400d6078303a581dec0f1200b9001881e3420ae079504898235421d6097b004d802fc018a00a703cd8035406be03610496841640f2203a70069806b415c203c302598161c1fba11f6806ac26dc20121021070583d140a3e0a03050a80f3407f60e0905098261413a900d381fa82ff40f0610eb03c681e240ef6074b0005825ec06d603a701c783f840786036101ae8382c132210c103c882b54252e0c89055c40316136e03f504bd82ac40b96071f01d38497a014f000105fe8375c0f0200a7082b81e5404a60031005f80fd40016074b03bd81e240172009b03c68244c11aa09b704bd8031409660499093c809c40f1e03a9013d809fc05b60ae101e182bb4154600b502c3810f413260037045d8238c1b0e02bd003283bbc24d60015061c845c2018b000105fe8375c0f0200a7082b81e5404a60031005f80fd40016074b03bd81e240172009b03c68244c11aa10eb04db825ec01760597057684164046a0abd079880ea406be099304c3849e4071e100908108054407c603ed04ea845740c0a0a12805fc000407ea000b05fe81d2c0ef60789005c8026c1bae078103c68415c0f2a0913046a826dc12f60647031f81e6c04a600a7005f812cc0aba1279013880ea404fe02db057080f0c15da0aa3005a8161c006e08e3015e836b41e360eef093580a9421aa0c6b08b8402fe00020bfd06eb81e040c7e079b00538415c0f2a025302988191c07ea000b03a581dec0f1200b9004d81e34122608d50875826dc12f600bb02cb82bb420b20235055e83cc40752035f06d48261c194a09d5093c80e3c20420a3700a88050c07c603ed02b681e3c14260e50805dc029c0136078d03ca8244c11aa078903a5826dc17fa03f504bd83c7404fe02db0551802d4006e08e3015f80af41db202a5077781e440f260a5b0629845c2017303f507ea401ae00020bfd01fa8002c0736078303c581df40e96077b03c481e1c0e920ba707c88387c10fe0e4d0052801ac01630b6b032381644015f05cb072e4029607ea10eb01cd81e240ef6074b01cc80e54136e000b03cd818fc142a009d02ad8280c079a0fe301fd82af41426063504c282b441f7d009d84db818541e9206168035c00040736078703c481df407ea000b03bd81d2c0e920ba707c88387c10fe003103c681e2c20ae0795048982ff40f060dd703c08233c21d6039901ca80e74136e097b0053801ac013a0aa3013f80b3c1e3a0597057684164046a022f055e83cc406be10f305d18264c130e0ca504ea846740f220af70882840dc05420aea804ec01ac0736000105fe81e0c1bae0781005381e2c20ae07950129800c40f1a0913046780fd421d60789000581e1c0efa0395067281d240ef6074b01cc80e74136e0099004d83b6415ce0de703c88382c15c20ab105768161c1f9210c5078e800fc117608e5013d80b6c0c2a0ae3003382ec40ac205d7044c83e4c0139) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb5093c822ec11c60ae5003283b641562001503c882a3426a20792805fc01ac000203f505fe825ec0e96000b03bd81e24125a0e1903c08027c0062078b03c381df40e920ba707c88387c10fe0e4d0083803f40102003503cd818fc20ae0795046a81e34240e059102c3815f4185a009d028a81e4418a60a1103c982ab426a200a782168019e0286) (ReplayFast.packedGroup 1 0xcb078703be81d24174e0f91070f821fc1c9a0107004a800c40f1a105703ca8244c11aa00bf00ab8126404de078f013d809fc04ae))))
def a21 : List (Nat × Nat) := [(26,0xfd07083601980c005b02d41520a004c824010007f024010406e028), (50,0x7e83841b00c906103001700b505702a41440990490240114088043821010007c034012008203e01b80bc050010), (51,0x19c090038814409a010), (53,0x7e83841800b5054826410007c024010406c028), (64,0x1fa0e106c030016e0b5054826412008003e0120082028), (78,0x10007e83e81cc0dc06102d414407c), (81,0xfd07c83841b00c906102d41520a204c824811408804301e406e028), (82,0xfd070832416e0b5054828413208803f01f0050010), (83,0x64831c120087038814409a010), (87,0x8003f41f20e806c02dc16a078), (88,0x7483501980c806283080aa048), (92,0x6c030816e0b505482881400990490228110018), (93,0xf805b02000fe07903b01a00b004101c00dc04c016), (98,0x1b00d005c02a41480a2050024812208a0440120050010), (105,0x70836016a0a9050026412208a02400d8050010), (124,0x7483501980c806102d413209104402140aa048), (126,0x3f41c20d806002d41520a104c824010007c03c8120082028), (127,0x5c02020fd07803841b00b8054828412008804201e40d804801800bc050010), (131,0x76b07e83841b00c905c02d4152078), (139,0x2e00f00670240100071036014005e010), (143,0xc705b02b81520a7051024006e010), (145,0x3601a00b805b02a414409004401e40e206902400dc050010), (155,0x7e83241800b5054826412008003f81e40d806802080dc050020), (157,0xfd06c030016c0b5054826412008003f81e409a04802080dc050020), (158,0x7e83841b00d006002d816a0a9050826412008504001e409a04802080dc05e028)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4b3024c81e3c1ce6027f070180264125a10bf000ac005406a5003f800082ff40f060dd703c080fd40f1610eb01cc80e54073a04ff03c381e240efa000b03bd81d2c0e920ba707c88387c10fe0e4d0083825ec006e105703ca823540062091104db8239c013e035f07148402416a2115903c680264016602cf01808026c0b2e0aed011a808bc21e60abd0798846ec17460791001f82bdc03b602ff016e8245c0f360df3031f843b41fc607930825843fa01370795046a8239c0166027f07e183f941d62079b00a1847fc0f1d009981af80e64072a039d03ca82354136e03f504bd80264013610cb052d80f741bee0aed03078174c07ce03e107e18467c0f35009f800082ff40f060dd703c080fd40f1610eb01cc80e54073a04ff03c381e240efa000b03bd81d2c0e920ba707c88387c10fe0e4d0083825ec006e105703ca823540062091104db824b420b2036b01d383f0c15c203c303cd8161c13260987031f830b41fc210c107df8430c14060ad507088186c21fe078f0398805241ce60389013f80f541f9a0ec68018c000412f603f5001b800c400d5003785fe8002c0eb207a103c2800dc1011006b85fe8002c0eee07af03cc820f4006f039b027f812c40189003180188000417fa03f50005825ec136e006b001b8140409fe04f901c8820ec0f16075f03d18207c105e0833004a8269c1bba03c304ee8027c01f21172804fc25ec0f1609a701e182d341c320d21049f81fbc149a0a3104678027c096e04b9041c8244c24ee1278801bc01ac136e0031000082ff407ea000b04bd800dc134e039b055e80f0c217a09dd0032812dc094204b90258820e41062075f040f82d34105e0913005f820ec0c8e05cb095a845c401270e19049d8020401260d26805fc25ec00020bfd01fa8269c07860b4d040f81d7c107210bd055e8002c012a023d00408386422e6035f064180e1413b2120b038f8322a01030839046a802d40fdd0065800380312006f006b00188000417fa03f5000581e2c0efa074b03bd81e240f0e074903c68415c174e079507c88235412260e1f043f83934020e0095007e80204006a079b031f8019401aa003702cb82bb402460ac70572812640f02078f005ac027c017d003781fa80d7c071e038500008002c0e96077b03c481e1c0efa074905d383e441c3e087f07268041c123600a303cd818fc012a105703ca8235412f6026f016d837f40f26053701b480404006e078105638161c0afa0443061683084013a0e0505a98280c160a03fd0512400de11aa026f013f80254136e009f0793802d4006e08e3079d82d1a0203056902b78038c0a2a0790806ac054402860f0d03c74019600d603f5000081e2c0f0e078903be8002c0ef6074b03a482e9c1f220e1f043f83934020e0095001881e3420ae079504898235417fa097b0496838640f02009f00328165c15da0ff7072f82b9402ae078f005fc095c24f1006580358000407ea0bfd04bd81d2c0016077b03c4824b41c320781004f801940f15) (ReplayFast.packedGroup 3 0xe04804dc00040ef6078b03a581e2407ea000b0059838a40f1a035f027f81e1c0efa074905d383e441c3e087f07268041c12f60037001f80254072a039d082b81e54136e003105fe804f42516115905768026a0167000104bd80fd4006e0031047381e2c20ae0795046a80e74007e0eed0167809fc09fe078703c481df40016077b03a581d24174e0f91070f821fc1c9a0107004a80e64072a091105fe824b41fee0e19009b809d40f02079b012d8095c049e024b007f828540f1e0d81072f814ec0b22009f8617818e2007f039501ce80fd40002078b027f81e1c0f12077d000581dec0e96074905d383e441c3e087f07268041c12f60037082b81e5411aa0031048882ff40f060dd7087581e04007e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe4d008380254122209b705fe802cc1236035f07148028c16a2078d004d81e041bae0ac7009d8048c0b0e057d074981e6c058a0cbd06168050c0c7e02ad03c981e3c0a6a) (ReplayFast.packedGroup 0 0x26e09fe009583c381e240efa000b03bd81d2c0e920ba707c88387c10fe))))
def a22 : List (Nat × Nat) := [(10,0x6702b813c090047822809e02f), (24,0xe106002d415209904001f0090028), (27,0x1c20c005c02a41480990240100050010), (31,0x7e83841800b50548284132090040012006c028), (50,0xd806802e01520a405102801240910440120050010), (53,0x1f80e105c02a414809903e0120050010), (64,0xf0064030015c080036014009e04802080e006e026), (73,0xf006c03201840c005c02a414e0a40510280132092045022010e080036014009e04802080dc050026), (74,0x1780b803f41c20d806803241800b805a82a41480a104c824010007d038812008203701800a0040010), (76,0xfd07803981c20d806002dc16a0a9050826412008804282000fa07902080e405e010), (77,0xbc05c01fa0e106803241800b805a82a41480a104c824010007d038812008203701800a0040010), (79,0x2f010007f83e81f00ee06f02000fc07903a01a0070037), (90,0x1e00c005702000e206c028013c08203801b80c005e026), (95,0x3f41e00d8064030016a0a9050026412208003c81b00a004f024010406e028), (106,0x4001fe0e106c0324140090038814409a010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2509 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2509 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2509 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2509 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2509 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 42, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2509 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<362) : outRef i%2≠0 ∧ outRef i/2<2509 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he3_4 : i<256
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases he4_5 : i<320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<362 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<362 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<362 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<362 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<362 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<362 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<362 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<362 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<362 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<362 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<362 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<362 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<362 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<362 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<362 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<362 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<362 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<362 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<362 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<362 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<362 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<362 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<362 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<362 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<362 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<362 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<362 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<362 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<362 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<362 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<362 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<362 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<362 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<362 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<362 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<362 → wantedMask (newAt (2240+i.val))=get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<362 → wantedMask (newAt (2304+i.val))=get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<362 → wantedMask (newAt (2368+i.val))=get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<362 → wantedMask (newAt (2432+i.val))=get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 13, newAt (2496+i.val)<362 → wantedMask (newAt (2496+i.val))=get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2509) : newAt i<362 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_20 : i<1280
  · by_cases he0_10 : i<640
    · by_cases he0_5 : i<320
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
          · by_cases he3_4 : i<256
            · have h := newPg3 ⟨i-192,by omega⟩
              rw [show 192+(i-192)=i by omega] at h
              exact h
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
      · by_cases he5_7 : i<448
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · by_cases he8_9 : i<576
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
            · have h := newPg9 ⟨i-576,by omega⟩
              rw [show 576+(i-576)=i by omega] at h
              exact h
    · by_cases he10_15 : i<960
      · by_cases he10_12 : i<768
        · by_cases he10_11 : i<704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · by_cases he13_14 : i<896
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
            · have h := newPg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
      · by_cases he15_17 : i<1088
        · by_cases he15_16 : i<1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · by_cases he18_19 : i<1216
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := newPg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
  · by_cases he20_30 : i<1920
    · by_cases he20_25 : i<1600
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases he22_23 : i<1472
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
          · by_cases he28_29 : i<1856
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := newPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
    · by_cases he30_35 : i<2240
      · by_cases he30_32 : i<2048
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases he32_33 : i<2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases he33_34 : i<2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
      · by_cases he35_37 : i<2368
        · by_cases he35_36 : i<2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
        · by_cases he37_38 : i<2432
          · have h := newPg37 ⟨i-2368,by omega⟩
            rw [show 2368+(i-2368)=i by omega] at h
            exact h
          · by_cases he38_39 : i<2496
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
