import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then 0x55000520004f00049000470003e0003c0003b0003a00039000380003700036000350003400033000300002f0002e0002d0002c0002b0002a000290002800027000260002500024000230002200021000200001f0001e0001c0001b0001a000190001800017000160001500014000130001200011000100000f0000e0000d0000c0000b0000a00009000080000700006000050000400003000020000100000 else (if page < 2 then 0x12f0012e0012d0012c0012b0012a00127001210011f0011e0011d0010d0010a00108000f8000f5000f3000c0000be000ba000b9000b8000b7000b6000b5000b4000b3000b2000b1000b0000af000ae000ad000ac000ab000a7000a5000a4000a3000a2000a1000a00009c0009b0009a000990009800097000960009500094000930008e0008d0008b0008a000890007d0006a00062000610005e0005b00059 else 0x2650026300262002600025f00251002340022e0022d0022c0022b0021b0021a0021900215002140021200211002100020e0020d0020c0020800202001fb001fa001f8001f7001f4001e1001d8001d7001d5001d4001d2001d1001d0001a00019d0019c00196001900018d0018c0018b00188001870017a001710016d0015c0015200150001440013c0013a0013900138001370013600133001320013100130)) else (if page < 4 then 0x35f0035d0035a003590035800357003550034f0034e0034d0034c0034b0034a00349003440031600315003120030f0030e0030d0030c0030b00309003080030700306002fb002f4002f3002f1002f0002ef002ee002ed002ec002ea002e8002e5002e4002e3002e2002dd002d5002d0002c3002a8002a7002a6002a5002a4002a3002a2002a1002a00029f0029e0029c00291002900028f0028d0028a0026e else (if page < 5 then 0x4b6004b5004b4004b3004b2004b1004b00049d0049c0049b0049a0049900498004970049600495004940049300492004910047b0047a00479004780047700475004740047200471004700046f0046e0046d0046c004690045600447004440042400413003f1003f0003ef003ee003ed003dc003ce003cd003a1003a00039f0039e0039d0039c0038a0037700376003750037400373003720036c0036600361 else 0x59a005990059800597005960059500594005930059200591005900058b005890058200581005800057f0057a00579005780057700576005750054a0054300542005410053500527005240051e0051d0051c0051b0050100500004ff004fe004fd004fc004fb004fa004f9004f8004ec004eb004ea004e9004e8004e7004e6004e5004e4004d2004d1004d0004cf004ce004cd004cc004cb004ca004b8004b7))) else (if page < 9 then (if page < 7 then 0x6980068800665006630065e0065d0065c006580065600654006400063b0063a006370063600635006340062e0061f0061e0061d0061c0061b0061a00619006180061700616005ff005fd005fa005f9005f8005f7005f6005f5005f2005f1005d8005d7005d6005d5005d4005d3005d2005d1005d0005cf005c9005c8005bb005ba005b9005b8005b7005b6005b5005b4005b3005b2005b1005ad005a30059b else (if page < 8 then 0x7e7007e5007e4007e2007e1007df007de007dc007d9007d7007d6007c9007bd007bc007bb007ba007b9007b6007b3007b0007a3007a20079f007980079500793007920078900788007850074f0074a00747007430073d0073c007390073700736007350072e0072b007290072800711006ef006eb006e6006e5006c8006be006bc006b9006b8006b7006b6006b2006ab006a5006a10069d0069c0069a00699 else 0x84a008490084800847008460084300842008410083f0083e0083d0083c0083b0083a008390083800837008360083500834008330083200831008300082f0082e0082d0082c0082b0082a008290082800827008260082500824008230082200821008200081e0081d0081c0081b0081a008190081800817008160081500814008130081200811008100080f0080e0080d0080c0080b007ec007eb007ea007e8)) else (if page < 11 then (if page < 10 then 0x8ac008ab008aa008a9008a8008a7008a6008a5008a4008a3008a2008a1008a00089f0089d0089c0089b0089a0089900898008960089500894008930089200891008900088f0088e0088d0088b0088a008890088800887008860087500872008710086f0086b008690086800866008650086200861008600085f0085e0085d0085c0085b0085a008590085700856008550085200851008500084f0084e0084c else 0x9630096200961009600095f0095e0095d0095c0095800954009530093d0093c00938009300092f0092e0092d0092c0092b0092a009290092600925009240091e0091c0091a0091900918009170091600914009130091200911009100090f0090e0090d0090c0090b009080090600905009040090300902008e4008e3008e2008e1008e0008de008dc008d0008bc008ba008b9008b5008b4008b0008ae008ad) else (if page < 12 then 0xa2700a2600a2400a2100a1a00a1700a0900a0700a0600a0500a0400a01009fb009f2009e2009e1009e0009df009de009dd009dc009d9009d8009d7009d4009d3009d2009d1009d0009cf009ce009cd009cc009cb009c8009c7009c5009c2009c0009bf009bd009bc009bb009ba009b9009b8009b6009b1009a00099f0099e0099d0099c0099b009830097600971009700096f0096c00968009670096600965 else 0xace00ac600ac500ac200ac100ac000abf00abe00abd00abc00aba00ab500aa800aa300a9800a9700a9500a9400a9300a9200a9100a9000a8f00a8d00a8c00a8b00a8700a8600a8500a8400a8300a8200a8100a7400a7300a7200a7100a7000a6e00a6d00a6900a6800a6700a6600a6100a6000a5f00a5d00a5c00a3700a3600a3500a3400a3300a3200a3100a3000a2f00a2e00a2c00a2b00a2a00a2900a28)))) else (if page < 20 then (if page < 16 then (if page < 14 then 0xb9600b9500b9400b9300b9200b9100b8f00b8c00b8a00b8900b8800b8700b8500b8200b8100b7d00b7b00b7a00b7900b7700b7300b7200b7100b6f00b4800b4600b4500b4400b4000b2a00b2900b2800b2700b2600b2400b2300b1e00b1c00b1b00b1a00b1900b1700b1600b1500b1400afb00af700af600af500af400af300af200af100adf00adc00adb00ada00ad900ad800ad700ad600ad400ad100ad0 else (if page < 15 then 0xbe400be300be200be100be000bdf00bde00bdc00bda00bd600bd400bd200bd000bcf00bce00bcd00bcc00bcb00bc600bc500bc300bc200bc100bc000bbf00bbe00bbd00bbc00bbb00bba00bb800bb700bb600bb500bb400bb300bb200bb100bb000baf00bae00bad00bac00bab00baa00ba900ba800ba700ba600ba500ba400ba300ba200ba100ba000b9f00b9e00b9d00b9c00b9b00b9a00b9900b9800b97 else 0xc4700c4600c4500c4400c4300c4200c4100c4000c3f00c3e00c3900c3800c3700c3500c3200c3100c2f00c2c00c2b00c2800c2700c2600c2500c2400c2300c2200c2100c2000c1f00c1d00c1c00c1b00c1a00c1900c1800c1700c1600c1500c1400c1300c1200c1100c1000c0f00c0e00c0d00c0c00c0b00c0a00c0900c0800c0700c0600c0500c0400c0300bef00bec00bea00be900be800be700be600be5)) else (if page < 18 then (if page < 17 then 0xd2700d2500d2400d2200d2100d1e00d1d00d1c00d1b00d1a00d1900d0400d0300d0200d0000cff00cea00ce600ce200cdd00cda00cd800cd700cd600cd400cb600cb500cb300cad00cac00caa00ca600ca200c9a00c9800c9700c9600c9500c9400c9200c9100c9000c8f00c8e00c7900c7800c7300c6e00c6b00c6a00c6800c6700c6500c6400c6100c6000c5f00c5b00c5700c5600c5500c4a00c4900c48 else 0xd7b00d7a00d7900d7800d7700d7600d7500d7400d7300d7200d7100d7000d6f00d6e00d6d00d6c00d6b00d6a00d6900d6800d6700d6600d6500d6400d6300d6200d6100d6000d5e00d5d00d5c00d5a00d5800d5700d5600d5500d5100d5000d4f00d4e00d4d00d4c00d4a00d4900d4800d4700d4600d4400d4300d3f00d3e00d3d00d3b00d3600d3400d3300d3200d3100d3000d2f00d2e00d2c00d2a00d29) else (if page < 19 then 0xe3300e3200e2d00e2400e1e00e1c00e1b00e1a00e1600e1500e0f00e0d00e0b00e0800e0400e0300e0100dfb00df400df300df200df100df000def00deb00dea00de500de200de100de000dde00dd800dd600dd500dd400dd300dd200dd100dd000dcf00dce00dc800dc400dbd00db400da800da200d9a00d9600d8a00d8900d8800d8700d8600d8500d8400d8300d8200d8100d8000d7f00d7e00d7d00d7c else 0x10d4010d0010ba010b401099010810107f0107c0103e00ff000f5100f2800f2300f1f00f1a00f1900f1800f1700f1500f0200eff00ef100eef00eed00eec00eeb00eea00ee900ee800ee600ee400ee200ee100ee000edf00ede00edd00eda00ed600ed500ed400ed300ed200ed100ecb00ec300ec200ec100eb200ea600ea500ea400ea300ea200e7b00e7300e7100e6e00e6c00e6900e6800e6500e6400e34))) else (if page < 23 then (if page < 21 then 0x12ce012cd012cc012c9012c7012bf012bb012b7012ad012a5012a3012a10129f0129901293012910128f01287012710125d0125b01255012490124301237012310122f0122701223012210121f01201011f5011eb011df011db011cd011ca011bd011b5011a40118b0117b011750117401170011540114c0114a011480113e0113a011240112301116011140110f0110e0110c0110b0110201100010f0010e4 else (if page < 22 then 0x14950148701482014810147f0147801474014700146d0146c0146a0146801463014610145f014590144701446014420143e014330142e0142b0142901427014200141e01416013f6013f3013e6013de013dc013cd013cb013c0013ba013b2013ae013990138c0138401381013740136001354013240131c01307013060130401303012fc012fb012fa012f9012f8012f0012ef012ee012ec012e8012e2012e0 else 0x163301632016240162301615016140160701606015f7015c5015c4015bd015b7015b5015ac015aa015a9015a30159e0159b01597015800157f0157d0157c0157b0157a0157901578015760157501574015730157201571015700156f0156e0156c0156a01569015680156701566015650154c0152101510015060150501501014d6014ce014b8014b7014b5014aa014a5014a3014a2014a00149f0149901497)) else (if page < 25 then (if page < 24 then 0x16ae016ad016aa016a8016a7016a6016a4016a1016a00169f0169e0169d01696016950169301692016890168801686016850167801677016760167501674016730167201671016700166f0166e0166d0166c0166b0166a0166901668016670166601664016630165701656016490164801647016460164501644016430164201641016400163f0163e0163d0163c0163b0163a0163901638016370163601635 else 0x178b0178701771017700176d017680176701765017630175f0175c017590173d0173c0173b0173901738017370172e016ef016e5016e2016dd016db016d9016d8016d7016d6016d5016d4016d3016d2016d1016d0016cf016ce016cd016cc016cb016ca016c8016c7016c5016c3016c2016c1016c0016bf016be016bd016bc016bb016ba016b9016b8016b7016b6016b5016b4016b3016b2016b1016b0016af) else (if page < 26 then 0x19270192601922018d3018d2018d1018cd018b0018af018ae018ad018ac018ab018a4018800187f0187e0187d0187c0187b018710185a01859018580185701856018550184b017e4017e3017e2017de017c5017c4017c3017bc017bb017ba017b9017b8017b7017b6017b5017b4017b3017b2017b1017b0017ae017ad017ac017ab017a6017a5017a4017a20179c0179b01799017980179701792017910178e else 0x193a01939019380193401928)))))
  (v >>> (20*(i%64))) &&& 1048575
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x1b1e362c6c48d871b0a360c6c08d7f1afa35ec6bc8d771aea35cc6b88d6f1ada35ac6b48d671aca358c6b08d5f1aba356c6ac8d571aaa354c6a88d4f1a9a352c6a48d471a8a350c6a08d3f1a7a34ec69c8d371a6a34cc6988d2f1a5a34ac6948d271a4a348c68e8d1b1a32345c68a8d131a22343c6868d0b else 0x1c46388470f8e1d1c2a384c7088e0f1c1a382c7048e071c0a380c6fb8df51be637c46f78ded1bd637a46f38de51bc637846ee8ddb1bb2375c6ea8dd31ba2373c6e68dcb1b92371c6e28dc31b8236fc6de8dbb1b7236dc6da8db31b6236bc6d58da91b4e36946d18da11b3e36746cd8d991b2e36546c98d91) else (if page < 3 then 0x1d4a3a8c7508e9f1d3a3a6c74c8e971d2a3a4c7488e8f1d1a3a2c7448e871d0a3a0c7408e7f1cfa39e473b8e751ce639c47378e6d1cd639a47338e651cc6398472f8e5d1cb6396472b8e551ca639447278e4d1c9639247238e451c86390471f8e3d1c7638e471b8e351c6638c47178e2d1c5638a47138e25 else (if page < 4 then 0x1e7a3cec79c8f371e6a3ccc7988f2f1e5a3cac7948f1f1e3a3c6c78c8f171e2a3c4c7888f0f1e1a3c2c7848f071e0a3c0c7808eff1dfa3bec77c8ef71dea3bcc7788eef1dda3bac7748ee71dca3b8c7708edf1dba3b6c76c8ed71d923b0c7608ebf1d7a3aec75c8eb71d6a3acc7588eaf1d5a3aac7548ea7 else 0x1fc23f7c7ee8fdb1fb23f5c7ea8fd31fa23f3c7e68fcb1f7a3edc7da8fa91f4e3e947d18fa11f3e3e747cd8f991f2e3e547c98f8f1f1a3e2c7c48f871f0a3e0c7c08f7f1efa3dcc7b88f6f1eda3dac7b48f671eca3d8c7b08f5f1eba3d6c7ac8f571eaa3d4c7a88f4f1e9a3d2c7a48f471e8a3d0c7a08f3f))) else (if page < 7 then (if page < 6 then 0x224a447c88b910f220e4414832906320c2417c82e905b20b2415c82a905320a2413c826904b2092411c8229043208240fc81e903b207240dc81a9033206240bc816902b203a405c80a90132022403c806900b2012401c802900320023ffc7fe8ffb1ff23fdc7fa8ff31fe23fbc7f68feb1fd23f9c7f28fe3 else 0x27024df49bd937326de4d9c9b2935f26ba4d6c9a6934926824cdc999931926164c24983930325ae4b2c96492bd25624ab495392a5253e4a6c9449283250249f4936926524c6498492f924d248a48ec91c922d244a4844906920723ea47cc8ec91d7239e46a48d291a3233646648a8914d229644cc898912d) else (if page < 8 then 0x2a9e5524aa2953f2a46546ca88950b2a0a5404a7e94d3299e5334a6594a1293e5274a4b9489290a5204a3f947928ca5174a2b945528a65144a27944b2892510ca20943d286650c4a0f9419281a5024a02940327ee4fb49f293dd27b24f5c9e793cd27964f1c9dd93b727664eac9d493a3273e4e749c29383 else (if page < 9 then 0x2e6e5c5cb7996f12dd25b74b6696b92d5e5a84b4b96832cfe59d4b3596652cbe592cb1696292c42587cb0c960d2c0657fcaf695eb2bd25784aef95db2bae5754ae595c72b8a570cad895a92b4e568cad095932b225634ac595892b0a560cac0957d2af255dcab9956f2ad655a4ab3955b2ab2555caaa9551 else 0x233a462c8c49135225644a4890911d223644548869103220241b4835906920ce40a481390252046408480f901b20323f0c7df8fb91ef63de47bb8f751da23b34763986730b6615cc2a985330a2613cc22983930366064c0b980f2fa25f14bd797ad2f565ea4bce979b2f325e5cbca97792ede5da4bb0974d)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x2d4e5a94b4f96952d1e5a34b4596872d0a59f4b3796692caa5904b1795b72b3a5654ac3957b29de526ca49947727ce4ef49d7939b266a4c6c98092ff25ea4bc496d92cf259a49dc90c9209240648048ff91fd23f647dc8f691e923ca478c8f091df23ba476c8ea91d323a2472c8e191bf236e46cc8d891a7 else 0x224e43e487b90f121de43a487390e121be436c86c90d321a2433486590c5218642fc85e90b7216a42bc8568fc91f8e3f147e08fbb1e4e3c947918f211da63b3c7658ec52f0a5e04bb697652ec65d7cbae975b2eb25d44ba797492e865cf4b97972d2e4a5c84b8e97032df25bdcb7696e32db65b04b5696a9) else (if page < 13 then 0x251a49e49389259228a5ca4b9397232e0e5a74b4496772c3a5794ae695c128c250dca0793b1268648148d6973f2e125c14b0495bf2b4a5664ab895212a0e540ca7c94ed29c65384a6f94952922523ca009399272e4e549b1936126b24cf499c92f925be4b1495a92a925424a4493a91f9237645548a79137 else (if page < 14 then 0x24aa494c928924f2496490c920923f247a48d491792272446488490f921b242a484c8e691b9236a46bc8d5919f232e46548c99191231e461c8c29141227e44f489d91392246446488991111f663ec47d78fad1c0237fc6fe8dfb1bf26134c2598472db257c4a9d94c9298a505c96a92c3257e4aec95c92b7 else 0x27124e1c9bf937726ea4dc49b6935326a24d3c9a59347268a4cfc99d932f26524c9c992932326424c7c98e9317262a4c4c988930f261a4c1497e92fb25ee4bcc97792ed25d64ba497392e525c64b8496e92d925a24b1c96092b3255e4a8c94e9299252e4a54947928b250e4a1493d927324de499c92e9257))) else (if page < 18 then (if page < 16 then 0x2a1e53fca7d94f729e653c4a7594dd29b65364a6a94d12986528ca46948b290e520ca3d946728c6516ca2c943f287650e4a1a942d2852509ca1294232842506ca0a94132822502ca0393ff27fa4fec9fc93f527e64fc49f793eb27d24f7c9ed93d527a64f449e493c527864f049dc93b5274e4e949d0938b else (if page < 17 then 0x2cb65964b2b96532ca2593cb2696452c8658fcb1e963b2c7258d4b18962b2c4e5894b11961b2c1e581cb0296012bfa57e4afb95f52bde574cae895cf2b6a56ccad795ad2b56566cacb958f2afe55d4ab695652ac65584aaf955d2aa65534aa595472a865504a9e95392a6e54c4a97952d2a5654a4a8f951d else 0x30925e4cbc8978f2f1a5e2cbc497872f065dfcbbe977b2eee5dd4bb997712ed65d9cbab97552ea65d2cba397452e825ce4b98972b2e3e5c64b8a97132e1e5c34b8596ff2dfa5becb7396df2dae5b54b6896cb2d925b1cb6296bf2d7a5aecb5b96b52d625aacb51969b2d325a4cb48966d2cce598cb30965d)) else (if page < 19 then 0x22c645848af915d22b645648ab915321ea43cc87690eb21ca438c86e90d721aa433c86490c7218242ec85c90b3216242ac854909b2132425c84a8e7b1c2e36b4b8d96f52c8e579caee950928d2511c93595fb2a32543494992312d02549cc3196e12c16578ca9994d727c64e4c9aa932b25a64aac8de912f else (if page < 20 then 0x30be6174c2c9843308260fcc1e983b306a60ccc18982f305a60acc149827303e6044c05980530066004bff97fd2ff65fe4bfb97f52fe65fc4bf797ed2fd65fa4bf397e52fc65f84bef97dd2fb65f64bea97c92be65304a5f94bd29324d5c934922b231a45f48bd917922ee45c48b7916d22d645a48b39165 else 0x30d661a4c329861)))))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else (if page < 2 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504)) else (if page < 4 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else (if page < 5 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504))) else (if page < 9 then (if page < 7 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else (if page < 8 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504)) else (if page < 10 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else (if page < 11 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else (if page < 14 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504)) else (if page < 16 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else (if page < 17 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504))) else (if page < 21 then (if page < 19 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else (if page < 20 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504)) else (if page < 22 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else (if page < 23 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else (if page < 26 then 0x14105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504141050414105041410504 else 0xe003700d803500d003300c803100c002f00b802d00b002b00a802900a0027009802500900230088021008001f007801d007001b00680190060017005801500500130048011004000f003800d003000b002850414100090020007001800500100030008001000050414105041410504)) else (if page < 28 then 0xd483510d4034f01c407001bc06e01b406c01ac06a01a4068019c066141006501900630188061018005f017805d017005b01680590160057015805501500530148051014004f013849e013404c012c04a0124048011c0460114044010c042010404000fc50400f803d00f003b00e8039 else (if page < 29 then 0x2b00ab12800aa02a40a8029c0a602940a4028c0a202840a0027c09e027409c026c09a0264098025c0960254094024c0920244090023c08e023408c022c08a0224088021c0860214084020c082020408001fc07e01f407c1410504127c07b01e807901e007701d807501d007301c8353 else 0x3900e303880e103800df03780dd03700db03680d903600d703580d503500d303480d103405040b7c25f0b7825e0b740cf09742dc03380cd03300cb03280c903200c703180c503100c303080c103000bf02f80bd02f00bb02e80b902e00b702d80b502d00b302c80b102c00af02b80ad))) else (if page < 33 then (if page < 31 then 0x47011b098c262098426004681190460117045811504501130448111044010f043810d043010b0428109042010704181050410103040810104000ff03f80fd03f00fb03e80f903e00f703d80f50b8c2e20b842e003d00f303c80f103c00ef03b80ed03b00eb03a80e903a00e703980e5 else (if page < 32 then 0x53814d053014b05281490520147051814505101430508141050013f04f813d04f013b04e813904e013704d813504d02e80b9c2e609982e509941330b9026404c81310d5c3560d54354141013004bc12e04b412c04ac12a04a4128049c126049450404901230488121048011f047811d else 0x1410504141050414105041410504141027209c427009bc17905e017705d817505d017305c817105c016f05b816d05b016b05a816905a0167059816505901630588161058015f057815d057026e09b426c09ac26a09a415b09a026705681590560157055815505501530548151054014f)) else (if page < 34 then 0x141050414102fe0bf44b712d82fc0bec4b512d02fa0be44b312c82f80bdc4b10bd82f512c04af0bd02f312b82f20bc44ad12b02f00bbc4ab0bb82ed12a84a90bb02eb12a04a70ba82e912984a514105041410504141050412904a312884a114105041410504141050414105041410504 else (if page < 35 then 0x14104ca13244c8131c50414104c613144c4130c4c213044c012fc4be12f44bc12ec4ba12e430212e01850c04184060c504141033b14103600d7c35e0d7435c0c0027c0608181120018009ec27a0bfc17f0d6c27905f827809dc35a05f42760d6435805f0275141050405ec17a09d0273 else 0xa542940a4c3040a4818f063850414102911410290141028f0a3828d0a3028b0a2818d06302890a20287062c36d0a1850414105040a145040a104810c0c36c0a0c36b0a082810da83290da418a0a0018906205040da027f061c1860d9c3660d943640d8c4cb09f827d0d883611410504)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x141019e0e1433e0a683050e1033d0e0c19d12544cd0e0819c066c19a0664381141033c0e0037f0df837d0df01980dec50414101970de83790de03770658195141037614104900dd419413305040dd01930dcc3720dc45040dc0299141036f0db819214101911410298064032a0a5c296 else (if page < 38 then 0xa803a10e8030c0e7c29f0e7829e0e7439c0e6c39a0e643980e5c3960c2c3950a7439406ac345120c3930a7029b06a81a90e4830a0d103910d0c1a80d083410d003090e401a70e3c1a6120830806941a40e38307068c38d068838c0e2c38a12443060e2433f0e201a10e1c386068019f else 0xef41be06f45040ef03bb06f03ba06ec3b9141050406e81b90c4431006e01b706d830f13384850ee03b70ed81b50ed41b40ed03b30cac1b30ec830e0ec430d06c82a306c45040ec050412103af0eb83ad0eb03ab0ea83a90a881b00ea03a70e983a50e903a306bc1ae06b43a206b02a1)) else (if page < 40 then 0xf603d70f583d5074c3d40f4c3d20f441d20f403cf0a9c1d1121c5040f381d00f341cf07383cc0f2c3ca07341cc072c3c907283c80f1c3c614102a607243c507203c4071c32c0a9450407181c50f0c3c207103c1070c1c20a903140c4c312121850414105040f003bf0ef81c107001bf else (if page < 41 then 0x7a45040fb41e80aa05041410504141050414104970fb01e70fac32f14101e60fa83e907941e4078c1e2078450407801df125850407781dd0fa01dc0f9c3e60cb83e5076c1da14103e414103e30f883e10f803df07645040f781d80d183dd0f703db0cb41d70f681d60f641d50750315 else 0xff81f50ff431d0ff05040fec3fa0aac31c0fe450414105040c6c31a0c643f80fdc3f612203f507d03f407cc1f207c434814103470fcc4d213444d01410504141050414105041410504141050414105040fc81f007bc1ee0aa84cf07b43180aa43170c583f10fc01ec0fbc1eb0fb81ea))) else (if page < 45 then (if page < 43 then 0x105c20c0ab020b082841608243210820415081c2060814414104c412104441008102030808201103c20007fc40e10341fe10301fd102c40a07f04090d24408101c50412244061014404100c402123850407ec320100440007e8493141050414101f90ffc49207e04980c7c1f70c781f6 else (if page < 44 then 0x89842712504261094424134c34a108c22508902231268332122822208844990880504087c21e108842110803310874504087021b08683300c9050414105040ac041f1078219107441c106c218085c323085821514102af106832210642ae0850213106021208442100ab420f083820d else 0x8cc2b614105040cd023214105040ad444408c42b4110c230110844108bc44010fc43e10f42b310f043b10e843908b8504126c43810dc2b210d843510d0433141043214104310ac422d10c022c10bc42e10b422b08a833310b02291410504141050410ac228122c32510a8429089c428)) else (if page < 47 then (if page < 46 then 0x117045b11682c70b1849c08f423c14102c5141023b11645040b1048c116023a0b0c34b115c456141045514102391150453114845114102c2114044f1138238113444c141044b08dc2c111282c00afc2be11242360af4336112044708d42bc11184450aec2ba0ae43350ae02b708d048f else 0x11d847511d024411cc47211c4470090c2d911bc24211b82d80b5c2410b582d50b502d311b446c11ac2d20b4424011a82d011a44680b3c4670ca02ce141046608fc50414104650b342cc119033a0ce42cb0ce02ca118c2c9127446208f84611180504117c45e11743270cdc3260b20504) else (if page < 48 then 0x13a44e8139c4e613944e4138c4e213844e0137c4de13744dc136c4da13644d8135c4d614104d5141024f141050414104d4141024e14105041410504141050414105041410504093424c092c24a1410504141050414102490920247091824511f847d11f047b11e847911e02db11dc2da else 0x140c5020970501123450013fc4fe096c4fd09682590960257095834e0d3447f0d3025513f04fb13e84f913e025414104f713d84f513d04f313c84f113c0504141050413bc504094c252094450414104ee094050413b450414104ec13ac4ea))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 13 then (if page < 6 then (if page < 3 then (if page < 1 then (0xa204d00880361808c026007002000d00500121808c02600b003800d0050012680b402200db403a011006f402200d005cb015802c0072c03600b001d601b005800e5803c016003ac01e00b001ec01e00b001cb006802c00758034016003d8034016003f006802c00724052019004c900c804401348064022009920190048016900c802400b9008802400b24032009003d2019004801f2011004801e0c086023009802c00e004001e3809c00e0038e017003800e700b801c0071c01e007001ce00f003800ee00f003800e3802400e0039c012007001f802400e0038a025002800e2805400a0039402a005001c500680140072803400a003a803400a0038a009002800e50048014007a009002800e1c106007001c08084022009002800c004001c1808c02600383011802c00706013005800e0c046007001c1804c00e00383005801c00706023002800e0c026005001c1802c00a003830038014007318e2c5a54a0a,0xb040ad60a720a0e09e009b309870959092b08fe08d008a308770849081c07f007c507970769073c070e06e106b50687065a062e05ca059c056e0541051304e604ba048c045f0434040603d803ab037d0350032402f602c9029e026f020b01dc01ad017e014f012000f100c2009300640035002d0028002000190011000a00020000) else (if page < 2 then (0x20808403a0198403a019008e1010807c0330404201f00cc201f00c8046100f80740331f088c7813c03e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e0160075f00f806c01f7c03e01b00bfc036017007c7013803c010007403401400647013805c01e008003a01a00647013805c01e008003a0140067601f00e806e321118c016007002000c80580280089902c80e40333205900c802664072019004cc81640420199901c80840333202100c8026640b201900acc80e40320159900c80540133202100c8056640b201900bcc80e40320179900c805c0133202100c805e6403201700acc825c032017ae03700c805eb806402e007dc032017003d700f806402fb807c032017f806402e007aa03500c8056a806402a005d4032015002d500e806402ba8074032015e806402a005a6033009800e9806c026003a6017009800e9805402600388024006002000880380180088802400a002000880380180088802400a0030010004401c00c8802400a0030010004401c0088802400a00300100044018008c402200f004cf017807c01f3c03e011007de01f008803fe011007801fe011007802e1a103,0xdf20dc40d970d690d3b0d0e0ce10ccb0c670c030b9f0b3b0b0d0adf0ab30a4f09eb0987095a094408e008b108820853082407f507c6079707680739070a06db06ac067d064e061f05f005c2059405670539050c04e004b204840457042903fc03d003a203740346031802b4025001ec0188012400f700c9009b006e004200160000) else (0x13403a00f007003501900900293405a01d007803801a80c80493405a01d007803801a80c80293405a01d007803501900900293405a01d007803801a80900296a03d01c80d6d4166035019d980ec06e033b301d80d40676603701a80cfb01b80d4067c4082031008f101880a4023c4082031014c101880b4023c406202d014c101880b4053c406202f008f102080c405fc406202f014e202f0148046080c405e029c405e02d014cbc2232e05700f806002f015009801d2e05701b807c03001780a804d2e05701b807c03001780a801d2e05701b807c030017809801dbc05e027007cb4253c40da031016c101e80c405b2c05600f006002d01500900192c05601b007803001680a80492c05601b007803001680a80192c05601b007802d01500900192c05601b007803001680900192a05501a807402e0158088015ac07602f015f602f015802fb01780b405729083ca00d003801800a404c0240044a015003801800a404c0240044a015006801c00c00520260124a015006801c00c00520260044a015006801c00c00520240045480c4052025a901880a404f5202901380964c0a603300b8050027011001b380bc052027dc05e029013c9014806401a00b004a0220026501680a404ba80b4052025c6033011800f180ac046003c6027011800f18094046003c20410108067080840320118202100c80470808403a019,0xfdd0f790f150eb10e4d0de90dba0d8b0d5c0d2d0cfe0cd10ca30c750c470c190beb0bbd0b8f0b610b330b060ad80aab0a950a3109cd0969090508d708c1089308650801079d073906d50671060d05df05b20585056f050b04a7044303df037b034c031d02ee028a025c022f01cb019d01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0x65026812408b8c0a6043001d0426b41097d0425b41094d0423b40040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00e006140060020008203e01e00e004140060020008203e01e00c004140060020008203e01c00c004140060020008203c01c00c00418208102080e7f01b80bc03ffc07e03b00fff01f80ec06ffc08203f00fff02080fc05f0407e02f00fff02080fc06f0407e03700fff02080fc0770407e03b00fc101f80ec05f0407e03b01bc081f408203dfa03d01a8077e80f406a02dfa04101e8077e810407a02d8203d0168077e810407a0358203d01a8076080f406a02dfa03d01d80b7e80f4076035fa04101e80ee080f407601d8203d01d80b6080f40760359d84a7f81ec07e03b9d02e80f403e01e00ec06402af603b01980afc80e4052019f204101c8066080e4052019f203901a8067901a80a40330407203500cf901c80dc033c80dc0520198203901b8067901b80d40333709acdc25b3605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d807c03801b809802d6e07701b809e6a129,0xd2f0d010cd30cbd0ca70c910c7b0c650c010b9d0b390ad50a710a0d09a9097a094d091f08f108c3089508670839080b07dd07af07810753072406f606c8069a066c063e061005e205b405860558052a04fc04ce04a0048a045c03f803ca039c036e0340031202e502b70289025c022e020101eb01d50171010d00a9004500160000) else (if page < 5 then (0x1d40aa053022dd02a814c02bd40ba055029dd02a814c08bd40b2055029d902a814c08b740b2055029eb834c0ae053d506981540a75203901680ac0540298108025a6073029804f4c0b6053009e981cc0b6053d302b814c027a607302b814f4c0b6057029e981540a6013d303981540a7a605b02a814f4c0ae055029f10308144023c40a2049008e10288124023c40c2051024f10288134023c40c2051026d10268124023840a204d024f1028813c023840a204f008f1030814409f4409e049008f1028813c093840a204f024e1028813c09bc40de051027ef027811c01fbc0be04f023d3425b4c06601b00b805002681100194a06501a80b404e026012c0854a065016809c04c02581080154a06501a809c04c02581080154a06501a80b404c02581080154a06501a80b404e025810801549094d2019006802c014009204600452019006802c01400920440045180cc056027012008e04200351818c06602b013809004702151818c056027012008e04200351818c066027012008e04200351818c06602b012008e04200351818c06602b013808e0420034f024811c00f44032015009804802281080094406201900a804c0240114085440620150098048022810800944062019009804802281080094406201900a804802281080094406201900a804c02281080098a0650268117140ca049022e28134092045,0xfcd0f9f0f710f430f150ee70eb90e8b0e5c0e2d0dc90d9a0d6b0d3c0d0d0cde0caf0c800c510c220bf30bc50b970b690b3b0b0d0adf0ab10a830a550a2709f909cb099d096f0941091308e508b708a1083d07d90775071106ad0649063305cf056b050704a3043f03db0377031302e50281021d01b9015500f1008d005e002f0000) else (0xb101c80d4066032018c084022e3039818c047c606b031808f8c0e606b031f1819c0c6023e3039819c0c7c606b033818f8c0ca063011f181cc0ca063e303581940c7c6067032818ec214db08506c211fb08476c2119b08446c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083f817c09e01ffe06102f807f0817c09e01ffe06102f813eba145ae03700c005d02d015009801cae03700f805d02d015009801cfa06102e80770817409a01dfa06102e8137081740aa01df605b029806ed814c09601bf605b029812ef816c0a601bf605f02d814ef816c0a604bba05b029806fd81740b6053ba05b029812ef81740b6053f20590248067c81840b2019c20590248067c81640aa019b20550248067081640aa019f205902b8066c815c092019c205902b8067b815c0a6017ae053023805fb815c0a6047be057029805fb817c0ae053be057029811fb81640ae053b2057029811ef81640ae053ea0550298056a814c08a015,0xcc80c640c350c060bd70ba80b790b4a0b1b0aec0abd0a8e0a780a620a4c0a360a200a0a09a6094208de087a081607b207840756072806fa06e40680061c05ee05c0059205640536050804da04ac047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000)))) else (if page < 9 then (if page < 7 then (0x5c01e008003881b00d00500184081c40de069fe06f02780bff81bc0ce02fe206f02780bff81c40de02ffe071037813f881bc0d602ffe07103781aeda163b603b00f807003681a80c804cfa06d02680b76819409a02de206d02680b7e81c40da02dfa0710368137881b40ca02de206d03580b75818c09602bf606b03180afd81ac0c604bde06b03180af781ac0c604bf606f035818f681ac0c602bda06b031812fd81b40d6063de06d035818ed00e803c01c00d20660320122d00e803801a40cc06402400a3c81a4092029e206902480a7c81c40d2029f2071034812748194092029f206903280a7881a40ca049f207103481973818c08e027ee067031809fb819c0c6047de067031809f7819c0c6047ee06f033818f4819c0c6027d2067031811fb81a40ce063de069033818eca149b28506c80e403a01b00d006502200932818c08a025ea0650318097a81940c6045da0650318097681940c6045ea06d032818f481940c6025d20650318117a81a40ca063da069032818ec6153b1849ec6103,0xbff0b9b0b6c0b3e0b100ae20ab40a860a580a2a0a1409b009820954092608f808ca089c086e0840081207e407b60788075a072c06fe06d006a2063e05da05ac057e0550052204f404c60498046a043c040e03e003b203840356032802fa02cc029e02880272020e01e001b201840156012800fa00cc009e00700042002c00160000) else (if page < 8 then (0x2040fa071020c081f40f20418103e81e40c30207f0308106040fe071020c081fc0f20418103f81e40c30207f03e8106040fe07d03cdfc2f37f0b8dfc26f7e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfc0ee05f01fff03d817c07ffc0f607701fdf42f37d0b8df42c37d0a0df426b7d096df42537c07e02000fa07a03a01b00797c07e02000fa07a03a01700797c07e02000fa0740360170079fc0f606b01dff03e81ec077790b8de42c3790a4de42837909ade425b79094de423f7804001e40ec07403401600717807c02000f207603a01600717807c02000f207603401600717807c02000f20740340160071f207903b81d6ec0f603c01dc0e406602b00dbf81dc0ce037fe07903b80dff81e40ee057ba03d00f807803a81c80c8054f207503280d7e81e40ea035e606302980cfd81cc0c6053ee073031814fa81cc0c6053b88586e2141b884a6e2111b803c010007103701b00d0050b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030,0xd460d170ce80cb90c8a0c5b0c2c0bfd0bce0b9f0b890b730b5d0af90a950a3109cd0969093b090d08df08c908b3089d08870871085b084507e1077d071906eb06bd06a70691067b0665064f06390623060d05a9054504e1047d044e03ea03bc038e036002fc02ce02a002720244021601e801d201bc01a60190012c00c800640000) else (0xcd056824411b9a09d0488236b413a091046e6824411a085ad048823410b9a09d046822eb413a08d045e6824411a08b9d0488234117940aa04d023811808b0056582ac116083cb04d822c1075609b045820f2c11e08b041d5823c1160839b047822c1079608d045820eac11a08b041cd82341160838f046822c107900a8048022410c0840046482a4132089c904c824411352099048822724132089042d4826411208599048822410b92099044821ea4132089043cc8244112087c6053025811c088043801b1c14e087041e3825c10e083a704b821c1078e08f043820e9c11e087041cb823c10e083c7044821c1074e089043820e3c112087041e2829410a083c504a82141074a095042820f1411a085041d2823410a0839504682141078a089042820e94112085041c6822410a083c20510248114086042020e8c126083001d1822c10600393045820c00746087041800e4c10e083001c5821c106003a3042820c00726085041800e2c10a083001c38214106003810388184083020790308106040f2071020c081f40c2041,0xc5c0c2d0bfe0bcf0ba00b710b420b130ae40ab50a5f0a300a0109d209a309740945091608e708b808890833080407d507a607770748071906ea06bb068c0636060705d805a9057a054b051c04ed04be048f04600431040203d303a403750346031702e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 11 then (if page < 10 then (0xd904c82240337209904480676414209900cdc8284132019a104c8224033b209904a8066e413209500ccc8254112019a104c8254033b209904b8066e413209700ccc825c112019a104c825c0333209704a80675c16e09904beb826412e087b704c825c10fae09f04c825edc13e09904bcf826412e087d505a826412baa09904a8216d4132095042ea8274132095b504e826412b3a09904a82174c166093041e9826c126083d304b824c107a6095049820ec01400910470230110010d0050024411c08c0440043401600910470230110010d0058028012208e0460043401600a00488238110010d0058028012208c0440043bc19e0af047e8833c12208fb1057824411f9c09e048023c1140860076702b813c08f045021801d9e0af047821f3c13e08f043e782bc11e08bcf04f823c1179e09f048823ebc13e091047e7824411e087af048823c10f3e091047821f3c12208f045d7824411e08b9f048823c117da0cd05682377419a09d046e8833412208db1056824411b5809c04802341140840066602b01380900468228019980ac04e02341140840066602b013809004682100199a0ad04680373415a09d046e6827411a085,0xd940d650d360d070cd80ca90c7a0c4b0c1c0bed0bbe0b8f0b600b310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f08700841081207bc0766071006ba0664060e05df05b00581052b04d504a604770448041903ea03bb038c035d032e02ff02d002a102720243021401e5018f013900e3008d005e002f0000) else (0x3041720b1054f402e01600a90530290111700b005482981480880147402e01600a90530290051d00b005482981480880147402e01520a60520220051d00b805802a414c0880147402e01600a90520220051620a904480a7a41520a5014d48294112029f707382dc14f7e0b7057829f9815c0a8053828810c026e705b82a414f6e0a9053821f9c15e0a9053d782a414e087b705782a414f7a0b50568297a41ca0a9052d882b41520a5e405602a014a0a20420093901680a80528288108024e405a02b014a0a204200939416a0a9052f282b41520a5b505682a414bc60b3051820f8c1560a3041f1829c146083e3052828c107c20c1050826784142099048e08284132091e10508274133820a104e82668413a099048f0828413e099c1050827c1334209f04c82468413e09d04cdf028013e09a04b023803dbc0be050027c13409600f6f02f814009f04d023803dbc0be050027c12c08e00f6f02f813e09a04b023803dbe0bf04f807f701780a004e826812808cbc050027413409404600737014009d04d025011801cdc05e028013a09a04a0073701780a004e826811801cdc05e028013a09404600737413a08d00ed0827411a01dda04f0270136092045006b6817409c04d824811401ada05d0278136092045006aec13e09b045ed82ec13a09bbb04f8274137b00b8050026412c0940446c82e4132019,0xfb60f870f310edb0e850e2f0dd90d830d2d0cfe0ccf0ca00c710c420bec0bbd0b8e0b5f0b300b010ad20aa30a740a1e09c809720943091408e508b608870858082907fa07cb079c076d073e070f06e006b10682065305fd05a7055104fb04a50476042003ca0374031e02c802720243021401be0168011200e300b40085002f0000)) else (if page < 12 then (0xf605f02e016e0a604b00dbd817c0b7059029812c036f705b829c06fee0bf05b80dedc16609701bfb82dc1660a7f405e02e016a0b20520253d01780b805a82c8148034f405e02e016a0b204a00d3d01700b50590290128034f405e02d41640a404a00d3d416a0a501ade82d414a035b5059825406be40b605a02cc1440920197902e81680b30510248065e40ba05b02cc1440920195d82dc166033bb05a82cc0676e0b505980ceec16e0b5059f803001620ae05602a0061e00b105702b01500900187803001620ae0560240061e20c10588247c41620a9048f883041620a9c105882a4123e20b10568247c41820b1056e082c415a091f105882b4153620ad0548247041620ad054e082c415e091f105882bc153820b105782a7041620af056ff83bc17e0aff107782c415f7c0b005782a814c08e0177702f81600af055029805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177702f815e0aa053023805dde0af053823efc15e0ab047f602f01600ad0550290119780b005682a814808c0167602f01600ad0550290059d80b005682a814808c0167602f01600ad0550230059d80bc05682a814808c0167682b415608dbf05d82bc157d40ae05602ac14408a0157502e81580ab0510228055d40ba05702ac14408a0157582ec15e0abbb05682ac117d60af05682aebc15a0ab045dd82bc15a0ab,0x10040fae0f580f290efa0ecb0e9c0e460df00d9a0d440cee0cbf0c900c610c0b0bb50b5f0b300b010ad20aa30a4d09f709a109720943091408e508b608870858082907fa07cb079c076d073e070f06e006b1065b060505af0559050304ad047e044f03f903a3034d02f702a1024b021c01ed0197014100eb00bc008d005e002f0000) else (0x6a833418a045e506a832418b9a0c906281175419a0c9062f1834c18608380030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e016004080030417c0bc05c02800810006082f81780b00500102000c105e02e01600a00204041820b9020e082fc142041c105f82e4083fc0c005f82e816c09e01f7f030017e0ba057027807dfc0bf05d02d815c09e01f7f82fc15e09fff05f82dc13ffe0bf05b82befc16e0af04fff82fc17609fff05f82ec15ffe0bf05d82defc1760b704fdf82ec16e0afff06082fc16f820bf05b827f0417e0b7057ff830417e0bbc105f82ec13f820bf05d82bf0417e0bb05bfe830417a0adc105e82b413bfa0c105e82d70417a0b504ee082f416a0adfd05e82ec15b7a0bb0568277f41820bd05de082f417609dc105e82ec15b820bd05d82d6f81780bb05902a813403afa05f02f01760b205500ebe817c0bc05d82c813403afa05e02ec1640aa04d00ebe817c0bb05902a813403af905c82a4133f20c105c8267041720a904cfc82e416a099b905a82a4133820b905a8267e41720b704cdc82dc152099c105c82dc133720b705a8267d817c0b805b82c814c096be05c02dc1640a604b00dbd817c0b805b82c814c036f605f02e016e0b204b00dbd81700b7059029812c036,0xeab0e7c0e4d0e1e0def0dc00d690d130cbc0c650c0e0bb70b870b580b290ad30a7d0a2709f809c9099a096b093c090d08de08af08800851082207f307c4079507660737070806d906aa067b064c061d05ee05bf05900561053204dc0486043003da03840355032602f702c80299026a023b020c01dd01ae0158010200ac00560000))))) else (if page < 20 then (if page < 16 then (if page < 14 then (0xf306b834c0a7b60d7069814f541a6093029f983541a6053db06a834c0a7ae0d5069814fc01c00d10670330190050f0070034419c0cc0480143c01c00d10660320120050f10708344123e20d10648247841a20c9048f8834419a091d10668324123e20d10668327c41c20d1067f8834419e0c9e1068833c193a20cf0668247841a20cf066f0837c1a20cfee06f034019e0ca063023bb81bc0d0067832818c04eee068033c1940c6047013bf41da0dd066f083741a20cdec06e034019a0ca0620133701a00cd065031011804cec06e034019a0c40460133a81b40ce066032c18404ada06703301960c2045012ba819c0cc065830811404aea06d03301960c2045012ba81b40ce065830811404aeb067832c117b60cf065822f3c19a0cb045ed833c19a0cbf10748344193d00d8068032418c0c40447403601a00c90630310091d00d006483181880880247403601920c60620220091d00d8068032418c0880247403601a00c90620220091920c706282274419e0c9063f3035819c0c8063830810dcc0d6067032018e0c20236b03381900c7061021808dcc0ce064031c1840860237303581900c7061021808dcc0d6067031c18408602367832418e087d1066832418bc80d4066032018a0c20427203501980c80628308089a80cc06403141840840227203301900c50610210089c80d406403141840840227203501980c50610210089aa0c504281173418a085022f2833418a045,0x10a01071104210130fe40fb50f860f300eda0e840e550e260df70dc80d990d6a0d3b0d0c0cdd0cae0c7f0c500bfa0ba40b4e0b1f0af00a9a0a4409ee0998094208ec08960840081107e207b30784075506ff06a9065305fd05a70551052204f3049d044703f1039b034502ef02c00291023b01e5018f013900e3008d005e002f0000) else (if page < 15 then (0x7f83841be09fe106f833c13ffe0e106f833f841be0d704fff83841be0d7e106f835c19fc20df06d827f841be0db067fe03801ba0da06a03300b9f80dd06d035019809c02e7e837419a09ddd06a833413bfa0e106e8277841ba0cd04efe83841ba0cde106e835413bfa0e106e8357841ba0d5066fe83841ba0dbe106e836c19bf60db069826f6c1a60cb04dfd836c1a60cbdf06d834c137f60df06d834f7c1b60d3065ee836c1a609bfb06e836c1a7ba0db069832f7c1ba0db069fc8364192099f90708364133c20d90648267e41b20d504cec8354192099e106c8354133f20d906b8267641ae0c904cf083641ae099f606f03601ae0c604b015bdc1ae0d304beb834c18e097f706b834c18fbe0d7069825fdc1be0d7069ef835c1a60c7f706c835c1a7b20d7069831f7c1b20d7069fa03701b00d506202500a9ea0d50698257541a60c504afa83541a60c5dd06a834c12bea0dd06a834f741aa0d3062fa83641aa0d3d906a834c18bba0d906a834fc81b40d606a034c184092f3069824c0a7b60d3049814fcc1b60d3029eb834c126053,0xc830c540c250bf60bc70b980b690b3a0b0b0ab50a5f0a300a0109d209a309740945091608e708b80889085a082b07fc07cd079e076f0740071106e206b306840655062605f705c80599056a053b050c04b604870458042903fa03cb039c036d033e030f02b9028a025b022c01fd01ce019f01700141011200bc008d005e002f0000) else (0x7783ac1c60abef075838c197f60ef075838fb41d60e3055f683ac1c60cbfb07683ac1c7de0ed075838e020f907883a7e01e00e90730390190068f807803a41cc0e405401a3e41d20c9054f883a41920a9f907883a4153d20e506482a7c41d20e5054f883a41ca0c9e90738324153e20e907382a7c41d20e7064f3838c18e0a7f7073838c14fee0e7071831fbc1ce0e3053f7839c1c60c7f7077839c1c7d20e7071829fa41ce0e3063fb83a41ce0e3ef074839c1c7ca0e30628297d41ca0e3052fa83941c60c5ed072838c14bda0e50718317d41da0e5071f483941c60a5e9072838c18bea0e9072838fb41d20e5071f903a81cc0e40718308145e60e3051818fac1c60a3031f983ac1c6063e7071828c0c7e60e7071818fac1ce0e3031f2838c146063f3072838c0c7d60e5071818f9c1ca0e3031c001c20de06e03601a0060e106f03701b00d00500182000e106f03701b00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183f81c00df06d035813c05efe06f83681ac0ce04f017bfc1be0d704fef835c19e09fff06f835c19ffe0df06d827f7c1b60cf04fff837c1b60cf,0xd730d440d150ce60cb70c880c590c2a0bfa0ba40b4e0b1f0af00ac10a920a630a340a0509d609a709780949091a08eb08bc088d085e082f080007d107a207730744071506e606b706880659062a05fb05a505760547051804e904ba048b045c042d03fe03cf0378032202cb0274021d01c60170011a00eb00bc008d005e002f0000))) else (if page < 18 then (if page < 17 then (0x8083fc1e20c18083fc1f20c18083fc1f20e18083fc1fa0c18083fc1fa0e18003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f4001fa0fa07a03b01b807c8003f41f40f407602f00f90007e83e81e80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f90107f83f41f7f80fb07903a81b40ba03d7f83ec1d60bbff07e83ec1770007c83d81e80e806c02e2000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907a03a01b00b803c7f03e01ee0f207303580edfc0f807b83c81cc0b603b7c03dc1e40e606b02d80edf20f706b82dfe41ee0e705bff83e41ee0b7fc07c03d41e40e406a01d3f01ea0f20720350168074fd07c83d416bfa0f907a8397cc1c60d3059fd83cc1c60d3f7079838c1a7ea0f3071834e000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00384001e20ec07403401600708083fc1e20effe07803bc1d40e606701bbf81de0ea073033815c06eef075833c15fe20ef06782bffc1e20ef057f883bc1ce0aff1077839c19fe20ef07582bfc41de0eb067fe03c01da0ea07203300d9f80f007683a81c80ac0367803b41d40e406602b00d9fa0ed06682b7c41da0cd056fe83c41da0adfd07883b419bd60e306582afec1d60e3055fd83ac1c60cb,0x10b81088105810280ff80fc80f710f1a0ec30e6c0e150dbf0d680d110cba0c640c0d0bdd0b870b580b290ad20a7b0a2409ce0977092108cb08750846081707e80792073c070d06de06af06800651062205cb0575051e04c70470044003ea039403650336030702d802a9027a024b01f5019f0149011a00eb00bc008d005e002f0000) else (0x1c706371c08dc5062714089c1060704081bb05d6ec075b705b6dc06db505a6d4069b30596cc065ad0566b4059a90546a40519f04f67c03d9d04e67403901040ff81fff40fbf607bf703bfa81d7c40e3de06fed036f481a7940cbc2061df02fee8177540aba2051cd026e5812efc07f7a03db1018d780beac0574e027a5012d080866c037220118f007c68036240130107f03f01f00e00600202020fe07c03c01c00c00404041f80f807803801800808083c41c20c18083e41c20c18083e41e20c18083e41e20e18083f41c20c18083f41e20e18083f41f20e18083f41f20f1,0x6f506df06c906b3069d06870671065b0645062f0619060305ed05d705c105ab0595057f05690553053d0527051104fb04e604d104bc04a70492047d04680453043e0429041403ff03ea03d503c003ab03960381036c03570342032d0318030302ee02d902c402af029a0285022e01d701800150012000f000c00090006000300000)) else (if page < 19 then (0x7c831c18a0790238117e418a0c103c8114083f20c105d81e408203bf906282d40f204501ae2830416a04502080d7041760b502080ec06bf20b705a81e406e035cf05b82d409e03701ae082dc16a04101b80d6ec16e0b501d80dc06b9e0c5056813c08a02df906082b40f2041016e4830415a04902080b7141760ad02280ec05b8a0b5056811406a02dc105a82b4082035016db82d415a03701a80b7041660ad02080cc05bf20c505481e408a029cf06282a409e045014e3831415204702280a7e41820a903c8104053920c10548124082029c506082a408a041014e082ec15204101d80a7e416e0a903c80dc053f20b505481e406a029c705a82a408e035014e282d415204501a80a70416a0a902080d40536e0b505480dc06a029c105982a4082033014fc82b415207901680a72415a0a902480b40538a0ad054811405a029c105682a408202d014da82b415203501680a6cc15a0a901980b40539e0c504f813c08a01fc7062827c08e04500fe2830413e045020807f1416a09f02280d403f8a0ad04f811405a01fc5054827c08a02900ffc830413a0790208076dc16a09d01b80d403b820b304e810406601dc1054827408202900ed682a413a02d0148076a413e09d014807c03bce0e307143801b40d606a0339c40e086e835819ce006ef881b60da86a3881c00d906b7f01c80e206d03641a9e2070036419e0cef103801ba0da06b035019cfc83e3f2078e7833b9e04ee4832392048,0x10bb107210290fe00f970f4e0f050ebc0e730e2a0de10d980d4f0d060cbd0c740c2b0be20b990b500b070abe0a750a2c09e3099a0951090808bf0876082d07e4079b0752070906c00677062e05e5059c0553050a04c10478042f03e6039d0354030b02c20279021501d801c201920162011800db0084006e00580042002c00160000) else (0x7002b813806001700730015c09c02000b8039e60a804e00a0039900a804e012005001cba051827007401cb604f027006c01e00e57027813802e00f00728c13c09c00f0073e019009303c0122d012607301a56027812602c00f7f03f012007e03e0043f01e609003e0043f81e009003f01c0021fc0e004801f80c0010fc07002400f80600087c03801200780300043cc1c00900300043c01c00900380180021e60c80480120021c00c80480180090010fc05d02400f803a0087982e812003a0087802e812007001d00438017409003000e80219c0ba0480138074010cc05d024009803a0086402e812004801d00430017409002000e8021f80b604801f006c010f305b024006c010f005b02400e00360087002d812006001b00433816c09002700d8021980b6048013006c010c805b02400900360086002d812004001b0043f016809003e00d0021e00b404801c0068010e005a02400c00340086702d012004e01a00433016809002600d0021900b40480120068010c005a02400800340087982b812002e0085d02b812003a0170042d815c09001b00b8021680ae04800d005c010ae056024005c02c0085d02a012003a0140042d815009001b00a0021680a804800d0050010ae054024005c0280085602a012002c01400438013c09003000780215c09e04800b803c010a804f024005001e0087f027012007e00e0043e013809003c0070021e009c04801c0038010e004e02400c001c00864027012004800e0043001380900200070021f20cf06281e409e045,0x1197114e110510c9108010440ffb0fb20f760f3a0f0b0ecf0e860e4a0e010db80d6f0d260cea0ca10c650c1c0bd30b970b4e0b050abc0a730a2a09e10998095c091308ca0881083807ef07a6075d071406cb0682063905f005a7056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 23 then (if page < 21 then (0xb605602a006c02c0145a02b015003401600a2b81580a801700b0051fc0f805181f80f1f80f805181f00f1fc0f005181f80e1f00f005181e00e1fc0e005181f80c1fc0ce05181f809de00ce05181c009dc00ce051818009dfc0cc05181f8099f80cc05181f0099e00cc05181c0099fc0c805181f8091f80c805181f0091f00c805181e00919c0c80518138091fc0ba05181f8075fc0b605181f806df80b605181f006de00b605181c006d740b605180e806df00b405181e0069900b405181200696c0b405180d8069fc0ae05181f805de00ae05181c005d9c0ae051813805d980ae051813005d900ae051812005d740ac05180e8059f00a805181e0051980a805181300515c0a805180b8051fc0fc04f01f80f801efe07002780fc06000f79838013c06000f79833013c04c00f79832013c04800f7e02e813c07c01d007bcc16809e01a007b8015c09e03000b803d6c0ae04f00d805c01eb4057027806802e00f7982b013c02c00f7f028c13c07e00f78028c13c07000f70028c13c06000f67028c13c04e00f5b028c13c03600f57028c13c02e00f7c03801380780300073cc1c009c0300073cc19809c0260073c019809c0380130039f00c804e01e009001cf3064027009001cf006402700e004800e70032013806002400738018009c0300100039980c004e013008001cf305b027006c01cf305a027006801c,0xfd00f870f3e0ef50eb90e7d0e410e050dc90d8d0d510d150cd90c9d0c610c250be90bad0b710b350af90abd0a810a450a0909cd09910955091908dd08a10865082907ed07b10775072c06e306a7066b062f05e605aa0561051804cf04930457041b03df03a30367032b02e202a6026a022101d8019c0153010a00c10078003c0000) else (if page < 22 then (0x67030017404e02000ebe01e00b603c01c006df00e005b01e00c0036f307002d80c0036f007002d80e006001b70033816c06002700dbcc1980b602600db381980b6027013006df00c805b01e0090036f306402d8090036f006402d80e004801b67032016c04e02400dbcc1800b602000dbc01800b6038010006d9c0c005b0138080036f305d02d8074036fc07802d00f807001a7c03c016807803800d3f01c00b403e0180069e00e005a01c00c0034f306602d0098034fe06402d00fc04801a79832016804801a78032016807002400d3381900b40270120069e00c005a01c0080034ce06002d009c04001a7802e816807001d00d3f81c00ae03f018005de60e0057018005de60cc057013005de60c8057012005de00c805701c009002efc05d02b80f803a0177982e815c03a0177982d815c0360176402d815c04801b00bbc01680ae03800d005d900b4057012006802ef307002b00c002cf306602b009802cf306402b009002ce006402b00c00480167f02e815807e01d00b32016c0ac02400d8059900b4056012006802cf306602a0098028f306402a0090028f005d02a00e003a0147002e815006001d00a3301740a802600e8051900ba0540120074028f005b02a00e00360147002d815006001b00a33816c0a802700d8051980b6054013006c028c805b02a00900360147802d015007001a00a3801680a803000d00519c0b40540138068028c805a02a00900340147f02b815007e01700a38015c0a803000b8051980ae054013005c028,0x1163111a10d11088104c10030fba0f7e0f350eec0eb00e670e1e0de20d990d500d140ccb0c820c390bf00bb40b6b0b2f0ae60a9d0a540a0b09c20979093d090108c5087c083307f707bb0772072906e006a40668062c05e3059a0551050804cc0490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x8203fb125c101feff83e7123ff83e9fa07a6245fa07abea0efc47fea0f07c01d588f77a1b288c77a1b3c600b00186cc353d906a3a90cf444fa80cec44fa80cf626053009b3c19388973a193c480a40126002edbf85d2217bf05ce217bf05d37d085efa173c2c09600b5d82d710add42d7ba05a6215ba05ab730856e6169c2809400a5ac2c1107da82bf107da82c1b4857f600aac41b5f0836be155c1808c006554209820110008f807001e00e6060f307003300c004cf807983200f0048f307003200c0048e006401cc0c0048f806703200f004e02479833018004c0207983201800480207c038017407803000ebcc1c00ba03000ebc01c00ba0380180075e60cc05d0130075fc0c805d01f809003af806402e80f004801d79832017404801d78032017407002400eb801900ba0300120075e60c005d0100075e00c005d01c008003a,0xa1409ef09d709b3099c09780961093d0926090208de08c708a3088c08750851082d081607f207ce07b70793077c07580734071d070606ef06cb06a70690066c0655063e0627060305df05bb05a4058d05690552053b0517050004dc04a00464042803ec03b00367032b02ef02a6026a022101e5019c0153011700ce008500490000))) else (if page < 25 then (if page < 24 then (0x4ec26b89de76136674134c4ef3b03d80ed3609862759b04c59ac4c39a44bd13acd225fce80f403a4c425789be6212c65e129c4df2f09532c093626d96049d94c491136ca6249c9c24389a64e12264411d64311ce4211c64111be4011b63f11ae3e11a63a117c4bf1d08c31c88ba25f8e445f8e045b12fc7022ec6e22c897e37116e36115c4bf1b08b31a88af1a08ab18089625d8c044d89843712cc4c21cc38212c36211c34210c3220fc3020ec2e20dc2c20cc2420789461210461110344a308881f08081625184040d83c409128c1e205c1c20389460e10260d10144a306880f060806251830405,0x743071e070606e106bd0698068006680643062b060705e205ca05a5058d05680550052b051304ee04d604be04a6048e0476045e0446042e040903f103cc03b4038f03770352033a031502fd02e502cd02a80290026b0253023b0223020b01f301db01c301ab0186016e01490131010c00f400cf00b70092007a0055003d00180000) else (0x1ca8e2f3303980cdbb0dae25bdd86d99681b405adb06c312bed8362ed6361cac0d602b6c43578957611abe5406a01533b19844879d0cbe243ce465d121e7032d890f371964487210308085960c8b730b6e223b6c5a3b54597b4858f10eda22c7d962c1d942c0d922bfd902bed8e2bdd822b6884ec015ac427600adb5f8ad2213afc56baf8567109d7c2b4d7a109d7a2b3c2409200956c2ab8846b5155eb4154c423598aa7558a8220baa853f105d542a0d52105d5229fc1408a005540295881e9f081e9f14ae06043001a9508160404200128ad1427f8a068a14068008002028013ac4f74009db3f89d227b9fc4eb9e81f407a,0x795077d07590734071c06f806d306bb06a3067f065a0642061e05f905d405af058a056505410529050404ec04d404af0497047f0467044f0437041f03fa03d503bd03980380035b0343032b031302ef02ca02b2028d02750250022b021301fb01e301bf019a0182016a0146012e010a00ff00da00c2009e00790061003c00240000)) else (if page < 26 then (0x15069fb069cc1a3ec1a76f4a7a4bd034ed25582099a494e08266525182099b40520250013365eaab041d17a6ac10725e8ab041d96aaac10745a9ab041c96a2ac107654a2a495020ee2d61e063a8b507818e62d21e063b8b586818ea2d41a06398b486818ec2941490a031dbdabfc0a74f69ff029cbda3fc0a76f6afd029d3da7f40a72f68fd029d7d27e91f4053b4155880669053620199414588066b013808c000cd95aacc0074569b3001c95a2cc0075549aa455000fd4fa83c989ffd41e567e07f01fbca1dfc4fbe50f03e48efa27df2477f9f01f807cf0076b13cf803b6f7e3b489e7be1da67807c01e3b61d5c4e7db0eb33903c80e5d60e86271eb0745eac743e8872f135f44398f42397f4039589afa01cb66a07501ab981c6c4cfcb0e2e267,0x91108eb08c50892086c0846082007ed07c707a1077b0755072f070906d606b0068a0664063e061805f205bf05990573054d0527050104db04a80482045c0436040303dd03b70391035e0353032e031602f202cd02b5029002780254022f021701f201da01b601910179015501300118010000db00c300ab0086006e004a00250000) else (0x5c9ac2c1c7526a0b071cc9a42c1c7714a8a4c5038ee0d5f60d3,0xcb00a5007f005900260000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1669 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<6785 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<6785 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<6785 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<6785 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<6785 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<6785 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<6785 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<6785 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<6785 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<6785 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<6785 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<6785 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<6785 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<6785 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<6785 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<6785 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<6785 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<6785 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<6785 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<6785 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<6785 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<6785 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<6785 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<6785 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<6785 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<6785 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 5, refAt (1664+i.val)<6785 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1669) : refAt i<6785 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_13 : i<832
  · by_cases he0_6 : i<384
    · by_cases he0_3 : i<192
      · by_cases he0_1 : i<64
        · have h := seedPg0 ⟨i-0,by omega⟩
          rw [show 0+(i-0)=i by omega] at h
          exact h
        · by_cases he1_2 : i<128
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
      · by_cases he3_4 : i<256
        · have h := seedPg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
        · by_cases he4_5 : i<320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
    · by_cases he6_9 : i<576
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
  · by_cases he13_20 : i<1280
    · by_cases he13_16 : i<1024
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
    · by_cases he20_23 : i<1472
      · by_cases he20_21 : i<1344
        · have h := seedPg20 ⟨i-1280,by omega⟩
          rw [show 1280+(i-1280)=i by omega] at h
          exact h
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases he23_25 : i<1600
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6785, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1669) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6785, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1669
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30005815021ee7000f029f43dc6001e053c87b7c003c0a750f6d8007814e21ed7000f029b43da6001e053487b3c003c0a650f658007814c21ec7000f029743d86001e052c87afc003c0a050f5d8007800340a010f5b80078003409fd0f5980078003409f90f5780078003409f50f5580078003409f10f5380078003409ed0f5180078003409e90f4f80078003409e50f4d80078003409e10f4b80078003409dd0f4980078003409d90f4780078003409d50f4580078003409d10f4380078003409cd0f4180078003409c90f3f80078138a1e7b000f027043cee001e04de879cc003c09b90f3780078136a1e6b000f026c43cce001e04d68798c003c09a90f2f80078134a1e5b000f026843cae001e04ce8794c003c09990f2780018001c09950f2580018001c09910f2380018001c098d0f2180018001c09890f1f8001811aa1e3b0003023443c6e00060466878cc000c08c90f1780018118a1e2b0003023043c4e0006045e8788c000c08b90f0f80018116a1e1b0003022c43c2e001e04548784c003c08a50f078007811421e0b000f022743c0e001e044c8780c003c08950eff8007811221dfb000f022343bee001e0444877cc000c08810ef78001810fa1deb0003021e43bce0006043a8778c000c08710eef8001810da1ddb0003021a43bae000604328774c000c08610ee78001810ba1dcb0003021643b8e0006042a8770c000c08510edf80018109a1dbb0003021243b6e00060422876cc000c08410ed780018107a1dab0003020e43b4e00060001020d43b4600060001020c43b3e00060001020b43b3600060001020a43b2e00060001020943b2600060001020843b1e00060001020743b1600060001020643b0e00060001020543b0600060001020443afe0012000501cb43af60012000501ca43aee0012000501c943ae60012000501c843ade0012035a875ac002406b10eb3800480d5a1d63000901aa43abe001203528756c002406a10eab800480d3a1d53000901a643a9e0012034a8752c002406910ea3800480cca1d430009019843a7e0012032e874ec002406590e9b800480caa1d330009019443a5e00120326874ac002406490e93800480c8a1d230009019043a3e001203188746c0024062d0e8b800480c521d130009018943a1e001203108742c0024061d0e83800480c321d0300090185439fe00120308873ec0024060d0e7b80048377c05fd0e7980048002c05f90e7780048002c05f50e7580048002c05f10e7380048002c05ed0e7180048002c05e90e6f80048002c05e50e6d80048002c05e10e6b80048002c05dd0e6980048002c05d90e6780048002c05d50e65800280aea1cc70005015c43986000a02b6872fc001405690e5d800280aca1cb70005015843966000a02ae872bc001405590e55800280aaa1ca70005015443946001a02a68727c003405490e4d800680a8a1c97000d015043926001a029e8723c003405390e45800680a6a1c87000d014c43906001a0296871fc001405290e3d800280a4a1c7700050148438e6000a028e871bc001405190e35800280a2a1c6700050144438c6000a02868717c001405090e2d800280a0a1c5700050140438a6000a027e8713c001404f90e258002809ea1c470005013c43886000a0276870fc001404e90e1d8002809ca1c3700050003809c21c3300050003809ba1c2f000506ef809b21c2b00050003809aa1c2700050003809a21c23000500038099a1c1f00050003809921c1b000500038098a1c1700050003809821c13000500038097a1c0f00050003809721c0b000500038096a1c0700050003809621c030ddf0117437fe1bbe022c86fec377c04550dfb86ef808a21bf30ddf0113437de1bbe021e86fac377c04390df386ef8086a1be30ddf010c437be1bbe021686f6c377c04290deb86ef808421bd30ddf01074379e1bbe020c86f2c377c04150de386ef808221bc30ddf01034377e000a00090000807f21bbb000d00d14376e001a01a086ecc0034033d0dd78006806721bab000d00cd4374e001a019886e8c0034032d0dcf8006806521b9b000d00c94372e001a019086e4c00040012010e86e3c00040012010c86e2c00040012010a86e1c00040012010886e0c0034020d0dbf8006804121b7b000d0081436ee001a010086dcc003401fd0db78006803f21b6b000d007d436ce001a00f886d8c003401ed0daf8006803d21b5b000d006c436ae001a000f006b436a6001a000f006a4369e001a000f006943696001a000f00684368e001a000f006743686001a000f00664367e001a000f006543676001a000f00644366e001a000f006343666001a000f00624365e001a000f006143656001a000f00604364e001a000f005f43646001a000f005e4363e001a000f005d43636001a000f005c4362e001a00b686c4c003401690d878006802ca1b0b000d00584360e001a00ae86c0c003401590d7f8006802aa1afb000d0054435ee001a00a686bcc003401490d7780068028a1aeb000d0050435ce00020005004f435c600020005004e435be00020005004d435b600020005004c435ae0002007286b4c000400e10d678000801ba1acb000100364358e0002006a86b0c000400d10d5f80008019a1abb000100324356e0002006286acc000400c10d5780068017a1aab000d002e4354e001a005a86a8c003400b10d4f80068015a1a9b000d002a4352e001a005286a4c003400a10d4780068013a1a8b000100254350e0002004886a0c0004008d0d3f8000801121a7b00010021434ee00020040869cc0004007d0d378000800f21a6b0001001d434ce000200388698c0004006d0d2f8000800d21a5b00010019434ae000200308694c0004005d0d278000800b21a4b000100154348e000200288690c000400060026868fc000400490d1d80008000c00450d1b80008000c00410d1980008000c003d0d1780008000c00390d1580008000c00350d1380008000c00310d1180008000c002d0d0f80008000c00290d0d80008000c00250d0b80008000c0021) (ReplayFast.packedGroup 3 0x70287e0c001c000a070087dfc001c000a06fe87dec001c000a06fc87ddc001c000a06fa87dcc001c000a06f887dbc001c000a06f687dac001c000a06f487d9c3e440d890fb187c881b0a1f5f0f91036043eb61f2206be87d5c3e440d790fa987c881a821f4f0f91034f43e961f22069c87d1c3e440d350fa187c881a621f3f0f91034b43e761f22069087cdc3e440d1d0f9987c881a321f2f0f91034543e561f22068887c9c3e440d0d0f9180038002c0006067687c7c003c0c390f8d80078186a1f17000f030c43e26001e061687c3c003c0c290f8580078184a1f07000f030843e06001e060e87bfc003c0c190f7d80078182a1ef7000300058151a1ef300030005815121eef000300058150a1eeb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7038a43f4e000e071287e8c001c0e210fcf800381c3a1f9b0007038643f2e000e070a87e4c001c1f22070887e3c001c000a070687e2c001c000a070487e1c001c000a) (ReplayFast.packedGroup 0 0xfdf800381c821fbb0007038f43f6e000e071a87ecc001c0e310fd7800381c5a1fab))))
def a0 : List (Nat × Nat) := [(1669,0xe005), (1670,0x16005), (1671,0x26005), (1672,0x46005), (1673,0x16007), (1674,0x26007), (1675,0x46007), (1676,0x2600b), (1677,0x4600b), (1678,0x46013), (1679,0x408084022009002800c004), (1680,0x10e007), (1681,0x34012005), (1682,0x94012005), (1683,0x114012005), (1684,0x5401a005), (1685,0x9401a005), (1686,0x11401a005), (1687,0x9402a005), (1688,0x11402a005), (1689,0x11404a005), (1690,0x3c012007), (1691,0x9c012007), (1692,0x11c012007), (1693,0x5c01e007), (1694,0x9c01e007), (1695,0x11c01e007), (1696,0x9c02e007), (1697,0x11c02e007), (1698,0x11c04e007), (1699,0x44012007), (1700,0xa4012007), (1701,0x124012007), (1702,0x44012005), (1703,0xa4012005), (1704,0x124012005), (1705,0xa4022009), (1706,0x124022009), (1707,0x124052009), (1708,0x3c01a00b), (1709,0x6c01a00b), (1710,0xac01a00b), (1711,0x12c01a00b), (1712,0x6c01e00b), (1713,0xac01e00b), (1714,0x12c01e00b), (1715,0xac03600b), (1716,0x12c03600b), (1717,0x12c05600b), (1718,0x2a013), (1719,0x2e013), (1720,0x36013), (1721,0x66013), (1722,0x7402a005), (1723,0xd403a015), (1724,0x15403a015), (1725,0xd402a005), (1726,0x15402a005), (1727,0x15406a015), (1728,0x7c02e007), (1729,0xdc03e017), (1730,0x15c03e017), (1731,0xdc02e007), (1732,0x15c02e007), (1733,0x15c06e017), (1734,0x12e017), (1735,0x2e015), (1736,0x42017), (1737,0x2e009), (1738,0x72017), (1739,0xb2017), (1740,0x42015), (1741,0x2a009), (1742,0x72015), (1743,0xb2015), (1744,0x42009), (1745,0x72021), (1746,0xb2021), (1747,0x72009), (1748,0xb2009), (1749,0xb2039), (1750,0x4600b00380100058028008), (1751,0x8403e01d), (1752,0x8403e011), (1753,0x10404201f), (1754,0x18404201f), (1755,0x8403a011), (1756,0x10404201d), (1757,0x18404201d), (1758,0x104042011), (1759,0x184042011), (1760,0x184082021), (1761,0x4a023), (1762,0x4e023), (1763,0x56023), (1764,0x66023), (1765,0xe406e035), (1766,0x104072037), (1767,0xe406e029), (1768,0x1e4072037), (1769,0x104072035), (1770,0xe406a029), (1771,0x1e4072035), (1772,0x104072029), (1773,0x1e4082039), (1774,0x1e4072029), (1775,0x43), (1776,0x51018806402a013008a004), (1777,0x51018806402a012008a004), (1778,0x510188064026012008a004), (1779,0x510188054026012008a004), (1780,0x51018806402a0130090045), (1781,0x5100c8054026012008a004), (1782,0x51818c06602b013808e006), (1783,0x51818c06602b012008e006), (1784,0x51818c066027012008e006), (1785,0x51818c056027012008e006), (1786,0x51818c06602b0138090047), (1787,0x5180cc056027012008e006), (1788,0x52819406a02d013809600a), (1789,0x52819406a02d013009600a), (1790,0x52819406a027013009600a), (1791,0x52819405a027013009600a), (1792,0x52819406a02d013809804b), (1793,0xae055), (1794,0xb6055), (1795,0xe6055), (1796,0xaa013), (1797,0xb6057), (1798,0xe6057), (1799,0xae013), (1800,0xe605b), (1801,0xb6013), (1802,0xe6013), (1803,0x2a407202d01580a8012), (1804,0x1aa055), (1805,0x1ae057), (1806,0x1740b2055), (1807,0x1640aa045), (1808,0x1d40b2055), (1809,0x1740aa045), (1810,0x1d40ba055), (1811,0x1740aa015), (1812,0x1d40aa045), (1813,0x15408a015), (1814,0x1d40aa015), (1815,0x17c0b2057), (1816,0x1640ae047), (1817,0x1dc0b2057), (1818,0x17c0ae047), (1819,0x1dc0be057), (1820,0x17c0ae017), (1821,0x1dc0ae047), (1822,0x15c08e017), (1823,0x1dc0ae017), (1824,0x1840b2057), (1825,0x1640ae049), (1826,0x1e40b2057), (1827,0x1840b2055), (1828,0x1640aa049), (1829,0x1e40b2055), (1830,0x1840b2049), (1831,0x1e40c2059), (1832,0x1e40b2049), (1833,0x17c0ba05b), (1834,0x1740b604b), (1835,0x1ec0ba05b), (1836,0x1740b601b), (1837,0x17c0b604b), (1838,0x1ec0be05b), (1839,0x17c0b601b), (1840,0x1ec0b604b), (1841,0x16c09601b), (1842,0x1ec0b601b), (1843,0xce065), (1844,0xd6065), (1845,0xe6065), (1846,0xca023), (1847,0xd6067), (1848,0xe6067), (1849,0xce023), (1850,0xe606b), (1851,0xd6023), (1852,0xe6023), (1853,0x2c407203501980c8022), (1854,0x1b40d2065), (1855,0x1d40d2065), (1856,0x1a40ca045), (1857,0x1a40ca025), (1858,0x1d40da065), (1859,0x1b40ca045), (1860,0x1b40ca025), (1861,0x1d40ca045), (1862,0x1d40ca025), (1863,0x19408a025), (1864,0x1bc0d2067), (1865,0x1dc0d2067), (1866,0x1a40ce047), (1867,0x1a40ce027), (1868,0x1dc0de067), (1869,0x1bc0ce047), (1870,0x1bc0ce027), (1871,0x1dc0ce047), (1872,0x1dc0ce027), (1873,0x19c08e027), (1874,0x1bc0da06b), (1875,0x1ec0da06b), (1876,0x1b40d604b), (1877,0x1b40d602b), (1878,0x1ec0de06b), (1879,0x1bc0d604b), (1880,0x1bc0d602b), (1881,0x1ec0d604b), (1882,0x1ec0d602b), (1883,0x1ac09602b), (1884,0xea073), (1885,0xee073), (1886,0xf6073), (1887,0xe6033), (1888,0x10e085), (1889,0x116085), (1890,0x126085), (1891,0x146085), (1892,0x116087), (1893,0x126087), (1894,0x146087), (1895,0x12608b), (1896,0x14608b), (1897,0x146093), (1898,0x1840a2049022810c084), (1899,0x234112085), (1900,0x294112085), (1901,0x314112085), (1902,0x25411a085), (1903,0x29411a085), (1904,0x31411a085), (1905,0x29412a085), (1906,0x31412a085), (1907,0x31414a085), (1908,0x23c112087), (1909,0x29c112087), (1910,0x31c112087), (1911,0x25c11e087), (1912,0x29c11e087), (1913,0x31c11e087), (1914,0x29c12e087), (1915,0x31c12e087), (1916,0x31c14e087), (1917,0x244112087), (1918,0x2a4112087), (1919,0x324112087), (1920,0x244112085), (1921,0x2a4112085), (1922,0x324112085), (1923,0x2a4122089), (1924,0x324122089), (1925,0x324152089), (1926,0x23c11a08b), (1927,0x26c11a08b), (1928,0x2ac11a08b), (1929,0x32c11a08b), (1930,0x26c11e08b), (1931,0x2ac11e08b), (1932,0x32c11e08b), (1933,0x2ac13608b), (1934,0x32c13608b), (1935,0x32c15608b), (1936,0x12a093), (1937,0x12e093), (1938,0x136093), (1939,0x166093), (1940,0x27412a085), (1941,0x2d413a095), (1942,0x35413a095), (1943,0x2d412a085), (1944,0x35412a085), (1945,0x35416a095), (1946,0x27c12e087), (1947,0x2dc13e097), (1948,0x35c13e097), (1949,0x2dc12e087), (1950,0x35c12e087), (1951,0x35c16e097), (1952,0x12e095), (1953,0x142097), (1954,0x12e089), (1955,0x172097), (1956,0x1b2097), (1957,0x142095), (1958,0x12a089), (1959,0x172095), (1960,0x1b2095), (1961,0x142089), (1962,0x1720a1), (1963,0x1b20a1), (1964,0x172089), (1965,0x1b2089), (1966,0x1b20b9), (1967,0x1b00b80500258128088), (1968,0x28413e09d), (1969,0x28413e091), (1970,0x30414209f), (1971,0x38414209f), (1972,0x28413a091), (1973,0x30414209d), (1974,0x38414209d), (1975,0x304142091), (1976,0x384142091), (1977,0x3841820a1), (1978,0x14a0a3), (1979,0x14e0a3), (1980,0x1560a3), (1981,0x1660a3), (1982,0x2e416e0b5), (1983,0x3041720b7), (1984,0x2e416e0a9), (1985,0x3e41720b7), (1986,0x3041720b5), (1987,0x2e416a0a9), (1988,0x3e41720b5), (1989,0x3041720a9), (1990,0x3e41820b9), (1991,0x3e41720a9), (1992,0xc3), (1993,0x1c80d40660314108044), (1994,0x1c80d40640314108044), (1995,0x1c80cc0640314108044), (1996,0x1a80cc0640314108044), (1997,0x1c80d4066032018a044), (1998,0x1c80d4066032018a084), (1999,0x1cc0d6067031c10c046), (2000,0x1cc0d6064031c10c046), (2001,0x1cc0ce064031c10c046), (2002,0x1ac0ce064031c10c046), (2003,0x1cc0d6067032018e046), (2004,0x1cc0d6067032018e086), (2005,0x1d40da067032c11404a), (2006,0x1d40da066032c11404a), (2007,0x1d40ce066032c11404a), (2008,0x1b40ce066032c11404a), (2009,0x1d40da067033019604a), (2010,0x1ae0d5), (2011,0x1b60d5), (2012,0x1e60d5), (2013,0x1aa093), (2014,0x1b60d7), (2015,0x1e60d7), (2016,0x1ae093), (2017,0x1e60db), (2018,0x1b6093), (2019,0x1e6093), (2020,0xf206d03581a8092), (2021,0x3741b20d5), (2022,0x3641aa0c5), (2023,0x3d41b20d5), (2024,0x3741aa0c5), (2025,0x3d41ba0d5), (2026,0x3741aa095), (2027,0x3d41aa0c5), (2028,0x35418a095), (2029,0x3d41aa095), (2030,0x37c1b20d7), (2031,0x3641ae0c7)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x112d0487447be11b208db0290447b623d60a73053a80fd223d7040301fb829e223d311e700ea8074414a511e7852c8296c039511e581fa80fc414ed11e3844e83b441d9a04c1025c8226c096604ae88f0c23ec11f20a4505218080223bf08fb047c829a414c6020088eec409c204208cb04254476e20360ec707ce83f4223b30f5d07a38386c0e6111d78468821c223ab102708108232c109111d380df806bc13ed11d186d9836e413e111cf84328233a239b11c708e280fdc08060a7888e5c472403ae01d905114472614320a4b00ed4471e02ca015b051d4471603e211c101c64470e2212110c88e0c448c07020a3f019e446fe037e01b10520446f6204e0ed307e481ddc0f2e0793045c81db40d9911bb825983d8c0a5511b98098804cc22a60e7b0180446de1ef60f7707bf819241e6e060888dac2134119511b387bc83dd4101a063302ca446c61ef60f77052a844ca235f1025081083de41eee05ad02d78441c096d11ad87c083df411be08eb0896446ae1da20ec7079683f640d9606c9044c81254091911a9847d823e411ba08df04a34469e2042101b046081fb2234b0c87063f8320419120c7d0642839ba234705eb02f883d3a2343049307b4812f2233f0f7707ba815f40b79119d87bb83dd4147e057488cdc22741e120f6902604466611f208fb033d4465e08fa048302e84465606c601c101bf8079407191193844e8129408fa06db025e4464605ae02dd06d24463e06c2024d01bf446361ef60f75031b83e140be5118b8532828f4067d118987bd83dd41e660f8702f64461e1c9e038f01df80b5407520da288c2c058406c6037f01e280f5223070cb7065a44606213a0cae88bfc427c1949117d88508326a22f710a3064a445e6214a0c8e88bbc429c1905117586088303a22e7106f0604445c620e20bfe88b7c41cc17ed116d883a82faa22d7107705f1445a620f20bda88b3c41f417911165883f82ec222c7108105d644586210a0b9a88afc421c16fd115d884482dea22b7108b05bb44566211a0b7288abc423c16dd115587c883b5222a70ddf068f445461ca2111288a7c37741baa0a5088a6c20441185114b87d5822c2229311450896823d411ee1147048c8238411c6093888a3c23dc11ea08f104798253a228b08eb08a14450e11d209150476823bc12851141846a8243c11b208db048e444fe1b7e0245016a444f61b4a0da90048444ee058601c301698079405cd1139819f8059c07011137889a83dec1ef20f7502ca81884090a089f0070444d61ef20f7503188120c0b2911338302817f41e8d1131870c83cb40ed2071c8897c3e141efe0a57052680e62225b0917048982432225708dd07bd8239c1eee0f75088b815fc1f0e08f704758245c1226090c8894c3ddc1eea0f0b02ba4449e1ef60f77046580e8414aa06050300822bc1b1a0f3705108022401d51125878481b940d61112381a0805940701112187bb83dd4147e1116888fc23e411f6067e888ec090c04a20a5c888dc3de41eea0599023f44466049a02bf016e4445e0af2057707ac444561c9e0e4d052f4444e0752033c8888c3774068603a88887c1fbc1181110d888580dd406f60a6c8885c29d414de03768884c2924148e0a4b01b94441e104a08c48882c198c115d1103845483de41eee0ed10766816940b5a04b3044d812c2220310ff050e829ac14de02ce887fc43f414e20a230166443f605a202cb050f443ee1236090c887cc002c1a1110f780058341a21eb000b0682443ce00160d028878c001c1a0110ef8003833fa21db0007067e443ae000e0cfa8874c003c19f110e78007833da21cb000f067a4438e001e0cf28870c000c19e110df8001833ba21bb000306764436e00060cea886cc000c19d110d780018339a21ab000306724434e00120ce28868c002419c110cf80048337a219b0009066e4432e00120cda8864c002419b110c780048335a218b0005066a4430e000a0cd28860c001419a110bf80028333a217b00050666442ee000a0cca885cc0014199110b780068331a216b000d0662442ce001a0cc28858c0034198110af8000832fa215b0001065e442ae00020cba8854c0004197110a7885283232214b10a306494428e21420c988850c427c1945109f884e832b2213b0cb706594426e21220c66884cc424418c9109788488318a212b109106304424e21220c5e8848c377c1f220c5c8847c423416e1108d884582dd22117108905bc44226210e0b7c8843c421417311085884182ea22107108105d54420620fe0bae883fc41f4178d107d883d82f5a20f7107905ec441e620ee0be0883bc41d417d11075883982fd220e7107105fe441c620de0c068837c30441819106d80058001c1071106b80058001c106d106980058001c1069106780058001c1065106580058201220c7000b04014418600160800882fc002c0ffd105d800581ff220b7000b03fd44166001607f8882bc002c0fed1055800581fd220a7000b03f944146001607d88827c002c0fad104d800581f522097000b03e944126001607d08823c002c0f9d1045800581f322087000b03e544106001607c8881fc002c0f8d103d800581f122077000b03e1440e6001607c0881bc002c0f7d1035800581ef22067000b03dd440c6001607b88817c002c0f6d102d800581ed22057000b03d9440a600160f9103d84409e0016000903d7440960016000903d64408e0016000903d5440860016000903d44407e0016000903d3440760016000903d24406e0016000903d1440660016000903d04405e0016000903cf440560016000903ce4404e000e07568808c001c0ea9100f800381d4a201b000703a84402e000e074e8804c001c0e991007800381d2a200b000703a44400e000e07468800c001c0e890fff800781d0a1ffb000f03a043fee001e073e87fcc003c0e790ff7800781cea1feb000f039c43fce001e073687f8c003c0e690fef800781cca1fdb0007039743fae000e072c87f4c001c0e550fe7800381ca21fcb0007039343f8e000e072487f0c001c0e45) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x12298474823ac122a095f04774489e15ca0b0102ee44896159a0b0102ed4488e1ede04c28910c16bc0c99121f82d78191a243b08eb048a823b411de0924890dc19040b5d1219890b822d4160e06e9058880b6a242f08b5037681bac05b60b04890ac15cc0af6103102a74484e1ed2120a8908c2a6c152205dc8907c2674133605dc8906c2a74153e06ec8905c130c08f9120987c5815ec0ae60f7502a78155a240f08c101a244816149e0a6100de4480e06ca0363053344806204a101b04618204a23ff0f7907ba8167408f511fd80e78072c143511fb81ff8100c14ed11f987ae83d640d4e096688fbc3b4c1da2089f0287447d61f1608df07c2823ac0cca11ef047a847c223e708d5046b8144a23e3) (ReplayFast.packedGroup 2 0x247f05b502dd82652247b08e904758245412de08ee891dc16f40b9205b704cf448e6241e123700b6448de1332099d02ed448d611d609150314823bc245a05d68919c26dc138e05dc8918c271c135205da8917c16bc0b5605b28916c18fc0c4d122b8793841b40bc5))))
def a1 : List (Nat × Nat) := [(2032,0x3dc1b20d7), (2033,0x37c1ae0c7), (2034,0x3dc1be0d7), (2035,0x37c1ae097), (2036,0x3dc1ae0c7), (2037,0x35c18e097), (2038,0x3dc1ae097), (2039,0x3841b20d7), (2040,0x3641ae0c9), (2041,0x3e41b20d7), (2042,0x3841b20d5), (2043,0x3641aa0c9), (2044,0x3e41b20d5), (2045,0x3841b20c9), (2046,0x3e41c20d9), (2047,0x3e41b20c9), (2048,0x37c1ba0db), (2049,0x3741b60cb), (2050,0x3ec1ba0db), (2051,0x3741b609b), (2052,0x37c1b60cb), (2053,0x3ec1be0db), (2054,0x37c1b609b), (2055,0x3ec1b60cb), (2056,0x36c19609b), (2057,0x3ec1b609b), (2058,0x1ce0e5), (2059,0x1d60e5), (2060,0x1e60e5), (2061,0x1ca0a3), (2062,0x1d60e7), (2063,0x1e60e7), (2064,0x1ce0a3), (2065,0x1e60eb), (2066,0x1d60a3), (2067,0x1e60a3), (2068,0xf207503981c80a2), (2069,0x3b41d20e5), (2070,0x3d41d20e5), (2071,0x3a41ca0c5), (2072,0x3a41ca0a5), (2073,0x3d41da0e5), (2074,0x3b41ca0c5), (2075,0x3b41ca0a5), (2076,0x3d41ca0c5), (2077,0x3d41ca0a5), (2078,0x39418a0a5), (2079,0x3bc1d20e7), (2080,0x3dc1d20e7), (2081,0x3a41ce0c7), (2082,0x3a41ce0a7), (2083,0x3dc1de0e7), (2084,0x3bc1ce0c7), (2085,0x3bc1ce0a7), (2086,0x3dc1ce0c7), (2087,0x3dc1ce0a7), (2088,0x39c18e0a7), (2089,0x3bc1da0eb), (2090,0x3ec1da0eb), (2091,0x3b41d60cb), (2092,0x3b41d60ab), (2093,0x3ec1de0eb), (2094,0x3bc1d60cb), (2095,0x3bc1d60ab), (2096,0x3ec1d60cb), (2097,0x3ec1d60ab), (2098,0x3ac1960ab), (2099,0x1ea0f3), (2100,0x1ee0f3), (2101,0x1f60f3), (2102,0x1e60b3), (2121,0xcdc659), (2122,0xce065b), (2123,0xce465d), (2124,0xce865f), (2125,0xcec661), (2132,0x2aa93548aa), (2133,0x12568b3), (2134,0x14569b3), (2135,0x1656ab3), (2136,0x2b013808c0), (2137,0x12828b1), (2138,0x14829b1), (2139,0x1682ab1), (2140,0x2be93f48fa), (2141,0x12f68fd), (2142,0x14f69fd), (2143,0x16f6afd), (2144,0x12f68ff), (2145,0x14f69ff), (2146,0x16f6aff), (2147,0x2c2941490a), (2148,0x131690d), (2149,0x1516a0d), (2150,0x1716b0d), (2151,0x131690f), (2152,0x1516a0f), (2153,0x1716b0f), (2154,0x2ca945492a), (2155,0x125a8ab), (2156,0x145a9ab), (2157,0x165aaab), (2158,0x125e8ab), (2159,0x145e9ab), (2160,0x165eaab), (2161,0x2d01480940), (2162,0x12928c1), (2163,0x14929c1), (2164,0x1692ac1), (2165,0x2de94f497a), (2166,0x13068fb), (2167,0x15069fb), (2168,0x1706afb), (2169,0x2e2951498a), (2170,0x132690b), (2171,0x1526a0b), (2172,0x1726b0b), (2173,0xe707183801ba0da06b035019c), (2176,0x1fc0e0067028c13c05f), (2177,0x1dc0ce05f02bc14609e), (2178,0x1fc0c005f82e816c09e), (2179,0x1fc0f007783a81cc0ce), (2182,0x1fc0f0067028c0de02f), (2183,0x1f00f007483981c80c8), (2184,0xbc03e010007903a0160092029), (2185,0x17807c02000f20740388160092038), (2186,0xf8064028c0c2059), (2187,0x1d00b00548298148028), (2188,0x16007002000fa07103081780b004d), (2189,0x3b019a0b0056828c12202c), (2190,0x19c0c805181c40c2051), (2191,0x7141aa0cd), (2192,0x1f00e8058028c0f0028), (2193,0x17007802000e206e0280124082029), (2194,0x3a01b00cd0648318188091), (2195,0x8f03c01700a303f81e40ee07002f013c040011), (2196,0x1d00c905c02a4146028), (2197,0x7103380e805c82a4146028), (2198,0x3881c00da06c835019c), (2199,0x3f01820b905181e40ea036), (2200,0x1e80d806a833418809d), (2201,0x1ec0be05b82c814c036), (2202,0x3b019a0bb056828c13a02c), (2203,0x2380fa07603341780bb056828c0b803c01d00b004001d), (2204,0x17007802000f20710370140052011), (2205,0x70030010007d03081600a004101c00c004001d), (2206,0x44012005902800c002200e), (2207,0xb0038010006102f016009e011), (2208,0x7103801b20ce82a413a029), (2210,0x1c40da86a0152029), (2211,0xe086ec152029), (2212,0x3881b20d40670152029), (2213,0xea06d033819608a), (2214,0x1f80f007683a81c80ac), (2215,0xf805a028c072029), (2216,0xbc03e010007903a01c4092038), (2217,0x204022009002800c004), (2218,0xa2049022810c084), (2219,0x75623d), (2220,0x77e23f), (2221,0x7a6245), (2222,0x7ce247), (2223,0x7f624b), (2224,0x81e251), (2225,0x86e259), (2226,0x89625d), (2227,0x8be25f), (2228,0x90e269), (2229,0x93626d), (2230,0x95e26f), (2231,0x986275), (2232,0x9ae277), (2233,0x9d627b), (2234,0x9fe281), (2235,0xe36267), (2236,0xe5e26b), (2237,0xe86271), (2238,0xeae273), (2239,0xed6279), (2240,0xefe27d), (2241,0xf2627f), (2242,0x7e03c010007d03a01c40d005c02800f005a029), (2243,0x2e20f807002000f207403401840bc050), (2244,0x1e80d505a82a4146034), (2245,0x3c01980a805181e40d204c), (2246,0x1e80c105a828c13a094), (2247,0x17007802000fa071034018409a030), (2248,0x5801c008003081780b8050), (2249,0x33c19a0b0050027c13a091), (2250,0x78030010007d03881a00a004101c00c005a020), (2251,0x7803341800b1057027411a030), (2252,0x71419a0c9), (2253,0x1a00c904e824411c08c), (2254,0x3e01d00b805182200f0028), (2255,0x3a01820b805682a4146088), (2256,0x6e834019a0b004e824411c010), (2257,0x1e80bc05a82c8148034), (2258,0x3a01c5c1d40e6), (2259,0xf807803a41500a3), (2260,0xe286a416a035), (2261,0xdc06a834019a0ca051825412004c), (2262,0x3881c00d906701720b7), (2263,0x3f81e00be05802bc14602e), (2264,0x1ec0f005f028c0e0036), (2265,0x3f419a0bb056828c11802c), (2266,0x1fc0f807b83c81cc0d6), (2267,0xf606082dc14609f), (2268,0xe406603200ec05e02b011004800c004), (2269,0x5f02c415e09f04d025812201e), (2270,0x4001fe0fc07083681b00d40518280138060), (2271,0x1740ac051810407a01d), (2273,0x1fc0f006702b814606f), (2277,0x1fc0ae051827808203f), (2278,0x3f81f00f005702a0146071037014009204101f00f0070020), (2279,0x2000fd07d03d01b80bc), (2280,0xa304f0270082021), (2281,0x1740a304e010407a02d), (2282,0xf807b835816c0a3), (2283,0x2000ff07d03d81bc0be), (2284,0xf606f035c18c0b9), (2285,0xdd066032018a0a3), (2286,0xfe07c03dc16c0a3), (2287,0x38a0fe066032014607e), (2288,0x38a0cc06402b814602e), (2289,0x6803381460a004f0244118088), (2290,0x1f80f805182040fe041), (2292,0x1fc0ba05b028c08203f), (2294,0x1fc0f8078028c102041), (2297,0x6741ba08d), (2298,0x3881b206f830417e0b9), (2299,0xda051827813809b), (2300,0xe806803241880c105c82b408202d), (2301,0x1f80f805182040e2041), (2302,0x16c0a304f010407e03b), (2303,0x2f01600ad051827412202c), (2304,0xfc07803b41980a3), (2305,0x1f80cc05181c40da02d), (2306,0x3f01900b4051812008203d), (2307,0x5a00e00690330190090028), (2308,0x1820b405802b01520a60440210050024), (2310,0x6882e81500910380180074028), (2312,0x6602cc15004c01d00d8066028), (2313,0x33416009d0488238110010), (2314,0x2e01680b005602a414c0a20440210050024), (2316,0x5801a20ba04881c00bc05c02c0120074020), (2317,0x6082ec1600af055029811c02e), (2318,0x3881b50d4027406a01d), (2319,0x6082dc1600af055029811c02e), (2320,0x5d82dc1600af055029811c02e), (2321,0x3041600910470230110010), (2322,0x78030016607002000e8068033), (2323,0x78030016607002000e806c033), (2324,0x3881b50d402b406e02d), (2325,0xb605a02cc144032), (2326,0x6082f01760b705902a813403a), (2327,0x3fc1600af055029811c02e), (2328,0x6002cc12004001d00d0066010), (2329,0x6002cc12004001d00d8066010), (2330,0xe206d43500c105d82a813403a), (2332,0x2cc15009001d00cc050010), (2333,0x1820b105480b8058010), (2334,0x3881b50d40304082037), (2335,0x3041620af05400b0050010)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c102be44f260f26079507f783fd40eb20fc889e3c234407be03e700d444f16075e039e89e1c0dac1cf6036c89e0c237402a608df00fb807e4027e014d008e44efe122a124889dec3fdc0cf206ae89ddc1e040d6a06d289dcc22f405aa038301c744ede11321153003e80202276b089f028644ece11f208fb034244ec611d208eb04b644ebe11d608df07c38237411d205cb04a2818fc0c52067289d6c4924122113ab8463820c4105a06b289d4c0444038a013689d3c354c012113a58817840d4106113a382fd8156c0bea08ed046f8239c225a091489d0c233410b9139f844c83c440b26048889cec22641e220585024444e6e10360817081444e660932049f08aa44e5e11f608f90474823ac12c51395847d823e411ba08df049d44e4e271a08dd046f84e3c272209110474823ac126d1391846f823741212090b049f44e3e11be08dd04808240c1279138d8934844b2271708f9047d82592271308a903128189c20b60f1502d444e1e0bbe017089c2c18ac260d1383844c801ec22a6008089c0c3ac41d4a013c89bfc20ac250a12fe89bec3d541ea6057502b98155226f708d301fb819aa26f30917087d44dde1ffa133904298211a26eb0da706d18021c02ba009089b9c22e41c4602c489b8c1b74110e133c89b7c231c070e038100a144db61bae03990727822f41b7602c300e384dac05b203dd01ed80eb4078e03d689b5c0ef407a6136889b4c071c07320dd701d680f1c07b11367844e8130a26cb08b5037981bbc096a089d026144d8e092e049d08aa44d861de6115507cf8126a26bf0d9106d18061226bb08bd07268094405a5135b844d8128c01e113598315818c411ee08d7048b8243226af08a30773840f40aa1135587b881bb4097a04b9024f812641e02115489a9c2074269d135186e080744059603f9016a807ac05cd134f8251819740b51134d8456818bc03dd134b832a81e1410dd134987c4820f4109d1347845480734025e014a89a2c3934047a02da89a1c3b8408de115489a0c23ec11f208e10471825aa267f08e904758245411da08ef04b844cf6117a12df03af84ce425220fef03c944cee239e0861046184154101d133983af81d6c1f911337847c823ec040113358512827ac1f9113338635831c418f20c730636831d418f61331063b838141c160c69063783ed226630fb707de831a418de0e028997c230c078203c301b5839ec06d9132d848b8492411f608f90498823f421f609050483824ca265708c7081284084105e082904628209c1045132982eb83e1c254e057102b9815340ac612608993c4c6c0ae2057302a58158c2051132582c2816bc0b52055d0829845540b2e04728991c4c6c0ae2057302a58157c2051132182c2820840b51131f82ad84a1a263b06dd07fd822f42072067d02f984a441e960798898dc1f7c0fca1028898cc3db40ec20f2d028f44c5e1f0e054902e081fa40ae1131582c381adc08d9131382e184a2a262305cd0375812ea261f0f710374812ec0982048e8986c0dd407c1130b82c0819340c4d1309842c819440c45130787c5819040b6e06748982c20ac250a081b040b840a226070f6d045e822140ece07908980c1f8c0fba1028897fc2064102a1028897ec239411ce129b092282bac15a2016c897dc0d94026e0231011944be611ca08e7094d8491415ee0ad900b644bde1f0e0fff097544bd6164209ef058d84a4225e705e502fb83d7a25e312b507af83cec22a912ef87b781724097512ed82ad8488225d707eb04b9815c40ae605e902fd8214225d312e504308224a25cf0973041e8214225cb086104318217a25c70f8f07ff81fac0d520f5f077b44b8615fa0add00b644b7e117a079103ca83fd4252112dd87b78173c097512db83f081f6c205112d982c48205c0b5112d783288216c0c3d12d584728239c248a129b054582a5402d912d386d38368403e21283017344b4611720513006f44b3e1eea0f7702bd44b3620ce106b04f38218a259706ad035483e4c1fed12c9868883434114e01348963c11b40d7512c584728239c12b912c3847382394134a129b09228268c1342016c8960c1ae40d760fc90814819f2257f09c9092d84912257b08e704728273c25361245094744aee11ce08e504e884a6c248a125c895cc273425361245092c44ade11ce08e504e584a6c248a09bb04d6805b2256b0f21079183d7a256708c9042083f6a256308e7047282acc156e016c8957c36a41b420407016a44ab615e20af5016044aae11ce08e5054682a5c02d912a98473823941532129b092282a3c150e016c8953c1f940fbe12608952c49840c9912a384b983ffc108608508950c0f7c1551129f88cd811ba253b05d704b983ffc10a205f9042284982253708e504738177225330aa70552805b2252f0da906d380eac07be03ec894ac248c2455129384e38239411ce1245093244a460eea077107e444a3e137e09b100b644a3611ca08e709228177414fa0a7f00b644a2e08f60f69026144a2615020a83016044a1e0b0212208942c1f84105206a7081a44a0e1b520da1045e80b622503013f00f8807da24ff0829041681f840fb608150814449f6114a0d1106858046c1cf60302893dc2a241526016c893cc49dc0c4e062302c78418a24ef0f7907bd8189a24eb0f2307938181a24e70f3b034a8110a24e308e50473848e224df0acf0574805b224db0f8702a4815ea24d70aff09338177224d309150914823b224cf0acb0571805b224cb09a90919805b224c708e504738176224c30627031183de420c6106b08144497e11ce08e504da8271402d9125d84d98270402d9125b847382394139209ab02ee805b413711259847382394135e09bd00b64495e080a03f504ed827941ff606dd03c981dea24ab08e9090e4494e1cfe035f01c2449461eae0f73035481aac0de206928927c487c0c8e105f02d344936027e013900a14492e11d2091502f3823bc0ce606468924c246412191247848a848f411d9124584728239c0bb5124381fb80f7a2483123f04cb829ec0b85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1401844e811fc0db604be89ffc22f4047a02cd016a44ff610da086b042f8224227f7055f09be816b4207d13f9890d816a4209513f787aa83d0c0c06060702b444fd620d208f5047b8199c1ed60f5507a18280c0c0513f386a98045c27a113f18414820b4207d13ef86e9835dc03e200e300f944fb6039e01cd04c844fae01ba02cf06c1803ba27d3098d043944f9e131613e089f2c278413be083a89f1c263c1322015489f0c0e64075113df820080ff4142d13dd86a98355413f113db847a823dc0cce0f6507b583d541e86060304fa44f66039e01cd04f944f5e04a60257055f44f5624fe06de89e9c364c011a00f089e8c025c029e015089e7c073c039a0a2689e6c235411ae051089e5c3d541ea6) (ReplayFast.packedGroup 2 0xa0ac3a1c1a5a115309c180c0406ba0e7a8a09c3a141d0e03a9011080eea282303a101d54503e04ae025104c2450361c9a0e4f05074502e1aaa024b003c8023a28130f5707a18386c0e61140786aa80224048200908a02c079c03d601408a01c245c0ada0549046e823ac1219))))
def a2 : List (Nat × Nat) := [(2336,0x3041620a801700b0050010), (2337,0x17e07f01fc0ec071037017808203e), (2338,0x6cc1760b5), (2339,0x1c40da86a0182041), (2340,0x3881ba0da06b035019c), (2341,0x71036a1a806082e016a0b00578294140040), (2342,0x9602b00e203c01680a804800c), (2343,0x75830416e0b0057829811c02e), (2344,0x3c01d00ce06483181820a104802200a0048), (2345,0x17007802000ea071037019406002d), (2346,0x1c40da86a013a01d), (2347,0x4001e00cf064828012008103c81c0082010), (2348,0x6cc19c0b605a024009c010), (2350,0x7802d81680b304801c0066010), (2351,0x6cc1f80b605a02400f8010), (2352,0x73039017c0bc05d82c813403a), (2353,0x6cc16e0b5), (2354,0x6002d016609002000e8066010), (2355,0x67030016c0b40598138080033), (2356,0x1c40da86a015a02d), (2357,0x6703001680b30270100074033), (2358,0x2d41600ad0548298110028), (2359,0x67032016c0b40598138090033), (2360,0x3660a804800e8050010), (2361,0x67832416e0a6047022010e006), (2362,0x17c0b805b8298126036), (2363,0x17c0bc05d828c13403a), (2364,0x17c0bc05d82c815c0ac04d022807402a), (2365,0x6702d81680b30540138066028), (2366,0x3901a80cc06401700a004e005), (2368,0x56020008203e01e00e006002d015009004000c), (2369,0x2c008003081780b8009), (2370,0x2000f107283601a00c905802200e0048), (2371,0x5d82dc1600af056829811c02e), (2372,0x70033015c0a802e80b805001d), (2373,0x2c015a09d0488238110010), (2374,0x3660bb05602a0058028), (2375,0x7002d81680b30480180066010), (2376,0x1e40e106f835019e092), (2377,0x3660c00480100074010), (2378,0x6082d81680b3051027408201d), (2379,0x3f81f008003f81e40ec06e034017807c009), (2380,0x6402d81680b3056012006602c), (2381,0x6cc1760b7), (2382,0x1f20f407403901920bc05d82e016e0b504d00e806e035), (2383,0x1a00c904e824411c08b), (2384,0x5f81fc0ba05602000ec06e02f00f807402c), (2385,0x1fe0f907a03a01920b805b82d406e035), (2386,0xe607202f01760b705902bc13403a), (2387,0xe906482f81780bb05902a413403a), (2388,0x3660c80540120074028), (2389,0x6cc1e00b605a02a00e0028), (2390,0x7003381980b602e813806c01d), (2391,0xb003800e206102f0140082009), (2392,0x6cc1900b605a02b809002e), (2393,0x1f80f807a83c81c8095), (2394,0xd805c0280126088), (2395,0x3660cc0480130074010), (2396,0x3660ce0480138074010), (2397,0x3660f004801c0074010), (2398,0x3660e00480180074010), (2399,0x3660c80480120074010), (2400,0x1e40e606b033c1960c9062828812408b), (2401,0x3660ae04800e805c010), (2402,0x1b306082b408202d), (2403,0x75833c15409a047023011600a), (2404,0x25406a01d00b8056005), (2405,0x1d00e406803301920c60440210090044), (2406,0x3cc1d80dc05e02400f8010), (2407,0x1700b0054828c110028), (2408,0x8e037411a03c010007402800c), (2409,0x8003081780b804101f00f0060009), (2410,0x3660e005d82a00c0028), (2411,0x7f83ac1760b705902a813403a), (2412,0x7883ac17c0bb05802bc11c02e), (2413,0x1e40f107503a41920a2), (2414,0x3c41a00c10488238110010), (2415,0x8003c81c20dc068033c140092), (2416,0x7c03c016c0b405981e00e0033), (2417,0xf906803241520a004a022010e048), (2418,0x3fc1fa0f4076037017807c), (2419,0x1fa0f907b03a01b00b805b82d406e035), (2420,0x3f41f00f407803b01c00dc06002f010007c), (2421,0x7c83601920b805b82d41600a904400dc06a028), (2422,0x5d82dc1600af05502a411c02e), (2423,0x3401820a90488238110010), (2424,0xd805c02dc1440a004a0228110084), (2425,0xd805c02dc16a0b3050022006e035), (2426,0x7c03841be0d406401e009c048), (2427,0x1f20c905b82d41600a904400dc06a028), (2428,0x3660f007002ec0e0060), (2429,0x6602b00e205c028013408803c01800b404800c), (2430,0x3660f006402ec0e0048), (2431,0x1e40f1077839019e0a2), (2432,0x1e40f107503a41520a2), (2433,0x1fa0f107083601a009d), (2434,0x10007903c41d00d806803241600af05102200e0048), (2435,0x4001820bc05d82bc1520a0), (2436,0x7f83f41780bb05b82c813403a), (2437,0x5e02ec16e0b205782b413403a), (2438,0x17e07f02000fe07a038817807c02f), (2439,0x3841920ad0488238110010), (2440,0x7883241520a00488238110010), (2441,0x30415a09d0488238110010), (2442,0xcf06682ec15a09a047023011600a), (2443,0x3c41920b505682a4110028), (2444,0x1c20d505e027413408c), (2445,0x1e40ea07483241520a2), (2446,0xf207283841b80cf06483141780b805a82c8148092), (2447,0x5d82dc1600af05682a411c02e), (2448,0x75833c17c0b005782b411c02e), (2449,0x3c81d40c905c02c015e0ad0548288110028), (2450,0x1d60be05e02c015e0ad054828813a092047021005c02c), (2451,0x3c81d40c905c02dc1600ad0548288110028), (2452,0x6482f81780bb05b82d41600a904d0220074028), (2453,0x7883b01d00d006702c015c0a3), (2454,0xe006d03581a80ce031c13e01f), (2455,0xfe07b03901c00da0660320130076022), (2457,0xdd86af), (2458,0x3681ac0d4056027805801e), (2459,0x71409a049), (2460,0x1fa0f207083741ac092), (2461,0x2000fd07a03c01c80dc06602f015807c), (2462,0x8003f41e40e1068033c140092), (2463,0x1c40da86a019e04f), (2464,0xe286b419e04f), (2465,0x31414409d049024411a086), (2466,0xb003800c205e02e013c092020), (2467,0x9701b808203b01800bc05a00e), (2468,0x4001fa0f9074036016a078), (2469,0x8003fc1f40ee06d82ec13e07e), (2470,0x14007e82f417604101f00e0060020), (2471,0x7f83b81600af055027c12202e), (2472,0x38018007f03081600a004f02080f0076038), (2473,0x7f83c41600af055027c12202e), (2474,0xf107082c015e0a20490244118010), (2475,0xc505a02a014a0a2), (2476,0x7103681ac0d402f41760ad), (2477,0x11e057824411e03e010007c034016), (2478,0x5801000710308170092020), (2479,0x4d816c07601f00dc04c021), (2480,0xe606b031c144092048823c108046), (2481,0x14409f049024411e084), (2482,0xf007003441980c80580280118088), (2483,0x1600a00488238118088), (2486,0x1f80f804001fc0fa07903080fc06a01d), (2487,0x5c010007103701a00a002d), (2488,0x7e83c81c20cf0648304140092), (2489,0x5700f805d02d013008a01c), (2490,0x8802400e205001c80bc03e011), (2491,0x4001fa0f907a03c81c20dd05c02dc124078), (2492,0x73838c1c00da06b035019c), (2493,0x6082f01700b005002040fe071), (2494,0x1d00ad0548298142028), (2495,0x10007903c41d00d8068033c1920b005102200e0048), (2496,0x9602b00de06b01e00c005a024), (2497,0x4c0160088038012006802800c004), (2498,0x4001820bb05782b41520a0), (2499,0x7902e816c0b30510248076037), (2500,0x1d60be05e02ec1640b005782a811603a), (2501,0x1c505d82b407602d), (2505,0x3881c00d9067015a02d), (2506,0xe286a415a02d), (2507,0xe286d415a02d), (2508,0x15e0a2049024411e084), (2509,0x1e40f1077839015e0a2), (2510,0x3ac1980af055827011a084), (2511,0x1da0cc055827011a084), (2512,0x1f80fb07903a81b40ba), (2513,0x71038019c07b82dc15e0a7), (2514,0x4001e20ee0728314160070), (2515,0x8802400a0030014808002200e), (2516,0x12c05601f40d803501800b405200c), (2517,0x2000f107703b01920b0), (2518,0xfc07203881ba0da06c835819c), (2519,0x6d43520f106082ec16e0a0), (2520,0x1b505d82dc076037), (2521,0x7141aa085), (2522,0x1b40ba04e026c12408a), (2523,0x4c0110070024010006802800c004), (2524,0x3c010007103701b00c205e02c0140060020), (2525,0x7f83b81b60d0067833418c04e), (2526,0x3a01aa0d0066832418c048), (2527,0x3881ba0db06b035019c), (2528,0x6a42820ae05601b807c03c01780b405400c), (2529,0x1d807c03901c00da06a0330190098022), (2530,0x17804001fc0f207403401600ae038), (2531,0x5f810007f03b01b80bc03b), (2532,0x10007903841bc0d00668280124060), (2533,0x3c41d00ad05482981480a1), (2534,0x67414208d), (2535,0x2d015c09e02080fc076034), (2536,0x57024007c03001780a804c0200088038018008), (2537,0x11e04f00f806202000f8068022009), (2538,0x10007903c41d80cf06482c0144070), (2539,0x3c01900ae030814405c011), (2540,0x2b813c09c02080fc07601c), (2541,0x7041ec0b205080d803c01c), (2542,0x1900a804e0070022009), (2543,0x3e01c009c04081f408201c), (2545,0x5702a013c09002080c403c010), (2546,0x7a83941c009003e01e00c0010), (2547,0xbc03e013809004001f40d005801c00d4038010), (2548,0x2000fa07b03b817c09c04801f8038010), (2549,0x23c09e03f818407c03b01b808003e01d), (2550,0x2b813c09002080fc076010), (2551,0x27010004101f00f006a030010007403400c), (2552,0x4001e20ec0738340160070), (2553,0x57024007c03701800bc054029010004401c00c), (2554,0x3820f3059028406c01c), (2555,0x1ce0be05b82c8142036), (2556,0xe706082f81760b005782a811c02e), (2557,0x1ce0be05802bc15a0aa054828405c028), (2558,0x3fc1f00f607803b81c00de06002f810007e), (2559,0xb002000c2058027812404001f), (2560,0x33c19a0b0056824411c088), (2561,0xe2070035819c07482b41520a5), (2562,0xa0030010004101f00e005a020), (2563,0x88024009e049018008003e011), (2564,0xf606f035c18c0a1), (2565,0x88024009a04901800b4040011), (2566,0x1f00c804e01840b201c), (2567,0x32013809003881840a201c), (2568,0x17807c02000fe0790340160070037), (2569,0x7c032010007903681a00ca0580280124070008), (2570,0x3901c40da066026011404401c0090034014006)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c90783812e22b5f036f01f080e141d4d15ad86ab8088404a115ab8110809422b530343019f8282a2b4f0e4f0ac9456961e4e0f2102f94568e1d760eb901d6856841ca20b1c8ad0c393c0759159f8488844b22b3b06690aca823da2b37063902f9456661d7e0eb904f6835dc1ba601bb00bd4565e11d208eb09238237c11ba09448acac3e1c235a08df04778531a2b2708bd016c836ea2b230ddd06ed8375c11ba08f50474844b22b1f03c700e3456361aaa025501104562e10ae0f8c8ac4c405c202a08c508838208c118e082902d84561e11a603fb042a4561611ea08f700f14560e11d608e900ba456061f1a08508abfc17241e0e05708abec3e34111608568abdc3aec1d720b25072880eb22af3114b0804455de115e01df0295455d6116e067f06f0455ce0a46052707a1455c6094e04ab08aa455be11f608f90341455b60a2a062c8ab5c3e341ffa088d0427455a620ce08c9088f8548c107d156787b5818b40a0a05188ab2c14a41e820f35028d811d4090211548ab1c203410c5156182e7812f22abf0f6b0795814522abb05c504174556e1e4a05050283828b41f911559879283dec20da0fc902f08141a2aaf080d0404828422aab0f6b031d8145a2aa703a50465455461aae033b00898048a2a9f0dbb0726822f40582024901694553606f2011900a64552e113a025300474552611ce08e500b74551e114a0ef102d1815922a8b0f830421817fa2a870db9003b8058c0125154186e9806ec1aee01f10a9b807ca2a7f0897035283bb408ae0eda8a9ec0af41c8e02d28a9dc020c00ea00928a9cc02141a8e00908a9bc226425a1153589248237c2a4a153304888242c121209548a99c239c11ca09408a98c22c41f61152f83c881e4c267207768a96c4b7c2522075c8a95c0634028a012900c58364a2a530149009280df22a4f0f49079c81e5c2671152584808240c12a51523847d823e40d01152187fa83fbc1f91151f86a984e9c012e007e8a8ec17041012082c8a8dc22f41ece06e103be81e522a3308fb047c8545c11ea08f704974545e2a2a1513047d823e429ce14e5099684de411fd1515847c823ec120e090504994544e11f208fb046f8237412511511844c83c3c0911150f80fc80e34070201490460822940ae9150d8797854041ebe0fc907f84542e113a04bb0261812422a1305250a7384cb411fe06d509bc8241a2a0f078303c483f222a0b01b701b4804ea2a070f63044e8170c097604b909b1811da2a030ff7079983d7a29ff0f8502b88152229fb0dd306ec823a411ba112c8a7dc221429ed14f987b182274097604b909b183b8229ef08bd0a7a81e4c0f2a0fef099c453d6117a077903b983f2426720ff503c8453ce06e6038101f580e2c278e012500c1453c60a12064f0295453be11ee091904798190c0a12052a8a76c53840b8d14eb810980d04047e01250a74453a6025a022500268088c1b2d14e78475823a4125914e584708238c125514e383c581e141f9114e1837383d8c113a14db09b1812ec097a0efb02388455229bf06e707b1822740b9e14db09b184b74097a0efb02388455229bb023b015f8464229b70f010373811e4097114d981bc80e8c07ca018901f44535e105e082b04038225229ab05cd03f4820ba29a70ee707708167a29a30d8300e98508a299f01e700f780722299b05d7031f818a40c4914cb8097806dc027914c9816680224227e0095016f4531e122e091309df4531601ce00e906d68025401b514c3817180b8405be00e306d68025401c914c18a5883162297f14b70616452f6295a0c528a5dc52e4187514b98a5b830aa296f14b50760852cc1a260c21060d8305a296b0c21060c8305429660d0d0609452ce184214a706118307a296314af062b452be295a0c508a56c52ac188d14ab861a830ac184214a70a548346418460c1e8a54c30d418560c210a52830dc186514a7876183b24289914a5876283b2c289914a384a18180a2943106d07bd83c9c15de0b0b09c34527e20da0f7b079382bec162a13868a4ec1e3c1175149b8833841b40be514998464840e41fae08408a4bc51f411aa08d7048f4525611aa08d704908450411e9149381f980fec1471149184ef8278c13c203ee8a47c0fcc07f609e88a46c3944048202228a45c355c047a02228a44c39441c9e09d68a43c3c0c1e5e0f5e8a42c3efc1f6a08c904204520e115e065e8a40c3bf41df2057c8a3fc239c11ca08e90475805ca28fb147709ca851ec272608e50473824d228f7147908a38246228f308e10471851cc28ea091304728239c126914778a388238411c6147508a48239411ce09348a3ac238c11c208f9047d824ea28e708e30470823d411ee09388a38c51bc11ea08f708a38246411f208fb04a8451be122e146b0a22823f411fe146d047c823ec12ad146d89248451228d7090504838517c11f208fb04ac451a600f20365009b4519e2456016c8a32c239411ce016c8a31c413c209608748a30c1b6c113a049b0238812fa28bf133f092445176046e023500754516e1aaa02230048808da28b3024f01b280dfa28af08a70810840740b420f1702c545156281a143105044514e080e0403050b451460db613ba8a27c3d5c1e860e1b039881e1a289b0c19060d83054182e0c1306854512e093606db035b81b42289304a10a1e4511e0402068305024511626f208e904758451411f208fb04a34510e2042101d0453816440b1914418256850f2287f140b01b280e2406fd143d87a983d0c1a4204428a1dc2274047e140701c080e2228730d8306e880b44282200eb01d8450de117a0763043b81e6a286b077b036c81e6a286708a901b8804cc02951431872683944142d142f816a80b3a285b0e2507428385c1cf603048a15c0dd4059e0381016a80e3a285302cd09ff803ac05c91427812380224274d1425844d8021c0b4e09fe8a11c2274012200eb00794508603aa141100f380ee2283f141d07b783dcc130d141d85038260c1ee1141b82d3812a228330d8300f08022c01d51417843c818f40ce1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2d88af2c36fc1b620a2a8af1c3d341e8a0b4b05a682cfc16920b3b06c74578616be0b5905ad82d8416ae0b5d008e4577e1156056f02e945776145e0abd04ea803b4010d15db8728844422bb315bf0ae88575c1dd20f4d08aa814741e2915d7844e812e22bab0dbd00b1807c22ba703df01d045746113a11a08ae7c36cc1b7a09928ae6c070403720ada8ae5c572403b601d9051545726146e0ac700eb4571e03b601d500ec828a22b8b01db00eb82a122b870ab50564816022b8301c100dc82b7a2b7f0f250790814722b7b15970adc856ec1232090d0a9a823722b7708f30478825ea2b7308e10471825a22b6f0f23079f83f222b6b01d501d080f7c07c60eac8ad9c355404a602208ad8c26241ede) (ReplayFast.packedGroup 2 0x57d61b9e01170097804ac034e01aa8af9c122c090e0ec28af8c239c11ca146500b882b54161a12448af7c249c2b7a08d48af6c578416ca0b6b05b682d9c16d20121008f82d5c16ba0b5b05b1457ae1c9e0e510555457a622de0bf305f6845c4074e0bf88af3c393c1b7e))))
def a3 : List (Nat × Nat) := [(2571,0x7f83f41820be05c02c015a040), (2572,0x8f02780bc04f01b80bc04001f), (2573,0x77033c17c0b0057829811602e), (2575,0x14209c0300100038010), (2576,0x7c030010007f03c81a00b004101c00dc060020), (2577,0x2780bc05001f00c004001f00b004401c008), (2578,0x3b81c00be058029813806000f807002200f), (2579,0x11004801c409e030014808003e011), (2580,0x27810006102c013c09203e010007c02c00e), (2581,0xf007002000fe07103401840b005001800bc04001f), (2582,0xea07203681a80cc05d02d0158044012), (2583,0x16007002000fe06102c014004001f), (2584,0x1f00e004e016409201c), (2585,0x9701c40d603e01d80c005e00e), (2586,0x8003fc1c20dc06c033c19a060), (2587,0x3fc1fa0e106f03601a00cd), (2588,0xf804f02000fe079034016009e03e01b808003e00e), (2589,0x3c010007103701a009e049018008003e011), (2590,0xc6053028411c087), (2591,0x780240100071034014009a04901800b4040011), (2592,0x19e0c60578298142087), (2593,0x1ce0bf05782b015608a), (2595,0x628300138085024811408001c), (2596,0x19e0c60530284122087), (2597,0x3b819e0cd063024411604e), (2599,0x1fe0f606b833c18c0a1), (2600,0x7f83b81b60cf066831812204e), (2601,0x3e01c009c04081c408201c), (2602,0x1f00e006402700b201c), (2603,0xe705f82e815608f), (2604,0x17007802000e206802680c005a011), (2605,0x148088032012006f03401600a004f02480c0040011), (2606,0x11e04f01bc09e04701f008003e016), (2608,0x19e0cd0580244116088), (2609,0x4001fe0fa073837814e07e), (2610,0x6cc06e035), (2611,0x16c0b4059828806e035), (2612,0x12c05601c409a03c01800b4048011), (2619,0xd40670152029), (2620,0x6b4152029), (2621,0x1c40e08670152029), (2623,0x36a1b3), (2624,0x3a018e0b805802a4148087), (2625,0x1fc0bf05d02d815c09e), (2626,0xfc07c03d41c80d7), (2627,0x3601700b5054828012c085), (2628,0x1c00c804801e40b2010), (2629,0x14806401a00c2058027812408c029), (2630,0x14806401e40d004f0248118022008), (2631,0x3f81f809004081e40c2010), (2632,0x7f03f01f00e004802040c0010), (2633,0x3f81f809e04081e40c201e), (2634,0x3881b20ce8304152029), (2635,0x5682a405a029), (2636,0xfc07c03d41e40c5), (2637,0x1e60bc05c02d4148094), (2638,0x1fc0e006f83681ac09e), (2639,0x3e01c00ba05b02cc0f0060), (2640,0x3e01900ba05b02cc0f0048), (2641,0x1ec0be05c02dc16a0b2054825806a029), (2653,0xaf8213), (2654,0xb4821d), (2655,0xad0211), (2656,0xb98223), (2657,0x2c209c04801600a003c01c008003e01d00a0044018008), (2658,0x48017c0b005001c008003e01b00a0044018008), (2659,0x3881c00db06c835019c), (2660,0x70024010006102c014009e02000f8044018008), (2661,0x12c05601f40d803b01800bc05a024), (2662,0x3e81820bb05b82d415403a), (2663,0xa003000fa04101f00e0060020), (2664,0x2780bc05002080dc06002000f804401c008), (2665,0x3b018a0bc05802b4154085), (2666,0x7883b81d80d006482a4122070), (2667,0x7f03e01e20ee07403801a00cd06002c0100070), (2668,0x7f02d810007f03d019c07c03801b80c805e026), (2669,0x3c419a0b0050024410a010), (2670,0xb0038010007d030817809e04d), (2671,0x3c419a0c1051027c124091), (2672,0x3c419a0b0051027c124091), (2673,0x1fe0f206f835013e092), (2677,0xc805402180e204f02480e00600290130038010007), (2678,0x3c419a0ad051027c124091), (2679,0x3881c10d6067014009f04b023811601e), (2680,0x5d82dc14009f04b023811601e), (2681,0x7802dc15008003f81c40d005e028013c07603801b80c0052008), (2683,0x8003f41e40e1068028013e092), (2684,0x6803141600a204f8248122088), (2685,0x7e83c81e20e1068028013e092), (2686,0x3881c00d90670082039), (2687,0x74030416a0b005682a4110028), (2688,0x3541920b805a828012c088), (2689,0x68030415a0a204f8248122088), (2690,0x12c05601f409a03b01800b405400c), (2691,0x1e40df06a033c13e092), (2692,0x7003581a80ce03b81bc0d0065031417c0a004f825811c045), (2693,0x19a0b0050024411c088), (2694,0x1e40da06482e016a0a004b0248110085), (2695,0xa083c01700ae054829011008003881b80a003e01800bc05000e), (2696,0x1980ac04e026c11a084), (2700,0xe2867013e01f), (2701,0x2000f1070837019e09f), (2702,0x8003f41e20ee06802b4152070), (2703,0x88024009a030014808002200e), (2704,0xf207083681b2092), (2705,0x7141ca0cd), (2707,0x2000fd07903841bc0a004f825c124060), (2708,0x25c12805702a010207101f00e006002f014809801c008), (2709,0x4b416c0a801f00e006e03201800a404c024), (2710,0x10007903841be0d00678334140092), (2711,0x2000ff07e83c81c20d80680280124060), (2712,0xda067033019608a), (2713,0x1b306082a4082029), (2715,0x4701ba08d01e008003a014), (2716,0x8802400a0030010007c022007), (2717,0x110048014006002000f807402200b), (2718,0xb0038010006102a814004001d), (2719,0xc706282a0120089), (2720,0xdd046820008203e01a80c004001d), (2721,0x8802400a0041016807402200e), (2722,0x3fc1f20be05b829812c036), (2723,0x1de0e6054029c14408f), (2724,0x6cc076035), (2725,0x8801840920300100044018008), (2726,0x12e05701fc0ce03e01800bc054029), (2727,0x2c0080030813409201d), (2728,0x9402a00ca04901c00c005a029), (2729,0x5d80f007703901980ac036), (2730,0x3701820ad04e826811801c), (2731,0x3f41da0ad04e01c009801c), (2732,0x3581a80b40598274136032), (2733,0x6b03501760b404e826c06801e), (2734,0x7883b81d80e8068030415a070), (2735,0x3701820bc05a827411801c), (2736,0x7883401820a00488238118010), (2737,0x7e83e81e80dc06682f015a07c), (2738,0x6f037019a0be051028013e09d04d024803c01c), (2739,0x3701820bb04f827412801c), (2740,0x1c507e03d419a0b4), (2741,0x1f20f40740384182078), (2742,0x6e03041760a004e825011801c), (2743,0x71419a085), (2744,0x19e0a204f824811e084), (2745,0x1bc0be04f826811c01e), (2746,0x5101aa0cd032013008a004), (2747,0x50027c13409604701fc07e03b), (2748,0xea06f833819608a), (2749,0xbc03e01c00800398180092038), (2750,0x3e41ec0f407883a01b00c1), (2751,0x3a01820b80548290122028), (2752,0x3e41ec0f40740360182078), (2753,0x6d407a039), (2754,0x704102039), (2755,0x7c83d81e80e805c02040fa061), (2756,0x8003f81de0ec07403941a00ce), (2757,0x4001f20f607a03a01b00c1), (2758,0xa403200e206802c0124088011), (2759,0x17c07e02000fa07a03a017006a01d), (2760,0x1c40d906700f2039), (2761,0x58010006102f01700b001d), (2762,0x3881c00d906701720b5), (2763,0xe206d4182041), (2764,0x2680b404981cc08201d), (2765,0x7e83d01820b805a82c8148094), (2766,0x71036419c08082e416a041), (2767,0x7e03901c40e006d036419c), (2768,0xbc03e010007903b01d00c2038), (2769,0xbc03e01c00c804001e40e6038), (2770,0x1e80bc05c02d4148093), (2771,0x58010007903081780b801d), (2772,0x3c019009c03c81a405201c), (2773,0x14806401c40d006102c0124088008), (2774,0x14806401c40d006102c0124088029), (2775,0xbf05c01fc0f004001fc0e206b034017807c030), (2776,0xf0068030415209c04601c0038010), (2777,0xa403200d006102c0124088011), (2778,0x17e07f02000fe0790358178082037), (2779,0xf206d035016e097), (2782,0x38819c07c83040f2041), (2783,0x1780a004e824c11801c), (2784,0x3f01e00b4038010407a02d), (2785,0x7802d015a0ab03800e806802e), (2786,0x3f815c0a802080fc05001f), (2787,0x16c0ae04f01fc08203f), (2789,0x3f81c00ae04f018008203f), (2790,0x3f01c00b4030010407a02d), (2791,0x1c009e0480180082021), (2792,0x3741a00cd058027412208e), (2793,0x17e07f02000fe079037017807c037), (2794,0xa0020008203e01e00e005a011), (2795,0x1a00b00500244118088), (2796,0x6e834019a0bc058028814009d048823010801c), (2797,0x5e01f008003c81d0092029), (2798,0x8f03f01740ae04f02400f805e01f00e804001a), (2799,0x3c01620ae0560240112029), (2800,0x6a03270548298148029), (2801,0x5f4089), (2802,0x1c00ae04f00b8042011), (2803,0xb0038010007903081780b8011), (2804,0x4c307c83d81e8079), (2805,0x1c00c805601e40b202c), (2806,0xde864e0b00548298148029), (2807,0x3880f906082740f2041), (2808,0x3660fe06401f8090037), (2809,0x1980ac04e024011a00c), (2810,0x17407a03400f807803b01b80c806002f01680a4048008)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16a30b4d80e2a2ee7012301bf80e2a2ee3037f00f880e322edf0dd300d6807c22edb016900ad8269a2ed7063b03168238c11e617328bb4c05f402f20d9c8bb3c3ff42c1d176587b585d7c0b92047d0bb145d8e116a175f07838575a2ec301e900f68368a2ebf0251012b827622ebb161707ff45d6e2c1a16f30b4245d661f8e102708aa84bc41dfd175780f380dfc07191755843e8192c0cdd175388348419c111607e7042a45d461f860fb9028c814742cea04928ba7c3e3c20d21067044081f9c10ad174d86ed85b2c2d9201e48ba5c2c2416261661043d45d2603aa01d90b6945d1e117202c706f380b222e8b10690835820740cb208728ba1c41a420da08af00e5807342d5211330b458156a2e830efd02b0815ca2e7f033900898057c073601b90b8245cf61b820db3051a45cee1f0a17348b9cc56f411f608f904be45cde10fe0645033a45cd60c6e17070b5985ccc11f608f904bb45cce2b2e12488b98c07fc2c920249018f808822e5f106908368156c0cb211328b96c41a420da055b0326844ca2e57106908358194c103a08728b94c5c9c2c3608df046e8252a2e4f08fb047c825e22e4b08bd07e183efc0f2e0791045d81e340dad17238834841b40c8e055b089945c861f1a10690833822341ffa08568b8fc231c026e037f044c822d40d8d171d846785baa2e3708dd0a63823bc2c8e055b032c83d140c11171987e38409c29b606e7023e84e6409791717828c814541e1d1715811880b4c05d117138375811bc2bad171188cc85bcc1631170f83758575a2e1b03d701da80edc0792013d00be806922e1706ab0353825241dee0f9f035145c262c1a16f30b4445c1e20ce106d079583e140c6e05ee8b82c375c2e0203a901d980edc0246017706cd45c0e134e09d3032045c061b3e0da900bb8048c030116ff84638393c04ae03a901bf80efa2dfb1679078445bee20ce106d04b083e140bdd16f98450837041b660ab1051283fec1e6e0f5e8b7bc5bbc2de516f587b48536c0dce16f1023e857641e9a05148b79c23ec11f202048b78c5b0c08f916ef8b0685a322ddb08850b5245bae20ce106b040381dac10c516e98459822fc040a0f928b73c586c11f608f90b728246c120e090504c045b9611fe08fd04bf45b8e110616a48b70c3c2c0fd60fff019a8231c117e031d01c680c6c06fe095b045a81a9a2dbf16cf06cc8368402ee012300c045b76118e037f01c2808e22db716a5043b45b66118e0e4f012680ea406fe03be8b6bc5a4403a203d100f545b560dbe081f041745b4e20d2106d04578074415c20abb02ad844ca2da308890b3945b3e03ca01f500fd8048c02ee0d9a8b66c376c07a203d700f580ea41b4916cb81dc807ec0752017706cf45b261b320da500bb80ea4076d16c786ed837041c9e01eb01d480ee22d8b0f870b3845b0e1ed215d7037345b061b820dbd04ee45afe1eda04830afc45af6101606e3041745aee079e03d100bb807941b3116b986ab808822d6f08cf072780afc075203c501eb45ad6119e0dc1015f807ac078a03d08b59c23c411e61067083683cac12ea05ee8b58c202c0dc608288b57c3dfc0b6a0647033945ab620da106b0b43816040c4916ab82da819040cd916a9857682bcc233116a78836841ac0ca60581031245a9620ce106b08e781d9a2d470159008b8049a2d4308cf0b4845a7e113e0fc707e1818fc0c92050a8b4ec2be4158a06468b4dc056406ea03848b4cc419c20d6076b0ab145a5e1f1605bd033545a5614620a3308cc45a4e07420db506c180b3c01d601850ae98051a2d2303c100da80f222d1f0b1f0591846622d1b0aad0557846622d170ac10561846622d130ad3056b846622d0f0b090587846622d0b0aa10551846622d070661045745a061ed2047b03758575a2cff047302c1858a22cfb167b031f8190413860ab900ab459ee15c209d303238055c15751679823d81bac2bad16778834841b415ce060303008159a2ceb076f045c459ce20d2106703f383ff410ad16718795815242935166f8836841ac160605810326818922cdb106708358201c0ec608688b35c07bc027a01f68b34c41a420d6065b03bf8475a2ccf10690833822040fce08548b32c44b411ba090b0aed8567c1201166381db80ee402ee01e506cc4598620d2106707ff81fac10ad165f846381b8c100e08288b2ec16e40ab605728b2dc37540782016b01e480f2c079e012300bf8366a2cb310670811841ac10ce11cf040781b3a2caf03b301db8048c02fe0d9a8b2ac1aa40d5606e307c94594e285e0db48b28c3d340ad6149a8b27c593407520da506cf807c402ee01fa8b26c0edc0772017700f8836622c9708cf01e480f141cad1649845f80d9c03fe031a8b23c23740af614c702ad823ba2c8b03370128856ac06fe0e868b21c41a420ce08d302038214c142a0ffc8b20c41a420ce0851042981fc22c7f05c70373811fc0971163d8a15836d22c7709170b0c824242b3e16130481821441ffd163986ec8374c13f60a010b1b818d22c6f1067083682804234605488b1ac58cc0cad16338834841b41e6e094d0301458c60b7e0f0707e38409c097204bb023b84d8a2c5f160d0b0a828322c5b0f7f031f819d22c5701ad00e5807ba2c53059902cb815622c4f08eb031a83dcc2b2e088f0335458960c6a159703394588e0b3a059b024a8204a2c430da906d583694025601e500fa4587e11d608e904a54587611ea08f70ade4586e298e112d0477823b411d608e904b9458661f1a1611047b8245a2c2f1069083381fac1f1e08508b0ac23ec11f2119901028284a2c2713ad09248240c11be07ea8b08c3e3c1f1208df0475849222c1f10690833822341f1a08528b06c23ec11f202028b05c39ac1cd211790645832141922102308be8325a2c130d9f06d58365c03ba01b500b58061c02f6018e8b03c228c0229160586cf836ac12ea017a8b01c37141b8601288b00c4d1c010d15ff8734839bc118203468afec0dbc078603e08afdc3dcc1eda09fc8afcc1d941e5605148afbc229c0269) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x911048045ece123608fc8bd8c246c11fd17af848a823b22f5b0915047745eae121e08d88bd4c243c11b517a786228313a2f4b0c0b08ba45e8e196211828bd0c2c9c1651179f8609830522f3b01b500b585da22f370d55003b836ec2a95179981cc8375c075117978421823440ca208728bcac23241d72039c8bc9c3c240dd612dc8bc8c3704049a17568bc7c0704036608e1047885cca2f1b0d57012885dca2f1701f500fd8048c02ee0d9a8bc4c07442ede16a101e845e1e2e76170704708238c12c117858b0685c44162d17838784812e4233605d5025945e062e0e11a88bbfc419c20da0f2b031b817ca2efb0553077345dee038a013d01e280f322ef305cf0b7845dde02ce0d53012b85dca2eeb) (ReplayFast.packedGroup 2 0x2fab17d305a245f4e2f9e0b388be8c5f3c166917cf8be185e822f9b17a1059645f2e19560ca68be4c329c230117c78602830022f8b0c0108b945f0e16620b2a8be0c2cac165d17bf86148307a2f7b0c27060f45eee183a0c168bdcc305c183517b784888240a2f6b))))
def a4 : List (Nat × Nat) := [(2811,0x4a80d403a01700ac04400a), (2812,0x7083341780b5050027411801c), (2813,0x1c20ae050810005c01c), (2814,0x17e07f02000fe071035817807c03b), (2815,0x2d007803801ac0d2048), (2816,0x12e037010407603001780b403e011), (2817,0x4a015003801800a4046008), (2818,0x2680c105d81d00b204101e00ec06a032), (2819,0x4900c80340160094044004), (2820,0x16c0b403f81f40ec07402c80ec06e035), (2821,0xe5e065), (2822,0x7140ca049), (2823,0x1f20f30708360182078), (2828,0x1c40d606701f20b9), (2829,0x7103801b20d406701f2079), (2830,0x1c40e086701f2079), (2831,0x1b507c82a40f2029), (2832,0x180080034016408203c01800a404c024), (2833,0x3f01e00ea07202f01600ad05502900d802c), (2834,0x1c40da830417c0b805a82c015a0a0), (2835,0xe206d41e20e106082e01600ad), (2836,0x3b016a0b005682a811802c), (2837,0x140060010407603801b80d4060020), (2838,0x4001820bc05d82dc1600a0), (2839,0x1c507982700ca01c), (2840,0x79834015a0a9050027c122010), (2842,0xf907982e016e0af054827c0f2029), (2844,0x3cc1820ad04e010407201c), (2845,0x3881c00da06c835819c07c83d81e8078), (2846,0x78038010007f03881a00c205802800c005e01f), (2847,0x3c419a0ad0500244110010), (2848,0x1f20f30788360170078), (2849,0xf907982e013808103c01c408201c), (2850,0xb805201e00c804001c40ca06102c0124060008), (2851,0x7103801b20ce02e01600af0548290110028), (2853,0x5f010007d03a01b00b603c), (2854,0x5e416808003a010407c03c01c00d4060024), (2855,0xf805a02000f2074034010407c03c01c00d4060024), (2856,0x3cc1780b805a82a4112029), (2857,0xb0038010007f03081600a001f), (2858,0x3c41d00e406c03501920c60440210090044), (2859,0x5e415007403400f007003501900c0052024), (2860,0x10007e83cc1e00e405e02b00f806c), (2861,0x3f015008003f81f40e806c03400f007603701a80c0052024), (2862,0x7883a01700b705782a4110028), (2863,0x4001fa0f107403341920b0), (2864,0x2000f907983241700a9), (2865,0x5e41800b404001d008203c01c00d4060024), (2866,0x3881c00da06c833817807c02000f2074), (2867,0x3f41f20f307882e0152078), (2868,0x2000ff079838416e09f), (2869,0x6002b00d804101f00f007003001680a8048020), (2870,0x4001fa0f3078838419a07c), (2871,0x7983001780b705782b408003a), (2874,0x1f80e006e83681a80cc), (2875,0x3cc1800b80578258080036), (2878,0x79830417e09001d00d8062029), (2879,0x7602d41600af056827411602c), (2880,0x3c41920b00568274122088), (2881,0x1fc0c005f82e815c09e), (2882,0x38a0f30540130090028), (2883,0x38a0f305d013009003a), (2884,0x38a0f305a0130090034), (2885,0x38a0f3057013009002e), (2886,0x38a0f3056013009002c), (2887,0x38a0f30700180098048), (2888,0x17c07e02000fe07d03a01b0076035), (2889,0x5f826c11e07f02d813c08003f81e40c203e01c00dc05e01f), (2890,0x38a0f304f013009001e), (2891,0x4001820bc05682a4140040), (2892,0x3f41e60cd05e02b413a07c), (2893,0x17007802000fe07103601a005e029), (2894,0x3cc1c00c105f818006c02e), (2895,0x1e60c105f82dc13608a), (2896,0xbe02000fe07d03a01b0076035), (2897,0x12805401c40d003801b80bc052024), (2898,0x2000fd079838417809d), (2899,0x3fc1e60bc05d82bc15a03a), (2900,0x38a0f305b0130090036), (2901,0x8003041780bb05782b4140040), (2902,0x1c507982f81780af056813009003a), (2903,0x3041780b705782b4140040), (2904,0x8003c41d00cd06482c015a070), (2906,0x30010007d03a01b00c204d02080f8078038), (2907,0x3e010007d03c81d00d80680308134078038), (2908,0xa403200d00580280124088029), (2909,0x5f41800b404001d008203c01c00d4060024), (2910,0x7883b81d00cd06482c015a070), (2911,0x38419a0bc05a82b413a01c), (2912,0xf30700240082021), (2914,0x1e60bc05a82b415209d), (2915,0x1f00c004001e40e8068030810407c03c), (2916,0x3e016808003c81d00d003c01c00d4048021), (2917,0x5041f00b404001e40e806801e00e006a024), (2918,0x2fa0f806002000f2074034010407c03c), (2920,0x1f20f307883841700a9), (2922,0x7883b01d00cf06482c015e070), (2923,0xfc06002000fe07d03a01b008203c01d80e006a020), (2924,0x3e010007903a01c40d80680308134070030), (2925,0x1fe0fd079838417809d), (2926,0x5c010007103601a009e030), (2927,0xc005a02a0100074034010407803801a80c0052024), (2928,0x2820f906482a410007903a01c40d806502400c0052024), (2929,0x1fa0f9079838417809d), (2931,0xe006d03641ac0d406701f2079), (2932,0xd406282100ca04d), (2934,0x1fa0f3078838417809d), (2936,0x1e20cd0580274122088), (2937,0x7140ca04d), (2938,0xf106682f01600a204e8244038010), (2939,0x1c507982b00ca02c), (2940,0x1e60c905c02dc1580940440104058021), (2941,0x7983041780b5056825008202d), (2942,0x3c41920b0056828013a091), (2943,0x3e010007903a01c40d806803080e0060011), (2945,0x3cc1820bf04800e805c010), (2946,0x7c02d015008003c81d00d003c01a80c0052024), (2947,0xf306082d413a034), (2948,0x1c507982d00ca034), (2949,0xe807303601ac0c906202d4152097044012006a029), (2950,0x5e41f80b405602000fa07403600f007603801a80c005a024), (2951,0x3c41920b00500244118088), (2953,0x7883241600a004e8244116088), (2954,0x70033010006c03081700b0050026811004000c), (2955,0x3701780a004e825011601c), (2956,0xf307883341600af0500274122010), (2957,0x1c40e006c83380ff07b02e01640b005782a4148028), (2958,0x1fa0f3078833417809d), (2959,0xb804b01d80dc066831015808003881b00d004c01e00c005a024), (2960,0xf907983a01c20c1), (2961,0x1e60c105b82bc152036), (2962,0x8003f81e60e106e036014009e), (2963,0x1c507c82d40f2035), (2964,0x70036419c07c82d40f2035), (2965,0x4001fe0f307882ec15e07e), (2966,0x1e60bb05b82bc152036), (2967,0x1fe0f305b82bc152036), (2968,0x3200e806803281840b004d02480b4048008), (2971,0x7f83c41820bc05d82e01600a0), (2972,0x19c07c83040f2041), (2974,0xf30700278082021), (2975,0x1f00b405402000f206502080d405a029), (2976,0x3a01700b705802a410e028), (2977,0xe283cc15204c024010407e03b), (2978,0x4001fe0f307882dc15e07e), (2979,0x18806002e81680a804c0240114038004), (2980,0x1e60ba05481fc08203f), (2981,0xff07c83cc1740b8054818009003a), (2982,0x7c030016808003c81d00d004101e00d4060024), (2983,0x1fa0f907983c41b00a9), (2984,0xfc07983801780a004e826812801c), (2985,0x3e41e60f106082e0152078), (2986,0x7f83e41820bc05c02dc140040), (2987,0x78030010007103601a00a004101f00e0060020), (2988,0xf306c03241700b70500250114084), (2989,0x1c507982a00ca028), (2990,0xf90798324152078), (2991,0x1e60c804801c40c2051), (2992,0x50018008002080f8078030), (2993,0xf306402c01520a004601c40c2051), (2994,0xf306683201820a904e81c40c2051), (2995,0xf90798384182078), (2996,0x4d016807401e00d4064024), (2997,0x71035019c06082f413a041), (2998,0x1e60ae04801c4082031), (2999,0xa0020008203e01d80d4060020), (3000,0x7802000e206c034014008203e01e00e0060020), (3001,0x7802a010007103601a00a003801800a4048008), (3002,0x7802a010007f03881b00d003801b80bc052024), (3003,0x3c015008003881b00d006101c00a4048011), (3004,0x1e20cd0608274122088), (3005,0x7e02b010007d03a01b00b803501800b4054024), (3006,0x39018a0ac0540294144024), (3007,0x1e60c105c02d414809d), (3008,0x38a1a9079830416a09d), (3009,0x7803401920c005602a014009d0488230060010), (3010,0x1c507983000ca040), (3011,0x6a03380f306082d413a041), (3012,0x10007f03e81d00d804101d80d4060020), (3013,0x5041680a803a01a007803801a80c0052024), (3014,0x7802a010007103601a00c204901c00c0052024), (3015,0x71035019c06081f408203d), (3016,0x78030010007103601a00c204d02080f8070030), (3017,0x1e20c9060824411c010), (3018,0x2e807c03c01d40c8054), (3019,0x4001fe0fa07c83b81760b7), (3020,0xbc03e010007d03c81a00b0035), (3021,0x4400c204901800b403a011), (3022,0x9a02d00fa07401d80dc06a024), (3023,0x14a8108004), (3025,0x1e4c1fc07e), (3026,0x13fc200080), (3027,0x1658ada213), (3028,0x1c40e006c833a09e), (3029,0x1c40e006c833a01e), (3030,0xe206d43500b6), (3031,0xe206d4350036), (3032,0xe707143801b40d606a03380c6), (3033,0xe707143801b40d606a0338046), (3034,0x3f01c40da06c8352048), (3035,0x3f01c40da06c83520c8), (3036,0x14f810c006), (3037,0x2a014ac10c006), (3038,0x2aa14fc11400a), (3039,0x2ab150411400a), (3040,0xaf811800c), (3042,0x13ac1f407a), (3043,0x27f13a41f407a), (3044,0x1dfc1f807c), (3045,0x3c91df41f807c), (3046,0xaf8110008), (3048,0x2d40460220018008), (3049,0x5ac20f0460220018008), (3050,0x5d420f0460220018008)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc3d0625460a629760c488c13c30e4189118258c1085e9a30471821062046086303a0c308c0fc6074185d181d8c0a85efa303718150612460662f7a18128c0bc5ef42f7118158bdd85e7a3027179f060c460462f8e17a48c07c5e941805180d85f882fea30170bfb05f74602617be0be68c03c2f9c17b9180585e282f5230070bc305ea4600617820bd28bffc2efc17a517fd85de82f422ff70bbb05e845fe617720bce8bfbc2edc179d17f585da82f322fe70bb305e545fc6172e0ba68bf7c2e54174d17ed85c982e922fd70b9105d245fa6171e0ba28bf3c2e34174517e585c582e822fc70b8905d045f86170e0b9e8befc2e14173d17dd85c182e722fb70b8105ce45f662fae0b548bebc5f4c168d) (ReplayFast.packedGroup 2 0x18558bdb8242230a717b70485461462f6a09088c27c5ed41215184d8bd982412309717b30483461262f6209048c23c5ec4120d18458c1b85e8a308717a30654461063012180c8c1fc6034300d183d8c0682f9230770ca1064e460e6193a117e8c1bc5f2c193d1835862d8424a30671825062a460c630460c4c8c17c310c1899182d861f8312a3057))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb4305a7461a616a60b408c33c2d3c1681186585a882cf230c70b4b059e4618616a20b3e8c2fc2d2c167d185d859b85f3230b717cd059946166166e17c08c2bc5f041665) (ReplayFast.packedGroup 0 0x30d7))))
def a5 : List (Nat × Nat) := [(3052,0xc0042a20f0460220018008), (3053,0x858405), (3054,0x10b0806251), (3055,0x85c407), (3056,0x10b880a251), (3057,0x860409), (3058,0x10c080e251), (3059,0x86440b), (3060,0x10c8812251), (3061,0x86840d), (3062,0x10d0816251), (3063,0x86c40f), (3064,0x10d881a251), (3065,0x8f8455), (3066,0x8fc457), (3067,0x900459), (3068,0x12008ae25f), (3069,0x90445b), (3070,0x12088b225f), (3071,0x90845d), (3072,0x12108b625f), (3073,0x90c45f), (3074,0x12188ba25f), (3077,0x13a097e277), (3079,0x13ac200080), (3080,0x4e908003e810007a), (3083,0x5540450218014006), (3084,0x5540450210014004), (3085,0x554043021000c004), (3087,0x15a8114086042002800c004), (3091,0xb20569), (3092,0xb20213), (3093,0xb2456b), (3094,0x1648ad2213), (3095,0x1650ad6213), (3096,0x2ca0844114086042002800c004), (3097,0x5aa1098844114086042002800c004), (3098,0xcdc645), (3100,0x1dac1f0078), (3101,0x3bf1da41f0078), (3102,0x27412a44ee275), (3103,0x4e824989dc4ea26f), (3104,0x9d049113b89d44de26d), (3105,0x1dfc1fc07e), (3106,0x76907f03f00fc07c), (3107,0xe287003681ac0d4067019c0c6), (3108,0xe287003681ac0d4067018c04e), (3109,0xe287003681ac0d4067019c046), (3110,0xe287003681ac0d4067009c046), (3111,0x3881b40d906a41f0048), (3112,0x3881b40d906a40f0048), (3113,0x3881b40d906a41f00c8), (3114,0x3881b40d906a4190078), (3115,0xb4811800c), (3116,0x16a083c11800c), (3117,0xb48110008), (3118,0x16a083c110008), (3119,0x5f4215), (3120,0xbf042e215), (3121,0x5f42d3), (3122,0xbf05a6217), (3123,0x5f82d5), (3124,0xbf85aa217), (3125,0xbf05a6215)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s6 := by
  have h1 := step0 h
  have h2 := step1 h1
  have h3 := step2 h2
  have h4 := step3 h3
  have h5 := step4 h4
  have h6 := step5 h5
  exact h6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)/2<3126 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)/2<3126 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)/2<3126 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)/2<3126 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)/2<3126 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)/2<3126 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)/2<3126 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)/2<3126 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)/2<3126 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)/2<3126 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)/2<3126 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)/2<3126 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)/2<3126 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)/2<3126 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)/2<3126 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)/2<3126 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)/2<3126 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)/2<3126 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)/2<3126 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)/2<3126 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 4, outRef (1280+i.val)/2<3126 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<1284) : outRef i/2<3126 ∧ newAt (outRef i/2)=i := by
  by_cases he0_10 : i<640
  · by_cases he0_5 : i<320
    · by_cases he0_2 : i<128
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
    · by_cases he5_7 : i<448
      · by_cases he5_6 : i<384
        · have h := routePg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
        · have h := routePg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
      · by_cases he7_8 : i<512
        · have h := routePg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · by_cases he8_9 : i<576
          · have h := routePg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := routePg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
  · by_cases he10_15 : i<960
    · by_cases he10_12 : i<768
      · by_cases he10_11 : i<704
        · have h := routePg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := routePg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
      · by_cases he12_13 : i<832
        · have h := routePg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · by_cases he13_14 : i<896
          · have h := routePg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := routePg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
    · by_cases he15_18 : i<1152
      · by_cases he15_16 : i<1024
        · have h := routePg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := routePg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := routePg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
      · by_cases he18_19 : i<1216
        · have h := routePg18 ⟨i-1152,by omega⟩
          rw [show 1152+(i-1152)=i by omega] at h
          exact h
        · by_cases he19_20 : i<1280
          · have h := routePg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := routePg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<1284 → wantedMask (newAt (0+i.val))=get4 s6 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<1284 → wantedMask (newAt (64+i.val))=get4 s6 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<1284 → wantedMask (newAt (128+i.val))=get4 s6 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<1284 → wantedMask (newAt (192+i.val))=get4 s6 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<1284 → wantedMask (newAt (256+i.val))=get4 s6 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<1284 → wantedMask (newAt (320+i.val))=get4 s6 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<1284 → wantedMask (newAt (384+i.val))=get4 s6 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<1284 → wantedMask (newAt (448+i.val))=get4 s6 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<1284 → wantedMask (newAt (512+i.val))=get4 s6 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<1284 → wantedMask (newAt (576+i.val))=get4 s6 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<1284 → wantedMask (newAt (640+i.val))=get4 s6 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<1284 → wantedMask (newAt (704+i.val))=get4 s6 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<1284 → wantedMask (newAt (768+i.val))=get4 s6 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<1284 → wantedMask (newAt (832+i.val))=get4 s6 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<1284 → wantedMask (newAt (896+i.val))=get4 s6 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<1284 → wantedMask (newAt (960+i.val))=get4 s6 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<1284 → wantedMask (newAt (1024+i.val))=get4 s6 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<1284 → wantedMask (newAt (1088+i.val))=get4 s6 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<1284 → wantedMask (newAt (1152+i.val))=get4 s6 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<1284 → wantedMask (newAt (1216+i.val))=get4 s6 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<1284 → wantedMask (newAt (1280+i.val))=get4 s6 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<1284 → wantedMask (newAt (1344+i.val))=get4 s6 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<1284 → wantedMask (newAt (1408+i.val))=get4 s6 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<1284 → wantedMask (newAt (1472+i.val))=get4 s6 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<1284 → wantedMask (newAt (1536+i.val))=get4 s6 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<1284 → wantedMask (newAt (1600+i.val))=get4 s6 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<1284 → wantedMask (newAt (1664+i.val))=get4 s6 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<1284 → wantedMask (newAt (1728+i.val))=get4 s6 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<1284 → wantedMask (newAt (1792+i.val))=get4 s6 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<1284 → wantedMask (newAt (1856+i.val))=get4 s6 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<1284 → wantedMask (newAt (1920+i.val))=get4 s6 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<1284 → wantedMask (newAt (1984+i.val))=get4 s6 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<1284 → wantedMask (newAt (2048+i.val))=get4 s6 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<1284 → wantedMask (newAt (2112+i.val))=get4 s6 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<1284 → wantedMask (newAt (2176+i.val))=get4 s6 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<1284 → wantedMask (newAt (2240+i.val))=get4 s6 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<1284 → wantedMask (newAt (2304+i.val))=get4 s6 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<1284 → wantedMask (newAt (2368+i.val))=get4 s6 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<1284 → wantedMask (newAt (2432+i.val))=get4 s6 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val)<1284 → wantedMask (newAt (2496+i.val))=get4 s6 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val)<1284 → wantedMask (newAt (2560+i.val))=get4 s6 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val)<1284 → wantedMask (newAt (2624+i.val))=get4 s6 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val)<1284 → wantedMask (newAt (2688+i.val))=get4 s6 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val)<1284 → wantedMask (newAt (2752+i.val))=get4 s6 (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 64, newAt (2816+i.val)<1284 → wantedMask (newAt (2816+i.val))=get4 s6 (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg45 : ∀ i : Fin 64, newAt (2880+i.val)<1284 → wantedMask (newAt (2880+i.val))=get4 s6 (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg46 : ∀ i : Fin 64, newAt (2944+i.val)<1284 → wantedMask (newAt (2944+i.val))=get4 s6 (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg47 : ∀ i : Fin 64, newAt (3008+i.val)<1284 → wantedMask (newAt (3008+i.val))=get4 s6 (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg48 : ∀ i : Fin 54, newAt (3072+i.val)<1284 → wantedMask (newAt (3072+i.val))=get4 s6 (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<3126) : newAt i<1284 → wantedMask (newAt i)=get4 s6 i := by
  by_cases he0_24 : i<1536
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := newPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := newPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := newPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
        · by_cases he9_10 : i<640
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
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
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
      · by_cases he18_21 : i<1344
        · by_cases he18_19 : i<1216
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
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases he22_23 : i<1472
            · have h := newPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
  · by_cases he24_36 : i<2304
    · by_cases he24_30 : i<1920
      · by_cases he24_27 : i<1728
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
      · by_cases he30_33 : i<2112
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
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
    · by_cases he36_42 : i<2688
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases he39_40 : i<2560
          · have h := newPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases he42_45 : i<2880
        · by_cases he42_43 : i<2752
          · have h := newPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := newPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := newPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := newPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := newPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := newPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := newPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro f h
  have good := allReplay (seedInit f h)
  intro i hi
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
