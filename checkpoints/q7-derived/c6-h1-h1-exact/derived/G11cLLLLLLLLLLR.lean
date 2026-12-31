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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x1db001da001cb001bb001b5001a70019d0019300191001900018f001660016500162001610015b001570014e0014b0014a00135001340012800127001260012500124001210011d000ff000fd000fc000fb000d4000d3000d0000ca000be000bd000bc000bb000aa000a9000a8000a60009f0009e0009d0009200091000900008e0008b0007700076000610005a00059000550003d0003200031000270001d else (if page < 2 then 0x3d7003d6003d5003aa003a9003a6003a50037f0037e0037b0037a003540035200351003500032400323003200031700316002ff002fe002fc002f3002e8002e0002da002d8002d7002d6002d0002cf0029e00298002960029500294002920028a0026b002690026800267002650025f0024e0023c0023b002380022b002260022300205002030020100200001ff001fb001fa001f7001f4001ee001de001dc else 0x4e1004e0004df004de004dd004dc004db004da004d9004d8004d7004d6004d5004d4004d3004c9004c8004c7004c6004c5004c4004c3004c2004c1004c0004bf004be004bd004bc004bb004ba004b9004af004ae004ad004ac004ab004aa004a9004a8004a7004a6004a5004a4004a3004a2004a1004a00049f0049e0048700484004830045c0045a0045900458004200041e0041d0041c00419003f3003d9)) else (if page < 4 then 0x59f0059e0059d0059c0059b0058f0058e0058d005860058500582005800057e0057d0057c005780056300562005570055600553005520054a0054900546005430053a005390052e0052d0052a0051c0051a005140051200511005100050f0050e0050d0050c0050b0050a0050900508005070050600505005040050300502004f7004f6004f5004f4004f3004f2004f1004f0004ef004ee004ed004e3004e2 else (if page < 5 then 0x620006150061200611006050060200601005fd005ee005ea005e9005e8005e7005e6005e5005e4005e3005e2005e1005e0005df005de005dd005dc005db005da005d9005ce005cd005cc005cb005ca005c9005c8005c7005c6005c5005c4005c3005c2005c1005c0005bf005be005bd005bc005bb005b0005af005ae005ad005ac005ab005aa005a9005a8005a7005a6005a5005a4005a3005a2005a1005a0 else 0x73900735007330073200731007300072f0072c0072b00728007080070500704006f8006f7006f4006eb006e8006e6006e5006e0006dd006dc006cf006ce006cb006ca006bc006b5006b4006b3006b1006b0006af006a2006a00069f0069e006810067e0067d006700066f0066c0066a0066300660006540065100645006420063b006300062b0062a006290062800627006260062500624006230062200621))) else (if page < 9 then (if page < 7 then 0x8b4008b000874008590084e00848008040080100800007f5007f3007d8007d7007d5007d4007d3007d1007d0007cf007c9007c8007c4007c2007c0007bf007be007bc007bb007ba007b9007ae007a3007a1007a00079f0079e0079d0079c0078f0078e0078d0078c0078b0078900788007850077a007780076b0076800759007580074a0074900748007460074500744007430074200741007400073b0073a else (if page < 8 then 0xca600ca300c9200c8e00c7300c5700c5600c5400c4e00c0500c0400c0300bfd00bd300bd200bd000bc700b7d00b7400b4200abf00abc00aba00a9b00a8d00a8c00a8700a8600a8500a8400a8300a8200a8100a7300a6d00a6100a5f00a4a00a4900a2000a1500a1200a09009e3009df009dc009d0009cf009c4009a00099e0099a00999009790096f00939009210090800906008e3008e1008e0008de008b9 else 0x115a01159011580115600fa800fa700fa600fa500fa400fa300f9600f9500f9400ea700ea500dfa00dc600dc100d8800d8700d8200d7600d7500d7400d7100d6f00d6e00d6c00d6a00d6600d6400d6300d6200d6000d5e00d5d00d5c00d5a00d5700d5600d5500d5300d5200d5000d4d00d4b00d4800d4700d4600d4300d4100d3d00d3c00d3b00d3200d3000d2d00d2c00d2700d2000d0300d0000ce900cdd)) else (if page < 10 then 0x158601585015840158301582015810157f0157e0157b015790157701575015710156d0156b01342013410133e0133c0133a013340133301332013160131501312013100130f0130e0130d0130c0130b0130a013060130401303013020130101300012ff012fb012fa012f9012e8012e7012e6012e2012de012dd012dc011f9011f8011f7011f6011f5011f4011ef011e7011e6011e50116401163011620115e else (if page < 11 then 0x15c6015c5015c4015c3015c2015c1015c0015bf015be015bd015bc015bb015ba015b9015b8015b7015b6015b5015b4015b3015b2015b1015b0015af015ae015ad015ac015ab015aa015a9015a8015a7015a6015a5015a4015a3015a2015a1015a00159f0159e0159d0159c0159b0159a015990159801597015960159501594015930159201591015900158f0158e0158d0158c0158b0158a015890158801587 else 0x160901608016050160401603016020160101600015ff015fe015fd015fc015fb015fa015f9015f8015f6015f5015f4015f3015f2015f1015f0015ef015ee015ed015ec015eb015ea015e9015e8015e7015e6015e5015e4015e3015e2015e1015e0015df015de015dd015dc015db015da015d9015d8015d7015d6015d5015d4015d3015d2015d1015d0015cf015ce015cd015cc015cb015ca015c9015c8015c7)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x167b0167a01679016650166201661016600165f0165e0165d0165c0165b0165a01659016580165501654016530165201651016500164f0164e0164d0164c0164b0164a0163401631016300162f0162e0162d0162c0162b0162a01629016280162701626016250162201621016200161f0161e0161d0161c0161b0161a01619016180161701616016130161201611016100160f0160e0160d0160c0160b0160a else (if page < 14 then 0x16f8016f7016f6016f5016f4016f3016f2016f1016f0016ee016ed016ec016eb016ea016e9016e8016e7016e6016e4016e3016e1016e0016df016de016dc016da016cb016c9016c6016c4016ac016ab016a9016a8016a5016a4016a3016a20169f0169c0169b0169a0169901698016970169401691016900168f0168e0168d0168c0168b0168a0168701684016830168201681016800167f0167e0167d0167c else 0x173f0173e0173a017360173501734017330173201731017300172f0172d0172c0172b0172a017290172801727017260172501724017230172201721017200171f0171e0171d0171c0171b0171a017190171801717017160171501714017130171201711017100170f0170e0170d0170c0170b0170a01709017080170701706017050170401703017020170101700016ff016fe016fd016fc016fb016fa016f9)) else (if page < 16 then 0x178301781017800177f0177e0177d0177c0177b0177a0177901778017770177601775017740177301772017710176f0176e0176d0176c0176b0176a017690176801767017660176501764017630176201761017600175f0175e0175d0175b0175a017590175801757017560175501754017530175201751017500174f0174e0174d0174c0174b0174a017480174701746017450174401743017420174101740 else (if page < 17 then 0x180d0180a01807018040180301800017fd017fa017f9017f6017f3017f0017ef017ec017e9017e6017e5017df017db017d8017d7017d4017d1017d0017cd017ca017c7017c6017c0017bd017af017aa017a8017a7017a6017a3017a2017a1017a00179f0179e0179d0179a0179901798017970179601795017940179301792017900178f0178e0178d0178c0178b0178a017890178801787017860178501784 else 0x18bc018b9018b8018b5018b2018b1018a8018a5018a10189e0189d0189a018970189601893018900188f0188c01889018880188501882018810187801875018720186e0186d0186a018690186601863018620185f0185c0185b018520184f0184c01848018450184401841018400183d0183c018390183601833018300182f0182c018290182601823018220181f0181e0181b0181a0181701814018110180e))) else (if page < 21 then (if page < 19 then 0x19600195d0195c019590195601955019520194f0194e0194c0194b019480194701945019420193f0193c0193b01935019310192e0192d0192a01929019230191f0191c0191b01918019150191401911019100190d0190c01909019060190301900018ff018fc018f9018f6018f3018f2018ef018ec018e9018e6018e5018e2018df018de018db018d8018d5018d4018ce018ca018c7018c6018c3018c0018bf else (if page < 20 then 0x19e6019e5019de019dd019dc019d9019d7019d5019d4019d3019d2019cd019c8019c4019c3019c2019bf019bd019bb019ba019b9019b8019b3019af019ae019ad019aa019a8019a6019a5019a4019a00199f0199e0199b01999019970199601995019940198f0198b0198a0198901986019840198301982019810197d0197c0197b0197801976019740197301972019710196e0196b0196a019670196401963 else 0x1a6801a6601a6401a6301a6201a6101a5c01a5801a5701a5601a5301a5101a4f01a4e01a4d01a4c01a4701a4301a4201a4101a3e01a3c01a3a01a3901a3801a3701a3201a2e01a2d01a2c01a2901a2701a2501a2401a2301a2201a1d01a1901a1801a1701a1401a1201a1001a0f01a0e01a0d01a0901a0501a0401a0301a01019ff019fd019fc019fb019fa019f5019f1019f0019ef019ec019ea019e8019e7)) else (if page < 23 then (if page < 22 then 0x1bdb01bd801bd301bd201bd001bb901d6901d6501bb301ba401ba001b9d01ce401ce301ce101b9701b9101b8e01b8901b8501b7d01b7801b7701d6401b7401b7301b6e01b6801b6501b4d01b4601b4401b3901b3701b3601f2101b1701b1601b1401b1101f2001ae301add01adc01ad701ad201ad001f1f01acd01ac801ac501ac001abb01ab901ab301a9a01a9801a7c01a7701a7601a7101a6d01a6c01a6b else 0x1e5c01e5a01c4b01d9401f0701f4f01c3201dc601c2301f4e01f4d01c1301f4c01f4b01f4a01f4901f4801f4701f4601f4501f4401f4301f4201f4101f4001f3f01f3e01f3d01f3c01f3b01f3a01d8301f3901ddf01c0101cfa01f3801f3701f3601f3501f3401f3301f3201f3101f3001f2f01f2e01f2d01f2c01f2b01f2a01f2901f2801f2701f2601f2501f2401f2301f2201cf001bf901bf701bde01cef) else (if page < 24 then 0x1f7901cd501f7801f7701f7601f7501f7401f7301f7201f7101f7001f6f01f6e01f6d01f6c01f6b01f6a01f6901f6801f6701f6601f6501f6401f6301f6201f6101f6001f5f01f5e01f5d01f5c01f5b01f5a01f5901f5801f5701f5601f5501cce01ccd01cc801cbd01ed401ed101ed001cb801ecb01cb701ebd01eb001f5401c9601e9601c8601c8201c7f01da101e7901f5301f5201f5101f5001c6801e64 else 0x1f8401f8301f8201f8101f8001f7f01f7e01f7d01f7c01f7b01f7a)))))
  (v >>> (20*(i%64))) &&& 1048575
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1dae3ae47548e8d1cf639cc7358e671cca39547268e391c62387c70b8e011bc2371c6db8dad1b4a365c6c68d851afe35c46b38d5f1aae35446a48d3f1a6e34bc6948d251a3a34546868d051a0233f46718cdb19a6332c65a8cad194a327464b8c8518fa31d46368c6918c231646288c49188630cc6158c25 else 0x210e4214841908120ea41c4836906b20d2419c832906320c2417482b9055208e41148219041207e40d4818902d204e40948109013201240047fc8ff11fce3f947ec8fcf1f863ee47d78fa51f363e447bd8f751ede3d947b18f591e9e3d1479d8f391e5e3cb47958f031dfa3bec77c8ef71dea3bcc7788eeb) else (if page < 3 then 0x229e45348a59149228e450c8a0913f227a44ec8959129224e44948919121223e447488d9119222e44548899109220a440c88090ff21fa43e487b90f521e643c487790ed21c2437c86e90db21ae435486990d1219e433486590c9218a42f485c90b7216a42cc85890af215642a48539099212a423c8469089 else 0x251e4a34901920123fe47f48fd91f923ee47d48f991ef23ce478c8f091df23ba476c8ec91d723aa474c8e891cf239a47248e091bf237a46ec8dc91b7236a46cc8d891af2352469c8d291a3234246748c7918b2312461c8c2918322f645e48bb917522e645c48b7916d22d645a48b3915922ae45548a99151)) else (if page < 6 then (if page < 5 then 0x2986525ca4a94932922523ca46948b2912521ca42948128fe51f4a3d947928ee51d4a39947128de51b4a35946928ce4fdc9fa93f327e24fbc9f693eb27d24f9c9f193e127be4f749ed93d927ae4f549e993d1279e4f2c9e293c3256a4ab495592a9254e4a9495192a1253e4a7494d9299252e4a549499291 else 0x2abe5564aab95512a9e5524aa3953f2a6654a48e5909120de41247918f211e3e3c7478b8f091bae35ecc34917f22fa44b48118f951f0a3e0c79f8f131e163c1c6f498bd30d6619cc32986129e653c4a7794ed29d653a4a7394e529c65384a6f94dd29b65364a6b94d529a65344a6794cd29965324a6394c5) else (if page < 7 then 0x2cbe5974b2d96592cae5954b29964f2c9a592cb2396452c865904b1f963d2c7658e4b1b96352c5a58acb1296232c3a586cb0c960f2c1a582cb0095ff2bfa57e4afb95f52be257bcaf695eb2baa5734ae295c32b7a56ecada95b32b5a56acad295a32b3a5634ac595812afe55e4abb95712ade55a4ab39561 else 0x211641f46a78cfb19ea33ac6628cbd1926618cb7d96f92dee5bd4b7996f12dde5bb4b7596e72dca5b8cb6f96dd2dae5b54b6796cd2d965b24b6396c52d865b04b5f96bd2d6a5accb5896af2d5a5aacb5496a72d4a5a8cb50969f2d325a5cb4a968b2d125a1cb3e967b2ce659c4b37966b2cd2599cb319661))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x1ffe3fbc7be8f3d1e6e3c9c76f8ecf30be6174c27984d30966124c239845307e60f4c0f981d3036605cc0198012fea5fccbf597e72fba5f6cbdf97bb2f725ec4bd597a72f3a5e6cbca978f2f125e1cbb597632ec25d14ba0973b2e6e5cbcb9397212e0e5c148f891ad2356467c8c0914521f6431c84b9093 else 0x259a4b2c96492c7258a4b0c96092bf257a4aec943928525064a0493f927d24f649e493a927324e249bc936926b24d2499c932926324b2495c92a925324a2493c926924b248e49149219241247e48f491d9239246e48d49149227244a488c910921f243a486c90b921524264844907920d241648249039205) else (if page < 11 then 0x26ae4d549a99351269e4d349a59349268e4d149a1933f267a4cec99c9337266a4ccc998932f265a4cac9949327264a4c8c990931f263a4c6c98c931726224c3c986930b26124c1c982930326024bfc97e92fb25f24bdc97a92f325e24bbc97692eb25d24b8c97092df25ba4b6c96c92d725aa4b4c96892cf else 0x28365064a099411281e5034a059409280e5014a01940127fe4ff49dd93b9276e4ed49d993b1275e4eb49d593a9274e4e949d193a1273e4e749cd9399272e4e549c99391271e4e349c59389270e4e149c1938126fe4df49bd937926ee4dd49b9937126de4db49b5936926ce4d949b1936126be4d749ad9359)) else (if page < 14 then (if page < 13 then 0x1c1237e46ed8dcd31d66384c4e94fb29f253dca7a94c1297e52f4a5d94b9296e52d4a5994b1295e52aca5494a7294a528ca50949d29365264a31946128be5174a2d945928ae5154a299451289e5134a259449288e5114a219441287650e4a1b9435286650c4a17942d285650a4a13942528465084a0f941d else 0x2022403c806900b200e400c7fd8fe31fbe3f747ed8fd71faa3f4c7e88fcd1f8a3f047df8fbd1f763edc7d88fad1f563ea47d38fa31f3a3e647cb8f931f1e3e1c7c08f791ee63da47b08f5b1eae3d547a98f511e9a3d1c7a18f411e523c947828f011d6a3ac47448e831cde398472e8e491c8238b47138e13) else (if page < 15 then 0x3132624cc48988930e23fcc7f48e951f96616cc29985130866104c1198213032601cc0297f72fd25f4cbe797cd2f8e5f14bc8977f2ef65dd4bac97552e965cc4b9197152e2644e487590d9215a4294851905f20a23ff47fa8fe11efe3ddc7b88f1b1d823a847388e451c5638446fa8c3f184262ccc5094ad else 0x31fa63ecc7a98f331da63a4c7298e331ba6364c6698c5))))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 25 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else (if page < 2 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc)) else (if page < 4 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else (if page < 5 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc))) else (if page < 9 then (if page < 7 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else (if page < 8 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc)) else (if page < 10 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else (if page < 11 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else (if page < 14 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc)) else (if page < 16 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else (if page < 17 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc))) else (if page < 21 then (if page < 19 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else (if page < 20 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc)) else (if page < 23 then (if page < 22 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc) else (if page < 24 then 0xf303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc else 0xf3000b0f303cc0f3000a0f303cc0f300090f300080f303cc0f300070f303cc0f300060f303cc0f300050f303cc0f300040f303cc000c3cc0e103cc0f303cc0f303cc00083cc0f303cc00043cc0f300000f303830f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc))))) else (if page < 37 then (if page < 31 then (if page < 28 then (if page < 26 then 0xf3001607f03cc0f301fb0f303cc0f303cc07e83cc0f303cc00543cc0f303cc00503cc0f303cc004c3cc0f303cc00483cc0f301f90f303cc0f301f80f303cc0f300110f303cc0f300100f303cc0f3000f0f303cc0f3000e0f303cc00343cc07dc3cc0f303cc0f303cc0f3000c0f303cc else (if page < 27 then 0x9c3cc05a83cc0f303cc0f300260f303cc0f303cc00943cc0f303cc00903cc0f303cc008c3cc0f3002207f43cc0f300210f303cc0f303cc00803cc0f303cc007c3cc0f303cc00783cc0f3001d0f3001c0f303cc0f3001b0f303cc0f3001a0f303cc0f300190f303cc0f300180f30017 else 0xf303cc0f3033e0f303850f303cc0f303cc0f3015d0f303cc0f3002f0f303cc0cf43cc05ac3cc0f303cc0f3033c0f303cc00b83cc0f303cc0f303cc0f303cc00b43cc0f303cc0f3002c0f303cc0f3002b0f303cc0f303cc0f303cc00a83cc0f303cc0f300290f303cc0f300280f303cc)) else (if page < 29 then 0xf303cc00ec3cc0f303cc00e83890d1c3cc00e43cc00e00370f303460f303450f303cc0f300360f303cc0f300350f303440f303880f303430f303cc0f300340f303cc0f300330f303420e1c3cc0d043cc0f303cc00c83cc0f303cc00c43cc0d003860f303cc0f3033f0f303cc0f30030 else (if page < 30 then 0xf300470118045011004301080410f303cc01003cc0f303cc0f303cc08e43cc0f303cc00fc3cc0f303cc08e03cc0f303cc0f303cc0f3038b0f303cc0f3003e0f3034b0f3034a0f303cc0f3003d0f303cc0f3038a0f303cc0f303cc0f303b80f303cc0f3003c0f303490f303cc0d203cc else 0xe3c23d015435c0e380540d6c38d014c3cc0f3035a0f3005201443590f303cc0d600500d5c3560d54354013c3530f303cc0d4804e0d44350058423c013404c08ec3cc0f303cc012c04a012434f08e834e05c417005bc16e0e303cc05b43cc05803cc0f303cc057c16c057834d012034c))) else (if page < 34 then (if page < 32 then 0x8fc3920de40610f303910ee806008f83cc0f303b9017c05e0de03900ddc3760dd405d0dd03730dc837101703700edc3cc0f3036f016c36e0db436c0dac05a0da83cc0f3036901643680d9c3660d940580d903cc0f30363015c3620d841640d800560d7c3cc0f303cc0d78163058835d else (if page < 33 then 0xf301fe0f303cc0f3007b0f3007a05cc07901e007701d807501d00730e500720f303cc01c40700f303930f303cc0f3017201bc06e01b406c01ac3cc0f303cc0f3006a0f300690f300680f303cc019c06605940650f303cc0f303cc0f303cc019037f0df837d0df00630dec3cc0de8062 else 0x2900a3080c0a202840a0027c09e027409c0e643cc0f303cc0f3009b02680990260398025c0960254094024c0920244090080808f0f303cc0f3008e0f3008d023008b02280890220397021c08602143960e543cc0f303cc0f3008408040830800174020808107fc08001fc07e01f407c)) else (if page < 35 then 0x5a0167033c0ce03340cc032c0ca03240c8031c0c603143cc0f303cc0f303cc0f300c4030c0c203040c002fc0be02f40bc02ec20402e80b902e00b702d839a0f303cc0f303cc0f3016602d40b402cc0b202c40b002bc0ae02b40ac02ac0aa02a43cc0f303cc0f300a80f300a702980a5 else (if page < 36 then 0x3ec0fa03e40f803dc0f603d420903d03cc0f303cc03cc3cc03c80f103c00ef03b80ed03b00eb03a80e903a00e705d40e60f303cc0f300e503900e303880e103800df03780dd0370208081c0db03680d903600d708180d60f303cc0f303cc0f303cc03543cc03500d303480d10340205 else 0x9c427009bc26e0f3026d09b026b09a826909a0267099826509903cc0f303cc0f302630988261098025f097825d09703cc096c25a0964258095c2560954254094c2520f303cc0f303cc0f30251094024f093824d093024b09283cc0924248091c2460914244090c242090424003f40fc)))) else (if page < 43 then (if page < 40 then (if page < 38 then 0xa582950a502930a482910a4028f0a3828d0a3028b0f303cc0a282890a202870a182850a102830a082810a0027f09f827d09f027b09e827909e027709d83cc0f3010f0f303cc0f3010e043410c042c10a0424108041c1060414104040c102040410003fc0fe0f303cc09d427409cc272 else (if page < 39 then 0xb4c2d20b442d00b3c2ce0b342cc0b2c2ca0b242c80b1c2c60b142c40b0c2c20b042c00afc2be0af42bc0aec2ba0ae42b80adc2b60ad43cc0ad02b30ac82b10ac02af0ab82ad0ab02ab0aa82a90aa02a70a982a50a902a30a882a10a803cc0f3029f0a7829d0a7029b0a682990a60297 else 0xbcc2f20f303cc049812504901230488121048011f04783cc047411c046c11a0464118045c1160454114044c3cc04483cc0f3011104403cc0f303cc0bc42f00bbc2ee0bb42ec0bac2ea0ba42e80b9c2e60b942e40b8c2e20b842e00b7c2de0b742dc0b6c2da0b642d80b5c2d60b542d4)) else (if page < 41 then 0x4cc13204c413004bc12e04b412c04ac12a04a4128049c3cc0c843200c7c31e0c7431c0c6c31a0c643180c5c3160c543140c4c3120c443100f303cc0c3c30e0c3430c0c2c30a0c243080c1c3060c143040c0c3020c043000bfc2fe0f303cc0bf42fc0bec2fa0be42f80bdc2f60bd42f4 else (if page < 42 then 0xf303cc0ce03370cd8335055c1560554154054c1520544150053c14e053414c052c14a0524148051c1460514144050c142050414004fc3340ccc3320cc43300cbc32e0cb432c0cac3800ca83290ca03270c983250f303240c8c32204f813d04f013b04e813904e013704d81350f30134 else 0x61c3cc0f3018606143cc0f30184060c3cc0f3018206043cc0f3018005fc3cc0f3017e05f43cc0f3017c05ec3cc0f3017a05e43cc0f303cc05e03cc0f303cc0f303cc05dc3cc0f303cc0f301760f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc))) else (if page < 46 then (if page < 44 then 0x68019f0f3019e067419c0f3019b066819906603cc0f303cc0f303cc0f303cc0f303cc0f301970f303cc0f301960f303cc0f3019506503cc0f3019306483cc0f3019106403cc0f3018f06383cc0f3018d06303cc0f3018b0f303cc0f303cc0f303cc0f3018a06243cc0f303cc0f30188 else (if page < 45 then 0xf301c907203cc0f303cc071c1c607143cc07101c307083cc07041c006fc1be06f41bc06ec1ba06e43cc06e01b706d83cc06d41b406cc1b206c41b006bc1ae06b41ac0f303cc0f301ab06a83cc0f301a906a03cc0f301a706981a50f303cc0f303cc06901a306883cc0f303cc0f301a1 else 0xf303cc07d41f407cc1f207c41f007bc1ee07b43cc07b01eb07a83cc07a41e80f303cc079c1e60f303cc07941e4078c1e207841e0077c1de07741dc0f303cc0f301db07681d907601d707581d507501d307481d107403cc0f301cf07381cd0f303cc0f303cc07301cb07283cc0f303cc)) else (if page < 48 then (if page < 47 then 0xe903cc0e8c3cc0f303a20f303cc0f303cc08543cc0f303cc08502130f303cc0f303a10f303a00f303cc0f303cc0e7c3cc0f302120f302110f303cc08403cc083c3cc0f3039e08383cc0f303cc08343cc0e7420c0f303cc0f303cc0f3039c0e6c3cc0f303cc0f303cc082c20a0f303cc else 0xf303cc0f303cc0eb022708983cc0f303cc08943ab08903cc0f303cc0f3022308883cc0f303cc0ea83cc0ea43a80f303cc0e9c3a60f303cc08843cc088021f0f303cc0f3021e0f303cc08743cc08703cc0f303cc0f3021b08683cc0f302190f303a508603cc0f3021708583cc0f303cc) else (if page < 49 then 0xf303cc0f303cc0f303cc0f303bb0f303cc056c169056815907d815808dc2360ed83cc0f303cc0ed43b408d423408cc23208c42300ecc3b208bc22e0f303cc0f303cc0f303cc0f303cc0f303cc0f303cc0ec43b008b422c08ac3af08a83cc0f303cc0f303cc0f303cc0eb83ad08a4228 else 0x3cb0f283cc0f303c90f203cc0f303c70cec3c60f303c50f1033a0f303c30f303c20f303cc0f303cc0f303c10f303cc0f303c00f303cc0f3015c0f303cc0f303cc0e083cc0f303cc0f303cc0f303cc0f303810f303390f303bf0f303cc0ef83bd0f303cc0f303bc0f303cc0f303cc))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x96841e5a105ad03680b404b5a06d01680aeb405a02b012cac207ac07602f015ca423329085ca420f29082c9c22f2708ac9c21327081c9814c06601b00a004e0220036701b80bc04f2508ac9421325081c8420720050018008002100f00700211f08cc7c2231f085c7c20f1f082c7813c03e010007c03401600747813c05e01f008003e0160074742331d085c7420f1d082c6c22f1b08ac6c2071a04d016807401c00d804801519088c6421719083c6420b17087c5c21b17081c5812c05601b007802e01200345421b15081c5012805401a007002a01200244421711083c4420b1004800c0040011007003001110048014006002000880380190f084c3c2077807c02200f8684261a103a204d00880361408a02500a803400e006002e12103840220090028008002400c00483021808c02600b003801000782021008802400a0030010005,0xa200a0a09f409c50996096709510923090d08f708e108cb08b5089f08890873080f07e107cb07b5079f07890725070f06f906e306cd06b7065305ef05d905c305ad05970581056b055504f104db04c504af04990483046d045703f303dd03c70363034d0337032102bd02590243022d020001ea01d401a60142012c00c800640000) else (if page < 2 then (0xa4842e92107a484168e117a384568e109a3840e8a117a284568a109a2840e82119a0842e82107a084167e1179f84567e103fe03f01b80bff01b80bc03f3d08bcf422b3d081fd01e80d405bf407a03b01acec26b3b08ccec2173b083cec20b3a05d01e807c03c01d80c80553a05d01e807c03c01d80c80353709acdc23337085cdc20f37082cd80ec03e01c00dc06402600b5b81dc06e0279a84666a10b9a841e6a1059a01d007803801a80c80480149a02d00e803c01c00d4048014b501a80cc02b3308bccc22b33081f603701a80ce6211598840e5e11f9784665e10b97841e5e1059702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03e01800bc04c00ede02f013803f780bc0560279684665a10b,0x8c808b2089c08860870085a0844082e0818080207ec07d607c007aa0794077e07680752073c070e06e106cb06b5069f06710643062d0617060105eb05d50571050d04f704e104cb04b5049f043b040c03f603e003ca03b4035002ec02bd02a70291027b024e02380222020c01f601e001ca01b4015000ec0088005a002c00160000) else (0xab8526ae141ab84eeae137ab84d6ae12fab84b6ae129ab847eae11dab8466ae111ab841eae105ab03580ec05e02c015c08c016aa853eaa14daa8526aa141aa84eeaa137aa84d6aa12faa84b6aa129aa847eaa11daa8466aa111aa841eaa105aa03500e805c02c0154088014a98546a614ba9851ea6145a984fea613da984cea6131a984aea6127a98496a611ba9845ea6115a9843ea610da98426a6103a8845ea2109a8840e9e119a7842e9e107a784169a119a6842e9a107a68417081740a204da5840e92119,0x634061e060805f205dc05c605b0059a0584056e05580542052c05160500049c04860470045a0444042e0418040203ec03d603c003aa0394037e03680352033c02d802c202ac02960280026a0254023e0228021201fc01e601d001ba01a4018e01780162014c01360120010a00f400de00c800b2009c00860070005a002c00160000))) else (if page < 4 then (0x2c6115b1843ec610db18426c6103b0856ec2157b08556c2135b084bec211fb08466c210bb0841ec2105b0038010006102f01700b0020af8566be153af845ebe115af8426be103fe05f027807ff817c0ae01ffe05f02d807ff81840be01fae8566ba153ae845eba115ae840fe81840ba04dfa06102e8157e81840ba05bad853eb614dad8526b6141ad84eeb6137ad84d6b612fad84b6b6129ad847eb611dad8466b6111ad842eb6105ad03680f405e02e016c09401aac854eb2151ac851eb2145ac84ceb212bac849eb210fac8436b2103ac03600f006002c81580a8048ab853eae14d,0x71206fc06e606d006ba06a4068e06780662064c06360620060a05f405de05c80564054e05380522050c04f604e004b2048404560428041203fc03e603d003ba038c035e0330031a030402ee02d802c202ac02960280026a0254023e0228021201fc01e601d0016c01560140012a011400fe00e800d200bc00a60090002c00160000) else (if page < 5 then (0xb503a80f406e03601ac09402ab4858ed2159b4854ed2115b48426d2103b403a00e00690330190090028f20690338126ce161b3855ece155b3853ece149b38506ce137b384d6ce12fb384b6ce129b3847ece11db38466ce111b3841ece105b303980ec06e034019c08c026b28586ca157b28556ca14fb28536ca149b28506ca13bb284deca135b284beca12db284a6ca11fb28476ca119b28446ca107b28416c80e403a01b00d00650220092c615fb18576c6159b1854ec6151b1852ec6147b18516c613fb184f6c6133b184c6c612bb1849ec6125b1846ec6117,0x6d0066c06560640062a061405fe05e8058405560540052a051404fe04e804d204bc04a60490047a0464044e04380422040c03f603e0037c03660350033a0324030e02f802e202cc02b602a0028a0274025e02480232021c020601f001da01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xbc84d6f211fbc8466f2111bc842ef2107bc8416f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40e806802c00e2ee163bb8566ee153bb845eee115bb840ff81dc0ce037f207703380dff81e40ee037fe07903b815eea163ba8566ea153ba845eea115ba8426ea103fa07903a80d6e216bb8859ee2165b8856ee2157b88556e2119b8842ee2107b88416de163b78566de153b7845ede115b7840edc0ee03f01c00de06a033013bf81bc0ce02ffe06f03580beda163b6854eda117b6840fe81b409a02dfa06d03580b6d6161b5856ed614fb58536d6141b584eed612fb584b6d611fb58446d610b,0x790077a0764074e07380722070c06f60692062e05ca05b4059e05880572055c0546051804ea04bc048e04780462044c04360420040a03f403c603b0039a0384036e03580342032c0316030002ea02d402be02a80292027c0266020201d401a60190017a0164014e012000f200dc00c600b0009a0084006e00580042002c00160000)))) else (if page < 9 then (if page < 7 then (0xdb05d82741377609f04e826f7c19e09f047ee833413a08dcd056827411b5a09d048823702163c0856702153c0845702103bf85f6fe179bf85aefe167bf8596fe15bbf855efe155bf84defe135bf847efe119bf842efe107bf8416fc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf81ec0ee06fbe85e6fa16bbe8596fa161be856efa157be8556fa119be8446fa10bbe841efa105be03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03a01b00b803cfa07b02e80f7e81ec0da05dbd858ef6153bd8426f6103fe07d03d80eff81f40f605bfe07d03d81aef216bbc859ef2165bc8586f215bbc855ef2155bc84eef2137,0x8c80899086a083b080c07dd07ae07980782076c07560740072a071406fe06e806d206bc06a60690067a0664064e06380622060c05f60592052e04ca046604380422040c03f603e003ca03b4039e03880372035c0346033002cc0268020401d601a80192017c01660150012200f400c600b0009a0084006e00580042002c00160000) else (if page < 8 then (0x1f80f807a83c81c80d403a7c03d41e40e406a02d00e90007883b81d80e805801c2000f107603a01a00b00387f03bc1d40e606702b80dde20ed06682b7f41e20ed056f883b41ca0adf107683ac15b0007083781b80d00500182000e106f03601a00a00304001c20dc06c03401400608083841ba0d9fd06e835413bba0d50668277f41c20dd04ef083741b609df1070834419fe20ef068833fb01b80d0066832811804cc105f02f01700b00500102000c105f02f01600a00204001820bc05c02c01400408083fc1820bfff05f82ec16f7e0bb05b827ffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb04fe082fc1760afc105f82ec16f820bd0568276f41760ad04edf02f01760b20550268075f40be05e02ec16409a01d7d82fc1760b3bf05d82cc1377e0b704b80defc16e0b301bdf82dc1660a7f405e02e016a0b20520253c81740b605a02cc144092bb05b82cc067760b705a82cfc41620ad048f883041620adf105882bc15bd80bc05802b41540a40467602f01600ad0550290059d80bc05802b414808c0167682b411a02db105682ac11bd40ba05702ac14408a0157302d815c0a8053828804dca0b50568296f814009f04d025811c01ede05f028013e09a04b007af014009d04d025011801cdc05e028013a09a04a0073701780a004e826811801cdc05e028013a09404600736817409e04d824811401a,0x100d0fb70f610f0a0eb30e5d0e2e0dff0dd00da10d4a0cf30c9c0c6c0c3d0c0e0bdf0bb00b810b520afc0aa60a4f09f809c80999096a093b090c08dd08ae087f0850082107f207c3076d071706e806b9068a065b062c05d605800551052204f304c40495043f03e903930364033502df0289025a020401ae0158010200ac00560000) else (0x6002a013c040014007ae815009e01d00a003d6c0a804f00d805001eae054027805c02800f7f02a012607e0147f02a00fc028009fe02a012607c0147e02a00f8028009fc02a01260780147c02a00f0028009e002a01260400146002a0080028009dd02a012603a0146002a01200400140042d815009001b00a00216a0b305680d406602db705a827c06e03500fd982b413e033016807f881c10dd06b0339c00ddf103801ba0da06b035019ce08103760badd80eb6a0b4d982cb66032d680b352028ce8073fc0fffa07dfb03dfa81d7c40e3de06fed036f481a7840c3be05fdd02eec81675c0afa2051bf01fdc80e6ac0574e027a5012cd806e5402b1a00d8b005c48026020f10708306020f90788306020fd0788306020fd0788386020ff0788306020ff07e83c6000fd07d03d01d80bc03e7e83e81e80ec06e02f00f9fc0fc07d83c81d40da03d7f83f41f60bb,0xa670a1e09d5098c0943090708cb088f0853081707db079f0763072706de0695064c060305ba057d0567051004fa04e404ce04b804a2048c04760460044a04350420040b03f603e103cc03b703a2038d03780363034e03390324030f02fa02e502d002bb02a60291027c02670252022201f201c201920162013200db0085002f0000))) else (if page < 10 then (0x1890bff1017d886f1017ee1c2fb86813401ac005d6217bf85d2217bf85d77d085e1604b005aea16a8856e816988561404a0052d2107c1c08e0077f03f015007e03e00a3f81f00a803f01e0051fc0a803f01cc051f80a803e01cc051f00a803c01cc051fc0e005401f80c0028fc07002a00f80600147c038015007803000a3f81800a803f0100051f80c005401f0080028c005401cc080028e006002a00c004001467030015004e02000a3301800a80260100051900c00540120080028fe05d02a00fc03a0147e02e815007c01d00a3e01740a803c00e8051c00ba0540180074028cc05d02a009803a0146402e815004801d00a3001740a802000e8051fc0b605401f806c028fc05b02a00f80360147c02d815007801b00a38016c0a803000d80519c0b6054013806c028cc05b02a00980360147f02b815007e01700a3f015c0a803e00b8051f00ae05401e005c028e005702a00c002e0146002b815004001700a2e815c0a801d00b80516c0ae05400d805c028fe054028c0fc028fe05401f8050023fc054028c0f8028fc05401f0050023f8054028c0f0028f805401e0050023e0054028c0c0028c0054028c080028c00540100050023ba054028c074028fe05402780fc02800f7e02a013c07c014007be015009e03c00a003dc00a804f018005001e,0xf110efa0ed60ebf0ea80e840e600e3c0e250e0e0dea0dc60da20d7e0d670d430cfa0cb10c750c390bfd0bb40b6b0b220ad90a900a540a0b09c20979093008e7089e0855080c07c3077a073106e8069f0656060d05c4057b053204e904a00457040e03c5037c0340030402c8028c0250021401d8019c0160012400db009200490000) else (if page < 11 then (0x1be0da77a1b288c77a1b3ef0363118ef0365dd86c2231dd86c7ba0d7c463ba0d863005800c36a1aa88af6a1abed0353115ed0355d986a222bd986a7b20d3c457b20d47621a688af621a7ec034dd786971502a8055ab0d0444faa0cfc44faa0d075219e889f5219fea033b113ea033dd38672227d38677a60cdc44fa60ce74a19bc4c0a601368032b112e8032dcf8652225cf86579e0c9c44b9e0ca73a19288973a193e70323112e70325cd8647120290049960c5c443950c54443950c5f2818988872818ae4c311110e4c313c9061e221c9062391088722187c400a001062c30110de282ff10de28301c485fa21b,0x76d07560732071b06f706e006bc06a50681066a06460622060b05e705d005ac05950571055a0536051f050804f104cd04a90485046e044a0433040f03f803d403bd03990382036b03470323030c02e802d102ad02960272025b02370220020901e501c1019d01860162014b0127011000ec00d500be00a70083005f003b00240000) else (0x3da1e3c880c40227a43bd11ffa43bff4077623ff4077be70ee447fe70eefcc1db88ffcc1dcf943b511ff943b7f2076623ff2076be30ece3e05f00fbbe1d488f7be1d5f783a711ef783a9ee874a23dee874fdc0e8c47bdc0e97b61d088f7b61d1f6839f11ef683a1ec873a23dec873f1e02f0079d50e54473d40e4c473d40e57a61c888e7a61c9f4838f11cf48391e8871a239e8871fd00e2c473d00e379e1c488e79e1c5f383898e0170038e506fe233e50703c90df4467c90dff901bd88cf901bef1c379119f1c37be306ee233e306f3c50dd4467c50ddf881bac640b201970036b118efc369118efc36bdf06ce231,0x77a0763073f071b070406e006c906a5068e066a0653062f061805f405dd05c605a2057e05670543052c050804f104cd04b60492047b04570440041c040503e103bd03990382035e03470323030c02e802d102ad02960272025b0244022001fc01e501c101aa0186016f014b0134011000f900d500be00a70083005f003b00240000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x12488ff2408fb3403a00d12f03780bd17889225d8bc44b8b844712ec5c224c5a22289762d111e2c110c4bb16088b1588871508832e03700b912886a25989443789043312cc4821ac4621889662310ce2210bc4b311086310885a25988442f88042d9601b00589401a005081c3f9125c0e1fdc0c1fb892e060fe6050fd44970287ef0207e624b8103f580c3f1125c061f9c041f8c021f7c940ca0257f43e5123ff43e7fe07c6247fe07cbfb0f8448ffb0f8ff41ef891ff41f0fe43dd123fe43dffc07bbf70f6e46063011be61e88917e61e9fc83cf122fc83d1f8879a245f8879ff00f2c48bf00f37de1e5fb83c9,0x76907510739071506f106cc06b4068f06770652063a061505fd05e505cd05a90584056c0547052f050a04f204cd04b5049004780460043c041803f303db03b6039e03790361033c032402ff02e702cf02b70293026f02580234021d01f901e201be01a70183016c0155013e011a00f600df00bb00a4008000690045002e00170000) else (if page < 14 then (0x2f017362805400a2ea16fc447748b7a223ba45bfba05bb111dd02dedce2dc888ee716eee616e622051008adf16a443f6f8b576f0b4e21fb785a9b745a510fdba2d3db82d2c3c09e00f5aa2ca8876d4164c43b6a0b2b698b2221db4c593b4859187013801c848124012ad4555108d682aac200900084ea26a89de75135e7413567607b01da6b13044eb35898735097e2759a84c19d01e80749844ad137cc2257cc025589be6012b65f12a44df2f89573703b80dd2b893226d95c49b958497136cac24ccaa24a89b655125e54124c4db2a092b3603b00d926890a269934487930483134c98242c9624089a64b120e4a11fc4d32509032488fa269,0x7ca07b2078e07690744072c070706ef06ca06b2069a067606510639061405fc05d705bf05a70583055e0539052104fc04e404cc04a80484045f0447042303fe03e603ce03aa0385036d03480330030c02e702cf02aa0292026d02550231020c01f401cf01b70192017a0155013d011900f400dc00b7009f007a0062003d00250000) else (0x34119be48064012339197f30192c483980c9b978c92241cbc64bcb8647120e5c324e5a32289072d191e4006001032618dc477930c73928c6a23bc94637c9063311de4831ae46319e44318c740ba01d63831188df1c18971b188446f8d8c478d0c3e237c68621c6461fc6061d8d816c036c4860f11ae24308e2230688d711183f10182c46b880c1b878c17870c131a02d0069840bf622fc205fdc1c5f9117e0e2fde0c2fb88bf0617e70517df0417d62e05700bafe179c45b7f0bd37e8bca22dbf45e7bf05e3116df82f2df62f1df42f0c580ac0165e82e988a6f41756f31744453798ba7790b9e229bc85d1bc45cf,0x772075a0736071e06f906e106bc06a4067f06670642062a060605e105c905a4058c0567054f0537051f04fb04d604be04990481045c0444042c041403f003cb03b3038e0376035103390321030902e502c002a80283026b0246022e021601fe01da01b5019d01780160013b0123010b00f300cf00aa0092006d0055003000180000))) else (if page < 16 then (0x71638089978a1bfc4cbc50e03c48dff3203900c9c10dde261e086f1e046ed130f02377f003758987801bb77f1bae600700183781b6c4b7bc0dbbbb8db225bddc6dbdd86d712deea36a896f751b5e5a06d016b6e1b1c4afb70d93b68d8a257db46c7db06c312bed8362ed6360895f6b1b0f6a1b065606b015b641acc4abb18d62255d8c6b3d886af12aec4358ec23568957601aac4abb00d5b2a03500a9ac8d3a24fd6469fd6069b127eb034eeae34c893f571a6f561a67551a5e4e067013b4f1a2449ba78d17a70d0e24dd38689d34685126e9a343e96341c980cc02668a33a89274519df4419cc493a20ceba18ce2249d0c673d08671,0x7b3078e076907510739071506f006d806b3069b0676065e0646062205fd05e505c005a80583055e0546052204fd04e504c004a80483046b0446042e041603f203cd03a80390036b0353032e030902f102cd02a80290026b0253022e021601fe01e601c2019d0185016001480123010b00f300cf00aa0092006d0055003000180000) else (if page < 17 then (0xad24e923480571be8d7013c6fa33e35d19f59c9ce467009e3751aa0258dd466c6aa336b313988cc012c83a39c03f20e8c78e7463d63271918c01f905472807641518b1ca8c5ac44e2231003b2828c18f945880463e51735709b845c004634d15600b8d3459d5926c916400b8c145c80263051631728b1ab04d822c00132568ab8b3455f7e3b5f6a3aa89cfb41d4c4e7da0eab3903c80e5d58e82271eac743ea873f138f543a0f5239e89c7a91cfe7007801c3a11cb44d7d08e5fd00e5626be8072de7c729135f3e395f3c39389af9e1ca66a07501ab971c644cfcb8e37cb0e2e267e58719e54715133f2a38bf28389899f941c57931c4e66073019b8d1c144cbc60e06265e30705,0x83c080907e307ca07b1077e0758073f072606f306cd06b4069b066806420629061005dd05c4059e05850552052c051304e004ba04a104880455043c0423040b03e603c103a90385036003480323030b02e602ce02aa0285026d02480230020b01f301ce01b60192016d01550130011800f300db00b6009e00860062003d00180000) else (0x49ba4ac10f26e92fb2e51724b810f26a92b042c9aa4b6cb145892c042c97a4ae4b525722a8f9038c8ba3e40e3630a1848c01c646521e06f91948bd8b285922c06f91948681b646522b628a1448a01b645d216067917487d87283921c067915485819645521b618a0c486019662d21721e90b90d485c7fa31c0bf60ca06483017e3f518a05db0450224100bb20e8fb02bc83a3febf93fc8fe02bc82a3ec0ab20a8fdafc4fe23f00ab2f68fb8ff47dc7ea3ee46517205191947cd7c27e11f00518df46380feb993cc8e601fc6ea31407b5c89e447200f657d19e03795f47380de57d1bf1ce8dfade4ef237806f2ba8cd01acaea39406b2ba8dd8e546ed6e27711b80358d346780beb593ac8d6017c69a33405b5a89d446a00b635d16602b8d545980ae35d1a71aa8d3,0x93f0919090008cd08a7088e085b08420829080307dd07aa0784076b0738071206f906c606a006870654062e061505e205c905b005970571053e051804e504bf04a60473044d0434040103e803cf03b6039003770344031e02eb02c50292026c0246022d021401e101bb0195017c01630130010a00d700b1007e0058003200190000)))) else (if page < 21 then (if page < 19 then (0x135299d07ecd4a696e915489a407ecd3a57c1ef34e99fb9e54f26781ef34a95d07acd2a676e7153899c07acc9a5dc1df72ca964cb03be64d2ea0edb9454a26501db32e98b075ccaa62c1d732e9939954c9dc92a493240eb9934c5cd4a5241c3352989b8854426201c32f694306ddc12a093040db9834bdccba4dc19f32e977b7653b25d819f32a935066ccaa5d6dd14e8974066cb1a57c17f6cca664b302fe58d2ba0bdb64532259017b2ce94305dcb2a50c1772ce9639654b1db129892c40bb99f46f82de59d1be0b799f4afcb3a57ed794bc95e05bccea37416b2ca8dd05accea5765952bb6b8a5c4ae02d66252820a19894a4da429212900a19834b1826e60d2872c6943b425212508137292941977497823e5dd26f66ca3649b023e5d525a08d97549ad9a28d126808d,0x9590933091a08e708c108a80875084f0836080307dd07aa07840751072b070506ec06d306a0068706610648061505ef05bc05a3057d05640531050b04f204bf049904660440040d03e703c103a8038f035c0336031002f702de02ab0285025f0246022d01fa01d401bb018801620149013000fd00e400be00a50072004c00330000) else (if page < 20 then (0xc8763bc1d9eece766bb31d819ff0af75f756c2fbab2179d590bf0ad75f8563af42b1d72158eb0747ba39d1ae8c74066e48b1b4193922c6f064fc8bdc7dc5b23ee2c91e71648fc8b5c7e458e3d22c71c91638c1c1ee0e706b831c01938eec71063fbbbdbfdbdaefedec77e6f63bfbbb5bfddd8dfceec6fc77637fb8bdbfdbdae3edec71e6f638fb8b5bfdc58dfce2c6fc71637c1b9edce6e6b731b818f8eac71062fbabdb7db5aebedac75e6d63afbab5b7dd58dbceac6dc75636fb8bdb7db5ae3edac71e6d638fb8b5b7dc58dbce2c6dc71636c1b1ed8e6c6b631b018b34a989080cd3a624203750aa84d404066a533e0ff9a94d3dd32a9934c0ff,0x7d807bf07710758073f0726070d06f406db06c206a9065b0635060f05f605dd05c405ab059205790560054704f904d304ba04a10488046f0456043d0424040b03f203d903c003a7038e0375035c034302f502cf02b6029d0284026b025202390220020701ee01d501bc01a3018a01710158013f00f100cb00a50072004c00330000) else (0xea7654fd4b69fea594fd52ca7ca9653c299f4cea66d332981ff952c8507efd4be97e95b53f4aca9ea5654fd4b697ea594bd52ca5ca9652c291f48ea46d232901fb952c9107cfd4be87e85b53f42ca9ea1654fd4b687ea5943d52ca1ca9650c281f40ea06d032801f3942c71074fd0be47e45b43f22ca1e91650fd0b647e85923d42c91ca1648c241f20e906c832401d394ec7706ffd3be1fe1db4ff0eca7e87653fd3b61fe9d90fd4ec87ca7643c219f0ce866c332181bf94ac7506efd2be17e15b4bf0aca5e85652fd2b617e9590bd4ac85ca5642c211f08e846c232101bb90ec6f067fc3bddfdddb0feeec87e77643fc3b5dfe1d8efd0ec77,0x7cc07b3079a07810768074f070106db06c206a906900677065e0645062c061305c5059f0586056d0554053b0522050904f004d704890463044a0431041803ff03e603cd03b4039b034d0327030e02f502dc02c302aa02910278025f021101eb01d201b901a00187016e0155013c012300d500af0096007d0064004b003200190000))) else (if page < 23 then (if page < 22 then (0x7583976c19609bdd06d826fec1ba0dbdf06e836fd41ba0d5f206d03581a8092d5049ed8357e41820b9c105c82d7041720b7b3051d5828e94147820a104eec02e014009604a0222e411372095b904bdb827c12faa09d04ada827412b66093cb04d822eac13608bab046822f24112085c9044821f980cf781ac057ec0de06bd2067013f7034819f781a40cf6203901a80cc0640117902c8127c81840b3e40b2055f205902bd480e405a02b0150025e4072035e406e035cc04784042011c202100fc201f008c600b00380100058028008b2009b20158402b700aee01f00bd501a80573009ce017003ce00f003e52b28420394eca1080c2a1f50ea86d432a0203952c8707ffd4be9fe9db53f4eca9,0x863084e082c080a07e807c607a407680753073e071c06fa06d806c306ae06990677062e0619060405ef05cd05ab0589057405520530050e04ec04ca04b60495047404530432041103c703a603850364034302f902d802b802a502840263024301ec01d801c401b1019f017f015e014b012b010b00e500bf0071004b003200190000) else (0x17807c02000fe079034016007003788024009e049018008003e011bf02000fe0760370178077c50da82b405bc40e006c83380ad016e282d01500a50516ec357ecc1c00bb0540180051b305d82df881b50d402b405b6c0b40598288065980b3054013007403601980a3d01820b50518274129d5c4e7d0c4e3cbc4d7c6c4cf35c4ef30c4eb2bc4df26c4db21c4d317c4bf12c4bb0dc4b303c4a3fd892fe7123fa6245efc47fd588f68812408a043021204022009002800c0048802400b2050018004401dc40e006d03641a80ce7c03a01600a303c00a264d217714a8a4c54c1a3eede94f497a949460da0290128125e8ab92d455d9528a925531690f98b486d8528292152f68ff97b47ed7d27e91f52828b1ac04e023024ad1675549aa455676330e7432fe7232ee7032dfa83cfec1d60abef07582afd41d20e5f207503981c80a2,0xa010990092c08d508a5085b081f080707bd079a075d072106be0675065d0645062d061505fd05e505cd05b5059d0585056d0555053d0526050f04f804e104ca048e044403ed03a3035a0341031b030202dc02c3029d0284026b0245022c021301ed01d401bb0195017c0156013d011700ff00e700cf00b700a20080005e003c0000)) else (if page < 24 then (0x77e3b483e00f1dac1f0078cdc645b54213108822810c084005001800965042208a04302100140060025942b5884ec915a4427648ad7640427640ad35a8114086042002800c0049d210007d02000f53a097e27790c45d12fc8622fc8422d897e4211764111644bf2088b72008ae25f9004598fc4578f845586c40d128c36207c3420589461a10361910244a30c88170c080e25186040985c405128c2e203c2c20189461610170010a883c1180880060022ea107823011000c00477f07e01f3881b50d400db881b50d402daf00f804001f40f206802c00d7c419a0b004e8244111f00b404001e40e806801e00e006a024010f083341780b50568274039e20ee07403341920b005681c3041780b705782b41400408003041780bb05782b4140040be02000fe07d03a01b0076035b0038010007f03081600a001fe206d41e20e106082e01600adcc056027012008d0065e01f008003c81d80e806101c6e03041760a004e825011801cdc06082ec13e09d04a0073701820ad04e826811801cd980ec06be40e106d03641256007002000fa06102f013c09b7304475a042369043bf80f807a83c818bb301b80d67810006102c013c09203e010007c02c00e,0xdd70da50d800d680cf50c8f0c6a0c450c2d0c150bfd0ba40b650b400b1b0b030ade0ac60aa10a890a640a4c0a340a1c09f709df09ba09a2097d096509400928090308eb08c608ae0856080b07e607b60786072206d9064f05f90596054004dc0478041403b00367030302a0024a01f401d1019501310119010100e900ad008a0000) else (0x5f82d310adfc2d510bdf82d310bdf821710adf4215b5041e0880045a820f0460033bf83f80fd3a092227713a89bc4db3a092627713a89be7412a44ee275,0x1eb01c701a3017f015b0144011300e200bd007100320000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1547 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8069 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8069 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8069 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8069 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8069 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8069 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8069 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8069 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8069 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8069 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8069 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8069 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8069 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8069 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8069 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8069 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8069 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8069 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8069 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8069 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8069 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8069 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8069 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8069 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 11, refAt (1536+i.val)<8069 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1547) : refAt i<8069 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
      · by_cases he9_10 : i<640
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
  · by_cases he12_18 : i<1152
    · by_cases he12_15 : i<960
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
    · by_cases he18_21 : i<1344
      · by_cases he18_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8069, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1547) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8069, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1547
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x800875fc1ffc0fd90ebd83f681fea1d7707ff03f543ae60ff607ea875bc1ff40fd10eb583fc81fa21d6707e503f943ac60fe607e28757c1fd40fc10ead83f081fba1d5707f503ef43aa60fde07de8753c1f740f910ea583e481f621d4707dd03e343a860fb207c6874fc1f6c0f890e9d83e081f4a1d3707d503df43a660f7e07ce874bc1f540f790e9583e781ef21d2707d103dd43a460f7607ca8747c1f440f710e8d83e581ee21d1707b703d143a260f6607a28743c1ed40f410e8583ce81eb21d0707ad03cd43a060f5e0798873fc1e640f510e7d83d781e5a1cf707a903cb439e60f560794873bc1e540f490e7583d581e4a1ce707a503c9439c60f22077e8737c1e2c16210e6d83c682c3a1cd707870587439a60f120b0c8733c1e0c16190e6583c181dea1cc707850585439860f020b0a872fc1d9c0eed0e5d83bb81d921cb7077903b1439660ec60772872bc1de40ec10e5583b981d821ca7077503af439460ebe076e8727c1dd40eb90e4d83b781d721c97077103ad439260ed6075a8723c1db40eb10e4585fd81d621c87074303a9439060ea60740871fc1d540e7d0e3d839f81d3a1c770755039e438e60e9e073c871bc1d440e750e35839d81d2a1c670751039c438c60e9607388717c1d340e6d0e2d83a481cda1c570747039a438a60e3e072e8713c1cbc0e390e25839881c6a1c47071b0395438860e620718870fc1cac0e310e1d839681c5a1c3707170393438660e5a0714870bc1c9c0e290e15839481c4a1c2707250389438460e4607108707c1bec0e150e0d838681be21c1706f90383438260e0e06f68703c1c240de90e05837a81c0a1c0707090379438060e0606f286ffc1c140de10dfd837881c021bf707050377437e60e0206ee86fbc1bfc17150df5837f81bb21be70bf90373437c60db206e686f7c1ba40dad0ded836b81b8a1bd706e9036a437a60dc606d486f3c1b940da50de5836981b7a1bc706e50368437860dbe06d086efc1b74170d0ddd837081b3a1bb706dd03674376617d60bf486ebc2fac17e10dd585fa81b221ba706c905f84374617e60b8886e7c2fcc0d8d0dcd85f681b1a1b9706bb0360437260d760b5c86e3c1b040d710dc585ae81ae21b8706c3035b437060d6e06be86dfc1b0c0d690dbd835f81ad21b7706a30357436e60d460b5886dbc1abc0d410db585ac81a821b6706b1034f436c60d3e06aa86d7c1ac40d390dad835581a721b5706ad034d436a60d3606a686d3c1ab40d310da5835381a621b470c01034b436860d52069686cfc30040d290d9d835481a521b370be503474366617ca0b5486cbc1a3c17c50d9585aa82f8a1b27069105f04364617c2068a86c7c1a4417bd0d8d834582f7a1b17068d05ee4362617ba068686c3c1a3417b50d85834382f6a1b07068905ec436060d120bd686bfc1a0c17ad0d7d834282f521af7067f05ea435e60d020bd286bbc19f417a50d758330819d21ae7066105a8435c60cea065e86b7c2d440cbd0d6d833b819721ad7065d0338435a60cee065a86b3c19c40cb50d658339819621ac706590336435860ce6065686afc19b40cad0d5d8337819521ab706550334435660cde065286abc19a40ca50d558335819421aa706510333435460cce064e86a7c19940c990d4d832382f3a1a97064705a643526179e064486a3c2d340c890d4585e88190a1a87064305e54350617a20640869fc2f2c0c810d3d85e6818fa1a77063f05e3434e6179a063c869bc2f1c0c790d3585e4818ea1a67063b05e1434c6179206388697c2f0c0c710d2d831b82efa1a570bc5031a434a6177e06348693c2f040c650d2585dd818ca1a470bbd0318434860c26062a868fc2d240c210d1d8315818421a37062d0307434660c1e0626868bc18b40c190d158313818321a2706290305434460c1606228687c18a40c110d0d8311818221a1706250303434260c0e061e8683c18940c090d05830f818121a0706210301434060c360602867fc18740c010cfd830c8180219f7061702ff433e60bbe05f8867bc177c16890cf582fc8177219e70b4502ee433c60bf605da8677c176c0be90ced82fd8176219d705f502ec433a60bee05d68673c175c0be10ce582fb8175219c705f102ea433860be605d2866fc174c0bd90cdd82f98174219b705ed02e8433660bde05ce866bc173c0bd10cd582f78173219a705e902e6433460bd605ca8667c172c0bc90ccd82f581722199705e502e4433260bce05c68663c179c0b890cc582f181712198705c102d1433060b4605bc865fc17040b410cbd82de81682197705bf02cf432e60b3e05b8865bc16fc0b390cb582dc81672196705bb02cd432c60b3605b48657c16ec0b310cad82da81662195705b702cb432a60b2e05b08653c16dc0b290ca582d881652194705b302c9432860b2605ac864fc16cc0b210c9d82d681642193705af02c7432660b5e058c864bc16a40b190c9582d58162a192705a702c5432460b0e056a8647c15ac0b050c8d82c3815a21917058502b3432260ace057e8643c16140ac90c8582bf815921907058102b1432060ac6057a863fc16040ac10c7d82bd8158218f7057d02af431e60abe0576863bc15f40ab90c7582bb8157218e7057902ad431c60ab605728637c15e40ab10c6d82b98156218d7057502ab431a60ade05568633c15c40aa90c6582a8814da18c7053702a6431860a9a0534862fc153c0a650c5d82998152218b7054f0298431660a920530862bc152c0a5d0c5582978151218a7054b0296431460a8a052c8627c151c0a550c4d829581502189705470294431260a8205288623c149c0a790c4582a1814921887053d0292431060a7e0522861fc14ec0a450c3d828f8141a18770507028d430e60a3a0504861bc14140a2d0c35828e8140a186705170281430c60a3205008617c14040a250c2d828c813fa18570513027f430a60a2a04fc8613c145409f50c258287813ea18470511027c430860a1604f8860fc2edc09e90c1d85db813c2183704f502754306609d604f0860bc13cc09d1) (ReplayFast.packedGroup 3 0xf1586ea81b121e270dd3036243c461ba206c48787c3bbc10750f0d8774820ea1e170eed041d43c261dce083a8783c20ec16c90f05873681df21e070e6903be43c061cc6077c877fc30141aed0efd822d811421df7045b022943be608ae0458877bc2ffc180d0ef585ff82ed21de70c07042143bc6176a08428777c210410690eed8420820ca1dd7083d041943ba6107e08308773c20fc105d0ee5841582d8a1dc7082b041b43b8616c60828876fc20dc10510edd8413820421db70811041043b66104e080e876bc2084101d0ed58411820321da7080d040e43b461046080a8767c207410150ecd840f820221d970805040b43b26100a0b5e8763c206410050ec584018204a1d870819040043b061026))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xed1040d43ca61d9a081a8793c206c16c10f25878c81b2a1e470dd9036543c861e2a06ca878fc3c440d950f1d86e781b2a1e3706cb05f743c661be606c4878bc2fdc0d89) (ReplayFast.packedGroup 0 0xf35876e8206a1e670ed5040d43cc61dca081a8797c3b8c10350f2d876c8206a1e57))))
def a0 : List (Nat × Nat) := [(1547,0x17f0b4c42e215), (1548,0xbf85aa215), (1549,0x1800b5442e215), (1550,0x5fc20f0460220018008), (1551,0xc0042e20f0460220018008), (1552,0x6442fb), (1553,0xc905f6221), (1554,0x6482fd), (1555,0xc985fa221), (1556,0x1930bec44221b), (1557,0x64c2ff), (1558,0xca05fe221), (1559,0xc985fa21b), (1560,0x1940bf444221b), (1561,0x650301), (1562,0xca8602221), (1563,0xca05fe21b), (1564,0x1950bfc44221b), (1565,0xca860221b), (1566,0x1960c0444221b), (1567,0x694323), (1568,0xd30646227), (1569,0x698325), (1570,0xd3864a227), (1571,0xd30646225), (1572,0x69c327), (1573,0xd4064e227), (1574,0xd3864a225), (1575,0x1a80c9444e225), (1576,0x6a0329), (1577,0xd48652227), (1578,0xd4064e225), (1579,0x1a90c9c44e225), (1580,0x6a432b), (1581,0xd50656227), (1582,0xd48652225), (1583,0x1aa0ca444e225), (1584,0x6a832d), (1585,0xd50656225), (1586,0x1ab0cac44e225), (1587,0xdd0696231), (1588,0x6e834d), (1589,0xdd869a231), (1590,0x6ec34f), (1591,0xde069e231), (1592,0xdd869a22b), (1593,0x1bc0d3446222b), (1594,0x6f0351), (1595,0xde86a2231), (1596,0xde069e22b), (1597,0x1bd0d3c46222b), (1598,0x6f4353), (1599,0xdf06a6231), (1600,0xde86a222b), (1601,0x1be0d4446222b), (1602,0x6f8355), (1603,0xdf86aa231), (1604,0xdf06a622b), (1605,0x1bf0d4c46222b), (1606,0xe006ae231), (1607,0xdf86aa22b), (1608,0x1c00d5446222b), (1609,0x738375), (1610,0xe786ea239), (1611,0x73c377), (1612,0xe806ee239), (1613,0x1d00dd4472233), (1614,0x740379), (1615,0xe886f2239), (1616,0xe806ee233), (1617,0x1d10ddc472233), (1618,0x74437b), (1619,0xe906f6239), (1620,0xe886f2233), (1621,0x1d20de4472233), (1622,0x74837d), (1623,0xe986fa239), (1624,0xe906f6233), (1625,0x1d30dec472233), (1626,0x74c37f), (1627,0xea06fe239), (1628,0xe986fa233), (1629,0x1d40df4472233), (1630,0x750381), (1631,0xea8702239), (1632,0xea06fe233), (1633,0x1d50dfc472233), (1634,0x78c39f), (1635,0xf2073e23f), (1636,0x1e40e7447e23d), (1637,0x7903a1), (1638,0xf2874223f), (1639,0xf2073e23d), (1640,0x1e50e7c47e23d), (1641,0x7943a3), (1642,0xf3074623f), (1643,0xf2874223d), (1644,0x1e60e8447e23d), (1645,0x7983a5), (1646,0xf3874a23f), (1647,0xf3074623d), (1648,0x1e70e8c47e23d), (1649,0x79c3a7), (1650,0xf4074e23f), (1651,0xf3874a23d), (1652,0x1e80e9447e23d), (1653,0x7a03a9), (1654,0xf4875223f), (1655,0xf4074e23d), (1656,0x1e90e9c47e23d), (1657,0x75623f), (1658,0x7a43ab), (1659,0xea447e23d), (1660,0xf4875223d), (1661,0x7dc3c7), (1662,0x7e03c9), (1663,0xfc8792247), (1664,0x7e43cb), (1665,0xfd0796247), (1666,0x7e83cd), (1667,0xfd879a247), (1668,0xfd0796245), (1669,0x1fb0f2c48e245), (1670,0x7ec3cf), (1671,0xfe079e247), (1672,0xfd879a245), (1673,0x1fc0f3448e245), (1674,0x7f03d1), (1675,0xfe87a2247), (1676,0xfe079e245), (1677,0x1fd0f3c48e245), (1678,0x7f43d3), (1679,0x7a6247), (1680,0xfe87a2245), (1681,0x10b07de251), (1682,0x8583f1), (1683,0x10b87e2251), (1684,0x85c3f3), (1685,0x10c07e6251), (1686,0x10b87e224b), (1687,0x8603f5), (1688,0x10c87ea251), (1689,0x10c07e624b), (1690,0x2190fcc4a224b), (1691,0x8643f7), (1692,0x10d07ee251), (1693,0x10c87ea24b), (1694,0x21a0fd44a224b), (1695,0x8683f9), (1696,0x10d87f2251), (1697,0x10d07ee24b), (1698,0x21b0fdc4a224b), (1699,0x7f6251), (1700,0x86c3fb), (1701,0xfe44a224b), (1702,0x10d87f224b), (1703,0x8a842d), (1704,0x8ac42f), (1705,0x115885a259), (1706,0x22c10b44ba259), (1707,0x8b0431), (1708,0x116886225d), (1709,0x116085e259), (1710,0x22d10bc4ba259), (1711,0x8b4433), (1712,0x117086625d), (1713,0x1168862259), (1714,0x22e10c44ba259), (1715,0x8b8435), (1716,0x117886a25d), (1717,0x1170866259), (1718,0x22f10cc4ba259), (1719,0x86e25d), (1720,0x8bc437), (1721,0x10d44ba259), (1722,0x117886a259), (1724,0x12488aa269), (1725,0x924457), (1726,0x12508ae269), (1727,0x928459), (1728,0x12588b2269), (1729,0x24b115c4d225f), (1730,0x92c45b), (1731,0x12608b6269), (1732,0x12588b225f), (1733,0x24c11644d225f), (1734,0x93045d), (1735,0x12688ba269), (1736,0x12608b625f), (1737,0x24d116c4d225f), (1738,0x8be269), (1739,0x93445f), (1740,0x11744d225f), (1741,0x12688ba25f), (1742,0x12f892a26f), (1743,0x27412544ee275), (1744,0x25f124c4de26d), (1745,0x4e824989dc4ea26d), (1746,0x97c497), (1747,0x130092e26f), (1748,0x12f892a26d), (1749,0x26012544de26d), (1750,0x980499), (1751,0x130893226f), (1752,0x130092e26d), (1753,0x261125c4de26d), (1754,0x93626f), (1755,0x98449b), (1756,0x12644de26d), (1757,0x130893226d), (1758,0x9d04c1), (1759,0x13a8982277), (1760,0x13a097e275), (1761,0x27512fc4ee275), (1762,0x986277), (1763,0x9d44c3), (1764,0x13044ee275), (1765,0x13a8982275), (1766,0xb20555), (1771,0x1648114086042002800c004), (1773,0xb70591), (1774,0x16e8b2221f), (1775,0xb7021d), (1776,0xb74593), (1777,0x16f0b2621f), (1778,0x16e8b2221d), (1779,0x2de164443e21d), (1780,0xb78595), (1781,0x16f8b2a21f), (1782,0x16f0b2621d), (1783,0x2df164c43e21d), (1784,0x16f8b2a21d), (1786,0xbc05b9), (1787,0xbc0223), (1788,0xbc45bb), (1789,0x1790b76229), (1790,0x1788b72223), (1791,0x2f216e4452223), (1792,0xbc85bd), (1793,0x1798b7a229), (1794,0x1790b76223), (1795,0x2f316ec452223), (1796,0xbcc5bf), (1797,0x1798b7a223), (1798,0x2f416f4452223), (1799,0x17a0b7e223), (1800,0xc105e1), (1801,0xc145e3), (1802,0x1830bc622f), (1803,0xc185e5), (1804,0x1838bca22f), (1805,0x1830bc622d), (1806,0x307178c45e22d), (1807,0xc1c5e7), (1808,0x1840bce22f), (1809,0x1838bca22d), (1810,0x308179445e22d), (1811,0xc205e9), (1812,0x1840bce22d), (1813,0xc60609), (1814,0xc6460b), (1815,0x18d0c16237), (1816,0xc6860d), (1817,0x18d8c1a237), (1818,0x18d0c16235), (1819,0x31b182c46e235), (1820,0xc6c60f), (1821,0x18e0c1e237), (1822,0x18d8c1a235), (1823,0x31c183446e235), (1824,0xc70611), (1825,0x18e0c1e235), (1826,0xcdc631), (1827,0x1968c62241), (1828,0xcb4633), (1829,0x1970c66241), (1830,0xcb8635), (1831,0x1978c6a241), (1832,0x1970c6623b), (1833,0x32f18cc48223b), (1834,0xcbc637), (1835,0x1980c6e241), (1836,0x1978c6a23b), (1837,0x33018d448223b), (1838,0xcc0639), (1839,0x1980c6e23b), (1840,0xd0865b), (1842,0xd0c65f), (1843,0xd0c65d), (1845,0xd1065f), (1847,0xd14661), (1848,0xd2c66f), (1849,0xd5c687), (1850,0x1ac0d0e24f), (1851,0x1ab8d0a24d), (1852,0x3581a1449e24d), (1853,0xd60689), (1854,0x1ac8d1224f), (1855,0x1ac0d0e24d), (1856,0x3591a1c49e24d), (1857,0xd6468b), (1858,0x1ac8d1224d), (1859,0x1b00d2e255), (1860,0xd80699), (1861,0x1b08d32255), (1862,0xdb06b1), (1863,0x1b68d62257), (1864,0x1b60d5e255), (1865,0x36d1abc4ae255), (1866,0xdb46b3), (1867,0x1b70d66257), (1868,0x1b68d62255), (1869,0x36e1ac44ae255), (1870,0x1b70d66255), (1871,0x1ba8d8225b), (1872,0xdd46c3), (1873,0x1bb0d8625b), (1874,0x1ba8d82257), (1875,0x3761b044b6257), (1876,0xe046db), (1877,0x1c10db6261), (1878,0x1c08db225b), (1879,0x3821b644c225b), (1880,0xe086dd), (1881,0x1c10db625b), (1882,0xe246eb), (1883,0x1c50dd6265), (1884,0xe286ed), (1885,0x1c58dda265), (1886,0x1c50dd6261), (1887,0x38b1bac4ca261), (1888,0xe58705), (1889,0x1cb8e0a267), (1890,0x1cb0e06265), (1891,0x3971c0c4ce265), (1892,0x1c144ce265), (1893,0x1cb8e0a265), (1895,0xe78715), (1897,0x1cf0e26267), (1899,0xe7c717), (1901,0x1cf8e2a267), (1903,0xeac72f), (1904,0xe5e271), (1909,0xed0741), (1912,0x1dac1f807c), (1913,0x1dac1fc07e), (1914,0x76907e03e00f8078), (1915,0x76907f03e00fc078), (1916,0x3881c00da06b035019c), (1917,0x1c40e086b03380ba), (1918,0x1c40e086b033803a), (1919,0x9d045513b89d44de26d), (1920,0x343196c190048), (1921,0x3441974190048), (1922,0x345197c190048), (1923,0x1d5c1e4072), (1924,0x3b41cfc1e4072), (1925,0x3b51d041e4072), (1926,0x76839e89c41e4072), (1927,0x76a39f89c41e4072), (1929,0x2c91554120010), (1931,0x594048022810c084008002800c004), (1933,0x1640124012), (1934,0x2c91554124012), (1935,0x5920490240024010), (1936,0xb285550490240024010), (1937,0x594049022810c084009002800c004), (1938,0x16f81240900450218108012008002800c004), (1939,0x1cbc1d406a), (1940,0x39e1c4c1d406a), (1941,0x39f1c541d406a), (1942,0x3a01c5c1d406a), (1943,0x3ab1cb41d406a), (1944,0x39689c41d406a), (1945,0x73e389899c1d406a), (1946,0x74038a899c1d406a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62e88efc34cc0c5d11dd8696818ba23b7062f05a544766238e061488ebc47140c2911d588e18185223a70d17030a447461a1e061488e7c341c0c2911cd86818185223970cff030a447260c2a0d1e88e3c346c0bf911c58689817f223870d0b02fe447061a4205fc88dfc34640bf911bd8688817f223770d0902fe446e60bfa0b4688dbc466c0bc111b588cc817822367119702f0446c6232a05e088d7c464c0bc111ad88c8817822357118d02f0446a619da05e088d3c33940bc111a5866e8178223470cd502f044686199a05e088cfc331c0bc1119d82f0833ca23370cf102e14466619d205c288cbc33840b851195866c8170a23270cd102e144646199205c288c7c33e40b85118d867b8170a23170cef02e14462619ce05c288c3c337c0b851185866b8170a23070ccf02e1446060b860b4288bfc45940b49117d88b18169222f7116102d2445e622be05a488bbc45740b49117588ad8169222e70cbf02d2445c6196e05a488b7c32bc0b49116d86538169222d70c9f02d2445a6193205a488b3c32540b49116586618162222c70cbb02c4445861966058888afc32ac0b11115d86518162222b70c9b02c4445661982058888abc32e40b11115586588162222a70ca902c4445461942058888a7c44dc0ad9114d889a815b22297113302b6445262262056c88a3c44bc0ad911458646815b222870c8702b64450618fe056c889fc31dc0ad9113d8637815b222770c6b02b6444e618ce056c889bc32440aa5113586458154a22670c8302a9444c618f605528897c31cc0aa5112d86478154a22570c8902a9444a6190205528893c31e40aa5112586388154a22471111033144486221e0662888fc44340cc5111d88858198a223711070331444661ad20662888bc35840cc5111586ac8198a2227066306b7444461ada064a8887c35940c95110d86ae8192a22170d550325444261aea064a8883c35cc0c95110586b58192a22070d630325444061ab6064a887fc354c0c9510fd832582d3a21f710e9029c443e621ce0538887bc43940a7110f58871814e221e70c5b029c443c618a605388877c312c0a7110ed8622814e221d70c41029c443a618ca05208873c317c0a4110e5862b8148221c70c4f02904438618c60520886fc31740a4110dd862a8148221b70c4d029044366188e0520886bc430c0cf510d58860819ea21a710bf033d443462176067a8867c363c0cf510cd86c3819ea21970d81033d443261afa067a8863c35e40cf510c5833d8365221870d93033c443061b160678885fc360c0cf110bd86cd819e221770d99033c442e61b220678885bc36240cf110b5833c82d4a216710a10284442c6213e05088857c42740a1110ad884d8142221570c350284442a6185a05088853c309c0a1110a586118142221470509028644286187a04f6884fc30e409ed109d8618813da21370c29027b44266187604f6884bc30dc09ed10958617813da2127107f035244246209606a48847c41ec0d49108d883c81a922117107703524422620e606a48843c36bc0d49108586d381a9221070d9d0352442060d4a0db4883fc413c0d25107d882681a4a20f70db30349441e61b560692883bc36840d25107586dd81a4a20e70db90349441c61b6206928837c36a40d25106d834982d5a20d7102b0276441a620b604ec8833c416409d910658829813b220c70c13027644186182204ec882fc13b409dd105d88148139a20b70c1b027344166182e04e6882bc306409cd1055860a8139a20a70c0f02734414609ce0c0c8827c40f40d79104d881d81af220971039035e44126206e06bc8823c40540d791045881981af22087102f035e441061b7e06bc881fc1af41b89103d880f81aca2077101d0359440e6203606b2881bc40640d651035880b81aca20670dc30359440c61b9606b28817c37240d65102d835982d6a20570c1f0271440a6177204e28813c307409c5102586058138a20470c0902714408609c604e4880fc3bfc17d1101d86d182fa220370c0305f44406617d20d9e880bc2fa41b81101585f482f9a20270be906de44046200a07e68807c3dac0fcd100d875e81f9a20170eab03f3440260fe207e68803c3fdc0fad1005875781f5a20070eb303eb440061d5a07d687ffc3a8c0fad0ffd874f81f5a1ff70fed03e143fe61fd607c287fbc3a9c0f850ff5875281f0a1fe70e9703e143fc61d1e07c287f7c1f340f850fed874d81ec21fd70e9303d843fa61d3a07b087f3c3a640f610fe5874881ec21fc70e8b03d843f861d0e07b087efc3d7c0f3d0fdd87ae81e7a1fb70e7d03cf43f661cea079e87ebc1e9c0f3d0fd587e481da21fa70fc703b443f461cae076887e7c393c0ed10fcd872581da21f970e4703b443f261cb6075687e3c394c0ead0fc5872f81d5a1f870e5903ab43f061ca2075687dfc3ed40e890fbd87d981d121f770e3b03a243ee61c66074487dbc38bc0e890fb5871f81cca1f670e37039943ec61c86073287d7c38f40e650fad871a81cca1f570fa1039043ea61f3e072087d3c38840e410fa5870c81c821f470e15039043e861c4a070e87cfc38740e1d0f9d871481c3a1f370e23038743e661c36070e87cbc3e340df90f9587c581bf21f270f89037e43e461c0606fc87c7c37ec0df90f8d870681baa1f170e07037543e261bfe06ea87c3c383c0dd50f85870581baa1f070e05037543e061bfa06ea87bfc1bac1bed0f7d87b68201a1ef70f35040343de61e66080687bbc3d9c100d0f75876d8201a1ee70ed3040343dc61d86080687b7c2054100d0f6d876381fda1ed70ebf03fb43da61d9607f687b3c3b240fed0f65876281fda1ec70ebb03fb43d861d6e07f687afc3a040f1d0f5d873c81e3a1eb70e8503c743d661cfe078e87abc39dc0f1d0f5587a581b6a1ea70f49036d43d461bd606da87a7c378c0db50f4d86ee81b6a1e970def036643d261bce06cc87a3c37c40d990f4586f681b321e870de5036643d060d9a0dde879fc3c3c10590f3d8786820b21e770f31041643ce61072082c879bc20b41dc1) (ReplayFast.packedGroup 3 0x1235800180d3a246700010126448c6000202248917c00040339122d8000805922457000100a1448a6000201068913c000401f5122580008043a24470001006244886000201e2890fc00040035121d8000802aa24370001003e448660002002e890bc000400d512158000800fa24270001004744846000202b48907c000401c5120d8000802da241700010179448260002004a8903c000406551205800080d32240711ed03244480623d6064888ffc47a40c9111fd88f28192223f70d410324447e61a72064888fbc34c40c9111f586958192223e70d270324447c61a46064888f7c19241a8d11ed86a2818ba23d70d3d0317447a61a6a062e88f3c35340c5d11e586a5818ba23c70d430317447861a76))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3003f44926000600308923c000c00d9124580018010224870003004844906000602b6891fc000c01c9123d8001802e224770003017a448e60006004c891bc000c0659) (ReplayFast.packedGroup 0 0x125580018044224a70003006344946000601e48927c000c0039124d8001802b22497))))
def a1 : List (Nat × Nat) := [(1947,0x1cbc1e0070), (1948,0x3ab1d041e0070), (1949,0x72d07803a80e006a), (1950,0xed073d07903c00e4070), (1951,0xed473f07903c00e4070), (1952,0x16e013801c), (1953,0x2dd164413801c), (1954,0x2de164c13801c), (1955,0x2df165413801c), (1958,0x2dd164413c01e), (1959,0x2de164c13c01e), (1960,0x2df165413c01e), (1961,0xb7859104f027003c01c), (1962,0xb7c59304f027003c01c), (1963,0x3571a1419804c), (1964,0x3581a1c19804c), (1965,0x3591a2419804c), (1968,0x38a1bac1c8064), (1969,0x38b1bb41c8064), (1970,0x3961c0c1c8064), (1972,0x3971c141c8064), (1975,0x3961c5c1cc066), (1976,0x3971c141cc066), (1977,0x39e1c4c1cc066), (1978,0x39f1c541cc066), (1979,0x70507303900cc064), (1980,0xe7c71307503980d4066), (1981,0xe8071507503980d4066), (1982,0xe5c70307303900cc064), (1983,0x1780144022), (1984,0x2f116e4144022), (1985,0x2f216ec144022), (1986,0x2f316f4144022), (1987,0x2f416fc144022), (1991,0x2f216ec150028), (1992,0x2f316f4150028), (1993,0xbc85b90540288050022), (1994,0xbcc5bb0540288050022), (1995,0xbd05bd0540288050022), (1996,0x306178c15802c), (1997,0x307179415802c), (1998,0x308179c15802c), (2001,0x306178c15c02e), (2002,0x307179415c02e), (2003,0x308179c15c02e), (2004,0xc1c5e305702b005c02c), (2005,0xc205e505702b005c02c), (2006,0x31a182c168034), (2007,0x31b1834168034), (2008,0x31c183c168034), (2011,0x31a182c16c036), (2012,0x31b183416c036), (2013,0x31c183c16c036), (2014,0xc6c60b05b02d006c034), (2015,0xc7060d05b02d006c034), (2016,0x32e18cc17403a), (2017,0x32f18d417403a), (2018,0x33018dc17403a), (2021,0x32d18c4180040), (2022,0x32e18cc180040), (2023,0x32f18d4180040), (2024,0x33018dc180040), (2025,0xcbc63306002e808003a), (2026,0xcc063506002e808003a), (2027,0x3571a6419c04e), (2028,0x3581a1c19c04e), (2029,0x3591a2419c04e), (2030,0xd60685067033009c04c), (2031,0xd64687067033009c04c), (2032,0x3601a5c1a8054), (2033,0x3611a641a8054), (2034,0x36c1abc1a8054), (2035,0x36d1ac41a8054), (2036,0x36e1acc1a8054), (2039,0x36c1b0c1ac056), (2040,0x36d1ac41ac056), (2041,0x36e1acc1ac056), (2042,0x3751b041ac056), (2044,0xdb46af06b03500ac054), (2045,0xdb86b106b03500ac054), (2046,0x3751b041b405a), (2047,0x3761b0c1b405a), (2048,0x3811b641b405a), (2049,0x3821b6c1b405a), (2051,0xdd86c106d03580b4056), (2052,0x3811bb41c0060), (2053,0x3821b6c1c0060), (2054,0x38a1bac1c0060), (2055,0xe2c6eb07203800c8060), (2056,0xe086d907003680c005a), (2057,0x4c108003e810007a), (2064,0xb4811c00e), (2065,0x2d4047023001c00c), (2066,0x2d4047022001c008), (2067,0xbf811c08c0440038018008), (2070,0x130c1e8074), (2072,0x27513041e8074), (2074,0x12fc2000fa07a02000f4074), (2079,0x130c1ec076), (2080,0x27513041ec076), (2081,0x4c107b03d00ec074), (2082,0x9d44bf07b03d00ec074), (2083,0x12fc2000fa07b02000f4076), (2084,0x49508003e81ec0f404001e80ec074), (2088,0xbe8128014), (2090,0x17e0b4c128014), (2091,0x17f0b54128014), (2094,0x30004a023811808800a0038018008), (2095,0xbe812c016), (2096,0x17e0b4c12c016), (2097,0x17f0b5412c016), (2098,0x2fc04b025002c014), (2099,0x5fc2d304b025002c014), (2100,0x6002d504b025002c014), (2101,0x30004b023811808800b0038018008), (2102,0x126c1d806c), (2103,0x25f12541d806c), (2104,0x260125c1d806c), (2106,0x26112641d806c), (2110,0x124c2000fa07b03d01d808003d01d80e806c), (2112,0x126c1dc06e), (2113,0x25f12541dc06e), (2114,0x260125c1dc06e), (2115,0x26112641dc06e), (2116,0x49907703b00dc06c), (2117,0x97c49307703b00dc06c), (2118,0x98049507703b00dc06c), (2119,0x98449707703b00dc06c), (2120,0x124c2000fa07b03d01dc08003d01d80e806e), (2121,0x45508003e81ec0f407703b010007a03b01d00dc06c), (2122,0x1930bf413401a), (2123,0x1940bfc13401a), (2124,0x1950c0413401a), (2129,0xc88140020), (2130,0x1920bec140020), (2131,0x1930bf4140020), (2132,0x1940bfc140020), (2133,0x1950c04140020), (2134,0x64c2fb050026804001a), (2135,0x6502fd050026804001a), (2136,0x6542ff050026804001a), (2137,0x658301050026804001a), (2138,0x117c1bc05e), (2139,0x24b11641bc05e), (2140,0x24c116c1bc05e), (2142,0x24d11741bc05e), (2146,0x117c1d0068), (2147,0x24911541d0068), (2148,0x24a115c1d0068), (2149,0x24b11641d0068), (2150,0x24c116c1d0068), (2151,0x24d11741d0068), (2152,0x45d07403780d005e), (2153,0x92c45707403780d005e), (2154,0x93045907403780d005e), (2155,0x93445b07403780d005e), (2156,0x1a60c8c148024), (2157,0x1a70c94148024), (2158,0x1a80c9c148024), (2159,0x1a90ca4148024), (2160,0x1aa0cac148024), (2165,0x1a60c8c14c026), (2166,0x1a70c9414c026), (2167,0x1a80c9c14c026), (2168,0x1a90ca414c026), (2169,0x1aa0cac14c026), (2170,0x6a0325053029004c024), (2171,0x6a4327053029004c024), (2172,0x6a8329053029004c024), (2173,0x6ac32b053029004c024), (2174,0x10dc1b0058), (2175,0x22b10b41b0058), (2176,0x22c10bc1b0058), (2177,0x22d10c41b0058), (2178,0x22e10cc1b0058), (2180,0x22f10d41b0058), (2185,0x10dc1b805c), (2186,0x22d10c41b805c), (2187,0x22e10cc1b805c), (2188,0x22f10d41b805c), (2189,0x43506e03600b8058), (2190,0x8b042d06e03600b8058), (2191,0x8b442f06e03600b8058), (2192,0x8b843106e03600b8058), (2193,0x8bc43306e03600b8058), (2194,0x1bb0d3415402a), (2195,0x1bc0d3c15402a), (2196,0x1bd0d4415402a), (2197,0x1be0d4c15402a), (2198,0x1bf0d5415402a), (2204,0x1ba0d2c160030), (2205,0x1bb0d34160030), (2206,0x1bc0d3c160030), (2207,0x1bd0d44160030), (2208,0x1be0d4c160030), (2209,0x1bf0d54160030), (2210,0x1c00d5c160030), (2211,0x6f034d05802a806002a), (2212,0x6f434f05802a806002a), (2213,0x6f835105802a806002a), (2214,0x6fc35305802a806002a), (2215,0x70035505802a806002a), (2216,0x1d00ddc164032), (2217,0x1d10de4164032), (2218,0x1d20dec164032), (2219,0x1d30df4164032), (2220,0x1d40dfc164032), (2227,0x1cf0dd4170038), (2228,0x1d00ddc170038), (2229,0x1d10de4170038), (2230,0x1d20dec170038), (2231,0x1d30df4170038), (2232,0x1d40dfc170038), (2233,0x1d50e04170038), (2234,0x74037505c02c8070032), (2235,0x74437705c02c8070032), (2236,0x74837905c02c8070032), (2237,0x74c37b05c02c8070032), (2238,0x75037d05c02c8070032), (2239,0x75437f05c02c8070032), (2240,0xeac17803c), (2241,0x1e40e7c17803c), (2242,0x1e50e8417803c), (2243,0x1e60e8c17803c), (2244,0x1e70e9417803c), (2245,0x1e80e9c17803c), (2247,0x1e90ea417803c), (2254,0xeac17c03e), (2255,0x1e40e7c17c03e), (2256,0x1e50e8417c03e), (2257,0x1e60e8c17c03e), (2258,0x1e70e9417c03e), (2259,0x1e80e9c17c03e), (2260,0x1e90ea417c03e), (2261,0x3a905f02f007c03c), (2262,0x79039d05f02f007c03c), (2263,0x79439f05f02f007c03c), (2264,0x7983a105f02f007c03c), (2265,0x79c3a305f02f007c03c), (2266,0x7a03a505f02f007c03c), (2267,0x7a43a705f02f007c03c), (2268,0xf4c188044), (2269,0x1fa0f2c188044), (2270,0x1fb0f34188044), (2271,0x1fc0f3c188044), (2272,0x1fd0f44188044), (2276,0xf4c18c046), (2277,0x1f90f2418c046), (2278,0x1fa0f2c18c046), (2279,0x1fb0f3418c046), (2280,0x1fc0f3c18c046), (2281,0x1fd0f4418c046), (2282,0x7ec3cb063031008c044), (2283,0x7f03cd063031008c044), (2284,0x7f43cf063031008c044), (2285,0xfec19404a), (2286,0x2170fc419404a), (2287,0x2180fcc19404a), (2288,0x2190fd419404a), (2289,0x21a0fdc19404a), (2291,0x21b0fe419404a), (2295,0xfec1a0050), (2296,0x2160fbc1a0050), (2297,0x2170fc41a0050), (2298,0x2180fcc1a0050), (2299,0x2190fd41a0050), (2300,0x21a0fdc1a0050), (2301,0x21b0fe41a0050), (2302,0x3f906803280a004a), (2303,0x8643f306803280a004a), (2304,0x8683f506803280a004a), (2305,0x86c3f706803280a004a), (2306,0xbf821008802400a0030010005), (2307,0xbe821008802400a0030010005), (2308,0x8f821008802400a0030010005), (2309,0xbc821008802400a0030010005), (2310,0x9b821008802400a0030010005), (2311,0xa0821008802400a0030010005), (2312,0xb8821008802400a0030010005), (2313,0x97821008802400a0030010005), (2314,0x8e821008802400a0030010005), (2315,0x94821008802400a0030010005), (2316,0x8c821008802400a0030010005), (2317,0x96821008802400a0030010005), (2318,0x9a821008802400a0030010005), (2319,0x88821008802400a0030010005), (2320,0xb0821008802400a0030010005), (2321,0x9d821008802400a0030010005), (2322,0xa7821008802400a0030010005), (2323,0xa4821008802400a0030010005), (2324,0xa6821008802400a0030010005), (2325,0xaa821008802400a0030010005), (2326,0xab821008802400a0030010005), (2327,0xad821008802400a0030010005), (2328,0xb2821008802400a0030010005), (2329,0xb3821008802400a0030010005), (2330,0xbf821808c02600b0038010007), (2331,0xbe821808c02600b0038010007), (2332,0x8f821808c02600b0038010007), (2333,0xbc821808c02600b0038010007), (2334,0x9b821808c02600b0038010007), (2335,0xa0821808c02600b0038010007), (2336,0xb8821808c02600b0038010007), (2337,0x97821808c02600b0038010007), (2338,0x8e821808c02600b0038010007), (2339,0x94821808c02600b0038010007), (2340,0x8c821808c02600b0038010007), (2341,0x96821808c02600b0038010007), (2342,0x9a821808c02600b0038010007), (2343,0x88821808c02600b0038010007), (2344,0xb0821808c02600b0038010007), (2345,0x9d821808c02600b0038010007), (2346,0xa7821808c02600b0038010007)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8468a7fc2c4c165114fd858982caa29f7149f055c453e6287a0ab88a7bc5054157114f589fc82ae229e71465055c453c6277a0ab88a77c2ae406e514ed855c80c7a29d70ab90175453a6157202d68a73c2ae4056514e5855c80a8229c70ab9013e45386157202208a6fc2ae4043d14dd855c8086229b70ab9010b45366157202148a6bc2ae4042514d5855c8084229a70ab90107453461572020c8a67c2ae4041514cd855c8082229970ab9010345326157202048a63c2ae4040514c5855c807f229870ab900fd45306030a14828a5fc061427c914bd80c28065a2977018500c8452e6030a01888a5bc0614039514b580c28077a296701850158452c6030a03708a57c0614032914ad80c280b522957018500c6452a6030a027a8a53c0614031514a580c28064a29470185017445286030a018e8a4fc06140439149d8a1f82aba2937141705574526627f60aae8a4bc4efc155d1495855780dba29270aaf018e45246155e02e68a47c2abc05a5148d855780aba29170aaf014f45226155e02788a43c2abc03b9148585578072229070aaf00cc45206155e013e8a3fc2abc0279147d8557804ea28f70aaf009c451e6155e01368a3bc2abc026914758557804ca28e70aaf0098451c6155e012e8a37c2abc0259146d8557804aa28d70aaf0094451a6155e01228a33c2abc0241146585578086a28c7005509e645186004e13c88a2fc009c0055145d80138028a28b70027006b45166004e00e08a2bc009c0235145580138071a28a7002700ed45146004e029c8a27c009c0559144d8013803e228970027016845126004e00688a23c009c005914458013803c228870027001e45106004e02e48a1fc009c024d143d8013808022877002109e3450e6004200248a1bc008400b9143580108026a286700210050450c6004200d48a17c008401bd142d8010807122857002100ec450a6004202aa8a13c008406d914258010803da28470021016745086004200668a0fc008404ed141d8010803ba28370021001d45066004202e28a0bc0084024914158010807fa2827000509e045046000a000e8a07c001400b5140d8002804622817000500eb45026000a031a8a03c001401e91405800280b3228070005003245006000a027489ffc0014002913fd8002803b227f70005008f44fe6000a01f889fbc2cfc06d513f5859f80c6227e70b3f017044fc6167e02ca89f7c2cfc055113ed859f80a6a27d70b3f013944fa6167e01d489f3c2cfc038513e5859f8061a27c70b3f008b44f86167e010289efc2cfc01e513dd859f803aa27b70b3f006e44f66167e00d289ebc2cfc013d13d5859f8026227a70b3f003a44f46167e006289e7c2cfc00b113cd859f8015a27970b3f001c44f26167e002889e3c2cfc004513c5859f8004a27870b3f000644f06167e000689dfc2cfc023913bd859f807da27771341013f44ee62516027e89dbc09fc051d13b5813f80a422767027f014544ec604fe029489d7c09fc050513ad813f80a1a2757027f014444ea604fe02c689d3c09fc051913a5813f80c422747027f014244e8604fe033e89cfc09fc06c9139d89898092a273712e5012544e6624b6024a89cbc48cc04951395812584ae22727024b013244e460496026689c7c092c04d9138d8125809422717024b012f44e260496025a89c3c092c04b113858125809522707024b012e44e06049602c489bfc092c04c5137d81258098226f7024b018744de60496025689bbc092c06c51375898a8088a26e712e7011144dc624ba022289b7c48c40445136d811184ada26d70223011f44da60446024089b3c088c048513658111808ea26c70223012444d860446022889afc088c046d135d8111808ca26b70223011844d660446022c89abc088c04691355811180b0a26a70223011e44d460446023889a7c088c0619134d8111808ba26970223019e44d260446036089a3c4a240335134589178066a2687019b095944d0603360292899fc066c036d133d80cd806e22677019b00dd44ce6033601b2899bc066c03e9133580cd806822667019b00d744cc6033601aa8997c066c0351132d80cd806922657019b00d644ca6033602c08993c066c0369132580cd806c22647019b018444c86033601a6898fc066c0671131d80cd80d7a2637125f00b144c66245a0162898bc058c2561131580b18091a26270163013544c4602c6017e8987c058c0301130d80b18060a2617016300bd44c2602c601f28983c058c02d1130580b1805da2607016300b944c0602c60170897fc058c02d912fd80b1805d225f70163015f44be602c6017c897bc058c02f112f580b180c1a25e7016300b744bc602c603368977c058c06b912ed89308050225d7122b00a044ba6028212ae8973c0504048912e580a0809a225c7014100ae44b860282015e896fc050402c112dd80a08056225b7014100f844b6602820146896bc050402a912d580a08054225a7014100a744b460282014a8967c050402a512cd80a080af22597014100ad44b26028201568963c0504060912c580a08053225870141019a44b060282035a895fc49dc154112bd892482a8225771219055044ae615420252895bc2a84045512b58550807a225670aa100d144ac61542016a8957c2a84029112ad85508045225570aa1008644aa6154201008953c2a84019512a58550802c225470aa1004144a8615420034894fc2a8400e1129d85508011225370aa1004a44a66154202ba894bc2a8401d112958550802f225270aa1017d44a46154200528947c2a840665128d855080d4a25170009014044a260012019e8943c00240225128580048042a25070009007f44a06001200c8893fc002403cd127d80048007a24f700090057449e600120080893bc0024006512758004801ba24e700090021449c6001200928937c00240571126d80048039a24d70009005d449a6001202f68933c0024009d1265800480cba24c7000901a84498600060144892fc000c02cd125d80018089a24b70003012744966000600fc892bc000c0211) (ReplayFast.packedGroup 3 0x1555845f8232a2aa708bf0460455461172152c8aa7c22e42a19154d845c8231a2a9708b9045d4552610a215228aa3c21442a0515458428822122a87085104434550610a208528a9fc54541669153d84b182cd22a770965059a454e6166a0b248a9bc2cd416451535859a8256a2a6715090598454c612a60b308a97c2cc4163d152d859882c722a570b3104a7454a62a020b268a93c23fc164d1525847c82c9a2a470b27058a45486164e08f08a8fc2c9c11e5151d846b82c822a3708dd059045466164208cc8a8bc2c84119d15158590823422a270b21059b45446117a0b1a8a87c230c1635150d858d822ca2a170b1b045a45426163608b68a83c2c6c16651505842a82c4a2a070b130422454061626))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8f5047b455a611b215388ab3c23642a2d1565846c823a22ac708d9046d4558611a615368aafc234c2a31155d84698238a2ab708d3046a45566117e152e8aabc22fc2a15) (ReplayFast.packedGroup 0 0x1575847d8242a2ae708fb047e455c611ea15208ab7c23d429fd156d847a824122ad7))))
def a2 : List (Nat × Nat) := [(2347,0xa6821808c02600b0038010007), (2348,0xa4821808c02600b0038010007), (2353,0xbf822809402a00d003801800b), (2354,0xbe822809402a00d003801800b), (2355,0x8f822809402a00d003801800b), (2356,0xbc822809402a00d003801800b), (2357,0x9b822809402a00d003801800b), (2358,0xa0822809402a00d003801800b), (2359,0xb8822809402a00d003801800b), (2360,0x97822809402a00d003801800b), (2361,0x8e822809402a00d003801800b), (2362,0x94822809402a00d003801800b), (2364,0x96822809402a00d003801800b), (2365,0x9a822809402a00d003801800b), (2366,0x88822809402a00d003801800b), (2367,0xb0822809402a00d003801800b), (2368,0x9d822809402a00d003801800b), (2369,0xa4822809402a00d003801800b), (2370,0xa6822809402a00d003801800b), (2371,0xa7822809402a00d003801800b), (2374,0x5fc0b00380100058028008), (2375,0x5f40b00380100058028008), (2376,0x47c0b00380100058028008), (2377,0x5e40b00380100058028008), (2378,0x4dc0b00380100058028008), (2379,0x5040b00380100058028008), (2380,0x5c40b00380100058028008), (2381,0x4bc0b00380100058028008), (2382,0x4740b00380100058028008), (2383,0x4a40b00380100058028008), (2384,0x4440b00380100058028008), (2385,0x4b40b00380100058028008), (2386,0x4d40b00380100058028008), (2387,0x4ec0b00380100058028008), (2388,0x5240b00380100058028008), (2389,0x5340b00380100058028008), (2390,0x53c0b00380100058028008), (2394,0x5840b00380100058028008), (2397,0x2100b004401c009004001600a0030010005), (2398,0x2180b004601c009804001600a0038010007), (2399,0x8a02c012807002a010006802c0140070030016008), (2400,0xbf83500e805c02c0154088014), (2401,0xbe83500e805c02c0154088014), (2402,0x8f83500e805c02c0154088014), (2403,0xbc83500e805c02c0154088014), (2404,0x9b83500e805c02c0154088014), (2405,0xa083500e805c02c0154088014), (2406,0xb883500e805c02c0154088014), (2407,0x9783500e805c02c0154088014), (2408,0x8e83500e805c02c0154088014), (2409,0x9483500e805c02c0154088014), (2410,0x9683500e805c02c0154088014), (2411,0x9a83500e805c02c0154088014), (2412,0x8883500e805c02c0154088014), (2413,0xb083500e805c02c0154088014), (2414,0x9d83500e805c02c0154088014), (2415,0xa783500e805c02c0154088014), (2416,0xa683500e805c02c0154088014), (2417,0xa483500e805c02c0154088014), (2420,0x3500e805c02c01540880380100058028008), (2421,0x6a02100e805c02c015408802400a0030010005), (2422,0x1a808603a01700b0055023011004c01600a0038010007), (2423,0xbf83580ec05e02c015c08c016), (2424,0xbe83580ec05e02c015c08c016), (2425,0x8f83580ec05e02c015c08c016), (2426,0xbc83580ec05e02c015c08c016), (2427,0x9b83580ec05e02c015c08c016), (2428,0xa083580ec05e02c015c08c016), (2429,0xb883580ec05e02c015c08c016), (2430,0x9783580ec05e02c015c08c016), (2431,0x8e83580ec05e02c015c08c016), (2432,0x9483580ec05e02c015c08c016), (2433,0x9683580ec05e02c015c08c016), (2434,0x9a83580ec05e02c015c08c016), (2435,0x8883580ec05e02c015c08c016), (2436,0xb083580ec05e02c015c08c016), (2437,0x9d83580ec05e02c015c08c016), (2438,0xa783580ec05e02c015c08c016), (2439,0xa683580ec05e02c015c08c016), (2440,0xa483580ec05e02c015c08c016), (2443,0x3580ec05e02c015c08c0380100058028008), (2444,0x1ac08403b01780b0057023011004801600a0030010005), (2445,0x6b02180ec05e02c015c08c02600b0038010007), (2446,0xbf83680f405e02e016c09401a), (2447,0xbe83680f405e02e016c09401a), (2448,0x8f83680f405e02e016c09401a), (2449,0xbc83680f405e02e016c09401a), (2450,0x9b83680f405e02e016c09401a), (2451,0xa083680f405e02e016c09401a), (2452,0xb883680f405e02e016c09401a), (2453,0x9783680f405e02e016c09401a), (2454,0x8e83680f405e02e016c09401a), (2455,0x9483680f405e02e016c09401a), (2456,0x9683680f405e02e016c09401a), (2457,0x9a83680f405e02e016c09401a), (2458,0x8883680f405e02e016c09401a), (2459,0xb083680f405e02e016c09401a), (2460,0x9d83680f405e02e016c09401a), (2461,0xa783680f405e02e016c09401a), (2462,0xa683680f405e02e016c09401a), (2463,0xa483680f405e02e016c09401a), (2465,0xda03d01780b805b02c012807002000d0058028008), (2466,0x1b408403d01780b805b025011004801a00a0030010005), (2467,0x6d02280f405e02e016c09402a00d003801800b), (2468,0xbf83900e806c0340194088024), (2469,0xbe83900e806c0340194088024), (2470,0x8f83900e806c0340194088024), (2471,0xbc83900e806c0340194088024), (2472,0x9b83900e806c0340194088024), (2473,0xa083900e806c0340194088024), (2474,0xb883900e806c0340194088024), (2475,0x9783900e806c0340194088024), (2476,0x8e83900e806c0340194088024), (2477,0x9483900e806c0340194088024), (2478,0x9683900e806c0340194088024), (2479,0x9a83900e806c0340194088024), (2480,0x8883900e806c0340194088024), (2481,0xb083900e806c0340194088024), (2482,0x9d83900e806c0340194088024), (2483,0xa783900e806c0340194088024), (2484,0xa683900e806c0340194088024), (2485,0xa483900e806c0340194088024), (2486,0xe403a01b00d006502c01100700240100058028008), (2487,0x7202100e806c034019408802400a0030010005), (2488,0x1c808603a01b00d0065023011004c02400b0038010007), (2489,0x7203500e806c03401940b805802a8110048014), (2490,0x1c80d603b01d00d806803281780b00570230110048016), (2491,0xbf83980ec06e034019c08c026), (2492,0x8f83980ec06e034019c08c026), (2493,0xbc83980ec06e034019c08c026), (2494,0x9b83980ec06e034019c08c026), (2495,0xa083980ec06e034019c08c026), (2496,0xb883980ec06e034019c08c026), (2497,0x9783980ec06e034019c08c026), (2498,0x8e83980ec06e034019c08c026), (2499,0x9483980ec06e034019c08c026), (2500,0x9683980ec06e034019c08c026), (2501,0x9a83980ec06e034019c08c026), (2502,0x8883980ec06e034019c08c026), (2503,0xb083980ec06e034019c08c026), (2504,0xa783980ec06e034019c08c026), (2505,0xa483980ec06e034019c08c026), (2506,0xe603b01b80d006702c01180700260100058028008), (2507,0x1cc08403b01b80d0067023011004c02400a0030010005), (2508,0x7302180ec06e034019c08c02600b0038010007), (2509,0x1cc0d403b01d00dc06803381700b0055023011004c014), (2510,0x7303580ec06e034019c0bc05802b811804c016), (2511,0xbf83a80f406e03601ac09402a), (2512,0xbe83a80f406e03601ac09402a), (2513,0x8f83a80f406e03601ac09402a), (2514,0xbc83a80f406e03601ac09402a), (2515,0xa083a80f406e03601ac09402a), (2516,0xb883a80f406e03601ac09402a), (2517,0x9783a80f406e03601ac09402a), (2518,0x9683a80f406e03601ac09402a), (2519,0x8883a80f406e03601ac09402a), (2520,0xb083a80f406e03601ac09402a), (2521,0x9d83a80f406e03601ac09402a), (2522,0xa783a80f406e03601ac09402a), (2523,0xa683a80f406e03601ac09402a), (2524,0x7502280f406e03601ac09402a00d003801800b), (2525,0x7503680f406e03601ac0bc05c02d812805401a), (2529,0x21a022009002800c004), (2530,0x21e022009002800c004), (2533,0x236022009002800c004), (2535,0x24a022009002800c004), (2536,0x24e022009002800c004), (2537,0x256022009002800c004), (2538,0x262022009002800c004), (2539,0x266022009002800c004), (2540,0x27a022009002800c004), (2541,0x27e022009002800c004), (2542,0x28a022009002800c004), (2543,0x28e022009002800c004), (2544,0x296022009002800c004), (2545,0x2a2022009002800c004), (2547,0x2ba022009002800c004), (2548,0x2be022009002800c004), (2549,0x2d2022009002800c004), (2550,0x2da022009002800c004), (2551,0x2de022009002800c004), (2552,0x2ea022009002800c004), (2553,0x2ee022009002800c004), (2554,0x2f6022009002800c004), (2555,0x302022009002800c004), (2558,0xa28220090028008002400c004), (2559,0x878220090028008002400c004), (2560,0xb48220090028008002400c004), (2561,0x938220090028008002400c004), (2562,0xba8220090028008002400c004), (2563,0xa38220090028008002400c004), (2564,0xbd8220090028008002400c004), (2565,0xaf8220090028008002400c004), (2566,0xa88220090028008002400c004), (2567,0x928220090028008002400c004), (2568,0x868220090028008002400c004), (2569,0x1100480140088024010005002400c004), (2572,0xbb82500a803400e0054024004), (2573,0x8d82500a803400e0054024004), (2574,0xa282500a803400e0054024004), (2575,0xb482500a803400e0054024004), (2576,0x9382500a803400e0054024004), (2577,0xba82500a803400e0054024004), (2578,0xa382500a803400e0054024004), (2579,0xc082500a803400e0054024004), (2580,0xb782500a803400e0054024004), (2581,0xaf82500a803400e0054024004), (2582,0xae82500a803400e0054024004), (2583,0x9f82500a803400e0054024004), (2584,0x9e82500a803400e0054024004), (2585,0x9982500a803400e0054024004), (2586,0x9882500a803400e0054024004), (2587,0x9282500a803400e0054024004), (2588,0x8682500a803400e0054024004), (2589,0x12805401a0088038015009002800c004), (2592,0xbb82580ac03600f005c024006), (2593,0x8d82580ac03600f005c024006), (2594,0xa282580ac03600f005c024006), (2595,0x8782580ac03600f005c024006), (2596,0x9382580ac03600f005c024006), (2597,0xba82580ac03600f005c024006), (2598,0xa382580ac03600f005c024006), (2599,0xb782580ac03600f005c024006), (2600,0xb682580ac03600f005c024006), (2601,0xaf82580ac03600f005c024006), (2602,0xae82580ac03600f005c024006), (2603,0xa882580ac03600f005c024006), (2604,0x9f82580ac03600f005c024006), (2605,0x9e82580ac03600f005c024006), (2606,0x9982580ac03600f005c024006), (2607,0x8682580ac03600f005c024006), (2608,0x12c05601b008803c017009002800c004), (2609,0x5001800800220108078038012008002800c004), (2611,0x21a07202d01580a8012), (2612,0x21e07202d01580a8012), (2613,0x23607202d01580a8012), (2614,0x24a07202d01580a8012), (2615,0x24e07202d01580a8012), (2616,0x25607202d01580a8012), (2617,0x26207202d01580a8012), (2618,0x26607202d01580a8012), (2619,0x27a07202d01580a8012), (2620,0x27e07202d01580a8012), (2621,0x28a07202d01580a8012), (2622,0x28e07202d01580a8012), (2623,0x29607202d01580a8012), (2624,0x2a207202d01580a8012), (2626,0x2ba07202d01580a8012), (2627,0x2be07202d01580a8012), (2628,0x2d207202d01580a8012), (2629,0x2da07202d01580a8012), (2630,0x2de07202d01580a8012), (2631,0x2ea07202d01580a8012), (2632,0x2ee07202d01580a8012), (2633,0x2f607202d01580a8012), (2634,0x30207202d01580a8012), (2635,0x7202d01580a8022009002800c004), (2636,0x4401c80b405602a0120050012008002400c004), (2637,0x12807202d01580a803400e0054024004), (2638,0x12c07202d01580a803600f005c024006), (2640,0x9583600f006002c81580a8048), (2641,0xbb83600f006002c81580a8048), (2642,0xa283600f006002c81580a8048), (2643,0x8783600f006002c81580a8048), (2644,0xb483600f006002c81580a8048), (2645,0x9383600f006002c81580a8048), (2646,0xba83600f006002c81580a8048), (2647,0xa383600f006002c81580a8048), (2648,0xc083600f006002c81580a8048), (2649,0xb783600f006002c81580a8048), (2650,0xaf83600f006002c81580a8048), (2651,0xae83600f006002c81580a8048), (2652,0x8683600f006002c81580a8048), (2653,0x9983600f006002c81580a8048), (2654,0xa883600f006002c81580a8048), (2655,0x6c01e00c005902b0150090022009002800c004), (2656,0x1b007803901800b405902b0150090012), (2657,0x21a07203501980c8022), (2658,0x21e07203501980c8022), (2659,0x23607203501980c8022), (2660,0x24a07203501980c8022), (2661,0x24e07203501980c8022), (2662,0x25607203501980c8022), (2663,0x26207203501980c8022), (2664,0x26607203501980c8022), (2665,0x27a07203501980c8022), (2666,0x27e07203501980c8022), (2667,0x28a07203501980c8022), (2668,0x28e07203501980c8022), (2669,0x29607203501980c8022), (2670,0x2a207203501980c8022), (2671,0x2ba07203501980c8022), (2672,0x2be07203501980c8022), (2673,0x2d207203501980c8022), (2674,0x2da07203501980c8022), (2675,0x2de07203501980c8022), (2676,0x2ea07203501980c8022), (2677,0x2ee07203501980c8022), (2678,0x2f607203501980c8022), (2679,0x30207203501980c8022), (2680,0x7203501980c8022009002800c004), (2681,0x7203501980c805a02b0150044012), (2682,0x4401c80d40660320120050022008002400c004), (2683,0x4a01c80d4066032015006802200e0054024004), (2684,0x4b01c80d4066032015806c02200f005c024006), (2685,0x6c01e00e406a03301900c005902b0150090022), (2686,0x2aa935492f), (2690,0x55526a91a600b), (2691,0x2be93f4983), (2695,0x57d27e920e057), (2696,0x57d27e920a055), (2697,0x2c29414993), (2701,0x585282922e067), (2702,0x585282922a065), (2703,0x2ca945492f), (2706,0x59528a926a085), (2707,0x59528a926e087), (2708,0x5952aa94549aa), (2709,0x2de94f4983), (2712,0x5bd29e92860db), (2713,0x5bd2be94f49fa), (2714,0x2e29514993), (2717,0x5c52a2932e0eb), (2718,0x5c52a2932a0eb), (2719,0x5c52c29514a0a), (2720,0x55926c91a600b), (2721,0xab24d9235c05600b), (2722,0xab24d9235405600b), (2723,0xab255526c935400b), (2724,0xb2a55928a936400b), (2725,0x57e27f120a055), (2726,0xafc4fe23140ba055), (2727,0xafc57d27f13f4055), (2728,0xb7a57e29e93f8055), (2729,0x57f27f920e057), (2730,0xafe4ff231c0be057), (2731,0xafe57d27f93f4057), (2732,0xb7a57f29e93fc057), (2733,0x586283122a065), (2734,0xb0c50624640da065), (2735,0xb0c5852831414065), (2736,0xb8a5862a29418065), (2737,0x587283922e067), (2738,0xb0e50724640de067), (2739,0xb0e5852839414067), (2740,0xb8a5872a2941c067), (2741,0x59628b126a085), (2742,0xb2c51625d411a085), (2743,0xb2c55528b1354085), (2744,0xb2c59528b1454085), (2745,0x59728b926e087), (2746,0xb2e51725dc11e087)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa048c0fc602c1355181d8c04827ca3037181504cd46066302609be8c0bc604413b918158b8f826723027171d04e0460462e3609e48c07c5d2413a1180d8ba3828323017173504d6460262e6609fa8c03c5ffc137118058bfe82722300717fb04ca460062ff209a48bffc5c34138117fd8b85827422ff716ff04ce45fe62dfa09ac8bfbc5fb42fbd17f58bf785f722fe717f10bed45fc62fc217d88bf7c5f8c2fad17ed8bf285f522fd7178b054445fa62eee0a888bf3c5d94151117e58be482a222fc717b5054445f862f3e0a888befc2a2414fd17dd8544829aa2fb70a89052b45f6615120a588bebc2a2414d917d5854482a022fa717d10be345f462f9617c28be7c5e8414e917cd8ba8829d22f971771053a45f2614ea0a768be3c29d4145d17c5853a829e22f870a75051845f0614ea0a7a8bdfc5ef42f6517bd8bdb85eba2f7717a3053045ee62e7a0a608bdbc5d7c14c117b585308298a2f670a61050d45ec614c20a648bd7c2984143917ad85308299a2f5717a90bce45ea62f4a17988bd3c5ca4149917a58bc2829322f470a4d054645e86149a0a8a8bcfc2934149d179d85268290a2f370a4d052845e66149a0a448bcbc293414a517958bc985e1a2f27178d0bc145e462e2e0a388bc7c5c241471178d8b92828e22f170a39052f45e2614720a3c8bc3c28e413bd1785851c828ea2f070a3904f045e0614720a3e8bbfc5df42ee5177d8bbc85dba2ef71719051245de62e9e0a248bbbc2894150d17758512828a22ee70a25050345dc6144a0a268bb7c28941411176d8512828aa2ed717690bb045da62ece175c8bb3c5ce4142117658508829ca2ec70a11050a45d86142209f48bafc28441425175d8508827da2eb70a11050b45d662eae174c8babc5d4c2e9117558b95827f22ea7170f04fe45d4613fa0a368ba7c27f413fd174d84fe8272a2e9709fd050045d2613fa09cc8ba3c27f4140517458ba185cea2e87173f0b9a45d062e5a09ea8b9fc5c0413d5173d84f58288a2e7709eb04d345ce613d609ec8b9bc27ac13dd173584f5826a22e6709eb04f845cc62e2209d48b97c5c0c13a9172d84ea826ba2e5709d504e945ca613aa0a4a8b93c2754132d172584ea8275a2e4709d504dd45c8613aa09d88b8fc27541331171d84ea826f22e3709d504ed45c6613620a0e8b8bc26c413cd171584d8827122e2709b104da45c46136209b28b87c26c41385170d84d8826da2e1709b104e345c26131a09e88b83c26341341170584c6826422e07098d04c745c06131a099e8b7fc2634132516fd84c68268a2df716db04c345be62da609868b7bc56a4130d16f58b748261a2de716e104c345bc62d6e09868b77c5ae4130116ed8b48826022dd716d904c045ba6130209828b73c5aec12f516e58b41825ea2dc716d104bd45b8612f6097c8b6fc585412e916dd8b46825d22db7097504c245b6612ea09768b6bc581c12dd16d58b3f825ba2da7096f04bf45b4612de09708b67c59b412d516cd8adb825aa2d97158304b545b262a76096a8b63c599412cd16c58ad78259a2d87158504b345b062a7a09668b5fc569c12a916bd8ad0825522d77095504c545ae612aa09888b5bc255412ad16b58b3b824fa2d671617049f45ac62d36093e8b57c5a3c127d16ad8b3c824ea2d571609049d45aa62d3a093a8b53c5a04127516a58b49824c22d471685049845a862afa09308b4fc59d41261169d8498824ca2d370931049a45a662c4e09268b4bc578c124d16958b088249a2d27092704a045a46124e09788b47c249c1251168d8493824aa2d17161f048e45a262bb6091c8b43c580c12391685848e824f22d07091d04b945a06123a091e8b3fc24741241167d8abd8243a2cf715310487459e6121e09368b3bc243c127116758487824422ce715b90483459c62ae609068b37c549c120d166d8483825322cd715b10480459a62ad609008b33c54941201166584808251a2cc715c10475459862aca08ea8b2fc557411d5165d8b28823aa2cb716490475459662c5e08ea8b2bc58c411c916558ab1823922ca7151b04724594611ca08e68b27c58cc11bd164d8aad8237a2c97151d046f4592611be08e08b23c58a4119116458ae7823222c8715530464459062a1e08c88b1fc58841189163d8ae3823122c77154b0462458e62a2208c48b1bc5654115916358adf822b22c6708ad0477458c6115a08ec8b17c22b4115d162d8b09822a22c5715d10454458a61152086c8b13c22a4114116258b02822922c4715c9045245886114a08648b0fc2294112d161d8afd8226a2c3715d3044d458662bbe089a8b0bc226c12591615844d824ba2c27089b044e458461136089e8b07c57cc1121160d8ae5822422c1715d7044845826112209228b03c22441249160584488224a2c070891044a458062a86088c8affc579c111915fd8af0822322bf7088d043e457e62a8a08888afbc57a4111115f58aec822222be70889043a457c62bca087e8af7c577410fd15ed8aa0821fa2bd71505043f457a610fe08808af3c21fc110515e5843b8223a2bc7087704514578610ee08788aefc21dc10f515dd84378222a2bb7086f044c4576610de08708aebc21bc10e515d58aaa8219a2ba7086704554574610ce08688ae7c219c10d515cd8aa68217a2b97085f04534572610be08608ae3c217c10c515c58acd8215a2b871593042b4570610ae08b08adfc215c10b115bd8ac4825222b77157504a4456e6129209088adbc2524129515b58ac38250a2b67156d04a1456c6128609028ad7c250c128915ad848b8567a2b5709170acb456a6122e09588ad3c245c123115a58ac782cb22b47159905964568612360b2c8acfc2cb41219159d8ac882c5a2b37084f058b45666162e085c8acbc2c5c165d159584248216a2b2708490425456461092084c8ac7c21241631158d84ae854d22b17095d0a894562612ba096c8ac3c257412d1158584ae8257a2b07095d04b04560612a2152a8abfc25442a0d157d84a8824522af709510489455e611f6151e8abbc23ec29f9) (ReplayFast.packedGroup 3 0x3bf01e4812f408fa04c3055a82a94039a02db017780d9c0616034900f080c8a30d70b9b020c461a616ce0ad28c33c2e141611186585ba82b8a30c70b6d05bc4618616d60ae68c2fc616414b9185d8c2b829c230b718550542461662fb20a5a8c2bc5f5c14dd18558bea82a0a30a7183b05194614630720a7c8c27c60dc143d184d8c1a829a23097183305234612630620a548c23c60bc13c518458c16829023087182b05054610630520a2c8c1fc609c13f1183d8c1282862307717c3051a460e62f820a848c1bc5ebc144118358bd6829c2306717990524460c62f2e0a5c8c17c5e0c13c9182d8bc0829223057176f0506460a62eda0a348c13c5d7413f518258bad828823047180f04e746086301a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3c901e380efc17660427016d80bbc06ce0301018180c2c30ea01cd0c37811f408f20a990052802d430ee03168c3bc0d2c018600848c3ac0d2403c203208c39c2ad415360aa50c37461c616760ef902268112c089204608c37c111c17620bb301df80f2408fa0487004e80b6c015202ef017f461b605920427022380344019e0449077c82ec41766) (ReplayFast.packedGroup 0 0x61e605921873055a8111c1762))))
def a3 : List (Nat × Nat) := [(2747,0xb2e55528b9354087), (2748,0xb2e59528b9454087), (2751,0xb8257d2a093f40db), (2752,0xb825bd2a094f40db), (2757,0xb925852a494140eb), (2758,0xb925c52a495140eb), (2766,0xac05582701360009), (2769,0x5a02b014809c0), (2770,0xb405582901360009), (2773,0xb4856029213800a1), (2774,0xb485a029214800a1), (2777,0x2dd1658a74516033411a085), (2778,0x2e496e8a9253a03b41d60cd), (2781,0x2dd965ca76517033c11e087), (2782,0x2e496eca9253b03bc1d60cf), (2785,0x1570ab04dc26c0022009), (2786,0x1580ab84e026e0022009), (2790,0x2bf15889fc4e201740aa01d), (2794,0x2bf958c9fe4e3017c0ae01f), (2805,0x15a4aaa4e926a805600b), (2806,0x15a4ab24e926c805600b), (2807,0x2b495989d24e600b4056025), (2808,0x2b4959c9d24e700bc056027), (2810,0x15a8acc4ea273005a025), (2811,0x15a8ad24ea274805a02b), (2812,0x2b515649d44d900b405600b), (2814,0x15acace4eb273805e027), (2815,0x15acad24eb274805e02b), (2816,0x2b595649d64d900bc05600b), (2821,0x15b8acc4ee273006a025), (2822,0x2b715889dc4e200f406a01d), (2823,0x2b715a89dc4ea00d405a025), (2828,0x15bcace4ef273806e027), (2829,0x2b7958c9de4e300fc06e01f), (2830,0x2b795ac9de4eb00dc05e027), (2833,0x15c8ac44f2271007a01d), (2834,0x15c8adc4f2277007a035), (2837,0x15ccac64f3271807e01f), (2838,0x15ccade4f3277807e037), (2842,0x15f0ab84fc26e00a2011), (2843,0x2be15609f84d80144022009), (2844,0x1608afa50227e80ba055), (2845,0x1608afc50227f00ba055), (2846,0x1608ac450227100ba01d), (2847,0x2c115c8a044f2017407a01d), (2848,0x160cafa50327e80be057), (2849,0x160cafe50327f80be057), (2850,0x160cac650327180be01f), (2851,0x2c195cca064f3017c07e01f), (2853,0x1628b0a50a28280da065), (2854,0x1628b0c50a28300da065), (2855,0x2c515f0a144fc01c40da051), (2857,0x162cb0a50b28280de067), (2858,0x162cb0e50b28380de067), (2859,0x2c595f0a164fc01c40de051), (2860,0x1630af850c27e00e2051), (2861,0x1630b1450c28500e206d), (2862,0x1630b1650c28580e206f), (2863,0x2c61618a1850601c40da065), (2864,0x2c6161ca1850701c40de067), (2865,0x2c61570a184dc01c40a2011), (2867,0x1668b2a51a28a811a085), (2868,0x1668b2c51a28b011a085), (2869,0x16e8b3453a28d019a08d), (2871,0x166cb2a51b28a811e087), (2872,0x166cb2e51b28b811e087), (2873,0x16ecb3653b28d819e08f), (2877,0x16f4b4253d29081b609b), (2878,0x1704b4254129081b609b), (2883,0x16b8adc52e277016a035), (2884,0x2d71598a5c4e602d406a025), (2885,0x2d715c8a5c4f202d407a035), (2890,0x16bcade52f277816e037), (2891,0x2d7959ca5e4e702dc06e027), (2892,0x2d795cca5e4f302dc07e037), (2895,0x16c4b42531290817609b), (2896,0x2e096c4a82531036c17609b), (2897,0x2d896b8a6252e02f41760b5), (2898,0x2d896bca6252f02fc1760b7), (2899,0x16c8b5c532297017a0b5), (2900,0x16c8b62532298817a0bb), (2901,0x2d915b8a644ee02f416a035), (2902,0x2d91684a6452102f417609b), (2903,0x16ccb5e533297817e0b7), (2904,0x16ccb62533298817e0bb), (2905,0x2d995bca664ef02fc16e037), (2906,0x2d99684a6652102fc17609b), (2910,0x1710b4054429001c20a1), (2911,0x1710b4854429201c20a1), (2912,0x1728b8a54a2a281da0eb), (2913,0x1728b9254a2a481da0eb), (2914,0x1728b7454a29d01da0cd), (2915,0x2e51668a9451a03b419a08d), (2916,0x172cb8a54b2a281de0eb), (2917,0x172cb9254b2a481de0eb), (2918,0x172cb7654b29d81de0cf), (2919,0x2e5966ca9651b03bc19e08f), (2922,0x1738b5c54e29701ea0b5), (2923,0x2e715b8a9c4ee03d416a035), (2926,0x173cb5e54f29781ee0b7), (2927,0x2e795bca9e4ef03dc16e037), (2929,0x1748b9c5522a701fa0f5), (2930,0x2e916b8aa452e03f41ea0b5), (2931,0x2e91710aa454404041fa0e1), (2933,0x174cb9e5532a781fe0f7), (2934,0x2e996bcaa652f03fc1ee0b7), (2935,0x2e99710aa654404041fe0e1), (2936,0x1750b885542a202020e1), (2937,0x1750ba45542a902020fd), (2938,0x1750ba65542a982020ff), (2939,0x2ea1690aa852404041c20a1), (2940,0x2ea1738aa854e04041fa0f5), (2941,0x2ea173caa854f04041fe0f7), (2946,0x20d8f6c738b9b1ad80c5), (2947,0x20d8f6c73ab9b1ad80c5), (2953,0x20dcf6e738b9b9adc0c7), (2954,0x20dcf6e73bb9b9adc0c7), (2960,0x20e0f70748b9c1ae00c9), (2961,0x20e0f7073839bdae00c9), (2963,0x20e0f7073839b5ae00c9), (2967,0x20e106c7b83db1ce0e6c6b835b01920c5), (2968,0x20e106e7b83db9ce0e6e6b835b81920c7), (2971,0x20e8f74742b9d1ae80cd), (2973,0x20e8f7473a39b5ae80cd), (2976,0x41d20e0f747b839d1ce0d746b803341920c5), (2978,0x83a41b1ee8e746ba35b019a0c5), (2981,0x20ecf76743b9d9aec0cf), (2986,0x41da0e0f767b839d9ce0d766b8033c1920c7), (2988,0x83b41b9eece766bb35b819e0c7), (2992,0x2108f8474239d5b080dd), (2993,0x2108f84752ba11b080dd), (2997,0x84241d1f08e846c235d01ba0cd), (3002,0x210cf86753ba19b0c0df), (3005,0x421a0dcf867b73a19cdcd866b7037c19e0c7), (3007,0x84341d9f0ce866c335d81be0cf), (3011,0x2120f9074839c5b200e9), (3012,0x2120f90750ba41b200e9), (3015,0x42420d8f907b63a41cd8d906b603a41920c5), (3016,0x42420dcf907b73a41cdcd906b703a41920c7), (3018,0x84841c1f20e906c835c01d20c9), (3021,0x2140fa0754ba81b400f9), (3022,0x2140fa07503a45b400f9), (3027,0x42820e0fa07b83a81ce0da06b803e41d20c9), (3029,0x8504241f40ea06d036401f20e9), (3032,0x2148fa4754ba91b480fd), (3036,0x42920e8fa47ba3a91ce8da46ba03f41ba0cd), (3037,0x4292140fa47d03a91d40da46d004041fa0f9), (3039,0x8524211f48ea46d236101fa0dd), (3042,0x214cfa6754ba99b4c0ff), (3043,0x214cfa67533a1db4c0ff), (3046,0x429a0ecfa67bb3a99cecda66bb03fc1be0cf), (3047,0x429a140fa67d03a99d40da66d004041fe0f9), (3049,0x8534219f4cea66d336181fe0df), (3053,0x2150fa87543a85b50101), (3054,0x2150fa87543a95b50101), (3059,0x42a2108fa87c23aa1d08da86c204041fa0dd), (3060,0x42a210cfa87c33aa1d0cda86c304041fe0df), (3061,0x42a2120fa87c83aa1d20da86c804041f20e9), (3065,0x8544281f50ea86d436802020f9), (3066,0x8544291f50ea86d436902020fd), (3067,0x8544299f50ea86d436982020ff), (3072,0x8363dd5cd80c5), (3073,0x8363dc5cd80c5), (3074,0x8373dddcdc0c7), (3075,0x8373dc5cdc0c7), (3083,0x8383e45ce00c9), (3084,0x8383dbdce00c9), (3085,0x8383db5ce00c9), (3086,0x83a3e15ce80cd), (3087,0x83a3db5ce80cd), (3088,0x83b3e1dcec0cf), (3089,0x83b3dbdcec0cf), (3102,0x8423e95d080dd), (3103,0x8423dd5d080dd), (3104,0x8433e9dd0c0df), (3105,0x8433dddd0c0df), (3106,0x8483e85d200e9), (3107,0x8483dc5d200e9), (3108,0x8503ea5d400f9), (3109,0x8503e45d400f9), (3110,0x8523ea5d480fd), (3111,0x8523e15d480fd), (3112,0x8533ea5d4c0ff), (3113,0x8533e1dd4c0ff), (3117,0x8543e9dd50101), (3118,0x8543e95d50101), (3119,0x8543e85d50101), (3120,0x5b02d0166032), (3121,0xda86a015a02d), (3122,0x6282d01500a5), (3123,0x7e03e01ea0c5), (3124,0xf406082d414609d), (3125,0xcc056027012008d), (3126,0xe207003380fe07c03801820bf05402000fa07901e80e006a028), (3128,0xe207003681a80ce02d415a035), (3130,0x2fc16007f038010007f03e81d80da06102f016007c020), (3131,0x2fc13a07f02e810007f03d01d807c03c01d80c805e027), (3132,0xe206d41fc0f8070030417e0b505402000fe07d03c81b40c203c01c00d4050024)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9d01eb80f4c173a042701e480f2c081e04d5024281384094e0ab5055280734152e02db05bf80d9c05fa030101a28011c016a00868c69c0ef407420ae10c5e81154088e04450c6886314089e0b3b02268112c17060b6f0c5c812cc07e6040f01e980f5415b603b301da80e1c080e03e5021e82c0c07f918d1822a8111c0912046702608103c07a60ae9057582ec407520b3b02264633e077a03a10570862f4088a18bf0c5d81154088e02c90c658033c17220b77059d8113c17620bb3057582b4c318a0ba5004e80f5c173a042701e480f2c319a0477023a81374093604d7024c812a4090e0ef3078d82ad4152e0f0b06ed82ebc1f260301070b838c41c9a0e67073982dcc310202dd002f802d2319b0441016d80c5c05e20341018180c9c0182042f020e80e1a319702c9022081114077a03a10570862f4317e045502238630c316618c5022782cec1df2044d022582e0c16de0449025a80344318e0adb0c648104c07aa0ba301d980f0c093a038701c4811ec085e0379020c80dd409560463014c82a8c00220325019880d0400320baf054f4632601a202c9022082b84077a04af055a862bc175e0341018580c9400f6029905d582da403c2037700e680e2408f6037c8c63c0ef407420ae10c59812d4317a03d701e980ecc07860413023d812bc154a01cd055a82ebc06160b9f00f080414085e0b6901c280dda318b04550575861c407ae0bb101df4630e077a03a10570862f408aa044702228122408ce18c1022782cec089a044b05c180ea415d203d701e980f2407960413023e8629c097a0aa500e682ad4175e030b05cf8078408520105021782da407ea037701ec82e4c15fa0acf020e80e02318302c9022081114077a03a10570862f4317e0455022382bac15a6187101eb82e7417620bb3021380f240796186d025e811f4098602db0c3f86242317f0455022381094155a0aab01eb812c4176603bf059d812fc172118bd85768104407a518bb821a81154088e04450c478113c16760ef902268112c17060b910224862e4316a04b1025f82dba31730ae101d080ef4087618b701d3862cc096603f3020780fe407f603d301ea82e8c087203db056d80ecc076a03f701c38101c15fe03e5021e80ff2316f0ad1057380ea409820ae9020780f4a316b044d056882b9c17220b830225810d415c203a101de810ec088202c90068862a415b20adb056e82ba4075218b3025a862c416e2041301ea82e8c076603c3024e80e1c0712047b021780de40832037501cb812ac08c603f9014c82a8c0022042901928005c066118b3820580f1407a918b18c5782ad408660ae7056880ea401a202c902208110c315618a50c5680c9408f6033b05528073403c118af857080ef4085e01c101c182da406ed18ad82198110415c203bd01be82e5408ba038b01c680e24085e0379021880dec064a04ab025680cec171918ab855a810cc15ce0ad101d48034405920441056282aa415260ae101d080ef400f60299014b82da406ee0bad05cb80e2408c6042f01f182bec06fa0aa70579811ec085601cd0c498078405de033b00f782af4064e00a7018a82a5429e518a985c882e0c0896044d057080e84077a03d701e980f44082618a70c52812f416e118a7825a8130c077d18a5855a8034405920aa9057382b4415260f1b06ed83e4c1c2e0e31056283c1c1dbe0435057080e84077a043b0c5180ea41f86189f01e380f241cd6041f003b801ec08fa0e7b055280734313a042f00e0806fc16d203f501bb80e0c1726039d056a82b341fce0393075482bfc160a0f7d05d3809bc097118a3855a8109c15ce0ae101de80e9c076603c301e0811ec093a0aa500e6862843132189d021780704070a0b6901bb46286084203908c4fc2ad4084e00d101648110415a20ae701d480f1c079203ad024f811f4154a01cd0c4c8626c05de0abd016c86274312e0313015180ca4068e03688c4ec110403c20325019d4626e08820ae101de80d043126032501bb8070416d1189980e682a94156a0ac5055480a5c00f21891055e80b642996189700f08625403d60061054882a3c008d1897856282aa4152601bf00de853ca312b044100f080cec03da0327004580d0a312702ff01858029c03c2041b021780e0a312301cd055282ad4173203670185861d2311f0435057080e84077a045502238111415d603d701e98109c07a2040f0209861c430c60bb105d980efc078e03c90c46812fc09a60b39026c82ff409be049102528120c08de046d004e83c2c039a0a97078d8376c1f260e170718839341cce0e7305b986204157602df055f82dec016a03588c46c111c088a187105d880f24078e03bf05d98618c084e03a101de8622c08e204db024b83bc409c20473024a81304090a04d5025383c6c1e1602db004e80734152e0ddb07c98385c1c620e4d0733839cc16e61881055d82afc16f600b501ac4622e088e04450c3882ecc176203af01e480f1c077e1863056982bac15c203a101de80b2430da1887020f80eac3112043701f880fbc1602049b0247861fa3113039b01cc82b9408460acb01c982bfc07fe0aef057882bd4070e041d01c04621e0592044705d880f24078e03bf05d98109c310604bd02408135c0946009d018b82a5c05b61885017782a7401520357005f80334016a18768c42c0d9c06020303005a861da310702c9022382ec4079203c701df82ecc30c60427056980e84077a0ab50c3e861fc08ee0475026e8126c1de604a902438130c09320f1b078582a5c013a0ddb07c98385c1c620e4d0733839cc16e61881055f82af4016a02ef018046206104a187b07b780fc41ec5187f855a80b2415c203bd016d80bbc0682032505d0810bc038204bb01c180dda30fb0ab501648111c176203c901e380efc176618630213810dc30f20477023a8137409360ef302548121c09860499078d83c2c152e009d06ed83e4c1c2e0e3107268399c1ce60b730c3d82afc157a02ef005a80c0230f70eb9041283dbc1ec60aff01c783dec07360399003982b2c0725) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x18e381db80ee4070e043f057c8100c160d18e181f580fb4171e03de8c6fc110c008e0355017e80d14069202ef055d82b04062a0ab30558853ca31bb0b9900e680bf4008d18db825b811fc06fa0ad701c580edc07720387057b810fc08060b068c6cc1154088e044501de80e8415c218bd0c5f86354092604d905fe8124408de046d078583c6c1bb60f93070b838c41c9a0e67073982dcc31ae04bf05c882ddc1676044f05d882ecc15d60ba5004e80f5c173a04a5021380f24079604d30c408120c09be02df002f80a94039a0a97005a82dec06b118d7822a8111c318a044f059d82e0c16de04b08c6ac0ef407420ae10c5e81114317e18bb022a8111c319e18d305c882cec089e0bb105d982bac174a) (ReplayFast.packedGroup 2 0x31d30435006c82a5c156a0b99005982af4011a0089021c82b0c29c614e70153809c4170118e781dd80ee4071203948c72c0b2408820465025b80e9415a603bb05568110c05b600db0c6d82a5c08be0aa300088637409960ba902638638c083a0049002880bf405de0a9f059e800640015))))
def a4 : List (Nat × Nat) := [(3140,0x1f80f807a83c81d80bc05d02c015c0ad052028013c09d04a01d005801c), (3144,0x1fc0f807002000fe07d03c81d80e806d03080f807001f), (3145,0x2f20e005e02d014009d04602000e806102f016007803801a809004001c), (3148,0x1fc0f807002b815a0a604f02000fe07d03c81d00da069032018407c03c01c00d806603001780b405001f), (3150,0x38010007d03a01b00c205e02e0160078020), (3152,0x1cc0b605702a014e0a2), (3161,0x7f83c41820bc05d82c0140040), (3166,0x3e41e20c105e02c0140040), (3170,0xe206a03380c105e02ec16a0b00568280080035), (3174,0x3e01780ba050027412808003f81f40f207403400f807803b01c00dc06401c), (3180,0x7101e40f1073030415a0a804e82000c804001a80c005001c), (3182,0x1f009e04001fc0f207603a018407c038010007c02c00e), (3183,0x7c027810007f03e81e40ec07403901a40c805e01f00e004402000f805802400e), (3184,0x10007903841bc0d00500274124060), (3185,0xfe07e03c817c0bc05d82c814009d04d025007401c), (3186,0x3e01e40c005f02dc16a0ad054028013a09004001fc0fa07902000e806e03501800bc05001c), (3187,0x2f81760b205882b414009d04d025007401c), (3188,0xbc04b81f00b7057027810007e03c81d00e407003481900c203801b80c005e028011008003e00e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x18ef021380f3c076203cd0268811fc05b60a9705518004431ba04cb05d48131c31e600470c6f80bf405e118f3823f81194154618dd02658133408d604690246810c4039e01d100e98132407ba18e10c7880bbc085a0ab70559863ac15be04c50a358014415920ac7002482d04083a0037020b463c6154602fd017c80124083a038701c480f9c08320adf000c8105231df02c9023281284096e03a5056980eec155a18e50c738107406fa047f054b8036415460011002480144012e02fd0c7682ebc156a18eb02658131c175118ed82328128408fe0011055180364099a048b021a863a409960ba90263863ac05de00b3055e802340112043905618538c29ce02a7013882df231d70a9f059e800640015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x37d01bf811fc152e00d90551800440092035500288025c03d602fd0c7c8132c156a18fb02688102408020407021e863b405d918fb816d863da31f3043301f081034171e038301f481064085200168c7bc110c099e04cb055a82e64039a01e1021e80d24085e043f0202463d60746046501cf8128415a604b701dd82ab4099a048b0234810ec0592) (ReplayFast.packedGroup 0 0x31fb04cf02328128415a603bb0235810ec083a))))
def a5 : List (Nat × Nat) := [(3189,0x8802400b204d018008002200e), (3190,0x5e025c11007c03001780b705a82b815a0a804f027412008003f01e40e8070034819008003801b80c005001c), (3193,0xf807903c41800bc05c02a014009e04e825812809004001fc0f207603a017c09a04001f00e8070030014007002c00e), (3194,0x3e01e40f106002e016e0b505882b41500a004e82000fa079032010007403701a80c005001c), (3197,0xbf05e02c00f807603801800bc05402000fe07c03c810007c03801b80a004001f), (3198,0xf807903c41d80c005d82dc16a0ae05682a014009d04d824010007c03c819008003801b80c005001c)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)/2<3199 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)/2<3199 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)/2<3199 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)/2<3199 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)/2<3199 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)/2<3199 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)/2<3199 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)/2<3199 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)/2<3199 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)/2<3199 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)/2<3199 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)/2<3199 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)/2<3199 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)/2<3199 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)/2<3199 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 12, outRef (960+i.val)/2<3199 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<972) : outRef i/2<3199 ∧ newAt (outRef i/2)=i := by
  by_cases he0_8 : i<512
  · by_cases he0_4 : i<256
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
        · have h := routePg3 ⟨i-192,by omega⟩
          rw [show 192+(i-192)=i by omega] at h
          exact h
    · by_cases he4_6 : i<384
      · by_cases he4_5 : i<320
        · have h := routePg4 ⟨i-256,by omega⟩
          rw [show 256+(i-256)=i by omega] at h
          exact h
        · have h := routePg5 ⟨i-320,by omega⟩
          rw [show 320+(i-320)=i by omega] at h
          exact h
      · by_cases he6_7 : i<448
        · have h := routePg6 ⟨i-384,by omega⟩
          rw [show 384+(i-384)=i by omega] at h
          exact h
        · have h := routePg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
  · by_cases he8_12 : i<768
    · by_cases he8_10 : i<640
      · by_cases he8_9 : i<576
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · have h := routePg9 ⟨i-576,by omega⟩
          rw [show 576+(i-576)=i by omega] at h
          exact h
      · by_cases he10_11 : i<704
        · have h := routePg10 ⟨i-640,by omega⟩
          rw [show 640+(i-640)=i by omega] at h
          exact h
        · have h := routePg11 ⟨i-704,by omega⟩
          rw [show 704+(i-704)=i by omega] at h
          exact h
    · by_cases he12_14 : i<896
      · by_cases he12_13 : i<832
        · have h := routePg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
        · have h := routePg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
      · by_cases he14_15 : i<960
        · have h := routePg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := routePg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<972 → wantedMask (newAt (0+i.val))=get4 s6 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<972 → wantedMask (newAt (64+i.val))=get4 s6 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<972 → wantedMask (newAt (128+i.val))=get4 s6 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<972 → wantedMask (newAt (192+i.val))=get4 s6 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<972 → wantedMask (newAt (256+i.val))=get4 s6 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<972 → wantedMask (newAt (320+i.val))=get4 s6 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<972 → wantedMask (newAt (384+i.val))=get4 s6 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<972 → wantedMask (newAt (448+i.val))=get4 s6 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<972 → wantedMask (newAt (512+i.val))=get4 s6 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<972 → wantedMask (newAt (576+i.val))=get4 s6 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<972 → wantedMask (newAt (640+i.val))=get4 s6 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<972 → wantedMask (newAt (704+i.val))=get4 s6 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<972 → wantedMask (newAt (768+i.val))=get4 s6 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<972 → wantedMask (newAt (832+i.val))=get4 s6 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<972 → wantedMask (newAt (896+i.val))=get4 s6 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<972 → wantedMask (newAt (960+i.val))=get4 s6 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<972 → wantedMask (newAt (1024+i.val))=get4 s6 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<972 → wantedMask (newAt (1088+i.val))=get4 s6 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<972 → wantedMask (newAt (1152+i.val))=get4 s6 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<972 → wantedMask (newAt (1216+i.val))=get4 s6 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<972 → wantedMask (newAt (1280+i.val))=get4 s6 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<972 → wantedMask (newAt (1344+i.val))=get4 s6 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<972 → wantedMask (newAt (1408+i.val))=get4 s6 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<972 → wantedMask (newAt (1472+i.val))=get4 s6 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<972 → wantedMask (newAt (1536+i.val))=get4 s6 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<972 → wantedMask (newAt (1600+i.val))=get4 s6 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<972 → wantedMask (newAt (1664+i.val))=get4 s6 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<972 → wantedMask (newAt (1728+i.val))=get4 s6 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<972 → wantedMask (newAt (1792+i.val))=get4 s6 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<972 → wantedMask (newAt (1856+i.val))=get4 s6 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<972 → wantedMask (newAt (1920+i.val))=get4 s6 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<972 → wantedMask (newAt (1984+i.val))=get4 s6 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<972 → wantedMask (newAt (2048+i.val))=get4 s6 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<972 → wantedMask (newAt (2112+i.val))=get4 s6 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<972 → wantedMask (newAt (2176+i.val))=get4 s6 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<972 → wantedMask (newAt (2240+i.val))=get4 s6 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<972 → wantedMask (newAt (2304+i.val))=get4 s6 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<972 → wantedMask (newAt (2368+i.val))=get4 s6 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<972 → wantedMask (newAt (2432+i.val))=get4 s6 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val)<972 → wantedMask (newAt (2496+i.val))=get4 s6 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val)<972 → wantedMask (newAt (2560+i.val))=get4 s6 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val)<972 → wantedMask (newAt (2624+i.val))=get4 s6 (2624+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val)<972 → wantedMask (newAt (2688+i.val))=get4 s6 (2688+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val)<972 → wantedMask (newAt (2752+i.val))=get4 s6 (2752+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 64, newAt (2816+i.val)<972 → wantedMask (newAt (2816+i.val))=get4 s6 (2816+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg45 : ∀ i : Fin 64, newAt (2880+i.val)<972 → wantedMask (newAt (2880+i.val))=get4 s6 (2880+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg46 : ∀ i : Fin 64, newAt (2944+i.val)<972 → wantedMask (newAt (2944+i.val))=get4 s6 (2944+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg47 : ∀ i : Fin 64, newAt (3008+i.val)<972 → wantedMask (newAt (3008+i.val))=get4 s6 (3008+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg48 : ∀ i : Fin 64, newAt (3072+i.val)<972 → wantedMask (newAt (3072+i.val))=get4 s6 (3072+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg49 : ∀ i : Fin 63, newAt (3136+i.val)<972 → wantedMask (newAt (3136+i.val))=get4 s6 (3136+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<3199) : newAt i<972 → wantedMask (newAt i)=get4 s6 i := by
  by_cases he0_25 : i<1600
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
  · by_cases he25_37 : i<2368
    · by_cases he25_31 : i<1984
      · by_cases he25_28 : i<1792
        · by_cases he25_26 : i<1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases he26_27 : i<1728
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
        · by_cases he28_29 : i<1856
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
      · by_cases he31_34 : i<2176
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
    · by_cases he37_43 : i<2752
      · by_cases he37_40 : i<2560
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
        · by_cases he40_41 : i<2624
          · have h := newPg40 ⟨i-2560,by omega⟩
            rw [show 2560+(i-2560)=i by omega] at h
            exact h
          · by_cases he41_42 : i<2688
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
            · have h := newPg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
      · by_cases he43_46 : i<2944
        · by_cases he43_44 : i<2816
          · have h := newPg43 ⟨i-2752,by omega⟩
            rw [show 2752+(i-2752)=i by omega] at h
            exact h
          · by_cases he44_45 : i<2880
            · have h := newPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
            · have h := newPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
        · by_cases he46_48 : i<3072
          · by_cases he46_47 : i<3008
            · have h := newPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
            · have h := newPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
          · by_cases he48_49 : i<3136
            · have h := newPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h
            · have h := newPg49 ⟨i-3136,by omega⟩
              rw [show 3136+(i-3136)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h
  have good := allReplay (seedInit f h)
  intro i hi
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
