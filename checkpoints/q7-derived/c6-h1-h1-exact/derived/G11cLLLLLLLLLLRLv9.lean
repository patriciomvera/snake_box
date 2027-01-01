import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 6 then (if page < 3 then (if page < 1 then 0x2fe002fc002da002d8002d7002d6002980029600295002940026b0026900268002670023800223002030020100200001ff001de001dc001db001da001a70019300191001900018f0016500162001610014b0014a0013500128001260012500124000ff000fd000fc000fb000d3000d0000be000bd000bc000bb000a80009e0009d00092000910009000077000760005a000590003d0003200031000270001d else (if page < 2 then 0x4e3004e2004e1004e0004df004de004dd004dc004db004da004d9004d8004d7004d6004d5004d4004d3004c9004c8004c7004c6004c5004c4004c3004c2004c1004c0004bf004be004bd004bc004bb004ba004b9004a20049f0049e00484004830045c0045a0045900458004200041e0041d0041c003f3003d9003d7003d6003d5003a9003a6003a50037e0037b0037a003540035200351003500032300320 else 0x5e3005e2005e1005e0005df005de005dd005dc005db005da005d9005ce005cd005cc005cb005ca005c9005c8005c7005c6005c5005c4005c3005c2005c1005c0005bf005be005bd005bc005bb0059f0059c0059b0058f0058e0058d005800057e0057d0057c0055600553005520052d0052a0051200511005100050f0050e0050d0050c0050b0050a0050900508005070050600505005040050300502004ee)) else (if page < 4 then 0x7c0007bf007be007a1007a00079e0079d0079c0078f0078d0078c0078b00759007580074600745007440074200741007400073300731007300072f006f7006f4006ce006cb006ca006b5006b4006b3006b1006b0006af006a2006a00069f0069e0066f0066c006420062b0062a00629006280062700626006250062400623006220062100620006050060200601005ea005e9005e8005e7005e6005e5005e4 else (if page < 5 then 0x15a9015a8015a7015a6015a5015a4015a3015a2015a1015a00159f0159e0159d0159c0159b0159a015990159801597015960159501594015930159201591015900158f0158e0158d0158c0158b0158a0158901588015870158601585015840158301582015810157f0157e0157b015790157701575015710156d0156b00d8800d8700d8200d7500d74007f5007f3007d5007d4007d3007d1007d0007cf007c2 else 0x15e9015e8015e7015e6015e5015e4015e3015e2015e1015e0015df015de015dd015dc015db015da015d9015d8015d7015d6015d5015d4015d3015d2015d1015d0015cf015ce015cd015cc015cb015ca015c9015c8015c7015c6015c5015c4015c3015c2015c1015c0015bf015be015bd015bc015bb015ba015b9015b8015b7015b6015b5015b4015b3015b2015b1015b0015af015ae015ad015ac015ab015aa))) else (if page < 9 then (if page < 7 then 0x16300162f0162e0162d0162c0162b0162a01629016280162701626016250162201621016200161f0161e0161d0161c0161b0161a01619016180161701616016130161201611016100160f0160e0160d0160c0160b0160a0160901608016050160401603016020160101600015ff015fe015fd015fc015fb015fa015f9015f8015f6015f5015f4015f3015f2015f1015f0015ef015ee015ed015ec015eb015ea else (if page < 8 then 0x16c4016ac016ab016a9016a8016a5016a4016a3016a20169f0169c0169b0169a0169901698016970169401691016900168f0168e0168d0168c0168b0168a0168701684016830168201681016800167f0167e0167d0167c0167b0167a01679016650166201661016600165f0165e0165d0165c0165b0165a01659016580165501654016530165201651016500164f0164e0164d0164c0164b0164a0163401631 else 0x171b0171a017190171801717017160171501714017130171201711017100170f0170e0170d0170c0170b0170a01709017080170701706017050170401703017020170101700016ff016fe016fd016fc016fb016fa016f9016f8016f7016f6016f5016f4016f3016f2016f1016f0016ee016ed016ec016eb016ea016e9016e8016e7016e6016e4016e3016e1016e0016df016de016dc016da016cb016c9016c6)) else (if page < 11 then (if page < 10 then 0x1764017630176201761017600175f0175e0175d0175b0175a017590175801757017560175501754017530175201751017500174f0174e0174d0174c0174b0174a0174801747017460174501744017430174201741017400173f0173e0173a017360173501734017330173201731017300172f0172d0172c0172b0172a017290172801727017260172501724017230172201721017200171f0171e0171d0171c else 0x1f2201f1f017af017aa017a8017a7017a6017a3017a2017a1017a00179f0179e0179d0179a01799017980179601795017940179301792017900178f0178e0178d0178c0178b0178a0178901788017870178601785017840178301781017800177f0177e0177d0177c0177b0177a0177901778017770177601775017740177301772017710176f0176e0176d0176c0176b0176a0176901768017670176601765) else (if page < 12 then 0x1f7b01f7a01f7901f7801f7701f7601f7501f7401f7301f7201f7101f7001f6f01f6e01f6d01f6c01f6b01f6a01f6901f6801f6701f6601f6501f6401f6301f6201f6101f6001f5f01f5e01f5d01f5c01f5b01f5a01f5901f5801f5701f5601f5501f5301f5201f5101f4b01f4a01f4901f4801f4701f4601f4501f4401f4301f4201f4101f4001f3f01f3e01f3d01f3c01f3b01f3a01f3901f2501f2401f23 else 0x1f8401f8301f8201f8101f8001f7f01f7e01f7d01f7c))))
  (v >>> (20*(i%64))) &&& 1048575
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 5 then (if page < 2 then (if page < 1 then 0x11a622d4452888910ee21bc433886310c221444248835105a206c40987fd0fba1f0c3d987a90f421e4c3c487810ef61db43b1875b0ea61d343a2873b0e661cac39287210e321c4438487010dfa1be436f86d70d9e1b1c35886a90d421a6434986810cf219c433486650cba195432686450c7e18bc3138621 else 0x15062a0453f8a7d14e229b45348a6714ca298c5308a5f14ba29645298a511486290451f8a3d147628c45168a291446288450e8a0f140a27f44fa89ed13c627844ea89cb137e26d44d589a1132e26344bb897112d625844af89551296250449b8935125624a449388ff11f223dc47a88f311e223bc47688e7) else (if page < 3 then 0x16962d245a38b4516862cfc59e8b3b16722cdc5938b2516462c8458f8b1d16362c6458b8b1516262c445878b0516022bfc57e8afb15f22bd45798af115de2bb45758ae915ba2b6c56c8ad715a62b445678acd15962b245638ac515822ae455a8ab315622abc5568aab154e2a945518a9515222a2c5448a85 else (if page < 4 then 0x191632245ff8bfd17f62fe45fb8bf517e62fc45f78beb17c62f7c5ee8bdb17b22f5c5ea8bd317a22f3c5e68bcb17922f145de8bbb17722edc5da8bb317622ebc5d68bab174a2e8c5d08b9f173a2e645c58b87170a2e0c5c08b7f16ee2dd45b98b7116de2db45b58b6916ce2d945b18b5516a62d445a78b4d else 0xd1e2f1c5468a6b148a247c48e891b1232244c48287d30eee2dec5bc8b29143e26444c0897f1276243c48389030fca37cc6f88def1bda37ac6f48de71bca378c6ef8ddd1bb637646eb8dd51ba637446e78dcd1b96371c6e08dbf196232a46538ca51946328464f8c9d1936326464b8c95192632446478c8d))) else (if page < 8 then (if page < 6 then 0x18c2317c62a8c5318a2313c6268c4b1892311c6218c41187e30f461d8c39186e30d46198c31184a308c6108c1f183a306c60c8c17182630446078c0d181630246038c05180630044fd89eb12f224e4499892311b6232c5f68ba9174e2e6c5be8b4115ee2b0c5498a8f150e29e43a586f70de21b9c36086b9 else (if page < 7 then 0x1a3a346c68c8d171a2a344c6868d0b1a12341c6828d031a0233fc67e8cfb19f233dc67a8cf319e233bc6768ceb19d2339c6728cdf19ba336c66c8cd719aa334c6688ccf199a332c6648cc7198a330c6608cbf197a32ec65c8cb71906320463f8c7d18f631e463b8c7518e231bc6368c6b18d2319c6328c63 else 0x1b3e36746cd8d991b2e36546c98d911b1e36346c58d891b0e36146c18d811afe35f46bd8d791aee35d46b98d711ade35b46b58d691ace35946b18d611abe35746ad8d591aae35546a98d511a9e35346a58d491a8e35146a18d411a7e34ec69c8d371a6a34cc6988d2f1a5a34ac6948d271a4a348c6908d1f)) else (if page < 9 then 0x12a2253c4a68949128624fc49e89251242240447e88b1115a221443f886b10ba2164422883d1052208c40788050fea1f5c3e48e2d1c5638a47138e251c46388470f8e1d1c36386470b8e151c1e38347058e091c0e38147018e011bfe37f46fd8df91b6e36d46d98db11b5e36b46d58da91b4e36946d18da1 else (if page < 10 then 0x15ce2b545548aa1153e296c52689f913e227744bd897312da245c45e889d10da2104413880d0fe218ec30e8a0d141628245038a0313fe27dc4ef89db13b2275c4e989d1139e27344e489c1137a26ec4dc89b7136626b44d489a7134a268c4cf8999132a264c4c7898b130625f44ba896f12ca25744ab8953 else 0x384c7088df71bea37846e48dc51b8636ec6dc89ef13ca22444e38b35))))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0xa3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f else (if page < 2 then 0xa3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f else 0xa3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f)) else (if page < 5 then (if page < 4 then 0xa3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f else 0xa3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f) else (if page < 6 then 0xa3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f else 0xa3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f))) else (if page < 10 then (if page < 8 then 0xa3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f else (if page < 9 then 0xa3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f else 0xa3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f)) else (if page < 12 then (if page < 11 then 0xa3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f else 0xa3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f) else (if page < 13 then 0xa3c28f0a3c00b0a3c28f0a3c00a0a3c28f0a3c0090a3c0080a3c28f0a3c0070a3c28f0a3c0060a3c28f0a3c0050a3c28f0a3c0040a3c28f000c28f09a828f0a3c28f0a3c28f000828f0a3c28f000428f0a3c0000a3c2690a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f0a3c28f else 0xa3c0170a3c016051028f0a3c1430a3c28f0a3c28f050828f0a3c28f005428f0a3c28f005028f0a3c28f004c28f0a3c28f004828f0a3c1410a3c28f0a3c1400a3c28f0a3c0110a3c28f0a3c0100a3c28f0a3c00f0a3c28f0a3c00e0a3c28f003428f04fc28f0a3c28f0a3c28f0a3c00c)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xa3c28f009c28f04cc28f0a3c28f0a3c0260a3c28f0a3c28f009428f0a3c28f009028f0a3c28f008c28f0a3c022051428f0a3c0210a3c28f0a3c28f008028f0a3c28f007c28f0a3c28f007828f0a3c01d0a3c01c0a3c28f0a3c01b0a3c28f0a3c01a0a3c28f0a3c0190a3c28f0a3c018 else (if page < 16 then 0xa3c0300a3c28f0a3c2270a3c26b0a3c28f0a3c28f0a3c1270a3c28f0a3c02f0a3c28f089828f04d028f0a3c28f0a3c2250a3c28f00b828f0a3c28f0a3c28f0a3c28f00b428f0a3c28f0a3c02c0a3c28f0a3c02b0a3c28f0a3c28f0a3c28f00a828f0a3c28f0a3c0290a3c28f0a3c028 else 0x8c428f0a3c28f00ec28f0a3c28f00e826f08c028f00e428f00e00370a3c22f0a3c22e0a3c28f0a3c0360a3c28f0a3c0350a3c22d0a3c26e0a3c22c0a3c28f0a3c0340a3c28f0a3c0330a3c22b09b428f08a828f0a3c28f00c828f0a3c28f00c428f08a426c0a3c28f0a3c2280a3c28f)) else (if page < 19 then (if page < 18 then 0x1202350a3c0470118045011004301080410a3c28f010028f0a3c28f0a3c28f054c28f0a3c28f00fc28f0a3c28f054828f0a3c28f0a3c28f0a3c2710a3c28f0a3c03e0a3c2340a3c2330a3c28f0a3c03d0a3c28f0a3c2700a3c28f0a3c28f0a3c2820a3c28f0a3c03c0a3c2320a3c28f else 0x4b024609d4157015424509d00540910273014c28f0a3c2430a3c05201442420a3c28f0904050090023f08f823d013c23c0a3c28f08ec04e08e823904ac156013404c055428f0a3c28f012c04a0124238055023704e813904e013709c828f04d828f04a828f0a3c28f04a413504a0236) else (if page < 20 then 0x98c062056427809880610a3c2770a10060056028f0a3c283017c05e0984276098025f097805d097425c096c25a01702590a0428f0a3c258016c2570958255095005a094c28f0a3c2520164251094024f0938058093428f0a3c24c015c24b092812e0924056092028f0a3c28f091c12d else 0x1f407c0a3c1460a3c28f0a3c07b0a3c07a04f007901e007701d807501d007309e80720a3c28f01c40700a3c2790a3c28f0a3c13b01bc06e01b406c01ac28f0a3c28f0a3c06a0a3c0690a3c0680a3c28f019c06604bc0650a3c28f0a3c28f0a3c28f0190268099c2660994063099028f))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x2980a502900a3052c0a202840a0027c09e027409c09fc28f0a3c28f0a3c09b0268099026027e025c0960254094024c0920244090052808f0a3c28f0a3c08e0a3c08d023008b0228089022027d021c086021427c09ec28f0a3c28f0a3c0840524083052013d0208081051c08001fc07e else 0x34014d04c8131033c0ce03340cc032c0ca03240c8031c0c6031428f0a3c28f0a3c28f0a3c0c4030c0c203040c002fc0be02f40bc02ec14c02e80b902e00b702d82800a3c28f0a3c28f0a3c13002d40b402cc0b202c40b002bc0ae02b40ac02ac0aa02a428f0a3c28f0a3c0a80a3c0a7) else (if page < 24 then 0x3f40fc03ec0fa03e40f803dc0f603d415103d028f0a3c28f03cc28f03c80f103c00ef03b80ed03b00eb03a80e903a00e704f80e60a3c28f0a3c0e503900e303880e103800df03780dd0370150053c0db03680d903600d705380d60a3c28f0a3c28f0a3c28f035428f03500d303480d1 else 0x63418c062c18a06241880a3c187061818506101830608181060017f05f828f0a3c28f0a3c17d05f017b05e817905e017705d828f05d417405cc17205c417005bc16e05b416c0a3c28f0a3c28f0a3c16b05a816905a01670598165059028f058c1620584160057c15e057415c056c15a)) else (if page < 27 then (if page < 26 then 0x6c81b106c01af06b81ad06b01ab06a81a906a01a706981a50a3c28f06901a306881a1068019f067819d067019b06681990660197065819506501930648191064028f0a3c10f0a3c28f0a3c10e043410c042c10a0424108041c1060414104040c102040410003fc0fe0a3c28f063c18e else 0x7bc1ee07b41ec07ac1ea07a41e8079c1e607941e4078c1e207841e0077c1de07741dc076c1da07641d8075c1d607541d4074c1d207441d0073c28f07381cd07301cb07281c907201c707181c507101c307081c107001bf06f81bd06f01bb06e828f0a3c1b906e01b706d81b506d01b3) else (if page < 28 then 0x83c20e083420c0a3028b049812504901230488121048011f047828a047411c046c11a0464118045c1160454114044c28904482880a1c111044028f0a18285082c20a0824208081c2060814204080c202080420007fc1fe07f41fc07ec1fa07e41f807dc1f607d41f407cc1f207c41f0 else 0x224088c2220884220087c21e087421c086c21a08642180a3828d085c2160854214084c2120844210)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 6 then (if page < 3 then (if page < 1 then (0x27a1159e840e761199d842e761079d84166e1199b842e6e1079b84166a1199a842e6a1079a84166610398840e5e11997842e5e1079784165a11996842e5a107968416561039484665210b94841e521059384564e10993840e4a10992840e421038f84663e10b8f841e3e1058e84663a10b8e841e3a1058d8456361038c84463210b8c841e321058b840e2a1038a02500a803400e005402400488842e221078884161e10987840e1a10986840e1408a02500a803400e006002e12103840220090028008002400c00483021808c02600b003801000782021008802400a0030010005,0x70606f006da06c406ae06980682066c06560640062a061405fe05e805d205bc05a60590057a0564054e05380522050c04f604e004ca04b4049e04880472045c04460430041a040403ee03d803c203ac03960380036a0354033e0328031202fc02e602d002ba02a40240022a021401fe01e801d201bc01a60142012c00c800640000) else (if page < 2 then (0xab853eae14dab8526ae141ab84eeae137ab84d6ae12fab84b6ae129ab847eae11dab8466ae111ab841eae105ab03580ec05e02c015c08c016aa853eaa14daa8526aa141aa84eeaa137aa84d6aa12faa84b6aa129aa847eaa11daa8466aa111aa841eaa105aa03500e805c02c0154088014a98456a6109a9840ea2109a8840e9e119a7842e9e107a784169a119a6842e9a107a6841696103a484669210ba4841e92105a384568e109a3840e8a115a284268a103a084668210ba0841e821059f84567e103,0x61c060605f005da05c405ae05980582056c05560540052a051404fe04e804d204bc04580442042c0416040003ea03d403be03a80392037c03660350033a0324030e02f80294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x2ce135b384bece12db384a6ce11fb38476ce119b38446ce107b38416cc0e603b01b80d0067023009aca161b2855eca155b2853eca14db28526ca141b284eeca137b284d6ca12fb284b6ca129b2847eca11db28466ca111b2841eca105b203900e806c0340194088024b18456c6109b1840ec215bb0855ec2155b08466c210bb0841ec2105af8456be109af840eba115ae840eb614fad8536b6149ad8506b613bad84deb6135ad84beb612dad84a6b611fad8476b6119ad8446b610bad8416b40da03d01780b805b025006ab2103,0x66a0654063e0628061205fc05e605d005ba05a4058e052a051404fe04e804d204bc04a60490047a0464044e04380422040c03f603e003ca03b4039e03880324030e02f802e202cc02b602a0028a0274025e02480232021c020601f001da01c401ae01980182016c01560140012a011400fe00e800d200bc00a60090007a00160000))) else (if page < 4 then (0x2fe10bbf841efe105be85aefa165be856efa157be8556fa119be842efa107be8416f6109bd840ef216bbc859ef2165bc856ef2157bc8556f2119bc842ef2107bc8416ee115bb840eea115ba8426ea103b885aee2167b88596e215bb8855ee2155b88466e210bb8841ee2105b78456de103b6840ed6161b5856ed614fb58536d6141b584eed612fb584b6d611fb58446d610bb503a80f406e03601ac09402ab48456d2109b4840ece161b3855ece155b3853ece149b38506ce137,0x5ce05b805a2058c05760560054a0534051e050804f204dc04c604b0049a0484046e04580442042c0416040003ea03d403be03a80392037c03660350033a0324030e02f802e202cc02b602a0028a0274025e02480232021c020601f001da01c401ae01980182016c0156014000dc00c600b0009a0084006e00580042002c00160000) else (if page < 5 then (0x1a80cf74e19c889f4e19de98337113e98339d2866f13029804da00cac44ba00cb73e19488973e195e78327112e78329ce864a225ce864f9c0c8c44b9c0c9736191c480a4012658317110e54315110e54317ca0626221ca062b930c44443930c4f24187888724188e44221c8861f1002800418b0c044378a0bfc4378a0c071217e886f1217fe202fb10de202fdc385f70d0268035800bac42f7f0ba442f7f0baefa10bc2c09600b5d42d510add02d310ac2809400a5a420f83811c00ee207043741ac0ce700377c40e006e83681ac0d40673760badd80eb02115c0840efe16bbf859efe165bf856efe157bf8556fe119,0x7790762073e0727070306ec06d506b1068d06760652063b0617060005dc05c505a1058a0573054f052b050704f004cc04b50491047a0456043f0428041103ed03c903a5038e036a0353032f0318030102dd02b90295027e02670243021f01fb01d701c0019c015f014900f200dc00c600b0009a0084006e00580042002c00160000) else (0x3b21cfc780bc01e75439511cf5039311cf50395e98722239e98727d20e3c473d20e47a21c688e7a21c7f4038b11cf4038de78712239e78717ce0e263805c00e3941bf88cf941c0f2437d119f2437fe406f6233e406fbc70de4467c70def8c1bb88cf8c1bcf14375119f14377e206eb1902c8065c00dac463bf0da4463bf0daf7c1b388c77c1b4ef4365118ef4367de06c6231de06cbbb0d84463bb0d8f741af88c7741b0c600b00186d4355115ed4357da06a622bda06abb30d44457b30d4f641a788af641a8ec434d115ec434fd8069baf0d2e2a05500ab561a0889f5419f889f541a0ea433d113ea433fd40676227,0x77a0763073f071b06f706e006bc06a50681066a0646062f060b05f405d005b905a2057e055a0543051f050804e404cd04a90492046e04570433041c040503e103bd03990382035e03470323030c02e802d102ad02960272025b0237021301fc01d801c1019d01860162014b0127011000f900e200be009a0076005f003b00240000)))) else (if page < 9 then (if page < 7 then (0x10387f70307ee24b8183f98143f5125c0a1fbc081f9892e040fd6030fc44970187e70107e30087df250328095fd0f9448ffd0f9ff81f1891ff81f2fec3e1123fec3e3fd07be247fd07c3f90f7448ff90f7ff01eefdc3db91818c046f987a2245f987a7f20f3c48bf20f47e21e68917e21e7fc03cb122fc03cdf78797ee0f27da1e3c880c40227a43bd11ffa43bff4077623ff4077be70ee447fe70eefcc1db88ffcc1dcf943b511ff943b7f2076623ff2076be30ece3e05f00fbbe1d488f7be1d5f783a711ef783a9ee874a23dee874fdc0e8c47bdc0e97b61d088f7b61d1f6839f11ef683a1ec873a23d,0x7510739071406fc06d706bf069a0682065d0645062d061505f105cd05b60592057b05570540051c050504e104ca04b3049c04780454043d0419040203de03c703a3038c0375035e0347032302ff02e802c402ad02890272024e0237021301fc01d801c101aa01860162014b0127011000ec00d500b1009a0076005f003b00240000) else (if page < 8 then (0x10802400213a89aa2779d44d79d04d59d81ec0769ac4c113acd6261cd425f89d66a13067407a01d26112b44df30895f30095626f9804ad97c4a9137cbe255cdc0ee0374ae24c89b657126e56125c4db2b09332a892a26d954497950493136ca824acd80ec03649a24289a64d121e4c120c4d326090b25890226992c48392847f134c94240c9223e89a64911fe4811f66807401a25e06f017a2f11244bb17889717088e25d8b84498b444512ec5a223c5822189762c11162b110e2a11065c06e01722510d44b312886f12086625989043588c43112cc46219c4421789662210c62110b44b310885f10085b2c03600b12803400a10387f224b,0x7bd07990774075c0744072006fb06e306be06a60682065d06450620060805e305cb05a70582056a0545052d050804f004cb04b3048f046a0452042d041503f003d803b3039b0376035e0346032202fe02d902c1029c0284025f02470222020a01f201da01b6019101790154013c011700ff00da00c2009d0085006d004900250000) else (0x46c0b601b62430788d712184711183446b888c1f880c16235c4060dc3c60bc386098d0168034c205fb117e102fee0e2fc88bf0717ef0617dc45f830bf3828bef820beb1702b805d7f0bce22dbf85e9bf45e5116dfa2f3df82f188b6fc1796fb178efa17862c05600b2f4174c4537a0bab798ba2229bcc5d3bc85cf114de42e8de22e7de02e6c500a80145d42df888ee916f4447748b7f740b76223ba05bdb9c5b9111dce2dddcc2dcc440a20115be2d4887edf16aede169c43f6f0b536e8b4a21fb745a7b705a587813c01eb5459510eda82c98876d41656d3164443b698b27690b230e02700390902480255a8aaa211ad0555,0x7970773074e0736071106f906d406bc06a4068c06680643062b060605ee05c905b105990581055d0538052004fb04e304be04a6048e04760452042d041503f003d803b3039b0383036b0347032202fd02e502c002a80283026b0253022f020a01f201cd01b5019001780160013c011700f200da00b5009d00850061003d00180000))) else (if page < 11 then (if page < 10 then (0xda86c19581ac056d906b312aec63588957631acf621abc4abb10d63b08d5a255d806ab12aec0356ca80d402a6b234e893f591a7f581a6c49fac0d3bab8d3224fd5c69bd58699d5469793819c04ed3c689126e9e345e9c34389374e1a274d1a1449ba68d0fa58d07260330099a28cea249d14677d10673124e8833ae8633889274319cf4219c74119be48064012339197f30192c483980c9b978c92241cbc64bcb8647120e5c324e5a32289072d191e4006001032618dc477930c73928c6a23bc94637c9063311de4831ae46319e44318c740ba01d63831188df1c18971b188446f8d8c478d0c3e237c68621c6461fc6061d,0x78c07740750072b070606ee06c906b1068c0667064f062b060605ee05c905b1058c0574055c0544052004fb04e304be04a6048104690451042d040803f003cb03b3038e0376035e03460322030a02e502cd02a80290026b0253022e021601f201cd01b5019001780153013b0123010b00e700c200aa0085006d0048003000180000) else (0x67032dc600b00380100058028008efc76bed4755139f683a989cfb41d567207901cbab1d044e3d58e87d50e7e271ea8741ea473d138f5239fce00f003874239689afa11cbfa01cac4d7cf8e5226be7c72be78727135f3c394cd40ea03572e38c899f971c6f961c5c4cfcb0e33ca8e2a267e54717e50713133f2838af26389ccc0e603371a38289978c1c0c4cbc60e0bc58e02265e286ff132f14380f1237fcc80e40327043778987821bc7811bb44c3c08ddfc00dd6261e006eddfc6eb9801c0060de06db12def036eeee36c896f771b6f761b5c4b7ba8daa25bdd46d79681b405adb86c712bedc364eda362895f6d1b1f6c1b0c4afb60d8bb58d82257dac6c3,0x7ff07e7079007780753072e071606f206cd06b5069006780653063b061705f205da05b5059005780553053b051704f204da04b5049d04780460043b0423040b03e703c2039d03850360033b0323030b02e702c202aa0285026d02480230021801f401cf01b70192017a01550130011800f400cf00b70092007a0055003d00180000)) else (if page < 12 then (0x274124c4ee275137ce825489dc4ebdf8ed20f803c66e322daa1098844114086042002800c004b28211045021810800a0030012ca15ac427648ad2213b2456bb20213b20569ad408a04302100140060024e908003e810007a9d04bf13bc8622e897e43117e42116c4bf2108bb2088b225f90445b90045712fc8022cc7e22bc7c22ac3620689461b103e1a102c4a30d081b0c881225186440b860407128c30204c2e202894617101e16100c4a30b080b80085441e08c044003001175083c1180880060023bf83f00f97304475a042369043bd5c4e7d0c4e3cbc4d7c6c4cf35c4ef30c4eb2bc4df26c4db21c4d317c4bf12c4bb0dc4b303c4a3fd892fe7123fa6245efc47fd588f604022009002800c004cec661ce865fce465d,0x8c208830851081f08070794072e070906e406cc06b4069c0643060405df05ba05a2057d056505400528050304eb04d304bb0496047e04590441041c040403df03c703a2038a0365034d02f502aa0285026d0255023d0225020d01f501dd01c501ad0195017d0165014d0135011d010500ee00d700c000a900920048003000180000) else (0x2fc1698856fe16a885efc169885efc10b8856fa10ada820f0440022d41078230019dfc1fc07e9d049113b89d44de26d,0x17a01560132010e00ea00d300a20071004c0000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<777 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Left) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedAll : ∀ j : Fin 777, refAt j.val<8069 ∧ rawSeed j.val=rootMask (refAt j.val) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<777) : refAt i<8069 ∧ rawSeed i=rootMask (refAt i) := by
  exact seedAll ⟨i,hi⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (h : ∀ j<8069, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<777) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8069, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<777
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53a845dc14e40a4d08b98293814d2116f05390292422d60a6a05248459c14dc0a4508b182998148a115f051f0296422b60a5a051c8455c14bc0a3508a9828d814a2114f052f028c422960a5205188451c145c0a0508a182818144a113f05170280422760a260500844dc145409fd0899827d81432112f050f027c4225609f205088449c143c09ed08918284813da111f050b027a4223609ea05048445c142c09e508898282813ca110f04f1026e4221609da04dc8441c13bc09b50881826b8139a10ff04e7026a421f609d204d2843dc134c09c5087982748134210ef04e30268421d609ca04ce8439c133c09bd087182728133210df04df0266421b6099604b88435c13140b09086982638160a10cf04c102c142196098605808431c12f40b010861825e812d210bf04bf02bf421760976057e842dc12840961085982588127a10af04b3024e42156093a04ac8429c12cc0935085182568126a109f04af024c42136093204a88425c12bc092d084982548125a108f04ab024a42116094a04948421c129c0925084182fc8124a107f047d0246420f6091a047a841dc123c08f10839823c81222106f048f023b420d6091204768419c122c08e90831823a81212105f048b0239420b6090a04728415c121c08e108298241811c2104f048102374209608b204688411c11a408ad0821823581152103f045502324207608d60452840dc119408a50819823381142102f045102304205608ce044e8409c1184089d0811823181132101f045f02264203608ba044a8405c10d4088908098223810ca100f0433022042016088204308401c110c085d08018217810f20fff0443021641ff6087a042c83fdc10fc085507f98215810ea0fef043f021441fd60876042883f9c10e40b6107f1821c8109a0fdf05f7021041fb60826042083f5c108c082107e98208810720fcf0423020741f96083a040e83f1c107c081907e18206810620fbf041f020541f760832040a83edc105c0b5907d9820d810220faf0417020441f560bd205f283e9c17a40bdd07d182f98100a0f9f040302f741f360be205ae83e5c17c4080107c982f5810020f8f03f501fd41f1607ea05a283e1c0fec07e507c182d180fca0f7f03fd01f841ef607e203f883ddc0ff407dd07b981fc80fba0f6f03dd01f441ed607ba059e83d9c0fa407b507b182cf80f6a0f5f03eb01ec41eb607b203e483d5c0fac07ad07a981f280f5a0f4f03e701ea41e9607aa03e083d1c0f9c07a507a181f080f4a0f3f05fd01e841e7607c603d083cdc17f4079d079981f180f3a0f2f05e301e441e560bc6059a83c9c0f240bc1079182cd817820f1f03cb02ef41e360bbe03c483c5c0f2c0bb9078981e2817720f0f03c702ed41e160bb603c083c1c0f1c0bb1078181e0817620eff03c302eb41df6078605d483bdc0ef40ba9077981df8174a0eef03b902e941dd6077605d083b9c0edc0ba1077181cd80eba0edf039b02cb41db6075e039883b5c165c0731076981d880e5a0ecf039701d541d960762039483b1c0eac0729076181d680e4a0ebf039301d341d76075a039083adc0e9c0721075981d480e3a0eaf038f01d141d560752038c83a9c0e8c0719075181d280e2a0e9f038b01d041d360742038883a5c0e7c070d074981c0817320e8f038102c941d160b9a037e83a1c164c06fd074182e780df20e7f037d02e441cf60b9e037a839dc172406f5073982e580de20e6f037902e241cd60b9603768399c171406ed073182e380dd20e5f037502e041cb60b8e03728395c170406e5072981b8816f20e4f05c301b741c960b7a036e8391c16fc06d9072182dc80db20e3f05bb01b541c76069a0364838dc163c0695071981b280d2a0e2f036701a441c56069203608389c0d9c068d071181b080d1a0e1f036301a241c36068a035c8385c0d8c0685070981ae80d0a0e0f035f01a041c16068203588381c0d7c067d070181ac80cfa0dff035b019e41bf606aa033c837dc0d5c067506f981a980cea0def0351019c41bd6063203328379c0c640b1506f1819980c5a0ddf058b018b41bb6066a03148375c0c54065d06e9819a80c4a0dcf032f018941b96066203108371c0c44065506e1819880c3a0dbf032b018741b76065a030c836dc0c34064d06d9819680c2a0daf0327018541b56065203088369c0c24064506d1819480c1a0d9f0323018341b36064a03048365c0c14063d06c9819280c0a0d8f031f018141b16064203008361c0c8405fd06c1818e80bfa0d7f02fb016e41af605ba02f6835dc0bec05b506b9817b80b6a0d6f02f9016c41ad605b202f28359c0be405ad06b1817980b5a0d5f02f5016a41ab605aa02ee8355c0bd405a506a9817780b4a0d4f02f1016841a9605a202ea8351c0bc4059d06a1817580b3a0d3f02ed016641a76059a02e6834dc0bb405950699817380b2a0d2f02e9016441a5605d202c68349c0b8c058d0691817280b120d1f02e1016241a36058202a48345c0a9405790689816080a8a0d0f02bf015041a16054202b88341c0afc053d0681815c80a7a0cff02bb014e419f6053a02b4833dc0aec05350679815a80a6a0cef02b7014c419d6053202b08339c0adc052d0671815880a5a0cdf02b3014a419b6052a02ac8335c0acc05250669815680a4a0ccf02af014841996055202908331c0aac051d06618145809c20cbf0271014341976050e026e832dc0a2404d90659813680a0a0caf02890135419560506026a8329c0a1404d106518134809fa0c9f028501334193604fe02668325c0a0404c906498132809ea0c8f028101314191604f602628321c098404ed0641813e8097a0c7f0277012f418f604f2025c831dc09d404b90639812c809020c6f0241012a418d604ae023e8319c08fc04a10631812b808f20c5f0251011e418b604a6023a8315c08ec049906298129808e20c4f024d011c41896049e02368311c093c046906218124808d20c3f024b011941876048a0232830dc16d4045d061982da808aa0c2f022f011241856044a022a8309c08b40445) (ReplayFast.packedGroup 3 0x91183e880ffa121f07cf01ff424360f9a03fe8485c23ac0ae509098472815ca120f08e902b94241611c605728481c15cc0b5509018434812da11ff0865025b423f610be04b6847dc18040ee508f9810d8084a11ef021b010a423d6042e02188479c17ec0c0508f182fd816ca11df060302bd423b60b66057a8475c15e40ad908e982bc815aa11cf057502b5423960aee05688471c15dc0acd08e182b1816a211bf056302b7423760b520560846dc15bc0ac108d982af8152a11af054b02ad423560abe05488469c156c0a9108d182ae8151a119f054702ab423360aba05448465c155c0a8908c982ac8150a118f053f02a8423160a7e05a48461c154c0a7908c1829e81532117f0553029d422f60a9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8cd02aa42496119205548491c15540b4d0921848a81012123f07d502024247612220404848dc24340809091983e581012122f040502f6424560fde03fe8489c17d407fd) (ReplayFast.packedGroup 0 0x931846c81552125f08d102aa424b611c205548495c237c0aa90929846a81552124f))))
def a0 : List (Nat × Nat) := [(777,0x17f0b4c42e215), (778,0xbf85aa215), (779,0x1800b5442e215), (780,0x5fc20f0460220018008), (781,0xc0042e20f0460220018008), (782,0x6442fb), (783,0xc905f6221), (784,0x6482fd), (785,0xc985fa221), (786,0x1930bec44221b), (787,0x64c2ff), (788,0xca05fe221), (789,0xc985fa21b), (790,0x1940bf444221b), (791,0x650301), (792,0xca8602221), (793,0xca05fe21b), (794,0x1950bfc44221b), (795,0xca860221b), (796,0x1960c0444221b), (797,0x694323), (798,0xd30646227), (799,0x698325), (800,0xd3864a227), (801,0xd30646225), (802,0x69c327), (803,0xd4064e227), (804,0xd3864a225), (805,0x1a80c9444e225), (806,0x6a0329), (807,0xd48652227), (808,0xd4064e225), (809,0x1a90c9c44e225), (810,0x6a432b), (811,0xd50656227), (812,0xd48652225), (813,0x1aa0ca444e225), (814,0x6a832d), (815,0xd50656225), (816,0x1ab0cac44e225), (817,0xdd0696231), (818,0x6e834d), (819,0xdd869a231), (820,0x6ec34f), (821,0xde069e231), (822,0xdd869a22b), (823,0x1bc0d3446222b), (824,0x6f0351), (825,0xde86a2231), (826,0xde069e22b), (827,0x1bd0d3c46222b), (828,0x6f4353), (829,0xdf06a6231), (830,0xde86a222b), (831,0x1be0d4446222b), (832,0x6f8355), (833,0xdf86aa231), (834,0xdf06a622b), (835,0x1bf0d4c46222b), (836,0xe006ae231), (837,0xdf86aa22b), (838,0x1c00d5446222b), (839,0x738375), (840,0xe786ea239), (841,0x73c377), (842,0xe806ee239), (843,0x1d00dd4472233), (844,0x740379), (845,0xe886f2239), (846,0xe806ee233), (847,0x1d10ddc472233), (848,0x74437b), (849,0xe906f6239), (850,0xe886f2233), (851,0x1d20de4472233), (852,0x74837d), (853,0xe986fa239), (854,0xe906f6233), (855,0x1d30dec472233), (856,0x74c37f), (857,0xea06fe239), (858,0xe986fa233), (859,0x1d40df4472233), (860,0x750381), (861,0xea8702239), (862,0xea06fe233), (863,0x1d50dfc472233), (864,0x78c39f), (865,0xf2073e23f), (866,0x1e40e7447e23d), (867,0x7903a1), (868,0xf2874223f), (869,0xf2073e23d), (870,0x1e50e7c47e23d), (871,0x7943a3), (872,0xf3074623f), (873,0xf2874223d), (874,0x1e60e8447e23d), (875,0x7983a5), (876,0xf3874a23f), (877,0xf3074623d), (878,0x1e70e8c47e23d), (879,0x79c3a7), (880,0xf4074e23f), (881,0xf3874a23d), (882,0x1e80e9447e23d), (883,0x7a03a9), (884,0xf4875223f), (885,0xf4074e23d), (886,0x1e90e9c47e23d), (887,0x75623f), (888,0x7a43ab), (889,0xea447e23d), (890,0xf4875223d), (891,0x7dc3c7), (892,0x7e03c9), (893,0xfc8792247), (894,0x7e43cb), (895,0xfd0796247), (896,0x7e83cd), (897,0xfd879a247), (898,0xfd0796245), (899,0x1fb0f2c48e245), (900,0x7ec3cf), (901,0xfe079e247), (902,0xfd879a245), (903,0x1fc0f3448e245), (904,0x7f03d1), (905,0xfe87a2247), (906,0xfe079e245), (907,0x1fd0f3c48e245), (908,0x7f43d3), (909,0x7a6247), (910,0xfe87a2245), (911,0x10b07de251), (912,0x8583f1), (913,0x10b87e2251), (914,0x85c3f3), (915,0x10c07e6251), (916,0x10b87e224b), (917,0x8603f5), (918,0x10c87ea251), (919,0x10c07e624b), (920,0x2190fcc4a224b), (921,0x8643f7), (922,0x10d07ee251), (923,0x10c87ea24b), (924,0x21a0fd44a224b), (925,0x8683f9), (926,0x10d87f2251), (927,0x10d07ee24b), (928,0x21b0fdc4a224b), (929,0x7f6251), (930,0x86c3fb), (931,0xfe44a224b), (932,0x10d87f224b), (933,0x8a842d), (934,0x8ac42f), (935,0x115885a259), (936,0x22c10b44ba259), (937,0x8b0431), (938,0x116886225d), (939,0x116085e259), (940,0x22d10bc4ba259), (941,0x8b4433), (942,0x117086625d), (943,0x1168862259), (944,0x22e10c44ba259), (945,0x8b8435), (946,0x117886a25d), (947,0x1170866259), (948,0x22f10cc4ba259), (949,0x86e25d), (950,0x8bc437), (951,0x10d44ba259), (952,0x117886a259), (954,0x12488aa269), (955,0x924457), (956,0x12508ae269), (957,0x928459), (958,0x12588b2269), (959,0x24b115c4d225f), (960,0x92c45b), (961,0x12608b6269), (962,0x12588b225f), (963,0x24c11644d225f), (964,0x93045d), (965,0x12688ba269), (966,0x12608b625f), (967,0x24d116c4d225f), (968,0x8be269), (969,0x93445f), (970,0x11744d225f), (971,0x12688ba25f), (972,0x12f892a26f), (973,0x27412544ee275), (974,0x25f124c4de26d), (975,0x4e824989dc4ea26d), (976,0x97c497), (977,0x130092e26f), (978,0x12f892a26d), (979,0x26012544de26d), (980,0x980499), (981,0x130893226f), (982,0x130092e26d), (983,0x261125c4de26d), (984,0x93626f), (985,0x98449b), (986,0x12644de26d), (987,0x130893226d), (988,0x9d04c1), (989,0x13a8982277), (990,0x13a097e275), (991,0x27512fc4ee275), (992,0x986277), (993,0x9d44c3), (994,0x13044ee275), (995,0x13a8982275), (996,0xb20555), (1001,0x1648114086042002800c004), (1003,0xb70591), (1004,0x16e8b2221f), (1005,0xb7021d), (1006,0xb74593), (1007,0x16f0b2621f), (1008,0x16e8b2221d), (1009,0x2de164443e21d), (1010,0xb78595), (1011,0x16f8b2a21f), (1012,0x16f0b2621d), (1013,0x2df164c43e21d), (1014,0x16f8b2a21d), (1016,0xbc05b9), (1017,0xbc0223), (1018,0xbc45bb), (1019,0x1790b76229), (1020,0x1788b72223), (1021,0x2f216e4452223), (1022,0xbc85bd), (1023,0x1798b7a229), (1024,0x1790b76223), (1025,0x2f316ec452223), (1026,0xbcc5bf), (1027,0x1798b7a223), (1028,0x2f416f4452223), (1029,0x17a0b7e223), (1030,0xc105e1), (1031,0xc145e3), (1032,0x1830bc622f), (1033,0xc185e5), (1034,0x1838bca22f), (1035,0x1830bc622d), (1036,0x307178c45e22d), (1037,0xc1c5e7), (1038,0x1840bce22f), (1039,0x1838bca22d), (1040,0x308179445e22d), (1041,0xc205e9), (1042,0x1840bce22d), (1043,0xc60609), (1044,0xc6460b), (1045,0x18d0c16237), (1046,0xc6860d), (1047,0x18d8c1a237), (1048,0x18d0c16235), (1049,0x31b182c46e235), (1050,0xc6c60f), (1051,0x18e0c1e237), (1052,0x18d8c1a235), (1053,0x31c183446e235), (1054,0xc70611), (1055,0x18e0c1e235), (1056,0xcdc631), (1057,0x1968c62241), (1058,0xcb4633), (1059,0x1970c66241), (1060,0xcb8635), (1061,0x1978c6a241), (1062,0x1970c6623b), (1063,0x32f18cc48223b), (1064,0xcbc637), (1065,0x1980c6e241), (1066,0x1978c6a23b), (1067,0x33018d448223b), (1068,0xcc0639), (1069,0x1980c6e23b), (1070,0xd0865b), (1072,0xd0c65f), (1073,0xd0c65d), (1075,0xd1065f), (1077,0xd14661), (1078,0xd2c66f), (1079,0xd5c687), (1080,0x1ac0d0e24f), (1081,0x1ab8d0a24d), (1082,0x3581a1449e24d), (1083,0xd60689), (1084,0x1ac8d1224f), (1085,0x1ac0d0e24d), (1086,0x3591a1c49e24d), (1087,0xd6468b), (1088,0x1ac8d1224d), (1089,0x1b00d2e255), (1090,0xd80699), (1091,0x1b08d32255), (1092,0xdb06b1), (1093,0x1b68d62257), (1094,0x1b60d5e255), (1095,0x36d1abc4ae255), (1096,0xdb46b3), (1097,0x1b70d66257), (1098,0x1b68d62255), (1099,0x36e1ac44ae255), (1100,0x1b70d66255), (1101,0x1ba8d8225b), (1102,0xdd46c3), (1103,0x1bb0d8625b), (1104,0x1ba8d82257), (1105,0x3761b044b6257), (1106,0xe046db), (1107,0x1c10db6261), (1108,0x1c08db225b), (1109,0x3821b644c225b), (1110,0xe086dd), (1111,0x1c10db625b), (1112,0xe246eb), (1113,0x1c50dd6265), (1114,0xe286ed), (1115,0x1c58dda265), (1116,0x1c50dd6261), (1117,0x38b1bac4ca261), (1118,0xe58705), (1119,0x1cb8e0a267), (1120,0x1cb0e06265), (1121,0x3971c0c4ce265), (1122,0x1c144ce265), (1123,0x1cb8e0a265), (1125,0xe78715), (1127,0x1cf0e26267), (1129,0xe7c717), (1131,0x1cf8e2a267), (1133,0xeac72f), (1134,0xe5e271), (1139,0xed0741), (1142,0x1dac1f807c), (1143,0x1dac1fc07e), (1144,0x76907e03e00f8078), (1145,0x76907f03e00fc078), (1146,0x3881c00da06b035019c), (1147,0x1c40e086b03380ba), (1148,0x1c40e086b033803a), (1149,0x9d045513b89d44de26d), (1150,0x343196c190048), (1151,0x3441974190048), (1152,0x345197c190048), (1153,0x1d5c1e4072), (1154,0x3b41cfc1e4072), (1155,0x3b51d041e4072), (1156,0x76839e89c41e4072), (1157,0x76a39f89c41e4072), (1159,0x2c91554120010), (1161,0x594048022810c084008002800c004), (1163,0x1640124012), (1164,0x2c91554124012), (1165,0x5920490240024010), (1166,0xb285550490240024010), (1167,0x594049022810c084009002800c004), (1168,0x16f81240900450218108012008002800c004), (1169,0x1cbc1d406a), (1170,0x39e1c4c1d406a), (1171,0x39f1c541d406a), (1172,0x3a01c5c1d406a), (1173,0x3ab1cb41d406a), (1174,0x39689c41d406a), (1175,0x73e389899c1d406a), (1176,0x74038a899c1d406a)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36885edc1cbc06d10bd9839480da217af036902c842f561786034e85e9c2f04069d0bd185df80d3a179f071301a742f360e16034e85e5c1c0c069d0bc9837f80d3a178f06fb01a742f16069e071a85e1c1c5c066d0bc1838780cda177f0707019b42ef60e3a033685ddc1c54066d0bb9838680cda176f0705019b42ed6066e058c85d9c2e5c06350bb185ca80c6a175f0b93018d42eb61722031a85d5c2e3c06350ba985c680c6a174f0b89018d42e960dd2031a85d1c1b8406350ba1836c80c6a173f06d1018d42e760d92031a85cdc1b0c06350b99818d81bba172f06ed017e42e560dca02fc85c9c1b7405f90b91836a80bf2171f06cd017e42e360d8a02fc85c5c1bd405f90b89837980bf2170f06eb017e42e160dc602fc85c1c1b6c05f90b81836980bf216ff06cb017e42df605fa058885bdc2d8405bd0b7985af80b7a16ef0b5d016f42dd616b602de85b9c2d6405bd0b7185ab80b7a16df06bb016f42db60d6602de85b5c1aac05bd0b69835180b7a16cf069b016f42d960d2a02de85b1c1a4405bd0b61835f80b0a16bf06b7016142d760d5e02c285adc1a9c05850b59834f80b0a16af0697016142d560d7a02c285a9c1ad405850b51835680b0a169f06a5016142d360d3a02c285a5c2ccc054d0b49859880a9a168f0b2f015342d16165a02a685a1c2cac054d0b41834480a9a167f0683015342cf60cf602a6859dc19cc054d0b39833580a9a166f0667015342cd60cc602a68599c1a3405190b31834380a32165f067f014642cb60cee028c8595c19bc05190b29834580a32164f0685014642c960cfa028c8591c19d405190b21833680a32163f0b0d01ce42c761616039c858dc2c2407390b19858380e72162f0b0301ce42c560eca039c8589c1d7407390b1183aa80e72161f039d03b542c360ed203848585c1d8407090b0983ac80e12160f075101c242c160ee203848581c1dbc07090b0183b380e1215ff075f01c242bf60eae0384857dc1d3c07090af981c28165215ef0ae5013942bd615c602728579c2b8404e50af1856f809ca15df0657013942bb60c9e02728575c191c04e50ae98320809ca15cf063d013942b960cc2025a8571c196c04b50ae183298096a15bf064b012d42b760cbe025a856dc196404b50ad983288096a15af0649012d42b560c86025a8569c2afc07690ad1855e80ed2159f0abb01da42b36156e03b48565c1e2c07690ac983c180ed2158f077d01da42b160ef203b48561c1dd407690ac181da81e42157f078f01d942af60f0e03b2855dc1dfc07650ab983cb80eca156f079501d942ad60f1a03b28559c1e1407650ab181d981662155f0a9d012142ab6153602428555c2a6404850aa9854b8090a154f0631012142a960c5202428551c188c04850aa1830f8090a153f0243012342a760c720230854dc18d404610a998316808c2152f0625011842a560c6e02308549c18cc04610a918315808c2151f0a7b01ef42a36148e03de8545c29dc07bd0a89853a80f7a150f0a7301ef42a1614de03de8541c1eac07bd0a8183d180f7a14ff079901ef429f607be07b0853dc292c07990a79852480f3214ef07af01e6429d60f4e03cc8539c1e7407990a7183db80f3214df07b501e6429b60f5a03cc8535c1e9407990a6981e68167214cf0a2701134299614ae02268531c2954044d0a6185278089a14bf060f0113429760c1a0226852dc089c04510a5985128088214af06170110429560c2602208529c185404410a51830880882149f060b011042936044206088525c28e407ed0a49851b80fda148f0a3501fb42916146603f68521c284407ed0a41851780fda147f0a2b01fb428f60f7603f6851dc0fdc0f810a39850d80fb2146f0a1901f6428d6142e03ec8519c285407d90a31850980fb2145f07bf01f6428b60f8e03ec8515c1f1407d90a2981f681682144f061b010e428960b6e021c8511c186404390a21830380872143f0605010e42876043a021e850dc23ec0bcd0a1983cf8179a142f05ff02f3428560bce079a8509c179c0f790a1182f381792141f05e703dc42836140205208505c259c0a410a09845c81482140f08a70290428160a5605208501c27cc0a210a0184558144213ff08af0288427f61152051084fdc227c0a2109f9844d8144213ef09e9027e427d613ce04fc84f9c228c09f909f18450813f213df0893027e427b6111604fc84f5c141c09f909e9844b813aa13cf088f027542796113204ea84f1c225409d509e18446813aa13bf0887027542776110604ea84edc256c09b109d984ac8136213af0879026c4275610e204d884e9c138409b109d184e28128a139f09c302514273610a604a284e5c212c094509c984238128a138f084302514271610ae049084e1c213c092109c1842d81242137f08550248426f6109a049084ddc26c408fd09b984d7811fa136f0837023f426d6105e047e84d9c20ac08fd09b1841d811b2135f08330236426b6107e046c84d5c20e408d909a98418811b2134f099d022d426961336045a84d1c207408b509a1840a8116a133f0811022d426761042044884cdc206408910999841281122132f081f022442656102e044884c9c2624086d099184c3810da131f0985021b426360ffe043684c5c1fdc086d0989840481092130f08030212426160ff6042484c1c202c0849098184038109212ff08010212425f60ff2042484bdc10940fe5097984b48150212ef093102a0425d6125e054084b9c258c0a810971846b8150212df08cf02a0425b6117e054084b5c153c0a8109698461814c212cf08bb029842596118e053084b1c23140a6109618460814c212bf08b70298425761166053084adc21f409910959843a8132212af088102644255610f604c884a9c21cc0991095184a381052129f0945020a425360fce041484a5c1f7c0829094983ec81052128f07eb0203425160fc6040684a1c1fb4080d094183f48101a127f07e10203424f6080e07da849dc242c0ac90939848481592126f092d02b2424d60ae205648499c159411b9) (ReplayFast.packedGroup 3 0xc318001807f2185f000100b6430b6000201448615c000402090c29800080382184f0001005f43096000200a28611c000401310c218000802aa183f0001003a430760002012e860dc000400250c19800080192182f00010028430560002001e8609c0004008d0c118000800aa181f0001002c43036000201b28605c000401090c098000801b2180f000100e843016000200328601c000403d10c018000807ea17ff0be901c142ff617ce038285fdc2f9407050bf985f080e0a17ef073d01c142fd60e6a038285f9c1cb407050bf1839380e0a17df072301c142fb60e3e038285f5c0e0c0e850be983a080da217cf073901b442f960e62036885f1c1d2406d10be183a380da217bf073f01b442f760e6e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3002943116000600208621c000c00910c418001800b2187f0003002d430f6000601b4861dc000c010d0c398001801ba186f000300e9430d6000600348619c000c03d5) (ReplayFast.packedGroup 0 0xc518001802b2189f0003003b43136000601308625c000c00290c4980018019a188f))))
def a1 : List (Nat × Nat) := [(1177,0x1cbc1e0070), (1178,0x3ab1d041e0070), (1179,0x72d07803a80e006a), (1180,0xed073d07903c00e4070), (1181,0xed473f07903c00e4070), (1182,0x16e013801c), (1183,0x2dd164413801c), (1184,0x2de164c13801c), (1185,0x2df165413801c), (1188,0x2dd164413c01e), (1189,0x2de164c13c01e), (1190,0x2df165413c01e), (1191,0xb7859104f027003c01c), (1192,0xb7c59304f027003c01c), (1193,0x3571a1419804c), (1194,0x3581a1c19804c), (1195,0x3591a2419804c), (1198,0x38a1bac1c8064), (1199,0x38b1bb41c8064), (1200,0x3961c0c1c8064), (1202,0x3971c141c8064), (1205,0x3961c5c1cc066), (1206,0x3971c141cc066), (1207,0x39e1c4c1cc066), (1208,0x39f1c541cc066), (1209,0x70507303900cc064), (1210,0xe7c71307503980d4066), (1211,0xe8071507503980d4066), (1212,0xe5c70307303900cc064), (1213,0x1780144022), (1214,0x2f116e4144022), (1215,0x2f216ec144022), (1216,0x2f316f4144022), (1217,0x2f416fc144022), (1221,0x2f216ec150028), (1222,0x2f316f4150028), (1223,0xbc85b90540288050022), (1224,0xbcc5bb0540288050022), (1225,0xbd05bd0540288050022), (1226,0x306178c15802c), (1227,0x307179415802c), (1228,0x308179c15802c), (1231,0x306178c15c02e), (1232,0x307179415c02e), (1233,0x308179c15c02e), (1234,0xc1c5e305702b005c02c), (1235,0xc205e505702b005c02c), (1236,0x31a182c168034), (1237,0x31b1834168034), (1238,0x31c183c168034), (1241,0x31a182c16c036), (1242,0x31b183416c036), (1243,0x31c183c16c036), (1244,0xc6c60b05b02d006c034), (1245,0xc7060d05b02d006c034), (1246,0x32e18cc17403a), (1247,0x32f18d417403a), (1248,0x33018dc17403a), (1251,0x32d18c4180040), (1252,0x32e18cc180040), (1253,0x32f18d4180040), (1254,0x33018dc180040), (1255,0xcbc63306002e808003a), (1256,0xcc063506002e808003a), (1257,0x3571a6419c04e), (1258,0x3581a1c19c04e), (1259,0x3591a2419c04e), (1260,0xd60685067033009c04c), (1261,0xd64687067033009c04c), (1262,0x3601a5c1a8054), (1263,0x3611a641a8054), (1264,0x36c1abc1a8054), (1265,0x36d1ac41a8054), (1266,0x36e1acc1a8054), (1269,0x36c1b0c1ac056), (1270,0x36d1ac41ac056), (1271,0x36e1acc1ac056), (1272,0x3751b041ac056), (1274,0xdb46af06b03500ac054), (1275,0xdb86b106b03500ac054), (1276,0x3751b041b405a), (1277,0x3761b0c1b405a), (1278,0x3811b641b405a), (1279,0x3821b6c1b405a), (1281,0xdd86c106d03580b4056), (1282,0x3811bb41c0060), (1283,0x3821b6c1c0060), (1284,0x38a1bac1c0060), (1285,0xe2c6eb07203800c8060), (1286,0xe086d907003680c005a), (1287,0x4c108003e810007a), (1294,0xb4811c00e), (1295,0x2d4047023001c00c), (1296,0x2d4047022001c008), (1297,0xbf811c08c0440038018008), (1300,0x130c1e8074), (1302,0x27513041e8074), (1304,0x12fc2000fa07a02000f4074), (1309,0x130c1ec076), (1310,0x27513041ec076), (1311,0x4c107b03d00ec074), (1312,0x9d44bf07b03d00ec074), (1313,0x12fc2000fa07b02000f4076), (1314,0x49508003e81ec0f404001e80ec074), (1318,0xbe8128014), (1320,0x17e0b4c128014), (1321,0x17f0b54128014), (1324,0x30004a023811808800a0038018008), (1325,0xbe812c016), (1326,0x17e0b4c12c016), (1327,0x17f0b5412c016), (1328,0x2fc04b025002c014), (1329,0x5fc2d304b025002c014), (1330,0x6002d504b025002c014), (1331,0x30004b023811808800b0038018008), (1332,0x126c1d806c), (1333,0x25f12541d806c), (1334,0x260125c1d806c), (1336,0x26112641d806c), (1340,0x124c2000fa07b03d01d808003d01d80e806c), (1342,0x126c1dc06e), (1343,0x25f12541dc06e), (1344,0x260125c1dc06e), (1345,0x26112641dc06e), (1346,0x49907703b00dc06c), (1347,0x97c49307703b00dc06c), (1348,0x98049507703b00dc06c), (1349,0x98449707703b00dc06c), (1350,0x124c2000fa07b03d01dc08003d01d80e806e), (1351,0x45508003e81ec0f407703b010007a03b01d00dc06c), (1352,0x1930bf413401a), (1353,0x1940bfc13401a), (1354,0x1950c0413401a), (1359,0xc88140020), (1360,0x1920bec140020), (1361,0x1930bf4140020), (1362,0x1940bfc140020), (1363,0x1950c04140020), (1364,0x64c2fb050026804001a), (1365,0x6502fd050026804001a), (1366,0x6542ff050026804001a), (1367,0x658301050026804001a), (1368,0x117c1bc05e), (1369,0x24b11641bc05e), (1370,0x24c116c1bc05e), (1372,0x24d11741bc05e), (1376,0x117c1d0068), (1377,0x24911541d0068), (1378,0x24a115c1d0068), (1379,0x24b11641d0068), (1380,0x24c116c1d0068), (1381,0x24d11741d0068), (1382,0x45d07403780d005e), (1383,0x92c45707403780d005e), (1384,0x93045907403780d005e), (1385,0x93445b07403780d005e), (1386,0x1a60c8c148024), (1387,0x1a70c94148024), (1388,0x1a80c9c148024), (1389,0x1a90ca4148024), (1390,0x1aa0cac148024), (1395,0x1a60c8c14c026), (1396,0x1a70c9414c026), (1397,0x1a80c9c14c026), (1398,0x1a90ca414c026), (1399,0x1aa0cac14c026), (1400,0x6a0325053029004c024), (1401,0x6a4327053029004c024), (1402,0x6a8329053029004c024), (1403,0x6ac32b053029004c024), (1404,0x10dc1b0058), (1405,0x22b10b41b0058), (1406,0x22c10bc1b0058), (1407,0x22d10c41b0058), (1408,0x22e10cc1b0058), (1410,0x22f10d41b0058), (1415,0x10dc1b805c), (1416,0x22d10c41b805c), (1417,0x22e10cc1b805c), (1418,0x22f10d41b805c), (1419,0x43506e03600b8058), (1420,0x8b042d06e03600b8058), (1421,0x8b442f06e03600b8058), (1422,0x8b843106e03600b8058), (1423,0x8bc43306e03600b8058), (1424,0x1bb0d3415402a), (1425,0x1bc0d3c15402a), (1426,0x1bd0d4415402a), (1427,0x1be0d4c15402a), (1428,0x1bf0d5415402a), (1434,0x1ba0d2c160030), (1435,0x1bb0d34160030), (1436,0x1bc0d3c160030), (1437,0x1bd0d44160030), (1438,0x1be0d4c160030), (1439,0x1bf0d54160030), (1440,0x1c00d5c160030), (1441,0x6f034d05802a806002a), (1442,0x6f434f05802a806002a), (1443,0x6f835105802a806002a), (1444,0x6fc35305802a806002a), (1445,0x70035505802a806002a), (1446,0x1d00ddc164032), (1447,0x1d10de4164032), (1448,0x1d20dec164032), (1449,0x1d30df4164032), (1450,0x1d40dfc164032), (1457,0x1cf0dd4170038), (1458,0x1d00ddc170038), (1459,0x1d10de4170038), (1460,0x1d20dec170038), (1461,0x1d30df4170038), (1462,0x1d40dfc170038), (1463,0x1d50e04170038), (1464,0x74037505c02c8070032), (1465,0x74437705c02c8070032), (1466,0x74837905c02c8070032), (1467,0x74c37b05c02c8070032), (1468,0x75037d05c02c8070032), (1469,0x75437f05c02c8070032), (1470,0xeac17803c), (1471,0x1e40e7c17803c), (1472,0x1e50e8417803c), (1473,0x1e60e8c17803c), (1474,0x1e70e9417803c), (1475,0x1e80e9c17803c), (1477,0x1e90ea417803c), (1484,0xeac17c03e), (1485,0x1e40e7c17c03e), (1486,0x1e50e8417c03e), (1487,0x1e60e8c17c03e), (1488,0x1e70e9417c03e), (1489,0x1e80e9c17c03e), (1490,0x1e90ea417c03e), (1491,0x3a905f02f007c03c), (1492,0x79039d05f02f007c03c), (1493,0x79439f05f02f007c03c), (1494,0x7983a105f02f007c03c), (1495,0x79c3a305f02f007c03c), (1496,0x7a03a505f02f007c03c), (1497,0x7a43a705f02f007c03c), (1498,0xf4c188044), (1499,0x1fa0f2c188044), (1500,0x1fb0f34188044), (1501,0x1fc0f3c188044), (1502,0x1fd0f44188044), (1506,0xf4c18c046), (1507,0x1f90f2418c046), (1508,0x1fa0f2c18c046), (1509,0x1fb0f3418c046), (1510,0x1fc0f3c18c046), (1511,0x1fd0f4418c046), (1512,0x7ec3cb063031008c044), (1513,0x7f03cd063031008c044), (1514,0x7f43cf063031008c044), (1515,0xfec19404a), (1516,0x2170fc419404a), (1517,0x2180fcc19404a), (1518,0x2190fd419404a), (1519,0x21a0fdc19404a), (1521,0x21b0fe419404a), (1525,0xfec1a0050), (1526,0x2160fbc1a0050), (1527,0x2170fc41a0050), (1528,0x2180fcc1a0050), (1529,0x2190fd41a0050), (1530,0x21a0fdc1a0050), (1531,0x21b0fe41a0050), (1532,0x3f906803280a004a), (1533,0x8643f306803280a004a), (1534,0x8683f506803280a004a), (1535,0x86c3f706803280a004a), (1536,0xbf821008802400a0030010005), (1537,0xbe821008802400a0030010005), (1538,0x8f821008802400a0030010005), (1539,0xbc821008802400a0030010005), (1540,0x9b821008802400a0030010005), (1541,0xa0821008802400a0030010005), (1542,0xb8821008802400a0030010005), (1543,0x97821008802400a0030010005), (1544,0x8e821008802400a0030010005), (1545,0x94821008802400a0030010005), (1546,0x8c821008802400a0030010005), (1547,0x96821008802400a0030010005), (1548,0x9a821008802400a0030010005), (1549,0x88821008802400a0030010005), (1550,0xb0821008802400a0030010005), (1551,0x9d821008802400a0030010005), (1552,0xa7821008802400a0030010005), (1553,0xa4821008802400a0030010005), (1554,0xa6821008802400a0030010005), (1555,0xaa821008802400a0030010005), (1556,0xab821008802400a0030010005), (1557,0xad821008802400a0030010005), (1558,0xb2821008802400a0030010005), (1559,0xb3821008802400a0030010005), (1560,0xbf821808c02600b0038010007), (1561,0xbe821808c02600b0038010007), (1562,0x8f821808c02600b0038010007), (1563,0xbc821808c02600b0038010007), (1564,0x9b821808c02600b0038010007), (1565,0xa0821808c02600b0038010007), (1566,0xb8821808c02600b0038010007), (1567,0x97821808c02600b0038010007), (1568,0x8e821808c02600b0038010007), (1569,0x94821808c02600b0038010007), (1570,0x8c821808c02600b0038010007), (1571,0x96821808c02600b0038010007), (1572,0x9a821808c02600b0038010007), (1573,0x88821808c02600b0038010007), (1574,0xb0821808c02600b0038010007), (1575,0x9d821808c02600b0038010007), (1576,0xa7821808c02600b0038010007)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x19500cf43696032a01c486d1c065403450da180ca8078a1b3f019500cd43676032a01f886cdc065404190d998687805aa1b2f0ce100b54365618ae016a86c9c30bc02d50d9180b5832d21b1f016b00c24363602d6018686c5c05ac03190d8980b5805c21b0f016b00bf4361602d6017a86c1c05ac02f10d8180b5805d21aff016b00be435f602d601c286bdc05ac03050d7980b5806021aef016b00f0435d602d6017686b9c05ac04150d7186888050a1adf0ce300a1435b618b2014286b5c30b402850d6980a1832ca1acf014300af435960286016086b1c050c02c50d6180a18056a1abf014300b4435760286014886adc050c02ad0d5980a18054a1aaf014300a8435560286014c86a9c050c02a90d5180a1807021a9f014300ae435360286015886a5c050c03bd0d4980a18053a1a8f014300fb435160286020886a1c321402050d4186158040a1a7f01030657434f6020601a8869dc040c023d0d398081804821a6f01030091434d60206011a8699c040c02750d318081804221a5f0103008b434b6020601128695c040c02210d298081804321a4f0103008a43496020601be8691c040c02390d218081804621a3f010300ee434760206010e868dc040c03e90d1980818081a1a2f0c5b006f43456185200de8689c037c19590d11806f8059a1a1f00df00c54343601be00fa8685c037c01f90d09806f803fa1a0f00df007b4341601be01388681c037c01c90d01806f803ca19ff00df0077433f601be00ec867dc037c01d10cf9806f803c219ef00df00de433d601be00f88679c037c01e90cf1806f8076a19df00df0075433b601be01f28675c037c04090ce9862e802f219cf0c27005e43396017a0caa8671c02f402c90ce1805e8062219bf00bd006c43376017a00da866dc02f401b90cd9805e8035219af00bd009b43356017a00c28669c02f401a10cd1805e80332199f00bd006543336017a00c68665c02f4019d0cc9805e806ea198f00bd006b43316017a00d28661c02f403b10cc1805e80322197f00bd00f8432f6017a0202865dc31cc0af90cb98622815f2196f0c1502be432d60afa01728659c15f402950cb182be804d2195f057d0085432b60afa00e68655c15f401890ca982be802c2194f057d0054432960afa009e8651c15f400f50ca182be801aa193f057d002b432760afa0024864dc15f400990c9982be800c2192f057d002f432560afa01b88649c15f401150c9182be801ca191f057d00eb432360afa00388645c15f403dd0c8982be80802190f000900cb43216001201068641c0024015d0c8180048029a18ff0009004e431f600120078863dc002402650c7980048005a18ef00090034431d6001200548639c002400450c7180048012a18df00090017431b60012005c8635c0024036d0c6980048022218cf0009003843196001201d48631c0024006d0c618004807b218bf000900ff43176000600c0862dc000c01c50c5980018051a18af000300b7431560006009a8629c000c0149) (ReplayFast.packedGroup 3 0x19086fdc001400210df980028023a1bef0005005c437d6000a013e86f9c161c041d0df182c3807921bdf058700e6437b60b0e01c686f5c161c035d0de982c3806b21bcf058700c7437960b0e012886f1c161c02490de182c3804021bbf05870059437760b0e00a086edc161c01250dd982c3802321baf05870040437560b0e007c86e9c161c00c50dd182c3801821b9f05870027437360b0e004086e5c161c00790dc982c3800ea1b8f05870013437160b0e001c86e1c161c00350dc182c38003a1b7f05870005436f60b0e000686ddc161c016d0db982c3804f21b6f0d3d00ca436d6190e019486d9c065403490db180ca8069a1b5f019500d0436b6032a01aa86d5c065403310da980ca806721b4f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x19009643896003201b08711c006404210e21800c8025a1c3f001900e54387600320044870dc006403250e19800c802421c2f0019001443856003201ce8709c006401750e11800c805021c1f000506de43836000a000c8705c0014007d0e098002802d21c0f0005009543816000a01e68701c001401290e018002807221bff00050021437f6000a) (ReplayFast.packedGroup 0 0x38b60032007e8715c006401050e29800c8049a1c4f))))
def a2 : List (Nat × Nat) := [(1577,0xa6821808c02600b0038010007), (1578,0xa4821808c02600b0038010007), (1583,0xbf822809402a00d003801800b), (1584,0xbe822809402a00d003801800b), (1585,0x8f822809402a00d003801800b), (1586,0xbc822809402a00d003801800b), (1587,0x9b822809402a00d003801800b), (1588,0xa0822809402a00d003801800b), (1589,0xb8822809402a00d003801800b), (1590,0x97822809402a00d003801800b), (1591,0x8e822809402a00d003801800b), (1592,0x94822809402a00d003801800b), (1594,0x96822809402a00d003801800b), (1595,0x9a822809402a00d003801800b), (1596,0x88822809402a00d003801800b), (1597,0xb0822809402a00d003801800b), (1598,0x9d822809402a00d003801800b), (1599,0xa4822809402a00d003801800b), (1600,0xa6822809402a00d003801800b), (1601,0xa7822809402a00d003801800b), (1604,0x5fc0b00380100058028008), (1605,0x5f40b00380100058028008), (1606,0x47c0b00380100058028008), (1607,0x5e40b00380100058028008), (1608,0x4dc0b00380100058028008), (1609,0x5040b00380100058028008), (1610,0x5c40b00380100058028008), (1611,0x4bc0b00380100058028008), (1612,0x4740b00380100058028008), (1613,0x4a40b00380100058028008), (1614,0x4440b00380100058028008), (1615,0x4b40b00380100058028008), (1616,0x4d40b00380100058028008), (1617,0x4ec0b00380100058028008), (1618,0x5240b00380100058028008), (1619,0x5340b00380100058028008), (1620,0x53c0b00380100058028008), (1624,0x5840b00380100058028008), (1627,0x2100b004401c009004001600a0030010005), (1628,0x2180b004601c009804001600a0038010007), (1629,0x8a02c012807002a010006802c0140070030016008), (1630,0xbf83500e805c02c0154088014), (1631,0xbe83500e805c02c0154088014), (1632,0x8f83500e805c02c0154088014), (1633,0xbc83500e805c02c0154088014), (1634,0x9b83500e805c02c0154088014), (1635,0xa083500e805c02c0154088014), (1636,0xb883500e805c02c0154088014), (1637,0x9783500e805c02c0154088014), (1638,0x8e83500e805c02c0154088014), (1639,0x9483500e805c02c0154088014), (1640,0x9683500e805c02c0154088014), (1641,0x9a83500e805c02c0154088014), (1642,0x8883500e805c02c0154088014), (1643,0xb083500e805c02c0154088014), (1644,0x9d83500e805c02c0154088014), (1645,0xa783500e805c02c0154088014), (1646,0xa683500e805c02c0154088014), (1647,0xa483500e805c02c0154088014), (1650,0x3500e805c02c01540880380100058028008), (1651,0x6a02100e805c02c015408802400a0030010005), (1652,0x1a808603a01700b0055023011004c01600a0038010007), (1653,0xbf83580ec05e02c015c08c016), (1654,0xbe83580ec05e02c015c08c016), (1655,0x8f83580ec05e02c015c08c016), (1656,0xbc83580ec05e02c015c08c016), (1657,0x9b83580ec05e02c015c08c016), (1658,0xa083580ec05e02c015c08c016), (1659,0xb883580ec05e02c015c08c016), (1660,0x9783580ec05e02c015c08c016), (1661,0x8e83580ec05e02c015c08c016), (1662,0x9483580ec05e02c015c08c016), (1663,0x9683580ec05e02c015c08c016), (1664,0x9a83580ec05e02c015c08c016), (1665,0x8883580ec05e02c015c08c016), (1666,0xb083580ec05e02c015c08c016), (1667,0x9d83580ec05e02c015c08c016), (1668,0xa783580ec05e02c015c08c016), (1669,0xa683580ec05e02c015c08c016), (1670,0xa483580ec05e02c015c08c016), (1673,0x3580ec05e02c015c08c0380100058028008), (1674,0x1ac08403b01780b0057023011004801600a0030010005), (1675,0x6b02180ec05e02c015c08c02600b0038010007), (1676,0xbf83680f405e02e016c09401a), (1677,0xbe83680f405e02e016c09401a), (1678,0x8f83680f405e02e016c09401a), (1679,0xbc83680f405e02e016c09401a), (1680,0x9b83680f405e02e016c09401a), (1681,0xa083680f405e02e016c09401a), (1682,0xb883680f405e02e016c09401a), (1683,0x9783680f405e02e016c09401a), (1684,0x8e83680f405e02e016c09401a), (1685,0x9483680f405e02e016c09401a), (1686,0x9683680f405e02e016c09401a), (1687,0x9a83680f405e02e016c09401a), (1688,0x8883680f405e02e016c09401a), (1689,0xb083680f405e02e016c09401a), (1690,0x9d83680f405e02e016c09401a), (1691,0xa783680f405e02e016c09401a), (1692,0xa683680f405e02e016c09401a), (1693,0xa483680f405e02e016c09401a), (1695,0xda03d01780b805b02c012807002000d0058028008), (1696,0x1b408403d01780b805b025011004801a00a0030010005), (1697,0x6d02280f405e02e016c09402a00d003801800b), (1698,0xbf83900e806c0340194088024), (1699,0xbe83900e806c0340194088024), (1700,0x8f83900e806c0340194088024), (1701,0xbc83900e806c0340194088024), (1702,0x9b83900e806c0340194088024), (1703,0xa083900e806c0340194088024), (1704,0xb883900e806c0340194088024), (1705,0x9783900e806c0340194088024), (1706,0x8e83900e806c0340194088024), (1707,0x9483900e806c0340194088024), (1708,0x9683900e806c0340194088024), (1709,0x9a83900e806c0340194088024), (1710,0x8883900e806c0340194088024), (1711,0xb083900e806c0340194088024), (1712,0x9d83900e806c0340194088024), (1713,0xa783900e806c0340194088024), (1714,0xa683900e806c0340194088024), (1715,0xa483900e806c0340194088024), (1716,0xe403a01b00d006502c01100700240100058028008), (1717,0x7202100e806c034019408802400a0030010005), (1718,0x1c808603a01b00d0065023011004c02400b0038010007), (1719,0x7203500e806c03401940b805802a8110048014), (1720,0x1c80d603b01d00d806803281780b00570230110048016), (1721,0xbf83980ec06e034019c08c026), (1722,0x8f83980ec06e034019c08c026), (1723,0xbc83980ec06e034019c08c026), (1724,0x9b83980ec06e034019c08c026), (1725,0xa083980ec06e034019c08c026), (1726,0xb883980ec06e034019c08c026), (1727,0x9783980ec06e034019c08c026), (1728,0x8e83980ec06e034019c08c026), (1729,0x9483980ec06e034019c08c026), (1730,0x9683980ec06e034019c08c026), (1731,0x9a83980ec06e034019c08c026), (1732,0x8883980ec06e034019c08c026), (1733,0xb083980ec06e034019c08c026), (1734,0xa783980ec06e034019c08c026), (1735,0xa483980ec06e034019c08c026), (1736,0xe603b01b80d006702c01180700260100058028008), (1737,0x1cc08403b01b80d0067023011004c02400a0030010005), (1738,0x7302180ec06e034019c08c02600b0038010007), (1739,0x1cc0d403b01d00dc06803381700b0055023011004c014), (1740,0x7303580ec06e034019c0bc05802b811804c016), (1741,0xbf83a80f406e03601ac09402a), (1742,0xbe83a80f406e03601ac09402a), (1743,0x8f83a80f406e03601ac09402a), (1744,0xbc83a80f406e03601ac09402a), (1745,0xa083a80f406e03601ac09402a), (1746,0xb883a80f406e03601ac09402a), (1747,0x9783a80f406e03601ac09402a), (1748,0x9683a80f406e03601ac09402a), (1749,0x8883a80f406e03601ac09402a), (1750,0xb083a80f406e03601ac09402a), (1751,0x9d83a80f406e03601ac09402a), (1752,0xa783a80f406e03601ac09402a), (1753,0xa683a80f406e03601ac09402a), (1754,0x7502280f406e03601ac09402a00d003801800b), (1755,0x7503680f406e03601ac0bc05c02d812805401a), (1756,0x2c6022009002800c004), (1757,0x2a6022009002800c004), (1759,0x21a022009002800c004), (1760,0x21e022009002800c004), (1761,0x22a022009002800c004), (1762,0x22e022009002800c004), (1763,0x236022009002800c004), (1764,0x242022009002800c004), (1765,0x24a022009002800c004), (1766,0x24e022009002800c004), (1767,0x256022009002800c004), (1768,0x262022009002800c004), (1769,0x266022009002800c004), (1770,0x27a022009002800c004), (1771,0x27e022009002800c004), (1772,0x28a022009002800c004), (1773,0x28e022009002800c004), (1774,0x296022009002800c004), (1775,0x2a2022009002800c004), (1776,0x2b2022009002800c004), (1777,0x2ba022009002800c004), (1778,0x2be022009002800c004), (1779,0x2d2022009002800c004), (1780,0x2da022009002800c004), (1781,0x2de022009002800c004), (1782,0x2ea022009002800c004), (1783,0x2ee022009002800c004), (1784,0x2f6022009002800c004), (1785,0x302022009002800c004), (1786,0xb18220090028008002400c004), (1787,0xa98220090028008002400c004), (1788,0xa28220090028008002400c004), (1789,0x878220090028008002400c004), (1790,0xb48220090028008002400c004), (1791,0x938220090028008002400c004), (1792,0xba8220090028008002400c004), (1793,0xa38220090028008002400c004), (1794,0xbd8220090028008002400c004), (1795,0xaf8220090028008002400c004), (1796,0xa88220090028008002400c004), (1797,0x928220090028008002400c004), (1798,0x868220090028008002400c004), (1799,0x1100480140088024010005002400c004), (1800,0xb182500a803400e0054024004), (1801,0xa982500a803400e0054024004), (1802,0xbb82500a803400e0054024004), (1803,0x8d82500a803400e0054024004), (1804,0xa282500a803400e0054024004), (1805,0xb482500a803400e0054024004), (1806,0x9382500a803400e0054024004), (1807,0xba82500a803400e0054024004), (1808,0xa382500a803400e0054024004), (1809,0xc082500a803400e0054024004), (1810,0xb782500a803400e0054024004), (1811,0xaf82500a803400e0054024004), (1812,0xae82500a803400e0054024004), (1813,0x9f82500a803400e0054024004), (1814,0x9e82500a803400e0054024004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s3 := by
  have h1 := step0 h
  have h2 := step1 h1
  have h3 := step2 h2
  exact h3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newAll : ∀ j : Fin 655, wantedMask j.val=get4 s3 (outRef j.val/2) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Fresh]
  decide +kernel

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f h
  have good := allReplay (seedInit f h)
  intro i hi
  change Replay.Sat f (wantedMask i)
  have ne : wantedMask i=get4 s3 (outRef i/2) := newAll ⟨i,hi⟩
  rw [ne]
  exact good _
