import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2548950253c94e48d06940cd43480cf837c1af43790de06bc1efc37a1ae46b80dd86b748cc2cd0b382d621007b90c3430a0a602991f007bd1ecc7b21ec41f607dc64a07f426019bc6b504081651ac81641ac00d419d00d219b866c034066b03f00fd1180160057415c102c0bf02f80bd else 0x491523717048fd17285c629105fa48c52241600598232c59327b059422f88c8279c55620e883915a497d25f056b20e097925e075625d896548d84261a7843210a042c27b445e1b086c0114c958494124348d43cb0f306550f6c3cd0f4c97f102467b255840619e095348c09570e5c955) else (if page < 3 then 0x11a8cf24a2128449c525f495923b0f903e00f88cef0e7039e33b0ceb33a9270497924848e8b610d583680d78cc40e20c230e0526f499924748e42ea2cb02eb0bb02fa0bb4c7f0c74b4c3070b470a7cc253078c1b3068c193060c1749b8b7d0624b1003a80e9039c0e60395264496d252 else 0x217cc852174c822178c833950e411e60e481e487903874791389ce264a4d2904a2928549cd26a498525748f45e433785ec179c6033665225160859a32e859f330c59b358459c32eccbe357855831e0c7715bcc7d15c4d2931d8c7531e8d2749c8b6610fc439119c46e358846c2e0ccf3)) else (if page < 6 then (if page < 5 then 0x28a8d8128b0a2b4a7529a4a552924a3128749d526c498d259493523f2878a0c285ca1139249c427e8d6c27d09f735989f8359c9a826709a2269c9a54a652914a2d28649d1262496124c48f8912248891a245ce3e38fce5a3964e3d21d48e933408dd2390cca2398ccd4898c421fbc854 else 0x1c78718439c79f43710c91a9c6d61b54f8f3e390db3e350da3e310d94334662197c660433869043310cb162855d12f84c113084cc1321074412d0494169059411505b110cf874170f833e09058415cf800fa03e910684193d510470c001162bf0b0137fcb04380cea82918a48366ce5d) else (if page < 7 then 0x441d13544191344518a21288107b41e507d43ad07a41f907c43a89d027609d4274c9fb27f913626b49b126a49ac26d89ab26bc9b526d09aa26cd12a252d12d44b1116225889722a089e442081a204d0122191011404c863434501043407ab1f7c7de1f747dc43d50f43ee07121c4c714 else (if page < 8 then 0x45c119d30d8c344664bc02f04bc72f1118e460117d45a5168459cf9b2e40f9a3e64b8f3e60b943e5d17f2e4cf9645f0b5f45c4b5e3d9116e2d7516b45a90aa2b40ac82b18b092c28b0c2c2cb0d2c3d14329c109629c90984448a74445113b29d509a445513c451ca3e422d105293108d else 0x42851ba477d1e6368d09046a8da442491ac475d1ab47591e53608d7d420507f420d1924201084464d0824644d593548d4a3538d4c35b906a35c106935bd06841b50433478d193448d184145050413d174414917333fd1cc33f91ca327cca032b4ca6460cc583164c64317d0173225016)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x44dd1d94768eb54480e9e3a6ceae3ac91263acd1274818e6139b0e6e446111a46f4e7144711bf39c911d4809209442510a397d10c46c11fc442d20838e8e353934e4e43bd0ed43c119443b90f146550ae37a4de73798e08382ce0938390b63834e10369d09d36f509f46dcdbf4778dc0 else 0x440082b43cc7b0439073143606ac431c667138905611150440fb52a74aa52ad4ab92b345951f74850f253c84f203c7cf1e456d1ef457115f47c116147c915d45811f14530efe3be8ef83bdcef53bd8f00455515145511563b6514a479d20c485cec73b3ced044fd14047851414788ec1) else (if page < 12 then 0x1d5c7521d147401ccc6cf1a286821058412103921e3cacf273bfd21b3b6121a4864ec94860ec5484cea6398d20538f11f537e91ee36ad1e83648d80476cd5d4750d244720ce946c4cb94698c724660c142f5917a2db91662ce11624568a544534a412891139277913344a494c44348b2 else 0x11dc3b6372c3b50ecc3b02f343ae2ca03aa0ea03a640f04d70e882b837282b70ad82b42f302b12c9c2ad0aa4ffe13582a53800c3330a4b542d4cb022bf4afb2bb0ad62b54ad4291c9a0267c999265c990263498c217084220ec82f1f347c51edc79b1e3878c1de07761dd47741dc8771)) else (if page < 15 then (if page < 14 then 0x27149c327089c126fc9be26f488521fc87d21ec87821d087121b486c21a07ff1fe07f71fd87f41fc47ee1fa87e41f886fa1bc46f01bbc6ee1bb46ec1b946e41b846dd1b6c64437b464018fc63d2f3c63b2ca4639207c63312984a412844a0127449c126c498125c493122448511fc4db else 0xdc414f05303220c3c0b302c00a30508143050413f02c40a402880a0192418f03b00df03300b6029d2e74b992db4b592d04b2cdc234e8d383418d05340cc933240c8f3230c443104c3d30ecc382eb0ba32e74b9c2e6cb982c90b212c80b1d2c68a932a34a882a18a842a0ca7e271c9c6) else (if page < 16 then 0x2578cfc1f587d91f60c303954b8c38b0b553870ebe3960e1e395ccf63620b1e1f287c41f2092a1d4074e20d48341cf48b922e074320b463518c85fc1598564164458f1664372114044d363ca381680575167459615c856c158c3b10e8494418245f8096c3090dfc373095c3050e3c37d else (if page < 17 then 0x422908941bd094424d071418508e413500a3f49149400900041010a04264ffd40ed0914230ffc40e908740fd03d40e50383e8512542d50b04061015403d03540b5025402502c3df8f7c3de9014403500b3d2d0013ffcffb3fe8f913e20f863df4f7b3de4f8b3dfcf773d70f503d18f32 else 0x35ac7961ca875d4749131474521543f91a443f518a4625203462120047fd0d34359179435517847f50d445dd1fa47e50c6482d20448050c447f91fb47e119f470d190463d1a846311b346351a743e50fb43e914544910e943a1104440d0e5443d10e439910143010bf42f90b441d9075))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x2b00f9e4b1c2c2044cbc60f38acf19845d421d83be0ca8475365496e1c746163f88fd1130cbc80efc86b0ca46540ef45680cacad11bd4f9c133891b2748b061c004a82734bae13403611c404d2108d0f23a680d635502e30a10fb7131871505d04da32a8eda007d0781fe890a083c810 else 0x16ccfee00ec9e31e4cd9a13785da21e4e4535d82e6154819c31301d634f488939ecc97371c7c30f146fc352cc460f083e343fc9ef02849a61248bba1ba491f1210262209c4870b283e11c283eb0470d09312c61f3b6c8903b70fad09ac3c63238d9c0f50faf2a608041ba8fd43f8c339) else (if page < 21 then 0x42b4fd708542fb189504102b0c6d2bd4fe7227441f16e8fce2ab4e91284c69b0d291972f40df737c8e20015c1fa07e41203eaca3039090423760eec37d075b25b405d24404ad21f855f003427b1bec6dc3a2c58623f8bc91a0083e2700e4c3fbc79417bc4cb28688d40d3469825aca0b else 0x1370a3228c4a2f34dcd863614d87356ccb82f4cbd22f54df837e52e44b8d2e24b852e04b7d2dd4b712da4b652d84b512d34b492d14b3d2ce4b292c54afd2be4af12bb4adc0383ca8de837c0de2267481822d4aa517241a026ece9800a072f1720ee7194864f16b47602aa8ee922950af)) else (if page < 24 then (if page < 23 then 0x186c61918602940a482910a4028f0a3828c0a282890a202870a18004000c023251c7a830387a601801a6067c19d06941a7049807101a8068019c07001b807201bc06b3384a0435f85a51994ec306b02be00c02960e7c0330118eb93850e223858e15277473015f062f18b462c1634561 else 0x1fb485712444803f0c709033c0dd0b906a11d290041d082db38dcba812b01780ac0634043035212e0f893dc411f347c62e2f08ac20be04b62af469c2f144d31c7001e28406a2375498a17000f00be48191760fec008072b11186ae1b50e502f28e6018906231888621188061e187461c) else (if page < 25 then 0x2ad0d421c38e8c0400aba2a80e12237c3962abca962deca9b25bc90b1c64ca531787a33844dc93fc4ba9155cba131acf780950ea32e808931784a253a8856a05f48002160f74350cc79198c86e2ebc758194482c12f490138ccf581b2c2ee12e8fac3cd484602e0c6039f080c2e04851 else (if page < 26 then 0x250093124c00800f44f1d1c3cf15038114b177cd5817cce403f2c8982e349622268e7a03a066412d0eee1c5cf73262cd0c2d9010735347973a0cb9f1820bd12ef80ce3a90f510e00c92328c595263cfc5012043717783ea0fb0de11e541b723e89003f4c76312c80c82f0c3983bd09e1 else 0x2470f933b842a23a54037277c19a3a7cd4034548a92e787e142889ba390d0c1430cc4a02044cd3fa482e3330ee3381c4dd3970dd7209074916d458e0b40acb0f60e960b948593bcce463258375084027934585a10984bce258c7112220e442208c1600287e8377c3e62324e8a2508943)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x3f08576318d003153c5511c346e80a785ac3c38ad242a0acc0d64ace38bc5c52d8caae2bc0833447c27a05ecdd601084e00b641044298def2ae497e0ae8101374cddc2bc827d154c54c4b3121d2efc4d104441fb2aa4939035cd6005e50a9344cab52eaca5603e8ed4354cd512d9438b else 0x12186f206f4a5516881060f40d8e25ecec03b08e1a3e490053dc80c9261888c25a40a803790bd06d0c9c352054a0a6cb343dd90b73f30bcb03ad0bc3494e7642e10bb31ccc7c189cd6d3eecb162c54b142c5cc12339cb3242e8f2c3fe4b332db4b6a2e6820006e8d3f356870b219cbb4) else (if page < 30 then 0x5289526556533b4c5137d527d43e51bd52a50554744d3144e5591485503541654b155655695604f114e208984bc2004c743e282e2032cee62590488384c8f920285a73c6c5a817c4c68022448e2bd098826245ce1764ed532344af39dc4bb19e85bb22cc0ca35045b8012c1f007c8e81 else (if page < 31 then 0x52dd4284c213dc54213f853cd4b652b934953c54fd50f133c53594d84f7d3e54ff145b4f4149e4fc93e04c853db4bd944752e148a509d48954912f2526548651f14374c5555c54a143851752fa4c0d561504d4954d1d3c24fdd3c0543153551ed4c350514c24e894b150495275589426 else 0x5f1992964217d062897d361758aa62ad7c85f657e15f6194d63a58fa6135977641d74958b95ea5ca163a5abd7ac5ba97ad5cd96ed5e716dc5e9d5865d696cb5d757855a0d682596d6535cdd576561d6d4562d6d55ad17605a8569e5c1168654f93e752214cb547d51e4e794094fd9557))) else (if page < 34 then (if page < 33 then 0x66f1aec6cada0f6979b296949a8f6601b01680d9005fa994362157eb63d58d25fc188d6511951655d93b65e58b3620987764f18f162398455f7587b5f9988b5f71833655595a5f6d9635fc5864626d9565fc97df608596a64097e0650989c5f117bf64258ac625591f60d596c65a17c5 else 0x7539c857295d426e99c086e5db90724dd827459c347191ca97481d1471f5c316fe1cec71859dd6635b486b21b676d25a7169cda5c68cdb3b6ce5a626d95aff6c2d9c0686db0f6b51a6468adafe6615b4b6ba59a16b2daeb6a55b0a6a19b096b69af26c85a806ce9b636c219dc6cf1b02) else (if page < 35 then 0x72edb8a7441bea6f2dc9975c5b6d74b9cd17209ca37149b9a7139be9742dbe57285c846fb1bb1701dd19710dd4075cdd2c6f41bbd6eedd1f748dd4570d9bd16e7dc166ecdbd76f59bcd6f51c006fc9be16f55d6e6ff5cfa7341ce06dc5d187049bcf7245cd86f99bfc6f01bc16e91bca else (if page < 36 then 0x6de9b796f11cc46e05bc56f31b9b6e75d766dd5b7f6e09cbf730dca075a9d057399cea6f7dba0718dbb9737db9371f1c956ef1c6a72d1d067455ce571ddba36fc5cd57359d0a71d1c9771cdc666f21c75721dbc77431cc07291d1274fdd0775a5bfe71d9ce46ffdc9b7289c9c7229bc3 else 0x762dc687445c907251bb47469caa7471c9d7221c11705dce26f39c4b71c5c7075c1c787201c696f69b8c6e9dba57401d3e71bdd7571e9ce8750dc60740dc537175c62))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3f809606b009305481d706a815102a8153086819803ac0ad0250045038418b03281e3051c1a2073c083072c1d605b40f904ec1da07e8078077809b04200200200057024402306800a300d8092008809a01a820904381b005e41e2028405f02b020a024019102e016601fc06702bc097 else 0x7e410a028007901ec225089406e045c05205f80df058818408940b7010c0fd069c19a03a4109011822508941bc089422508941f508940ae08901e0044816b000004106141e100a020601001c3047c06507b40b4003c1f7016c163059009e043c19b071011c07a4126009814b03180db) else (if page < 3 then 0x7481c001b02250298120017022505d8225089420c05f40820440225016422505d4225027422503ec22501d41b7041c0660038099041007a04d822500d006101080e805780fc05f01d9087800506d81d307c009804881a30894106076c225089420e089401100f414f08941ab07f8169 else 0x5c82190894225089422502d42250894225089422508941eb033c22502f41b107d8181002c0d6014014006500a9017419e030413105ec0e4027c1b40694056062820808941f40894141035c19d00b41ea065408903d40fa02cc15904f01ec08580a508941d105101650388193089406d)) else (if page < 6 then (if page < 5 then 0x4780d0074001f0894225059c22508942250894111089422508942250894225089422503d803006a422508941e7089419008942250894225034c2250894225089422503dc20707902250894225089422505fc225089422504c81800624130089422505a01a80018225087410b087c225 else 0x24086055c07005cc0c7040c12f01a415403200f308940da08940ea08942250144156089413f075021003482250894225083c225067018605e00010854102089417108940320324225089412900cc113089415a00401f108941bd013410500ac2250894225005022507c801c04ac05a) else (if page < 7 then 0x8941c90894039046408501dc22508940ba0894225045010c08941f3080c225013015d009c07c053812a089422502c40b2003413302302250220199080422307bc03f03c020003742250468225089406201bc22502d81b5029c08e02a01ff04e4146085c0c50718225071c08a08940bc else (if page < 8 then 0x4b8021089415f0178225089422508941fd00dc0440308174089412300940b0013822508940150894225050c225032c09c03542250894024045822504d0047002013a089412c082c095056018f06c80070234225089406b08941ba05dc225089422502ec076089407308940c40894160 else 0x894225089422508941830894225089422508940f1089422501a0220089422508942250124225089414c053421308882250180149089422508942250894225052022500c4192023c1fc089422507941240698071046c018089401b0894225058422508940550128225089401a00101ee)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x63822508940ce0894225089418d08940ee089422500b8225089422505c022507ec08b08941960894225089422508942250894225089422508940f4030c2250894225089422508942250894225054001208942250894048057017a0754225089421c089412105bc0d908941b30894225 else 0x7742250894225089422508940e70894225089422508942250894225036008108941a408942250894225089422508940ec0894225089402f089420502f822503bc0160684225089422508940840894115089422503c81be05b8142089414504d4225089422502ac155089411d065c12d) else (if page < 12 then 0x89422502fc22506300a20030225071422500a822508942250894225005c22508942250894225089422508942250894053089414a0894100089422508941bf089422508940ed089403c089401d08940de08942250894225060822508942250894225089422508342250894101089421b else 0x894225089422508942250894225088422501d0225034422508942250894225089422508942250460225089422508942250894225089422508942250894225089422508942250894204089422508940f808941ca085022507300e0089422502e404b073400a08941dc030022500e0225)) else (if page < 15 then (if page < 14 then 0x89422508942250894225089422508942250894225039822508942250894225089422508942250894225089422508942250894225089422508942250708225089422508942250894225089422508942250894225038c1f80894225089422508942250894225089422508942250894225 else 0x894225070422508942250894225089410d089422508942250894225089422508940dc01f403e00e822508941e60894225089422508942250894225089422508942250894225089422507a02250894225089422508942250894225089422508942250894225089422508942250894225) else (if page < 16 then 0x89422508941c8089422500a4225089422508942250894225089422508940d4062003b089422508942250894225089422508942250894003061c225089422508942250894225021c1ae089422508942250894225089422508941ce084422508942250894225089422508941df0894225 else (if page < 17 then 0x894225089422508942250894225089422508942250894225089422508942250894225089422506b422508942250894225089422508942250894225089422508942250894058089422508942250894225089416a03fc1af0894225089422508942250894225089422508942250894225 else 0x15022508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422504f4225089422508942250894225089422508942250894225089422508942250894225))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x89422508942250894225089422508942250894225089422508942250894225089416c0894225089422508942250894013089422508942250894225089422508942250894225089422508940a408942250894225089422508942250894225089422508941b808941d806e42250894225 else 0x8942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225) else (if page < 21 then 0x894225089415b089422508942250894225089421208942250894225089422508942250894225089422508942250894002080822508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225 else 0x894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225049c22500d422508942250894225089422508942250894225)) else (if page < 24 then (if page < 23 then 0x8942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894128089422508942250894225 else 0x8942250894225089422508942250894225089422508942250894019089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508940720894225089422508942250894225089422508942250894225) else (if page < 25 then 0x894225086022508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422506ec22508942250894225 else (if page < 26 then 0x8942250894225089422508942250894225019022508942250894225018c2250894225089422508942250894225089422500b02250894225089422508942250894225089422508940e508942250894225089413808942250894225089422508942250894225089422508942250894225 else 0x89422508942250894225089422508942250894225089422508942250894225089422508942250894137049422508942250894225089401e0894225013c225089422508942250894225033422508942250894225089422508942250894225067c0cc0894225089422508942250894225)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x8942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225 else 0x8942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225) else (if page < 30 then 0x89422508942250894225089407e08942250894225089422508942250894225089422508942250894225089413e0894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225 else (if page < 31 then 0x8942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225 else 0x8942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225))) else (if page < 34 then (if page < 33 then 0x8942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225 else 0x8942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225) else (if page < 35 then 0x8942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225 else (if page < 36 then 0x8942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225 else 0x2250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225089422508942250894225))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xb301d80d40676603701a80cf980dc06a033ec06e035019cbc2532e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801dbc07e02f007d781bc05e027af017809c01fbc05e027007ef01f80bc04fbc07e02f015fe02f015803ebc05e02b013ef01780ac04f780ac04e00ffc05e02b013cb42532c03600f006002d01500900192c05600f006002d01500900192c05601b007803001680900195a06d01e80b6b40da02d015ed01680ac01b680ac04a00d9502a807402e01600ac04400a9502a80d403a01600ac04400aab03580bc057ac07602f015d580bc05a02bd602f01680afb01780b40572803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a00700300148090011520690148026a40d2029012d481a40520279302980cc02e014009c044006dc052027003d380bc052027bc052027003ee02f014809e9406a025002d280d405a025d405a025002d280d4052025ca03501480975014809400ba80b40520258b025806c01e00c005c0240068b02580ac01e00c005c0240069702b80dc02f2e05700b801e5c06e017003d701b805c00f2a05501a80565406a015002d501a805400ba807402a005,0xeb80e890e5a0e2c0dff0de90d850d210cbd0c590c2b0bfc0bcd0b9f0b710b430b160ae70ab90a8c0a5f0a4909e50981091d08ee08bf089108640800079c076d073f071006e206b5065105ed0589052504f604c704980434040703d803ab037e034f032002f302c402960269023c01d801740145011600e700b9008a005b002d0000) else (0xa084b682129a0020008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00e0060020a0030010004101e00e0060020c1040810407b0204101e80867e1279f845e7c0be03f00fc074036017007afc08203f00fdf810407e02f8203f017807efc08203f01bc101f80dc03f0407e037017c101f80ec05f0407e03b01bcf017807c02000f407402c00e5e80f406a02dfa03d01a80b7d01a80b403b7a04101e80d7e810407a0358203d01a8076080f406a02d8203d01d80d6e40f203901af901c80d4053e408203901af901c80dc06b37094cd816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601f00e006e03200b4d816c07601c00dc06402600b4d816c07601f00e006e02600b5b81dc07e037b701f80dc02fdc07e037013f701b80cc04fb80cc04e017ee03f01b80ce6a12f9a84b66a1299a01d007803801a80c80480149a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803801a80c80480149a02d00e803c01c00d4048014b503a80f406bd407a03500af501e80d404b6a07501a80cfa80d4066015ea0350198097a80f406a03399849ed4166035019cc816407201d00d80660220095981cc06a033,0xe800e6a0e540df00d8c0d280cc40c950c660c500c3a0bd60ba70b780b4a0b1b0aed0abf0a910a6309ff09d009a209750946091808ea08bc088e085f0831080307d507bf075b06f70693062f05cb059c056d053f051104e404b604a0048a0474041003ac034802e40280021c01ed01bf019101620134010600d800c20093002f0000)) else (if page < 3 then (0x17c0ae05300bf702f815c0a7550a7d5429b550a0d5426b55097d542535406a01d00b805802a81480295406a01d00b005502901100295406a01d00b805802a8110029aa05d02a814ea40d203901680a8053021004aa40d203901680ac053021004b4c0ae055029f302b81540a76c0ae055029d3c2834f09ad3c25b4f094d3819c06e02f014009e04a02353819c06e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076781bc0be04fde05f027803f7817c09e04b9e04b023803e9a141a684de9a12da684a69806c02e014009a04a0220032980cc03601700a004d0250112980cc02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d0250032980cc036017009a04a0220033340da05d026ed02e813401bb40ba04d022ed02e8134097b409a04b022d2819406a02d01300960420056581ac09e04bcb03581340979605b026812f5816c09a04bcb0278134097ac09e04d025db0278134097490a0e3815c09e047ae04f023801e880c40320150098048022810b140aa045002e502a811400b8a04d02280172813408a005aa04d022801682137a084d68212f,0xd710d430d150cff0ce90cd30cbd0ca70c910c2d0bc90b650b360ad20a6e0a3f0a1109e309cd09b709a1098b092708c3085f07fb07cc079e07700742072c0716070006ea0686062205be055a04f6049204630435040703d903ab0347031802e902ba028c025d022f020101eb01bc018e012a00fb00cd009e00700042002c00160000) else (0x1f40e206d016fd03881b409bc40da065016f1036819409bc40da06b016f103681ac09bf40e206d035c081e40e2069e903c81a4053d207903881a7c81c40d2029f206903280a7c81c40d2065f206903380a7a40e2069033f903881a40cf610abd842ab610a7d8429b610a0d8426f6109ad8425f61094d8010006102f01700b00500105801c008003081780b80580285801c008003081780b00500105801c008003081700b00500107082040c2021e104081840bb5f08bd781bc07e02f81680ac04e00f5f02b813c03f7c0b6057027ef81840be01fdf030817c09f840be04f00fef81840be057c205f02b807f0817c0ae04fc205f02d813f0817c0b6057ae03700f805d02d015009801cdd02e815409bf40ba055026e102e813403bf40c205d026e102e815403bf40c205d02ae102e815409b740b6055026e102e816c09b840ba05b02ad5c2835606b01d80bc05802b814808d5606b01d80bc05802b814802d5606b01d80b0057029011802dae057023805f5c0be05700beb81dc0be057d702b814c02fdc0ae053023eb817c0ae053,0xc6d0c3f0c110be30bb50b870b590b2b0afc0acd0a9e0a700a420a1409e609b709890973095d09470931091b090508ef08d908c3085f07fb07970733070406d506bf065b062d05ff05d005a105730544051604e804ba048c042803f903cb039d036f0341031302e502b70289025b024501e1017d011900ea00bb008c005d002f0000))) else (if page < 6 then (if page < 5 then (0x17a03f01f00f607203501680757a07d01f80f807b03901a80b57a07d01f80f807b03901a80757a07d01f80f807b0390168075790b8de42c3790abde42ab790a7de429b790a0de426f7909ade425f79096de42537807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f20740340160071e40ee075034dd81ec07e03b81c80cc05601b7b81e40ee037f703c81dc0afe40ee05701bf903b819c06fe40ee06702bf903b81cc06fe40ee07302bfa81e40ea035f207502a80d7c81d40ca035fa07903a80d7c81d40e6035b88586e2155b8853ee214db88506e2135b884bee212db884a6e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3c40e206d034f881c40de069f103881bc0db0207103781b7881bc0da069b703b80fc06f035019809c02eef03881bc05fde071037813f881bc09e02fe206f03380bf881bc0ce04fe206f03580bf881bc0d604fb6845ed80ec03e01c00da06a0320132d80ec03e01b40d406402600b3881b409a02d,0xcd90c750c110bad0b490b330b1d0b070af10adb0ac50aaf0a990a830a6d0a570a4109dd0979091508b10883081f07f007c1079307650737070906db06ac067e0650062205f405de05c805b2059c05860570055a0544052e04ca04660402039e036f0340031102e202b40250022101f201c401960168013a010c00f60092002e0000) else (0x3a01700b00548298110028e805c02c01520a404400a3a41720b1054dc82a414e029e905c82a414f720a905382979816c0ae053828810c026b7053821c04f5e0a7043809edc15e0a7043f382a414e087e705b82a414f6e0a9053821f9c15e0a9053d782a414e087b705782a414f720b50548297901680ac0540294144024e405a02a014a0a20420093901680ac0528288108024e505a82a414b5a0a905280979415a0a9052da82b41520a5de05f028013e096047007b701780a004e825011801cb8050026412c09404400636014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c02801320940440063641720a104cec82e4132095d9050826412bb20a104c825ee414209904bdc826412e095b905b826412fac0b604f025c12408600b6b82dc12e087d705b826412fae09904b821edc132097043eb827c132097b704f826412f3e09904b821f5016809804a8248108014d405a027012a09204200535413209500ada826412a015d504c825410baa09d04c82573015809c046822810800cc6053025811c088043801a040f2061020c081e40e20418103c81c40c30207d03c8106040fa079030c081f40f2071fd03e817407bfa07d03680f7f40fa06d02efe82040fa06d,0xe7e0e280dd20da30d740d450d160cc00c910c620c330c040bd50ba60b770b480b190aea0a940a3e09e809b9098a095b092c08d60880082a07d4077e072806d206a306740645061605e705b805890533050404d504a604770448041903ea0394033e030f02e002b10282022c01d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0x3f41820bd056fe830417a0b5fd05e82ec15bfa0bd05d82d7f41820bd05dfc03001720b605a02a0071f00c005c82d816809801c6082e4152099b905a82a4133820b905a8267041720b5054dc82dc152099c105c82dc133720b705a8266e416e0b5054df02e016e0b2053025806dec0be05c02dc16409601b7b02f81700b7053025806dec0be05b82c814c09601b5b829c12e037b905b829c06ffa0f505e82d7d416a09501afa82d414a035b5052825406b7a0b504a80d7d41720b501adc82d412a035b905a829406b7a0b905a80d7d416a0b301ada82cc12a035bd05a82cc06b720b705a82cfc81740b40598288124032f305d82dc167e60b705a82cffc1de0bf057df02c015e0aa053023805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177e83b417a0adec05e02c015a0aa04600b3b01780b0056829011802ced056829411b7a0ad05280b6f415a0a5046f682b415608dad055829405bda0ad0558296b41560a5046de82b41560a5ea05d02b81560a204500aaec15e0ab015f582b415602bbb05682ac0575e0ad05580afac15e0ad055dd82bc15a0abe805c02c01520a60520222e01600a90530290110028e805802a414c0a404400a3a01700a90530290110028,0xe7e0e4f0e200df10dc20d930d3d0ce70cb80c890c5a0c2b0bfc0bcd0b9e0b6f0b190ac30a6d0a1709e809b9098a095b092c08fd08ce089f08700841081207e307b407850756070006d106a20673061d05c70571051b04ec04960440041103e203b303840355032602f702c802720243021401e501b601870158010200ac00560000) else (if page < 8 then (0x7683341960c5eb06d833c197d60cd065812f3c19a0cb025ed833c19a0cbd8068032418c0c40440123a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048e906c8344193d20d9064831f641a20c9063f4832418e0c5d9064831c18ba20c906383179c1ae0c7043e7831c10e047e7067831c10fae0cf063821f2418e087023f3832418e087d7064831c08fae0c9063821f9c1ae0c9063e7832418e047cf064831c10fce0cf064831f5419a0c5022f2835419a0c5d5064831408baa0c90628217941aa0c9062e6832418a045e5066832418baa0cd0648316000c105f02f01700b00504001820be05e02e016004080030417c0bc05c02800810006082f81780b00500103041720b1020e082f4162041c105e82e4083820bf05881070417e0b9020e082fc17a041c105f82f4173fe0bf05780fffc17e0af04fff82fc16e03fff05f82dc13ffe0bf05b82bffc17e0bb01fff82fc1760afff05f82ec16ffe0c105f80fffc1820bf04fff830417e0afff06082fc16ffe0c105f82ef0017a0ba05a02b013803cfd05e82b413bfa0bd05a82b7f41820bd01efe830417a09d,0xd230cf40cc50c960c670c380be20b8c0b360ae00ab10a820a530a2409f509c6099709680939090a08db08ac087d084e081f07f007c1079207630734070506d606a706780649061a05c3056c051504be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200bc008d005e002f0000) else (0xff070837c13ffe0e106f833ffc1c20df06bff83841be0dbfd06e83540bbfa0dd06a8277f41ba0d5066fe83841ba05dfd070837413bfa0e106e8337f41c20dd06afe83741b60cdfd06e836c1abfa0e106e836fe81bc0dc06d834819405af807003641ac0d40640163841b20c904cec8354192099e106c8354133c20d906a8327641ae0c904cf083641ae099e106c835c193b20d706a8267641ae0d5064fb03781b00d706903180adec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b7b03781ae0d206302580adae0c704b815fdc1ae0c704bef835c12e057df06b831c12fae0d304b815f5c1a60c704bfb83641ae097f406e03601aa0d20620253d01b80d806a8348188054f406e03601aa0d204a0153d01b00d50690310128054f406e03601aa0c404a0153d41aa0c504aee835418a095d5069831412bea0d50698317741aa0d304aee83541a60c5db06a834c0a7e60db06a834f5c1aa0d3029f9835c1aa0d3de068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eef067832c18fb80d0066832818808c02676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099ba0cd0628237341960c5026e6832c18a08d,0xecc0e9d0e6e0e3f0e100de10db20d830d540d250cf60cc70c980c690c3a0be40b8e0b5f0b300b010ad20aa30a740a450a1609e70991093b08e5088f0839080a07db07ac077d074e071f06f0069a064405ee05980542051304e404b504860457042803f903ca039b036c031602c0026a021401e5018f013900e3008d005e002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x7e83d41aa0b5fd07a83941abfa0f50798357e81ec0f407983481640728003c41dc0ec07403401610007883b81d80d005801c2000f107603a01a00b00387883b4162071f107683a40e3e20ed07482c7c41de0e9038f883bc1d20b1f107783b41d3e00ef075039819c0ae0377f83bc15e06fff077833c0dffe0ef06782bffc1de0e7057ff83bc1ce0cfff07783ac0dffe0ef07582bffc1de0eb067ff83c41de06fff07883bc15ffe0f1077839ffc1e20ef075fe83b419a0adfd076839415bfa0f107681b7f41e20ed056fe83c41da0cdfd07883b41cbfa0ed07582b7f41e20ed075fc03c01d20e607203200d1f00f007483981c80a8034748324152069f107482a40d3e20e906482a7a41ca0c9054f883a41ca0a9f10748394193d20e706482a7c41d20e7054f883a41ce0c98003841bc0dc06c03401410007083781b80d00500182000e106f03601a00a00304001c20dc06c0340140060e106c82840c3c20d90688187841ba0a1030f083741b2061e106e8364143c20df0688187841be0dd030f0037c1b40d606702780bdfe0df067827ffc1be0d702fff837c1ae09fff06f835c19ffe0df06d817ffc1be0db06bff83841be05f,0xd9b0d6c0d3d0d0e0cb80c610c0a0bb30b840b550b260af70ac80a990a430a1409e509b609870958092908fa08cb089c086d083e080f07e007b107820753072406f506c60697064105eb05bc058d055e052f050004d104a20473044403ed0396033f02e802b9028a025b022c01fd01ce019f0149011a00eb00bc008d005e002f0000) else (0x35a0acd680b3560aad580ab520a8d480a34e0a6d3809b4a0a4d2809332018cb825b2e016ca82532a0148003fc1fc0fd07e03ec1f40f807b83d81e80f007703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb075039c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e206f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d2066032c1948083fc1fa0c18083fc1fa0e18083fc1fa0f18003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0ef06f82fffc1ee0ef06fff83ec1be0bfff07d83bc17ffe0fb077837ffc1f60f705fff83ec1ee0df8083fc1be0bf8083fc1de0bf8083fc1de0df8003f41f40f407603701790007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd06e82f40fb0107e83b417bfa0fb06e82f7f41f60ed05efe83ec1ea0bdff07e83ec0f7fe0fd07d82effc1fa0fb06dff83f41f60ebff07e83ec1e7f00f707903981ac0b603b7f83dc16e077ff07b835c0effe0f706b82dffc1ee0e705bff83dc1ce0d7ff07b83cc16ffe0f7079835fe01ea0f20720350168074,0x156a1554153e1528151214fc14e614d014ba14a4148e14781462144c14361420122810300e380c400a480a1809e809b80961090a08b3085c080507d607a707780749071a06eb06bc068c065c062c05d5057e052704d00479042303cc039d036d033e030f02e002b102820253022401f5019f01700141011200e300b4008500560000)) else (if page < 12 then (0x6082d415204101a80a7c41660a903880cc053820af054810405e029f105682a40e202d014e082ac15204101580a7c41c20a7038818404fe20e105281c40c2025e106082940c2041012f8838412a07103080578418a095030811402bbe0c104a817c082015804201008203fe07efe81f3f60fafd81ebf20f8fb83dbee076fa83d3ea074f883c3e2070f781bbd20e8f481a3c20e0f08183be0deef817bba0dcee8173b2058eb835bae056ea8353aa054e9834ba6052e7833b9e04ee683339a04ce5832b9604ae481238e0c6e3811b8a0c4e28113820c0df82fb7e03ede82f37a03cdc80e36e0b6db80db6a0b4d982cb66032d782bb5e02e,0x7b3076a072106d8068f064605fd05b4056b052204d9049004790462044c04360420040a03f403de03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x980118063c00e0013e00498183800c0013d602b004f3809c013c804981232009001393021db00d80275c02e009d400a00274609398049806260030013f0038002f80116060e0030002f580ac00bce027002f20116048c8024002e2c0876c036005d400a00174608b9804580626003000bfd07883840fa071030fe83c419607d038812f841a60cb030814c097fa0e106281f40c2045f107083140e2061022fe83c418207d0388107f41c20c103e8184083e20e106081c40c2041e106683040c204d020fe831418207d0228107c418a0c10388114083c20c5060818408a041f107082f40e206101efe838416a07d03080d7c41c20b5038818406bfa0cb05a81f4096035dd06582d40ba04b01af0831416a06102280d7c41820b5038810406bc20c105a8184082035fd07082b40fa061016e2830415a04502080b70416a0ad02080d405b960af056812c05e02dc506082ac08a041015df82d415603f01a80af0415a0ab02080b4057fa0f105481f40e2029fd07082a40fa061014f8838415207103080a78418a0a90308114053fa0c105481f4082029f706082a40ee041014f8830415207102080a7841820a90308104053be0c1054817c082029,0xdc80da60d840d620d400d1e0cfc0cda0cb80ca30c810c5f0c3d0c280c060be40bc20ba00b7e0b5c0b3a0b180af60ae10abf0a9d0a880a660a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 15 then (if page < 14 then (0x6b02d80ac036d405b015006d9c0b602700db3016c04c01b6402d8090036b602180db0016c04001b7802b80e002ee0057018005dac0ae02b00bb5015c0540176702b809c02ecc057013005d900ae02400bab808602ec0057010005d6c0ae01b00bbc01580700167002b00c002cd60560158059a80ac02a00b33815804e0166602b009802cc80560120059800ac02000b2d81580360165702b005c02cf005401c0051c00a803000a3581500560146a02a00a8028ce0540138051980a802600a32015004801454010c051800a802000a2d81500360145702a005c028ac05400b0051e0070011f0028c0c1c0060011eb01580479c04e011e4028c09190048011d1810ed806c023ac05180b2a0050023f004c01c0031c009803000635813005600c6a02600a8018ce04c01380319809802600632013004800c4c010c031800980200062d813003600c57026005c018ac04c00b00315009801400628c130018,0xae30ab40a850a560a2709f809d609a709780949091a08eb08bc088d085e083c080d07de07af07800751072206f306c4069506660637060805d905aa057b054c051d04ee04bf049d046e043f041003e103bf039d037b03590337031502f302de02bc029a02780249021a01eb01bc018d015e012f010d00de00af0080005100220000) else (0x4f00f803e7803c00f7803c00f1a00d9a02d006cd0068016d0068016900480169004801e3802400f3802400f7004801e2803400b1401200594012005a802400b4602387003c28016180163002cc00b6005e2c703e046efc9c63bc48611bf45e7b4c593f007001c00c1e00d6038015b801ac06002b7803500e0054e006a01800a9ac0d402b0153c019c0700277003380c004ed6067015809da80ce02a013bc01980700267003300c004cd60660158099a80cc02a01333819804e0267803200e0048e00640180091ac0c802b01235019005402467032009c048cc0640130091e0070021f00180087ac056021e7013808790048021f803000e0040e00600180081ac0c002b01035018005402067030009c040cc0600130081900c00240103c016c07001b7002d80c0036,0x93f091e08fd08dd08c808a70886086608460826080507e507c607a50784076407450730071b070606f206df06cd06bc06a4068c0674065c0644062c05fd05ce059f05700541051204e304b404850456042703f803c9039a036b033c030d02de02af02800251022f020d01eb01c901a701780149011a00eb00bc008d005e002f0000)) else (if page < 16 then (0x1dc0e6033ee073029eb02580af781ac057b40d602bda06b025fb03681afb819c08fdc0de067da065022ed0348197cc0e7d606be5032f3035dd02d814ef81740b74c087ec07602bec06602bf407602be2041018f101880a6080c4053c406202d82031016e202d014f101880be080c405f880bc053880bc05b5808e7011e102080870808403b0404201dc202100fc1010807ef80fc03f7c03e00fbe01f00bfe01f00bed816eec0773e01f9d00edb00ff601fb601dec03bf00ed3009dc02762031a1010e202184013080371007c200ff004f80363c01f3c05e00f,0x6c506a4068306620641062005ff05de05bd059c057b055a05450530051b050704e604c504b1049004700450042f040e03ed03cc03ab038b036a03490329030902f602e302c202a10280025f023e021d01fc01db01bb01a60191017c016701530140012c0119010700f300e100cc00b700a40091007e006b00580047003600210000) else (if page < 17 then (0xe105082770414209da104e82678414209fc1050827e8413e099df04f825f7417a09dbd04e82567412a08dda05d02781380920456d82ef6c1177608bdb049ed827eec13f3e08b9f049ed8276ec13b3a08b9d049cf82774c1276609397049ca824f401600a00470230111a20b1d1050d882874411b6208da1046e8823ec411f4208f8f046e782bc11f9e08f043d7823c10f3e08f043e682b411b9a09d046d6827411b5a08d042e5822eac1171e08b8d045e3829c10f8e097043d3825c10f8e08f043d3823c10f2e08f043d1821e4c10f16087a3042c982162c10b0e085,0x6e006be069c067a06580636061405f205d005ae058c0543052e0519050404ef04da04c504b0049b04860471045c04470432041d040803f303de03950380036b03560341032c0317030202ed02d802c302a1027f025d023b021901f701d501b3019e01890174015f013d011b00f900d700b50093007e00690054003f002a00150000) else (0x5f02e014607903b815e000f1076034016007903480a6e01600a304c80a2f00f804001f40f206802c00d4053ee0f3069fa83cc167ea0f3069fb83d41e7de0eb055f783ac197da0eb055fb839c18fde0e7063fb83bc1cfd20e7063fb83a41cfde0e9073f2831414bea0e5052fa839418bda0e5052f6839418bea0ed072f4839414bd20e5062fa83a41cbda0e9072f9828fcc1d7e60e7eb073f2828fcc1cbd60e5e7072ed834c197e20e1068f88344193c20d1064f0834419ba20cd064f0834419fa20cf064e8833c19b760b3055df82ec1577a0bb055df82f4177e20c1058f882c4153820b1054f882c415b820b1056d882b4153e20b1057e082c415f620af054d882bc15b560a3a7051d2828f841820a1e1050826704142099,0x8c3087a081607da076907470725070306e106bf069d067b06590637061505f305d105af058d056b05490527050504e304c1049f047d045b04460431041c040703f203dd03c803b30391036f034d032b030902e702c502a30281025f023d021b01f901d701b501930171014f012d010b00e900c700a50090007b0066004400220000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x3fc1820bc05c02c0140040d00580280116088980499a082700b803c010007402800ce806a832418c0a604b022010e0480037403541a00c906302200917905a01d00700350190090029fa0e106082e016a0b00207e83c41da0b40528288108024f807002000f207603401840bc05802800e00411e08702700bb041680a904e026412c08804200600294e064831c13008703701840ae05000c003b2415a098030817403a018fd07083601a00c10300176f00f804001e40ec05802a80e006bca0c905682a414c08801445c0e406a0330190084022ff07e83741aa0c105f827012408afd06e835417409e04e0248115c20c904c825812808800c7403601aa0cd0648220091900c005a012007c03801900c004802000e8052c41520400175381fa0e806e03401920c4050026011008703701400900180077682d014a0a204200b4049700b405002701320960440210030014d906482a013205d01400769c0fd06e03401920c7050026010e06e028006001dfa0e106082f01700b00207882e01520a604401a4051fe0fd07d83981c8087d506482e016a09904b02200317907802000e206e0340140061fe0b805b82c814c09601b780380102079020d402181080289804302100316c08604200db2010c08402470832417009904b02200317106701b80bc050027811801dd00b805482981420880146c03541820b505002641100189b02d80ec04101c00dc05e02600b7d02f81780bb05902abfc1e20ec07403401600709402a00d003801a80c0052005ff07b036c1b00d706a82580ad2c05601b007803501800b405200c8b816807401e00e0048015e20c905c02c01520a30446c02dc14009904a0220031e20c905482981480880144a015006801c00c005e029003ec035416e0b5050026412c018ff077035c1a00cf064823809d0007f83f41dc0ec06f037017607e03e7203501980c804201100480140060027403041600a905302901337007e830414608003881a00597007802000fa071034014009a0309401a007003701a80c005e02d0148023f41600ad055029011802c,0x17b617601724170c16a8162b15d51571151b14b8142113f2137512ea1294123e11cd1177112010b0104d0ff70fa10f0a0edb0e0f0db90d3c0ce60c410beb0b950b4c0ae90a850a2f09f309c409950966093708e1087d082707c40753070a06b4065005ed057c052504cf0479042303bf035c02f9027b01ff01a9014500d400560000) else (0x1e00e004001c40d806102c015c09e0300178083f41b40c105e827812408ae406a033019008402901100480140090025e01f008003c81a00c205701c00de000fd078834015a07903480a7f41ba06102eeb832416e0a905002640316007002000fa06102c01340416e0a403b01b80d5058028c0fc07103781b40d006602f81600a002eb805181e40e2069b0038010006102f01700b12c05601b006a03001680a80196f8b2609e04e00780392902800c004000e0060023f41e20ed0430210099680a803a01a007803801a80c005202400a00235810c08402b57021810802ef004302100e19c086042013b8010c0840305c01e008003881b00d605001800af801a8080030816c0b005702a814008802000a7f83d01d80dc06082f015007c0147f83601ae0d206302580adfa0f807883701a80d006683041780b404601f00e804ce006a02000fa06102c01540a004401a80800295406a01f40f206102c0154088014f007683a81c80cc0565e01f008003c81a00b005702080dfa0170048016000fd07d03b01b807c03c81d406b520a704c021c06c018e806a832418c08d0440123a01aa0d006482e01600a9044021c0900289683c010007103701b00a0030c9058028013008e0440130058018f006002000e206802781040700370178027f419a0bc05802b414802c98047821c05c0189603b015807c03901c00d4066032013008403c01800b40480220067c035010007903b01d00d005c02c0154088014e706482e01600a9044021c051a80b404e0254108014cf064829812c088043801b5010c08402a66021810804ca981c80d40660320108045fa0f807a03c01c00dc06002b41560a504001f3fc1e20be05802bc1520870177e83e01e80f007603801b80c005e02000f9a00cd05682a414008e0445c029c0f006702000e206e02e813c09a046004f0035010007403081700b00550280110040014c9063821c0ac04efd06a834019a0c904601b40bb4105a01d007803801a80900299a0c905802b414008e044600218108040ac0430210059d00d806803241700b0054822010e0480144001fe0fd06d03041700b505802801380920457f83681820bf04e02481152e05701b808203701800bc04c00e,0x193918a2184c17c3175216ee16bf16691605152c14f01499143513e91392134912b212831254122511f611c7115610bf104f0ff90f480eb10e400df70d860d5a0ce90ca00c4a0bc00b5c0aec0a620a0c09d008f7086007fd07b4075e072f070006a9061205af052504cf043703a003640301029d0247021801e9015f00c700710000)) else (if page < 21 then (0x10007f83841b80db06c0340141fe0da05f82e815e09c049022a500a803400e006a02d0148022980cc03601700b605002781340197b03901a80cc064021008b701820ad05002741292c05601b007803501800b4018005ec06e03341940c40265c01e008003881b00d0050020ff83f41f60e106f827012408aff06782f81600af053023805dc00d604001d80c205e02c015c0a0046010005a800c004001f408203801a80c0041b40af05682ac13c09c049022a000c105a82c015a0a90500103fc1e20e807082c015e070bc03e00fa07903b01a00b00389702b80e204f01f00bc04d2e05701b807c03b01800bc05a00eff07e836c1ae0d50657403601920c60620122000e106f03701b0060f107083781b00c103071707903a81cc072035019a880d506481900a80480228108009800a8040010407803801b80c005e02901200226a0c005602a010004101e00e005e02d0148090011920c6057829812c0870036783341600a004e8238111928c420ba01d68032418c0c404401e40e2069dc06682f014009d04a4001fe0e106e034013e0608003f41f40ec06e02d40f90007f83841b80d80678182f00f804001e40d005802a80d40537807c02000f206802c0154070035cd06202901280880428012e00f004001c40d606802800c3601aa0b8050026411008500c7002f81600aa05302380c002edc06082b414009d04a0072d010807402200f007002400a0030013901a80cc06402d010807402200f007002400ac105881c0051da0e805f02c015e0ad054829810e02e0147f83f41e20ee06802c015a070ff07082f814009f04c821c03d79060020008203e01e00e0061d00d806b833c19208802454829414408604200d404bc80b4056029414408401a80b6d811a08602600dbe01d20c805401a7681820ba0508248115fe0f107603a01a00b003c81a40536007f837c19e08003081600a0020d505c02801320960440062f00ff07b835c10007903401600714e06701c40bc050027811805f4e06701c40bc050027811805e00ef005702000e206e036014009e03e01800bc04d2907c01e40ec06802c01540700359483e00f207603a01a00b0038,0x1891182d17ca176616f5169e165515e4159b153714d4147113da1369130612a2124c11e81191112010d7108e10440ffb0fa20f310e9a0df50d9f0d490d170cb40c6b0c140bbd0b660af50a840a2e09ca0967090408ae0832079c076d06e30680061d05b90563050d04aa046e043203e90379030802b2024101dd016c00d500640000) else (0xb2457d04c006327189417403ac9862305d00eb24187c17403ad8a0da06b01680adbb8d8a0da02d6ec36183680b5b1c1b405addc6c506b015b4f833809da78cea0c802469c33983200919dc190048e046ed07001837783800c1bb8d8fbb0d8bb18d3fb10d3bb08d37a78cefa70ceba68ce7930c4b928c47920c43888bf7880bf3878bef840bd37e0ba37d8b9f690afb2608bb0207c3f00ee78c1b2ec833dc405ab5a010c0840030012758400101fe0fd070836c1a00a00307f83841b80cf0608182000ff070837019e0a00306a02d0138095042015406bd80c105a82c015a0a904600b2e00f004001c40d805002780c005f0006d030417c0bc05d02c012408a0205001fe0c005f82dc08203c01c00c00414102800c004000e0060023fc1ec0b805b829812c03f01b4001fe0f1076033c160070a281080440120050018009e20c905c02a414c028bc830010004101e00e00600208003fc1fa0f407602ec15a07c9602b00fa04d01e00c005a0249602b00d804d02080d406002d01250018008002080e006a02d0107202d01500a5051021006a029ff078830416e0990204001fa0fa07a03c41780ad03e7f83b816e0b005782a411c02e8003fc1e20e106e036c1b00a0,0xe0c0dda0da80d760d440d050cd30ca10c7c0c4a0c250bf30bc10b9c0b6a0b450b2d0b150afd0ae50acd0ab50a9d0a850a6d0a550a3d0a250a0d09f509dd09c509ad0995097d0965094e09370920090908ca08a5084f080607af075906f6068506070589053204cf0478042103d80374031002ac023b01d70174012b00c700640000))) else (if page < 24 then (if page < 23 then (0x9f81c80d406603201080452b03901a80cc064021008a4e07203501980c80420115ec0b403a00f007002400ab7816807401e00e00480156d02d00e803c01c009002abe05a01d00780380120055740b403a00f007002400aa9816807401e00e00480154702d00e803c01c009002a7e05a01d00780380120054f40b403a00f007002400a99816807401e00e00480152b02d00e803c01c009002a4e05a01d007803801200546013008402c011007002400d00500180091004802100a0044018009002801200600249c084022009002800c004bc83c80f407603a01cc0a4032b883a80f406e03601ac09402ab083680f405e02e016c0a404aa082e80f403e01e00ec06402a840280110060024010005001c00c0040016e2050018008001c00c0044d40a0030010003801800896814006002000700300116102800c004000e0060022f2050018008001c00c0044a410c046013005801c008003dc41080440120050018008002cd41080440120050018008002cb41080440120050018008002ca41080440120050018008002d841080440120050018008002d3c1080440120050018008002de41080440120050018008002d541080440120050018008002d041080440120050018008002c3220483400a1dc0e341780b801e00e22e10cc1b0058cf06220a405000900419e0c4c1480249d44c107a01d312047023011000e0060022d4047023001c00cb28092045021810801200500180095f012408a009002ac915a4124012b2408a04302100140060025680450210014004e860f203970307503981c806a0330193a11c5c1d40e6035019ba11c0c1d40e40350193a11c0c1cc0e403301931d189416c036bcc5d105400a2e8169414409e011007af416fc144022bcc5bd051008ae8169c144022b785a704f007ad315f413801c,0x14b4145d140613af1358130112aa125311fc11a5114e10f710a010490ff20f9b0f110e870e300dcc0d680d040ca00c160bbf0b680b110aba0a6309ff099b093708d3086f080b07a7074306df067b064905fe05cc05810550051e04c60488041503d603a4034b030c02e7028e024201f601aa0178014600fa00c80096006400320000) else (0x1ac0ce06382b008e02cb803c010007d03881a00a002dd7064829811c08701b0063041720b701400636817a0ba04f024811a08ae805c02dc1600a9044021c051700b00548298110035014009400b7107201d00d8068032811006a0059602b00e206c01e00d405a0290064b81900ae038813c09003e0134b01900ac036013409003c01a80c0053b80bc050027412808c9702b80dc04f01f00dc06002f014cb015807d03880f006002d0120033e01ea0f00748398150068f807803901b00d006483101500880340123601820b5050026411008500c4a015006801c00dc060029003d3819c06e02801180172805401a0070030014808e8c0d706481980ac048023810800d4e06701b80a0046021803b5c1920b8050026411008700c6b832415e0a904c821f5c1920b70530238110087d7063029813e088043801bf41e80db06c035c1aa0c402a6222de8288045b00d706783241880880247e830417c0b805802800814c07e83741aa0cc036014009a0440066c02e016e0a004c822010e0188003041780b705802800812e07003441920ae038818007c02f0136c035419a0c90630220091ae0c906082dc13208800c6082d415a0a90530220051e40ee07203501900ae04201100480140060025c41f008003c81d00d005801c4b815c08604201c409e03e0134001fe0e106e035c132060bc03e010007903401600aa04101ad0018008002080f006e0300105a026810807402200f004801a00a0035301fa0e106e81b00a004d0220033f41d80b505802b415208c01658010006102c015c0aa0500278134041fa0e106e82e813c0920457703901bc0d4064021008802400a0030013041460990144b8210030017a704200a004f520a7042009fc41d2069990448123f41da06dbb81c80d406603201080456f03901a80cc064021008ada07203501980c804201157c0e406a0330190084022ae81c80d406603201080454b03901a80cc064021008a8e07203501980c80420115140e406a0330190084022,0x16c91680161c15c6158a153414d1146113f0137f131b129d125411e31172111c1092102f0fcb0f810f2a0eb90e620dff0db60d600d0a0ca70c750c1f0bc90b4b0ae80a910a1309bd09670911087b081707b3075c06eb0687060b059a053704b9046303da03ab037c034d031e02fc02da02b80261020a01b3015c010500ae00570000)) else (if page < 25 then (0x1fa0f106082e015a0a00207b03781ae0d2053821c0adda0e806802c015a0a9053028011c0880147e83c41d00e105802b40e1ac0c605b029813c098049023811008700b001a000ff06082f015e0a00204001fe0da06082f01600a004e0248114040e2e70307503980e406a0330192000ff07883a01a00b0037813c05f6407203501980c804201d00d80660220094001fe0c105b82a4140040ff07e83d81c20de06e83041600a004902280fc040cc064831c0ae04c023c001b40c105c02c014009e04a8248114040bc03e010007903981600ae03801adc01e008003881b00d605002780c3a01820b80548290110028ee06d834019e0c6047013bb01b60d0066831011804c9704b015c0ac03701b007c03c01800bc05a02ae060e607201c80d40660327f83f41c20df068030417a0920450183fc1fa0e106f83741740920457483200e20690246ee06402e809003a00e6f83200c205f0247e838419a0c40568133401600a7050023010f5a01140290050026000f107703b01d0070cea0da0640168091fe0ee06882dc15e0870175801c008003e81e40c20550280082e01600a905302200e206901cff83c41d00cf06081c28008002080f807003501800766c0b603b015c07c03801b80bc00fe00c105881c00594c07083741980c9062821810807102800b75c1920b7057822010fec0de06c035c1920b7043815b8a055026f482d01580a80528288049a80c5057013408a02ee406402d01580a505102100912c06402f4158071026812006a0299602b00e204d01e00c005a024b803c00e206b034014006002f016ec030416e0b104c821c031f00f004001e40e807103601a00ae05001c00c3e01e00e906282a014e068d506482c4148099042d1819208702b012008e042013d3019806c035814009e04d02200336016e0a9050026410e018e106802c015a09d0470223541920a404c8230110085a603300e205c028013408802d9a02d00e803c01c00d405a014002fe83b01c20d0066831011804cf006a02d013809504201c3b01780b0056822c059e00c906381c009e047b803c0100071034014009a02d,0x181517bf176916df168915f2159b151014aa143913af135812b4126b11e0116f10fe10a810520ffc0f640f0b0e8e0e2b0def0da30d670d1e0cd50c960c4c0c0d0bb70b460ae30a9a0a3609c5098908fe08b50852082f07d90790072d06bc065805e7059104fa04a4045b03f70386033002da0284022001af014c00f600ad00640000) else (if page < 26 then (0x1e20ef06002a00fc031f00600104063e00c906001040636808403c815408803c01c00d404800c0040016680b705a01dc07803801b80d4048014ff07e83d81dc0de05f01fad415a0a905302641100288003fc1f40f606f02bc0fde00e806c0340192088038012008a0058003f41f40f307603701aa0bcb003c01c008003801600ae04f0107b03cc1bc0d706a832418c056b003fc1e00ef07002bc10007002c015c041e00e905481e40e0069da05d02841320920457f82c015e0aa053023805de00c704381c008f40060020008203b01c00dc06bfe0bb05802bc15a0a604700bbf41e20e806803341600810386a03140a8045002e282d01580a50510093841ae09904a022010e0188003f41e80ec06e02ec0f9d00b705802a41480880146b833c16e0a9044021ef00f807a82000f206802c010406b9a0c906282180a94e06701b80d605e027813408d26053019806c02e013801bd81bc0d706a831812c056fd07883b81a00b003c81a4053fa0f10770324152070f807403801ac0d0064831813008802c012380180098010d930640123c41b00c906202a41100489a02d00f205501e00e006a024002f0307801c3441880a404a0216980cc02e014009a04a022003ffc1e00db066831810e0700276f036c19e0cd063023809d5606b01d80b0057027811806e01faa03500b805802a8148088035cc05e829411a08ae005102100c004201100480095606b01d80b0057021805ac00e004001840b00570278083741a80b404a8248108014d405e829412a09200a7f83c41c20d806782800c10007883ac1a00b003c81a405341038813c06002f0100030011f00c003c81a00c205702080f806e030a003000f206102080f8070030ff07e83ec13c09c049022b141680a8052828806a029d706a8280132094044021c031a20b805a027013209604200d4030005e806b83401920c40440123480e406a03301900b405602981080440128003f41f40ec06a82f00f97807c02000f207402c015c070037,0x16b9167016411605156e14f0149a144413ed1370130c129b123811ad1164111b10c5108910250fc20f5f0f230eda0e840e2d0dd70d8e0d1d0ce10c7d0c260bd00b6d0b240a9a0a6b0a4609f0097f095a091e08ba085708010790072c06f0068d063605d2057c053304dd047904150398033402de0288022501a8015200c800710000) else (0xb803f41da0cd04001c40d00500187b03b81ce0c9054821e000fd07a03b01b80da05a827812408a03e568064831c11404f023802bf41e20e80708334160070c002000180097807c03c018007903401840ae04001c00df380dc05e028013c08c0300100038018008fd07883b01d00e105801c3d81bc0d706a832412c08702b7a03701ae0d506202500a9fe0eb05f02c015e0ad04700bbe01d00e006b033c1920c604c02200b0048b1043021005c02c8003f41c20de06c034018a0a30507f835c146099043021007e036ad05181e40e2069fd070837418a0a3df051f603701a00ca046021810804c9482100aa04d01a8090018008002ee83601aa0c5050026412c08800c7e836817a0ad04f024811528054028c0d003801780b6e00f0060828c100068027c001fa0fa076037013a09503e7083041520a304c8187601aa0b505482801320188003f41e80dc05e01f00dbfa0f1070836013a060ec05e02b41540a40164a01500a303400dc06a030014d001800a304000e006e0350180082ca828c03d2c05600f007603001780b404800ca30204d016807d03a00e006a02d0148052000fd07883a019a0b00384b015807d03600d405a0290065301fa0e106e832418a08604201c40a002d8003f41e80ec070833417807cc105181e40e2069d1064821810804e9602b007803001680a804800f9401a006e03501800bc05a0290047203501980c804f026812c08403a01100780380120057a036c1b00d506202500a941051807eca028c052009e806b833c1920990245e01f007903401600ae05501c00dc06bd00b00518220051620ad043021005d600a303c81c40d3fe0c1058028c0de02efd076036c1a00cd04601300976808403701a80cc04401e00e00480140060027602c015408c043021008203d0167f83f41c20de0680334140060dd05a025410805500a7502b81560a204500ec05ffe0fd078833c1600ad0385702b0150031fd0780300150031,0x163815c7157e14f3149a14441415138a130012aa124711f1118e110410c810570ff40fb80f7c0f670f040e930e230dcd0d760d1f0cbb0c720c1c0bc50b7c0b330acf0a5e0a3909c809b3094208eb088707fc0798075c072006bc064b059b0545052204f004a7042903ed03b10375032c02c9023301c30160011700c1006b003c0000))))) else (if page < 32 then (if page < 29 then (if page < 28 then (0x1a00c10580288132092047023011569c1500a202d00e805002200f7603541a00cd06502300995f011788cafa0ba05402880b403a0140078039a7cb7857d02d0078039d00b805b82d41600a9051024811408801474035415009902601200514a06783340d404e026012c08400aa0030008203e01c00d405a0208003fc1fa0f606f02f813c09c04902280fd0007f83f41820b705a8103fc1fa0c105b82d41600a08003fc1820bc05b82c0152040a703380c205b028013c09a0460077e83841820b80568102e00f004001c40dc06c0345002000fd06082e016a0b0050020008203c01c00c00414e06701b80bc05b028013c09a046fd078830416a0a90500102c008003081780b80580280106e00f004001c40dc05002680c005b0007f83c41d80e806782c3c81dc0e406a03201680ae04201d008803c01c009002a500a8034010406e029003ff83c41c20d704c8182500a803901a80d0066032010807003701800a40440120050013841aa0b505482640314f05601b0078030016809001926042019806c028013808800d0006082f01700b70578283f41c20d806683040c10007f83041700af0500102c014606d01e80d61810800b8b02dc13203600f006002e0068003841aa0cd04c8182000ff070835c1920a00305801c007903081700b0050020eee2be836814409e04e024811405a01100780380120055bc2be836c03c01cc9457d05d028807402200f0072e71697da0fdf106c032418c0a90440122c915f41c20d505c026412c08800c6b829813208e044021c08e0069402a008203701780a40480088003041780b505802640816007002000c205c02c00c6500a803c81a006a03001480174019e0ca06302380c205f02bde415006801c00dc060029003ff83f41820bc05c02dc1600a0fd06c03541a40c404a0153fc1fa0c105e02c015e0a00207803a01b00c606201c0091e00a9053821c0e004101fd6806302dc15e0990450220014006f007002040fa079ff07983841b00d706902580adfe0f306f03601ae0d204b015bc01c00ce04001c40dc06803081780b0050027811bc01c008003881b80d006102f01600a000f,0x185d17ed1787173117191699164d15c3156d14fc1498140d13b6136012fc128b124211eb113910c81072100e0f9d0f460e960e3f0df60d2a0ce10c7d0c190bc20b790b220ae60ac40a600a1609bf095b08a70868080207ea07d4077e070b06a8064405ed0596053204cf046b040803b2034f02f902a3023001f40191012e008a0000) else (0x4001fe0fd07083401680ae04c822010e08402b00d405c018ff07e83c41d00e105a02c015e0a9044021c1080610147f83b81c00c005802bc14c08e04001840b0057028013c08203801800300119c0b6057013808203fddc57d0b005001c00c0051027813808003081600a004202080e006002201063025811c08804382100500270034d016804101d80e006e0350120052bc15a0ab050826412408a02dc001fa0fa07603700f804101e80d7fc1fa0fb07c03d41a80c505a01d3fc1fa0fb07c03d41c80d405a01d3f41d80e807283541880ad0548193fc1dc0e8073835c18c0a9043fe83541780a004e82641198c0af0548258110087c005602000e204d02080e006a02d0100017e01c008003c81a00c205802a814009a04101af702f81600af054823810e02eba05b02d016608701b80d7f41e20ed060026010004101c00d40400180060017901680ac0528288108035002fe83c81e20ed073028b8010006102c015c0a004f01800bc04000c0047f83b81ae0d0067821c09dfe0f306b835418c09904b015b7715f414405a02100e804401e00e56809403a01700b0054829014409204502200d00380180090015a80c806282b41520a502274035c1aa0cd064828812408a043fe83d41d40e605a828b5c1aa0c905782b41520a204c8248115d00d806b83541920a20508248114048e406a033018a055002ff83c81e20ef072028b681ac0d406982480ae0558003f41e20ec07203701a00bc05802880f8070ff07b83a81c80b70517f83f41f60e6072028b6819c0cc065822809e04dea06d033019608a02d813777164c14404201173035819c0c704302100af920a204902281139d8c9a042ce864b021672324810b27810ba81b40ce0658228095e40da06b034c124052e406a032018a0840227903a81cc0e405151024811408604275036819c0cc065822b901a80cc0628210089cc0d6067032018e046e606b033818e0860237403581a00a204381580a804e024568094038019e0c905b826412c08703000e00520240045602a00d806801e00e005a0290120030011ec0de06b835418c0a704b021c0ad9341ac056e805c02c015e0a9051024811408701454829c10e0360177403541a00c904c822010a048,0x1957189817e716f516ac15b7154714d6147314021392132212b2124f11f911b01126108f102c0fd60f320ecf0e860def0d990d360cc30bf50b9f0b2f0ae60a6909ec09a3095a0904086c082307da0784072e06ef0699065d0638061305ee05d6058d054404fb04bf0483043a03f103a8035f02ef023b01b10141011c009f00630000)) else (if page < 30 then (0x3fc1fa0f807883b01b80d406683041780b8058028010e07c03c81d00d006102c014009804101ac001fe0fd07603541780a004f026411808703e7f83f41f60d505e028013c0990490230115d00d006082fc1600ad054826410e08401a80a0030005da05d02b014409e049022810802c0025602a00d806802080e006a02d0148030011f00d406602a010e08003c81a00b004c02080e006b6007f83f41f60c104e026410e08003081600a00209702b80e204f02080dc05e0298003fc1fa0f107783b01aa0bc050026410e07cb8050026412608800c4a41cc07603701a00ce04601b80a75016809c04a821006a0059a02d00f207301e00e006e0350127f83f41f60f107483241452c05601ac09a03501800bc05bb00a205002641140880430210031b00a004c824c1100188003fc1fa0f107683981b80d505e028810e07cff07e83741aa0c105f821ffc1fa0fb06a82f015a0a004f026412408afd06a82f015a0a004e8266980cc030816c0a60500268110019b18c9a042f805b02b81580a804001e40d005802a80e006a0290047f83f41ae0d506502f81740a004c821c031ac0b605601e40ee02cea067033019608a0278137fc1ae0d105f027c10f2c05601c409a03c01a80c005a02900670035010007403081700b0055028011006a020002c001fe0fd07883bc1d80e406e035414407cbc03e0100079039816007003701aff83c41820b0054826010e02e00c70307503901520a704381a80cc0648003f41f40f8076033418007c03c81a00c205802801040700350187602c015a0a404580b3f41e20c0054028c10006803080e006a0300148082000ff07d03b81ae0be03f7e83c41da0c0043021010004d01c00d4052020b003fc1be0d704001840b00500107e83b01a00cd06202740997905402100f206802200d40520140040016f41700b5050026412c08801a8062c00fd06e83340f206102c01400830007e83e81f00ec06682f00f807903401840b005002080d68210007e83e81f00ec06a81f00f206803081600a004101afe83c41da0c0043820009804101c00d40416007e83741aa08003081600a004d0107c03dc1e40e606b02d80f3fe0df067017c0ac04ed506802e01600a004c823011008700c7f83f41f40f1072035419a0b005101f00e1ae0d505c028013208700c5e01f008003c81a00b003d01c00d404b4006002d815c0ac04001040700350180083e018007903401840ae04101b80c005f800ac04001b008203801a80b4040005ff06f035c1920b704c821c0ad2908003f41f00ec06e030010007c03c81a00b004101c00d4060020b0038015809904381e40c205802b014009e04d02080b0030004c005402000d004101c00d405a0290100022c20f806002a0100079034016008203801a80a4040008ff07e83c81e20e806802c0144070,0x1fee1ebb1e231d991ce81c6b1be11b3d1a981a34199c195318e2188c181b17c5176116f116a8161015ba153014da146914441393130912c0126a122111a310ff107410030f930f200e470dfe0d5a0d030c6c0bfb0ba50b1a0aaa0a39097a08bb083107b3075d07140697060d05b7053904ae043103b40351027801ac012200700000) else (if page < 31 then (0x7f82fc10c08402080fe800ff060028c13208003c81dc07e03801a80c00414107f83f41d80b005181c80d40660320140084030016008002400a004001218108013f606f03601ae09302b7030b803fc1fa0f006a832415209804382000ee07203881a00cc0640280134060018ec06e035419a0c90568133fc1980c605802a413208703881bc09804101fff83301600a9047021c0de04c02080fc06fd807c03901b40d40660320130058005ec06e035419a0c90460133b81bc0cf064831810e04eb004001fe0ee073835c17c08003f01840b00500104d01f00c105a02a4138099043821010007903401600aa03c01c00d40300059483fc1fa0f4078035418209904381f00f207103401840b0050020d801fa0dd06a81e40c20580280106680b403b80fc07803801b80d4048014afa1780a003fc1fa0f8078030015a0a904381e40e0068030816008404101c00d4044018bc03e01e00c105c021c10007903801a00b004101a8063fc1fa0f807a03c01d00dc06002b415208704001f00e006902080fc06e0289702b80da06b01f00c005e00e9b02d81520a704201d807c03801b80cba01aa0b7054826410e02800c4d016807703a00fc07003701a809002941042011006a02d00a002000b7807c035816c08003c81a00b0041009db02b80e406a033019008404101f80480140060025b02b808203f011ff82dc15209904381dc07ffe0ee05802bc15208e04380fc05d4007f830016c0ac054821c10006f02080fc0700350180083fc1600af05302380de03f0177f83f41f00f407803b01b80c005e02000f96007001e40c205802a814008404101f80e804401c009002800c004b005001fe0fd07c03b01b80d406683041700b0056826410e08003e01d00c205802801040700350187a82d01580a5051021006a02dbc03e01ac0b605602000f206802c01040596007f83f41e80dc06a830415a09904382000f806102c01400417007f83f41f00f4078035418209e04c821c0f807903b81c80e206803201840b005002080d4009fe0fd07d830417a09e049022bfc1fa0ec06a830415a09e04c821c0f96007f83f41d80d506082b413208704001f00c20580280082f00f806b02d815008003c81a00b00410145b01c80d4066032010806c00a0030012b00e406a03301900580060027e835419a0bc0500274133aa0b7054828013208700c5c01e008003881a00a004f017fc02d010007903401600aa03c01c00d4052005f005602000e206c034014007802d0120033fc1dc0c105802a413008e04380b80312c05601ac0780300168090019c0c1fe0fd07d81c80d40660324001fa0f407603541a60bc04a81f3fc1fa0f4078035418209904381f00e00400167f83f41e80d506082b413208703e0103541820b704c821c031fe0fd07603541820b0056826410e07c0207802a0100071034014009a03801a80b4052008bc03e01ac0d405b02000f20680308150071ae0c9050026412808700c4001fe0fd07603541780ad050027813208703e7f83f41f60f107482a414540040010407803801b80c005e020,0x22cb228221dd20ea20c8207f1f701f1a1e831df91d7c1d261cd01c2b1b381a5f19ee1970185417a216b0164c15ce156b14ed1489140b1367132b12d5126511a6114310b90fe00e9f0e3c0db10ce50bb10b4e0ad10a120987090a08a7085107fb07970700067605f90595052f04be042703aa036102d7024001b5015f00c700710000) else (0x16007003580f206102c01580aa05002080fc07401c0090018009dc0de06b833c1920870276b02d80f2077021de01f00d605b02000f207203501a00cc06402c010400c004bc83fc1e00c005b02b015208703c81c40d0061028010406a0300106b01c80d406603201580840060025481ea0f303901680ac053021004ac983681740a204f0270084022c9859305d028813c09c0117f83f41f00f006082b014408804382100f807903401840b0055028010406a03001400800300060025001fe0c105f82b0144092045021010004101c00d40600200027802100e0004980420060009fa0f107703b01c20b00385e01f00d606a02d810007903401600a804101aea02d815c05402080fe5c0ae02080ec06002f016809801dfe0f707903a81c80d70515801fe0fd06e032413207903081700b0050020fa03701aa0c904c82140a9c80d4066032016808402f01680ac04401e00e004801580080028013408203801a80b404000e0046b033016c07903b81330015c079037018408203e01c00c005e0260076b02d815007903b80a3fc1fa0c105e02dc1600a90504001fa0fa07c03c01aa0bc03e01e40e206803081600a004101aff83f41820b805b82b4141fa0f106e034019a0c40460132f00f806a02d810007903401600ae04101afe835418209d04c8216e00ff07803bc100071034014009c030ff06b830413e099047540214050006ff07e83c81e20ef06802c01520a20387702f815e0ad053023805df40f607a03cc1b40d205b827813809204501ca000ff07d03b81d40e405f02dc14407ed506482dc14009904280635c1aa0a004f826410a018b884001f40f807002f813008003f01e40d006102c01400700370100063e016c08003c81cc0b003701a809802dfa0ec06d833c19a08c0266701c80d406603201380840060025d02d813c09c04280d800dfe0fd07c033c1820bd05b826411c08504001f80f207103401600a00380187802140e00068003fc1f40f806f033c17c0b704001f80f207103401600a00380185930540288051f00f507203501a60b403a7802b8100071034014009e03e017809b4f16f41740a202100e80459d8bce0ba02100eb5c1700a004c82501100188003fc1fa0f6077037818209c04281fa6c0ff06a830417e0bd05b026411007602b80e006e02600c6a02b80f207501a80bbf41e20c105a8264081f00f507383901a80b403a7c03d41c80d405a02cc0e92803781a007e03801a80bc05a0290047c03801a80c805c02801320940440160031fe0fd07a03b01aa0c1054826410c08403e00b0031c20c90580264116088,0x1d711ca51c4f1c131b541a7b1a0b199a193418db179b16cf16a01671161b1583153a14c9147313db138512d5124b1202116b112210bf0ff30f9d0f3a0eaf0e660de80d9f0d700cf30c9d0c060b880b320adc09f60979092308b3085d076b073c0663063105db055e050504c6047003f2033302ea02a1024b01f5017700ed00490000)))) else (if page < 34 then (if page < 33 then (0xf805402000f206802c015c082037014801e520f804001e40d005802b810406ffe0e006f81800be04fddc57d0a70338144057028013c08c04201780b4056027011007803800efd06f835c1aa0c4050026410a05400c70037c1b40d606702780ae04fff07e83c419e09804902280fc0600200062580ac036013408203501680a69c0ce03901b80d406603201780a00460070018009fe0fd07883841b00c105002481140600204b42000ff07e83841a00ce05001b80d8060028013c09a0460220038019fe0fd07883841820a904c82481100600207e83c41da0a804c01a008203801a80a4030008002c001fa0e106a8340132060f806c030016c0b4054028013209404400e0031fa0f107683801500680300104070035014802000bfe0f107783800c004101f80dff41e20ed0700180059fe0fd07883801aa0b003e01c00c000d002ec028013e09904a022010e018fd07883841aa0990307c03d41d60d405a01d2000ff07e83c41d80df06e03401780b005482880f9fe0fd07883841b80da05682a411408703e01c00c10007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea07383981ca0e407183881c00df06f03701b60da06b83581aa0d406983481980cb0650165d00e405802b01520a6051022010803501680a2000e106a034019209904b0248110084030015406a018f1070832413208a044021810802800c7f83f41e20e407083701b40b0056822810e07c0380183d817c0b705902a413208701b5b82a414009904a022010e018a603f41c20dd035814009a044006660210098004ff07e83e01e20e106d03501900c005802b4150099045022010e08403e01c00d005501c00d4031fa0f10768380108060022010406a03000a0030010005d005f82e01600a705002741320880438210031fe0fd07c03c41c20c1054026410e07c03801a00c004c0027203501980c805a0210104074022010807002400a8003fc1fa0f407783b01c20bc050026410e07c8003fc1fa0ef076037c1b80bc03e540210050004cc056025411a08a0424001fe0fd07c03c41a80b805982c01520a6051025412408804201f00e8035014005000b36070035816c09704201e40c003e01c00dc04c0188003fc1fa0ec06e030415a0a004f025012408a03e0072000ff07e83b01b80bc04f027012408a03e56026006a02500c0017501080540024a016c0ae05602a00d003801a80a4011fe0fd07083681820bd04c821e000ff07e83bc1d80e106082f01600a004381f0081c00a20420180009fa0f10708354182099030780300100071034014009a04101c00d405a020ff07e83e01e00c0054828811008604201f00f206803081600a004402080d406002000c003000c004bc03fc1fa0f807803b01b80c004001f00f207103401600a004202080d40600220100048014006002510218108043a204302100474408a04302100b403a00f0073fc1fa0f107783b01c80a204302100f806102e8136d815c04101f802fc81d40e406b831c144087ff07d83bc14009f04c823810f9c05a027010807401e00e004800c004,0x22f0226621f521ac20c420471fe41f5a1ef61e511dc71ce11c571bb31b5c1ac51a2119be197518eb1888183f17f6175116ad14b5141e136c12ef123e11db1178110710d80fa50ef40e5d0d9f0cfc0c640bf30bc40b7b0a6109bc090a087f08360807078907260681064505ef0558041802d702a8027902160172013600e0007d0000) else (0x3901a80cc06282100aa04dff07e83c41d00c10548264108079038012008003500c7403541a00cc06482c01580a004c821c10804800c74035c1a00c904c821c091a808403a01840b005502680d4048008002ea03301900a804201e40c205802400d400ba808403a01700b0055026809002800c0040017201080480027e83e00fc07902c012406a018cf06682b41520a00470223f41f00f007081f40f20680308160082035a0030010004101e00e0013fe0fd07883841820b0054826410807d038018008203501400637715f414405f02d010807e03a0110073b81c00b0054821c0c004101f80dee016009403f41e00e005402100fa07903401600a004101afe82a010807e03c810007203500c4a01fe0fd07803041500a004201e40e006802000e006a0089403801500680300104070035002ff83f41c00b004c818008002e0167f83f41e20c105c02a410804001b00d40500189403fc1e20c1054026010806801c00d4030008ff07e8380132084030010006a02800c0016000ff07e83c41d60e80387c03c010007903a01c40d0058028013c07002fff07e83841be0c105e82481150007f83b81c20d705f01f80ef0007e83e81f00ec06e030017a08003e01e40d005802080e006a0300105c42000fd07d03e01b80c004001f00f206802c010406a0300107f83b81c20d0063026010e04e00c4001fe0fd05002600e20400188063f41c20d506483040c1fe0fd07083341820bd0500248114060ff07e83841ae0c1054826412408a04401800310007f83f41b40c105c02c014009e04e0248115fe0fd070835c18209904902280c00408003f41820be05682800813605b01d80ae04101c00dc05e007ddc57d09b02d814407602d010808203801b80d404401e00e005a000ff07e83b01b80d406803341900bc04f024811408403e01300897007f83c01de08003881a00a0030ff07e83841ba0c105802a414409904a0210031fe0fd07403841be0d006082c0152099049022810e08403000a00310007083241820b805802641240880300103001080400027f83f41f40ec06d035418209e04902280f9fe0f0070035c1a00c606002a412c08e0440210100068030014008203c01c00df3c1920b705482641100870035001c00da066032c1800ad0558278138080030013408203801b80d4061e00e006302a412c08e0440210100068030014009e04101bfc03c00f207103601a00b0055028010406a0298003fc1820bc05b8280132040f807803581a80a803c81b00d005002080d4051fe0fd07083681aa0c1058026412408c0438102500f005402100e006802080e006bf00d506002e416c0a804c8254071fa0ec070834011604cf605f02e016e09604380d804f0007f83841ae0d004c8183fc1b40c105f82b412408d0457f83f41c20dd06082c0132092045021c081fa0f107682a013006802080e006a0180044001fe0e106e035c1aa060ff07e83801600af05682640c0040,0x21562100204f1fab1f551ecb1e411daa1d7b1d181cc21c381be11b161a961a26196718f7183817c7175716c01628159e154714b0144d13e91303123711c71156110d10900ff90f610ee40e8d0e1c0d4e0c750c040b6d0a950a0a09db0951085207ef0709064b05b4055004b9042203b1034102f80295023e01db015100c700700000)) else (if page < 35 then (0x1780b003fc1f00d7064826410e08003c81a00c205f02c0140070020f8070035019808403c81a00c2058028010406a004e006a033019008403c81840b0050024010406bf00a804001e40e806802c00e006a0300148017fc1fa0f8078833418209904382100fc07c03c81a00c2058028010006a018002ff83f41f00f106a83341920c104c82100fc07c03c81200800188003fc1f40f807903b81cc0d605f02d80fc079da05d028813c09c0450218108042011002800c004ff07e83c419a0c906082f014008703e01035816c0ae02b00a404ffe0fd07c03c419a0c8060826410807c03c81a00c2058024010006a018ff07e83c41d80e806a83241600a2050026410e07c0240062680fa07b03d01e60d205b82d00e403c01c00d40480149483541a00c905c0280132087042012006a02400c00300100058003fc1e20ec0680300160070020003e9812c08003f41f40f107683981b00d506603241600ac051028011408804382100f8061028013409003501680a400bf00c005e82e416c0a801c00d7e01a80cc05402000f206803081600700350140017fc1fa0f106a83301920c1056028813208704201f00e204800c7f83f41e20c906082a413208403c81c009004001a8063fc1fa0f807883a81c80d406603241820ac054026410e08403c81b00d006102c014009004001c00d4052005cc056003400ba80cc064030417209904201e40c205802400d400b0007e83e81b80bc03e01e40ea035a603fc1fa0fa07883981aa0cc064830415809904382100f807002e014009a04802000335c1a00c9062026410e0488003f41f40f406a833015808d04502100f9fe0fd07883b01aa0d00660304158099045021c10807c03801030016808003c815408203c01a80c0048020002e002b01300800360104070035010006000bfe0fd07883a01a00c004c02000e005002080e006a030010006000b4107c02000f207402c015c070037a083e010007903b01d00b0038e806a833419209902470033818007903901b80cc06403081600ae050027813408404101a80c005e0220090030015800ac05402000d804101c00d4050020002e002000a004101c00d406002d0100038010005e406a032018a08402a8017c41800ad04001d00e204101c00d405a02000a0017201800ac04001b009004101c00d4040005ff07e83c41d00cd0640300100070028012008203801a808000bfe0fd07883b01a00c80608264108079034812008203500c0017fc1fa0f107403201800b105602000e0050026812008203801a808000bc00d406701e40c2058028013809a04101a8017801a80ae03c81840b0050026810406a02e002fc03801ac0ce06002b815007903701980c806102c014009a04101a80c0050005c806002b0100071026812008203801a808000bfe0fd07883a01a00ad03870035019007903081600a004d024010406a005ff07883201820a9043812005dfe0f1064030410804801b80a404fe20b7054826411008703480a2820e006b02b811808804001c40c2058027813009004201800b005002201000700300120030013501a00c1058029414409904a824811c08a042015406bd00d00648318110055024011400ba80cc04c01e40d806102c014006a018002ff83f41e20c1051026010807903801a40c205002400d4031e20c00548264110084034810006c028ff07e83c41d00cc064830015209904201f00f206c03081600a004802000d4050005d406603000f206c03081600a004001a8017fc1fa0f807883a01980a804c821010007c03c81b00c2058028012008003801a80a0030005ff07e8320132084024010006a02800c00175018008403a01840b004d02000d4048008002ff83f41e20d006082a013208404081e40e006903081600a004802000d4030005,0x2ab929e0293c28a5280e270f264425ac2508247e24352350229221e0211420961f211ebe1e1a1d4f1c9e1b441b151a711a0018e618901805173a16a31619154114d0146c142312fd127311dc118610e210580f8d0ec20ddd0d460caf0bb00b190ac30a2c09c9095908f607c2071106a10617055904dc03d003460220019600ff0000) else (if page < 36 then (0x1fe0fd07c03c01a00c906082a0132088043021010007903401600a004001c00d405a02900c0013f41e00d506803241820a8051026411008604202000d005001c00d406002d0148060009fe0fd07c03c01920a804c821810808003e01e40d0058028012008003801a80c0052018002d801fe0fd07a03b01c00c104c821c10007c03081600a0020b805802500ff07803801aa0c906082d815009904382000fc07903881a00c2058028012007003501800b4052004ff07e83e01e00e906082a013208704202000f807903401840b00500240100070035014806000bfe0fd06082dc132088043821008003500c0016520d706803341920a004c821c10804801a809003000c00400168812907e83d01aa0cd064826410806402a0130090024006002000b0007e83e81e80dc06d030413c09204501f3f41d80cd06082900f806d035019009802c0030012e016009403fc1e00e006b03401920c105b02a010e08003f01e40e206803081600a003801800a4048004b805802500ff07803801ac0d0064830416c0a804382000fc07903881a00c205802800e006a03001680a40096007f83b81c00d0067832410e08003081600ae0500105801fe0fd07a03b01b80c104c821c10007c03081600a0020f6074035c1aa0c9050026410e0560240063a41920a803c81a7fc1fa0f006082a0140040018ff83f41e00c10500100062029ef05d02b01560a204500aa9e0ff07e83c01820ac0540280100050027813408003501800a000bfe0fd07803041580a80500210100050027813408804001a80c00500140040017f41ac0c1054026410807e03c81dc0800350140062a80d403a01840b0055026805000b5c0a803881bc09e028f005402100f20690027f83f41f00f0064030415009904202000f807902c014009004001c00d4031fe0fd07c03c41c008403f01e40c205802800d4031fe0fd078832418009804001f808203801a80c4040018002ff83f41e20c104c02100f206903081400900350148063501800ac04202000d805402080e006a020ff07e83c41600a803f01c0090041018ca01a80a804201e40d005402080d7fc1fa0f107703401800b003801000620298003fc1fa0c8060826410804802000d4062018ff07e83e01e20e806a030011008404001e40e006102c015c0a004802000e006a02d012002000b3405a01e40aa03c01c00d405a005f806a033015008404001e40d006102c00e006a028ff07e83c41da0d406603041500a0049022810807903081600a004001a80a2500cc054021c0d004c01c00d7fc1fa0f8078835419a0a804c02100fc07c03c81a00c2058028010006a03000c5381fe0fd07883a01aa0bc04c021c0e00610280120080018ff07e83e01e20ec06a833015009804201f80f807903401840b005002000d40600188003fc1e20ec06802c01300310148062680b405602600f205501e00e006a018002ff83f41f00f106a02a013008403f01f00f206803081600a004001a80c0031fe0fd07c03c41a80cc04c02100fc07903401840b005002000d40312805402600f206801a80c0030005ff07e83e01e20d5066830013208704201f80f807903401840b0050024010406b6007f83b81c00d0067831811c08003081600ae0500107f83f41e20ed06b83541980c904c821c0fc04800c7f83f41f40f807883b01aa0c906001f80f807903401840b005002080d7fc1fa0fb07883601aa0c9044021c0910007f83c41d80d006402c0090041018ff83f41f60ec07403981aa0c405682a41440648003f41f00ec06a83201800a803e01e40d006102c014009004101a8016500d70648304150099045022010c08403400d40600189402a012408a04302100d003701a80c00532806402a00f2068024010406a005ff07e83c41d80d5066032418209904382100f80480208062000ff07e83e81d80d506803301920c1058028813208704201f0090018ff07e83c41ae0d5064830413208703e0120082018ff07e83e01e20d5064030415009904382100f807903401840b0050024010406a018f106a03241820a904c822010e08401a80a0030005,0x2e552d222c092ae32a2428bc278926f22626254d24c2241e22d0217520c320041f7a1f3e1edb1e781e221d491c4a1ba61b351aec1aa319b1190d184f179e171416971626159c150413d1136012bc11ca116610670fa80e9c0e1e0d930ca10bc90b580a5909a70903081e07a10723068c05a604f4046903f8033a025401b000a40000) else (0x326164c1fa0c105e828813c022ff07e83e01e00e807003541920c1054026410e08403c81a00c205802b814009004101a80a40310007f83f41f00f006a82f014009e04c823010e07c03c81c40d006102c0140082035ff07e83e01e00c906082a013208704202000f207003401840b004101a8063fc1fa0f8070030413208403f01e40d206102c014006a018e006b03501980b604001e40ee07403081600ae050010005000b0007f83f41cc0d4052825410e08403c81d406bbb8afa0a2030817c0b405702100e804401cff07b030416e0a904c821c06dfe0f006a83241500a004c821c0f20700348158090018ff07e83e01c009904201f80f206102c014008003500c5581d00d6068032411008703b01780ba05802b8154090045002f483601aa0d306483181720a904b0254110087024001ba016e0b005482981320880147f83f41f00f0074035c1a80c906002a4140099049021c10808003e015409003500c00169c0ce03881b40d205e02e814009e04d0077f83f41e80e406e83541920b605782b41520a20500270132092045022010e07201b80d405c018ff07a03901ba0da06a832416c0af05682a41440a004e026412408a044021c0e403701a80b8031fe0fa07a03bc1d40e6072037c1a40b205101ca6c0d805b028013209404402100ec03e01c00dc064018ff07e83e01e00d506082a413208704201f00f207103081600a004802000d40310007e83e81f00f006e03541820bd05c02d81600ae04c821c10807c03c81c40d006102c01400900350148063c015808003881b00d005001e00b4048005d405a027012a08401a8013c01a80cc04201e40e006102c00d4048008002f8035010807903801840b005502680d4048008002fc03c015008404001e40e8070034016007003501874035419e0c9044021c091fe0fd07c03c01d20d506082f015009904202040f807903a81840b005002401000700350168063fc1fa0f407603541820bd04f024811407cff07e83c01820a804c821010207c03c81a40c2058028012008003801a8063a01a00c905a02a014a0a2047822010e04801a80a7a01ca0d0066832418c0880247f83f41f00f006a83241820b605682a013c09904382000f807903401840b005001c00d406002800c5e41fa0f007682000e206802800c2680fd06082f40e803801a8090029fe0fd07c03c01aa0c906082d815009904382000f807903401840b005002400e006a03001680a00317807f83f41f00d5064830416c0a804c821c10007c03c81a00c205801c00d4050018,0x1cd21c6c1b391a2c193a187c17b11719168c1629157814c713fb134a12e711ce114310100edd0e460d940c950b3a0ab00a5a09c3091f087b082506f20668057604d2046f032f02be024d010d0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2342 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (7564+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7564 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7564 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7564 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7564 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7564 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7564 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7564 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7564 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7564 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7564 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7564 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7564 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7564 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7564 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7564 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7564 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7564 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7564 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7564 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7564 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7564 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7564 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7564 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7564 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7564 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7564 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7564 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7564 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7564 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7564 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7564 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7564 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7564 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<7564 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<7564 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<7564 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 38, refAt (2304+i.val)<7564 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2342) : refAt i<7564 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7564, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2342) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7564, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2342
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc302a482624107a09dd02848101c1aa2066f81de8386a0ca700c3049b82f641ef2107f06a082ac4201e0e19058f838a410aa085d07f7418260186093705ec836ec1102036701d88181c1266097d03338214c10c6085b0337841fc22e103ab891b81ef423920939087782e4c24860019049880ddc0392093704ed81f541ef2088102ab8030c08ba0edd07b080eac04c20277049082f6421c20a6f085782e4411fe09df05dc83abc231e093304868193410aa0867042e8194c17ba0608847fc220417260931022e83b7413b607d503de8327c036209d904558181c058603af0293813f408560be081d7c24dc075e037f04be826241c320a7b069e8347a0c0f0937044080d9c0762093304be8463207570881087782e4c00320931022e83b7423921237049c8490c06ee093704ed81f540aae07bd0061823e40c0e09df05dc8282c1d5e0933047f80eac074e038f01c980ea41f9609dd01618145c0046029904c183e6c12130d2b04be423fe17720933049b8276c1ef2055702a6815240a2e05190857808ac12420bd908c78350417ba0855042e8194c0c130ab107f882c7a0c0f124308e4848dc127200c3012d81ef421de0b93000c824c406ee01c9049b8276c0faa088102ab82714193e025100d9824cc13b2036701c683f24115608ff02a482624215e05fb88fe817ae04560d9a81bbc24dc13b607d507bc836ec0186027500e7808ec04b2025b049082f6414660225011e809040fde037704ef82ee4231e093303298372a06ef00c3012c80904047a025b049b83de41b76088104e2824cc06ce038d07e4823fc1312100f04fd829ea003312430440848dc0f7a11c9049c8030c21de0b93000c81c9c21e207d501bb80dc4113605eb0390845ec1f0a024305d68000c04d60267013a809dc187e0ea706bf847e41e76035303688032c181505eb839381f54110207bd049c82e4c1e1e0a0d074a81bdc101e081703918093c138a096d013a809dc189a01af06d9829bc215e071f014182e4408220f2d0454814760da20c01038e40dde0e4e07d50878824e4018606bd08c5845e4047e024507b1817ea0033080d0921822040aae123703de84724127200c3087782e4c06ee001901b88226c17a6092903ea81474135605f7012c809d404ee0db300e4829bc215e09f5014182e4423f20607062f80c1409620815071a80b2c0a560a3d01c08291c0bd609688303c24e401860259013a836cc13ea075d04068155c0f7a08db01a8828641c6a102107f6845f406fe0ea482fbc1ef412720243011f809140e7605f70300c030c04b609c507e28143c2475051d83ea8226c06e2080b0404820341102055703de824e40186060902ff8181c04b2026b0130809d404ee0db300e4829bc215e09f5030082e4423f20a470484845f41e760feb01dc814740a950909844d8005c0ee20a19001c82e5c12110a478258812ac0a020e3504788154214330557046d8395c0a02037f0289814aa0c0f060903de824e404860245039d8181c0bef0275013b817da0c0f00c3012d827141f8a0607091d424a61102037105e98226c1016080904068155c0f7a09390061819840cfa06b1038d832cc1fd2073f07ad81d0c1642074f072f8099c04ea0c9f0398836cc0392073900cf80654036601b101e6820bc19560a4707268261401920f64800cc0ddc24860557091b81ef4239209390061843bc248a07d502fd8096404c20275013b842bc003210e10537840bc22ba0b910457847e4125206c5064f847940d81001988e48490c246e0939092281f540186037702fd8096404ee10af013a809841016088102ab81ef421de0b9308bc8408422fa0e5f084d830fc115e0d7f0753847e412520019015580d9c0596000701a980a8407020ead029580ef41cd50929844081ef417260bd3087c80ea4119a0f67025c40066127207d506bf822bc1466075d0061847a423ce001b000c847aa0bf707bd049c8090c047e024508df8073c045605f788fc8121617220a6e81bbc202c1012124304408155c246e07bd08e4824e4018610ef05c983c3c08ba0929074380dc411360bd3050680b0c173602a5040b8205405320c8f05dd83bc40faa0377018280bfc11a205f7012c809d404ee0db300e4829bc215e028305c883f2c214a03a702428152a0bef080b0404820340aae023f012283f2c2422037f05c88286414de0277079b40dde1726088101b882834102a080f01528226c1e1e080b0404820340aae060907e580ddc06fe03a704fe8119c244205fb067080cb40bee11d88778c202c1012080d03de824e401860661033e81ac40e360cb3038183d6c0e860731059081d3c04d202750127836cc039201a300cb806c421650e8787878490c246e07bd08e4824e4018610ef092281f541d0e0ef1012c8098404ea02770870829bc24060b91079681aca1de30f0f03de8030c047e02450901848040d66027507b083cd21d0f123708e4824e42486124503ea83c3c1016080904068155c0f7a00c3087783a1c176a1179012c809ac04c20275013b8072421c20a6f08fb842bc172211f90796813f41fd604b9047083d9c19ea0ecd80d981b62176b07d5022e83c3c0eba080b0404822040aae07bd006182e4c047e023d0120809141ec6092105ec83b34141a02c901d680a641f960c8f0778820ac1f7e0275011d8096c1e9a0a3305da849340dfd0bb584e2819440dea0bb48766c11740f7a0b9301528205c17760ecd07b083cd423c608cb025c8230c138d0ecd8061809d404760f33012d43a1e246e11c9049c8490c248a07d5078781ef4018610ef05c9844f4242a12490766845e404b2103f0130809d404ee09f10537847dc17220f2d074381b521d9b0b93090a844f4248a07d5022e83c3c0eba080904408155c0f7a00c3011f808f40482024507b18248417b2124b050680b24075203ad014c83f2c0a2a0517028c83bc41c2e0ecd013a808ec0dfe025b051984936049a0ff88925c202c1012080d04408155c172602a501568205c0cb606770703825d41636083f058f8492c248d) (ReplayFast.packedGroup 2 0x11c9000c8276c0faa10ef04988490c0f7a0939006182e4c126e037706d9807240fbe03ab04fa8269404860e5f05d68426c187e117904d18098404ee0b910457842bc075e09df08c7820841036040881d7c43bc126209a30457822040aae00c305c9806cc0362090d030483bac075e052b0289814540a2e0af1056e82b5c0ca6093301c683f241b2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfb04d180e4c177603af821e81522075709db053782e440faa10af04408155c138a0251049980e341f920d9501538153c1312052109088300410360f6b04d140dde246e) (ReplayFast.packedGroup 0 0x1d5c08ec14de10af05c880eac13be0a0b07c18032c1802))))
def a0 : List (Nat × Nat) := [(12,0x3fc1fa0f8070030413208704201f80f206102c014006a018), (443,0x3fc1fa0f8070030415009904201f80f206102c014006a018), (469,0x2f01610a004001fe0fd07c03d01e00d806a83241820b805802a4132097049022010c08404001f80f807903b81c40d0058028012008203801a80c0040018), (471,0x10007f83d81dc0d706382f812e07e), (578,0x17007e83c01da08003881a00a0041), (654,0x2e00f0066032015808003881a00a0048), (757,0xb882a00f206801a80c0052005), (763,0x7f83f41f00f007003581a80c1054826410e07903a81c40d006102c0140082035), (765,0x5c41fa0f006a83401920c105402881320880430210100079034014007003501800b4052018), (768,0x5e01fe0f806a030415209904382000f206802c015c082035), (771,0x2500d006082e4150099049022010c084034010406a030), (823,0x3c81d40e6066832418a0a2), (1156,0x6482c014008b044021810804e), (1172,0x1fe0fd07c03c01c00d40648304152099044021c10807903801a00c2058028010406a018), (1292,0x7f83f41f00f507603701a80c105a029414408403e01d006a005), (1315,0x4001fe0fd07c03d41dc0e906f03501920b405482880fc074), (1498,0x7f83f41f00f007483541920c1054026410e08003c81d40e206803081600a004802080d4052018), (1894,0x1be0d605601840be02c), (1912,0x3e01e00e006b03301820b805b021c0f207003401840b005002080d4030016)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7bd049c8030c21de11cd03a981d540eae0b21055f80d6c03d600130135809d401ea0c9106d980724019200cd03ef81ecc1a570dfd05808215c10a20d1186fb82c2c161b0acb054dc1d2416190013887784724246e001901ad807ac0d7a01e700f0807b4239a075903ab81d540ea60cfd03de824e401860b9300098115c21f20a1d0421822bc0d820bd3078381afc0692000503ba80dd41862050b035a80844057e0c2f08f083abc0d8601dd04a4c090c23a102bf80618318c22750013887784724246e001901ad807ac0d7a01ed0405847340ea6080903aa82c840eae080d067e81ef4127200c305c981b1400260db300e48327c13ea07df00d881b04079a082f04558485423ca03f101f9836640d8608ed026f8136c1292010f0121830fc0006019b035a8097c0d7e024f012883f3c02fa040101de80ffc0556016d070d805dc01ea0c9100648034401ce0dfd079f82c0411ea087b016680afc06bd0013891b8030c2392093908778006406b601eb03628318c0d7a01e700f0807b4239a080b0404833f40f7a0b9300eb8077403b60a8b007a832440d6600c9006780344019a0013041a820ec10820843054d81b0c04860003012f84744049e025107e781afc0556039f026580ca41a2203cd07d580fc419c602c10689c229c06bd0d11835981afc099608430420820ec106a07550405820341f3e0b1f03a981d74101206c105f0806bc0d6a0d8b017680c2407b200b106718302e1a220154854dc1b140eaa080b040683e7c163e06bd03ac81d5c0ea60b93090a837c412ea06c101ab8206407b201af01d1823fc01620155035b8331c023202db8070828a20027123708e4824e4018607bd000c833f403ae00f5006680344019e00c9087780d6c03d60a8b03598324403b601dd03628318c0d7a01e700f0807b4239a080b05c98004c0d86024300018097c23a2024f012883f3c0d7e02ab01cf822bc099602db01af82a6c05960341040c8327407e60f3f01de83e2205b706b303618000c23a206bf026581af4115e080b03a9820240eaa0b2103ab820340f7a0b9301b280b6c111a06b5007282f84079a03f101f980afc077e09d300b5837f413ea0a41058042f860d8201af04ff808440f020bb987b682e760fea0150816dc22bc101a098d04d98204c0042120b016d4004e246e11c9049c8030c0f7a0019067e8075c01ea00cd00688032421de035b00f582a2c0d660c9100ed807640d8a0c6308e681d541016080d07cf82c7c0d7a01e700f0807b40ea60809059081d640eae0b93022e844f4242a0ed506f881b041602077500d780d5c111a03a3047f81adc1f9e00e1012f837f40126009500098065c0232094b009c82436102e090781e28295a11ff082d03ae820241b1602ed01ec802c401db015500a78331c0232077f0514402c60426021101964004e105a01eb036281b04035e080b040683e7c163e01e700f081d7410120257004a80dd405560d8b005880f6414d207ad0009803b412ba00eb01058331a06af06c108e7844920163075d01ab802c4052a03d9053440d6e101611cd03a9820240eaa0b2103ac81d5c101a0cfd03de824e401860cb3036481d3c03de035b0153809ac04ea00f506d980724019200cd03ef848f206b711cd036481dc4002e01ef039381d0c21f208430457848e424350347890c81cfa054f0cb303a781c9c10160753040481d541642075903ab8203419fa07bd049c8030c172602a706d9833ac039207df039c806c4079a08ab090a80fcc0e7e010f01218067c0006025f0726805f40192016d00bb803d2054f06c903b88005c19fa07bd049c8030c03ae01cf0545803d419220037006480344019a02a7041a821041086034701ad81cfc0486025f0127809440e0602ab0329c0e7c2119035b83938202c0ea6080903aa82c84101a0b93089e8485412ea0731040c80f6406790347842182104106a06dd036481dc40e4e080b03a9820240eaa0b21040682e4c058203ef01f882064079a03d9019e81cc413660347064640cf60e7201af00ed832cc0e9e075903ab81dd41ca60b4b037881dfc0746032d07268138c1bb502a7849c8030c0f7a0cfd00eb803d4019a00d1006482a2c0dba06c903b88005c039e003706488076c0e4e075d05c980a9c0e7e0243087b8097c0e62024f012881c0c0556039f017880d6c134e073900d780ddc06ba033d015440dde0eba09a7039c820dc111a0295037880f640f0202ef80328053a055308af040682634241a09b28153c076c1966074f03938202c0ea6080903aa82c840eb2075703ae8203419fa07bd05c9844f4242a0ed5039881ce40eea01af072982d2c0de2078303bf8223405de0e4d073d833840f560119027180c2410d6015501528337c12ed0019891b81ef4239209390061843bc17260881092180064126209db03ea80ddc06e2089b077580a9c04d60261013a809dc03920a6f0112842bc055209df05dc824cc0c1209d904558243c12fa0831070c827741b7a0f008304c276c1a9e0f21070c827740a13081d040f80eae071e032e8154c1f54110207bd064f806c413b208ab04be83864173a090706de834f41a2600fb068f83e1a054f0881087782e4c06ee037107758226c246e11c9000c8276c0faa0931092181ef4127200c305d68332c04b2025b04d2808fc08ba0a0d06a480b0c0532029f01d5836cc03920f6103ef80a9c13be0bb9050583abc0552093301d3808cc045e0231028482e74201a100f070c8219410ce0df904be82bc4115e08ab056e8268c13b20ad700d1806d41c520b01058182c1c0e920acb057d815260192051f806d803ea0a1309db03ea8155c0f7a00c302848262406fe0fcb01dc8323c071e097d04ee822ac1dde09d88284c032c002a0f5f007d40e9e0faa05570537842bc17220cf501d38149a054f07bd00e481f541102055704e28327c0366093304ec80e341b2a02a7045583e840a3e097d090840eae21de0b9301b882204175a09a50506824c408ba00c3012c808fc04b60ccb07758226c13b607d502ab8075c0755) (ReplayFast.packedGroup 2 0x785059a4051e19fa07bd049c8030c03ae02750545803d4192206dd0064803341b1a089500a381cfc0486025f012780cf61e8e070280a3c07641966074f0405819841012067d059081c9c0e3606b1040682e4c08ba113d090a81cc40e72077505a581e0c0efe033d07268337c028e0197052b80f1402710013840582024101a123708e48006419fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x71b03588203419fa07bd049c8030c1726014706d9833ac039207df039c806c4079a08ab090a8479407e6073f02708137c021e000300cf81bc41c9a00c9006e803d41fa2) (ReplayFast.packedGroup 0 0xd6e1012067d059083fa40e4e))))
def a1 : List (Nat × Nat) := [(9,0x7f83f41f00e0054026410e08403f01e40d206102c014006a018), (12,0x1fe0fd07c038018209904201f80f206102c014006a018), (88,0x5f02c015e0a604701c40de04f), (118,0x14e06701c80dc06603201780a004f026811808403a011007002400a), (163,0x16107f83e01e00e8070030015209904381e40e006102c015c0a004802080d4010005), (339,0x2f00ff07e83e01e00e8070030015009904382100f207003081600ae050024010406a005), (340,0x7e83a019a0c905e02d01600ad054028011008702400d4058029), (351,0x17807c038019c0c004001e40dc06603201840b0057028013c09a04202080d406002f011004801800a), (365,0xe406a03301900b404202080fc074037011007002400a), (375,0x29c0ce02f014009e04601f80bc04e00e), (414,0xff07802a413208703b81c007e036), (419,0x78035010807903801840b004d01a8090010005), (427,0x7c03801ac0ce06002b815007903881980c806102c014009a04101a80c0050005), (429,0x6ee07f83e01e00e80700300152099049021c10807903801840b005702801200820350130090014008), (443,0x29c0f006482c415a0a604b022010e07002f014007e027), (467,0xb803fc1fa0f607a03c01bc0dc06082000fc07c03881a00a0041), (469,0x7f83b81820b005782a811c02e), (644,0x3fc1dc0c105802bc11602e), (655,0x140040010407803b01c00dc060020), (676,0x140040010407603801b80d4060020), (772,0x17007f83c01dc0c1058024810c08404001a00a004f), (809,0xff07b02e016e09604380fc06c027), (1151,0x5680a703381920be05b82c015e099044021c0e407103301900bc050027813408403a011007002400a), (1155,0x3a01b00d50648318090045), (1158,0x7403601aa0c904b821c090045), (1188,0x2a80d403c81840b005502680d4028005), (1357,0x2fd1744150028), (1414,0x3111744150028), (1486,0x14e06701b80da06b02f014009e00e), (1500,0xa703b019c07c03901b80da06603201780a004f02600b001c005), (1520,0x5381e00ec070033815008003e01c80e206603201840b0057028013006002f01600a0040005), (1541,0x29c0fd076036c1a00ce06682300dc05e028013c098046), (1672,0x2d295f41740a805102780b403a014008803c01c), (1673,0x7b02f81760b805b82ac12c036), (1685,0xb4a57d05402880b403a014008803c01c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10ef089e840fc047609590793806bc01ea00d102c98033c0bc6057d06488077c03b60b9303fc816ac1ea6058d090a816ec0aea05cd02cc8163c0b9205a302f2817740ad60da902de8176404be024301228024c01120091004a816d40bae056302c2815b40b12079901eb8205c103203d902b48257c14d2019104a081e5c0fba05e103e080e8c0162011d0113805540252059a83e0c401c1e95011d82cf815cc12b205c302d78179c0ba603a300588165c0b9e0227083782f6c02aa07810485804ac023a058103e0816fc0b4e0ca182bc8157a0f330b9303fc844f408ba0975052b8210c107e079884acc07d418c10799849c8030c0f7a0cfd00eb803d401a20e65022e83524078a00cd00678032404ea0c63064882a2c047601df00ec83d4c0eba025f01228024412b20cad080383d240f320f3f05c8827fc044e066b0371829260412090a83ccc06bc207e09f5021480b241736018f065081e641456090b008c807d40275095983ae8202c1012080d017180e8c01620a4901818089c054a0cd505c880ca41e7e006b818482562005f10ef05c984724246e00190009800b403da07f9090a844f403d60f5300f380784101a0cfd03de824e40186002f06d980724193e0f6100d5806c40df6072904f88068c1a8208950035809ac01ea0c9100688038c01be06e90171835a4065a0a25026e83cfc1b1704fb06a7c257c1c35006b887782e4c242a0f53037d8093c0ff2001908e4848dc127200c30631801ac04bd07f9841c8204c12e9006b81228030c127207bd05c984854227a072906a0822540eea0f53037d81d640eae075503a981d7419fa006b01eb8206419e6030304af80084133e094106a78037c192207f90082808cc012607610046829e4153a00bb053b828a400b6027d06a8c1ea416a90d4f867081ba200d700c3049c81ef417261215089e81ca41a82089507a98117412ea006b0421835221a830e61036a41fe6048a06fb067e824e401860c91007f8040c020a02330739828a416c601f5053c800ac044e06e90670802ec0ff2099f00448014c0da9006b837d8203412720a5700358037c0dd202e301818338400420d2584cf8335200d706fb03ac81d5c0eaa075303ae833f4127200c30648804140466006b0374829e414520079005c802ec17360e74853cc082c14f1006b83ac81d5c0eaa075303ae8203405c60a49018182e6c00420cd504cf802d401720ce1003c801ac14520a7980fa8089a005f10ef05c984724246e00190009800b403da1215089e807ac1ea6045d00f380784101608090406833f40f7a093900618075c04ea01d900ed808ec151600f506488318c019200cf0066800bc106a084104218261c12ea03ef01b78206407b2030300108335414f206f903948038c01be0f6f00d781b9c044e015505128331e0fea0f6c853cc2104106a00c3049c8318c03ce01e1053c82104106a00c3049c8318c03ce01e103de8097c0a6a0245037d8037c0dd20ce101848267c18f704670671400be246e11c9049c8030c0f7a0019067e8075c01ea00d10067809d418c60c910545808ec21de00130016807b4227a01eb07a98202c1012080d05c9814a41072083f0422800bc1cca06f907e981b4c01be0f6f012f81b9c044e0245017182e4412be122b079f414a619fa00f500688033c1ea6045d05c9825d407de0813040b8206405920429021583cfc1722022707a18225418f5002f891b84724127200c303de8006419fa01d7007a8033401a200cf0064809d418c60c9105458076c03b210ef05c98004c005a01ed090a844f403d60f5300f3807841072083f042283994005e03d7040c80f640a52025f053cc093c0df601af020e808440dbe07ad81d1802c2083b014f03bf810720a5301ed00f583d4c03ce01e1040582024101a07bd01228095c0a6a06fb036a8038c01be095f037482504144a122b0294414d60eea075903ab81d540ea601af053481eb4083a02190104828a408c70197053c410760eb2075703aa81d4c198e0d2500aa400be04ea10ef05c984724246e00190009800b403da1215089e807ac1ea6045d00f380784127200c3052b80f04083a025f0121800ba083b07750061824e404ea0c6303de8075c1516075903ab81d540ea60cfd012783b2c0df6041d036f808442275041d83ba824e4018607bd067e8075c01ea00d100678032404ea0c630648808ec0eb2075703aa81d4c0eba080b04048203405c603a30524802c4054a0227015f8323c172201f506b480cb419c20c8305bf83b2409ba0309029a803ac1c36086b03d18119c083a04628017c0f140eea0939006181ef419fa01d7007a8033401a200cf0064809d418c60c910545808ec03be01db00ec807b403d60f5300f3807840eba080b04048091404ae0093004882cf40f0e002f037d81b5401be06e901718292406060ce1015280c2412b2099e8017c0f140eea075903ab81d540ea601af001781084195a0d3b8514833ae032e0cdf808c804e2195b00e5007081b7a0843011b017cc082402a1002f83ac81d5c0eaa075d04058202405c603a30524802c4173602a5011380544031e0c8f05c8807d40232052904d08108402cd002d840581ef41272072707f483394005a002f03a180ab407a60457087c8273c1b1e0843045783c1c0e62000502138042c0e7e09cb0917400be1966074f0405819841012067d0590833940e4e071b03588203419fa07bd049c8030c1726002f06d9833ac0392073900d5806c4079a082f04558485423ca04df039f81bc4033e019b072681cc40f5200c906568338c01ea10ed007f81b74003a003183b9834ea005f0cb303a78202c0cc20809033e82c8419ca071b03588203419fa07bd00618075c04ea0a8b007a8324418c606dd00648033c019a0d8d044a8257c05fe036903818093c01c600e1006f8097c1c9a06f10121809140f56082d039f83d640666047501848338c2451002d867281c9c0eba0b930016800bc0062035b03a180ab407a610f90421820e417a602f9014a40d6e1966074f04058198406b5) (ReplayFast.packedGroup 2 0xf506488318c019200cd008e81bec0d520715032c819d4049e00e1054b840041f52025f00cb807d4023e02430527804ea023b1237006184724127202750631800640f7a01d70545808ec21de113d081f83d4c0eba0cfd04ac83c9c02520895008e404a6049e0ffb032883ca2023b075d091b8030c003211c9049c81ef403ae0a8b013a8318c19fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb5d08008337400f200db0082808cc04d600bb063182e641f520a7900154047621de113d081f82e4c242a0f5303ae848dc23920019067e81ef4127200c300eb809d403b2) (ReplayFast.packedGroup 0 0x476023a0db300e48327c0346019700d881bec0d520715032c819d4049e))))
def a2 : List (Nat × Nat) := [(22,0x7f83f41f00f0070030015209904382100f207003481840b0050024010406a018), (23,0x7f83f41f00e006b035419209904382100fc07903481840b005702800d4030005), (24,0x12c05600f007603001780b4048005), (53,0x1fa0dd06a82bc15a0ab04f027012408a), (142,0x7f83f41f00f007403801ac0d506703241800b6054826410e08404001f80f207103301900c205802b814009a04101c00d4060028010006000c004), (148,0x35816c07903b81c80d4066032015c00c004), (380,0x14e06701c40d605e028013c09400e), (429,0x1fe0f807803a01c00c0054826410e08403c81c00c205802b814009004101a8098048008), (526,0x29c0ce03901b80cc06402f014009e04d02300e8038005), (528,0x14e06701c40d605e028013c09a00e), (561,0x14c06601b00c205b028013c09a00c), (660,0x2e014007f83f41f00f007403541a00c906002a414009904382000e2050024010407e03801a80a0040018), (666,0x14e0a603801ac0ce06602000ec07203881a40cc06403081600ae050027813408c03f01d0080038005), (982,0xff05802bc14c08e03881bc09e03f), (992,0x5b02b80e406a033019008404101f804800c004), (1020,0x3a01aa0c9047822010e048), (1196,0x17007802000e206b028013c09a030), (1316,0x3901c40de066032013c084022009002800c004), (1340,0x17007802000e206b028013406002f), (1597,0x7e83741aa0ba050826412408a), (1616,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb075039c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a034c1a40cc065832802a), (1622,0xb6057010407e01f), (1635,0x1d807c03901b40cc064026012c058005), (1647,0x14c06601700b6050027813408800c), (1653,0x14c06601840b6050027813408800c), (1682,0x3f41f00f407803801b80c506002d01560a505102000f8024), (1693,0x53019807203501980c8061028013c09a04402100e804401e00e004801800a), (1696,0x670300158080038813809a04101c00d4040005), (1703,0x1e40ea073032415a0a90530288110028), (1704,0x5040f403e01e00ec06402a), (1733,0x7e83d41d40e606a832415a0a90530288110028)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x959058b400be21de11c9091b800640026002d00f58079c03c201ed03ae833f40f7a0939006182e4c0bca056b00178021c1b6601c9064f806ac0362008308108090c033e02bb015580b9c06d20a69017f80c040e2a0675080082104112a00c9016581b5401ea000701a78007c131d02bb86d9840840336103f0457816a4033e07bd049c830fc048601c900d981714193e05ad00d8806ac13ea05b702dd815d40b9a075d040582024101a0cfd05c9817240b460379020180f34105e11e5020b8168407e603f106558137c09c204db026a80ffc07f203bf020080ef41c76100707a48173c0b4a059b070d825040b6602bb012783fec0cda06df015ec03741e7902bb82f08160c0b1a05e302ea8170419fa059902f38030c0b1e05d302ee836a40b7a05d9012f809ac151600f50748815f401a2089504cc8164c1e7e052b019382e9406520ce3015e80aec11ea0537016a81624061e056502b48161c0b2e056d02bc81562080706fb038a819d401b6100081bcc1ef4039201b100d58327c0eba00c306488040404d60c63012f8093c1ff601290328819b40d4206fb051582d7423ca0dc5026f813840dbe01638020801d20107123703de84724127210ef000c8004c005e0087064f800b403d601ed067e82e4c0bca056b004180aac05ce0369053480bfc06020733042082254004202cb036a80d3c019611468041c07b403c201e700f58100c0f7a0939064f807241b6605bb02ba833f401860b9301bc81cac0486000300cf8058c2482024f00be822bc0df603cd08f280fcc09be010f036f805b401ba017700ba809c4151600f500688020a02c7093903958000c0ac607bd061f8178c048605d506d98067c0b1a05a9040581d4c10120755059081d640eae01c900d98171413ea05c1064f816b4036201ab02db81734101a0cfd02cc8179c0186058f05c98174c0b9205a302ee836a40b7a05d9012f809ac04e202770545803d40afa00c9006882dd40b2609d301e6822ac23ca05a101f98137c09c204db026a8043c0b060e9102e78089c0b36016d044a82e440406016300bf83cfc0fee07f303fa816cc0ace0e45046c815e40bbe05a502c4838fc1c36094104d9823d40a56002102c3814dc0ada059702ac4274e101a06fb057681b540e5200df056b8225409960829045781ba41c520329018481e5c0fbb0afb05e4836ba0e5707bd064f81cac0e6606fd04578479401be04df037540de603da01e100f3807ac080607bd049c8327c039205bb067e8030c17260c9100bb80de404ae024f00be83f4c0dfa06fb04578000c079a111300b640de601860939067e8324404d60c6301198041401fe059502c68100c0b52075903ab81d540ea607bd00e4806cc0b8a0db304fa81704193e05ad00d8806ac0b6e057502e68202c1012080d02cc8179c0b1e0b9302e9817240b4605dd06d4816f40bb2025f0121808fc048a072b039981bf40bc605d7045780f34105e11e5020b8168407e603f106558137c09c204db01ff80fe419ae040101de8160c0dd605cf011383cfc0b4a059b04a0803440bc2059101bc822540afe06d7000e81dcc00a601f702b6800ec007e0a2902bd800040ac60b3503a6c1e1c13860fd102b3802e41732008f003e815cc0b12104e81bcc211c10ea02c106718354c05fa0379072b4100e0eb2075703aa81d4c0f7a093900e4806c4036601ab064f836cc19fa00c305c9844a4033601a301e6820bc115611e505348105c0dfa03f3026f813840806024f066b8449c1c2a00df0648804140466026b0113829e418c60201051481b5c00f20f5504af4021e005a01eb00f38078403da075d040582024101a0cfd03de824e401860b9300eb809d404760a8b007a8324418c600d100668021c20420243012f8093c1e8e0ffb0765804a40ca2066d03508388c112a0b1b05af81d34163e0b0f03a582b14161207dd037d820bc115609d3081f8132c10520999019483eac10f6087503cb832b413cd09d380fa829e4044e06df070183d020fbb08950350819b40ca2023b00ed81d74172601af010482564044e103f05c881fd4115e0829019482d841ca60b4b036f81e0c0fba09988043c24e4018607bd067e8075c01ea00cd00688032419220a8b00e9809d403ba002d00f5807b41726008705dc8020c05ce0369053480bfc114f0895036a4020e0eae075503a98030c18c6080b040481ef417260a6b01218000c04be1241012783b2c115e04cb041481bec112a032705d280ca41f5603cd04178263400420797067180fcc01320cad04538043c010609d305b3429ae14d6073285dcc44a414d20a6b054bc090c02750a6b836b81bf4112a011c8534c1d742141011d84178038c01be06eb0073c0b8c14d50087849c8030c0f7a0cfd00eb803d401a200cf0064809d418c60c910545808ec03a601d100ed8075403ba002d00f58079c03c201ed05c9806bc023a00e7012f8093c1e8e0fd3076581bf409960829044a8000c064e0ba50194800840132008703c1820bc105a06df010882ee413fd0087844a8132c115e01af03ab81d540eba0809040682e4c13320469010c83db40fee07f503f381f740dbe031503c08229c00e600830043837120fbb089504148132c115e080b04048203417260e0503cb80b041f5603f103ccc0f6402a9046984ff8089c0dbe0e0303d64039e127200c303de833f403ae00f500688033c04ea0c63064882a2c1012080d0121809140e5606d704578132c10520895019380ca41e7e02d3023481e5c0dd609ff006f8039c1eda07f7037e81f9c062a0e370453841120f2f080b0404820b406120ce304cc40476035e075903ab8030c18c601eb00f38078403da095905bd8047404ae024f07a381bf40277000308e840476019a00c900618097c04860089036b82254023a011f8173848c2023b075703ae81bf401c600df0375820b405c600b1001580cb4016e04df05cd8107407b20e628017c43bc23921237000c8004c005a01eb00f38078403da075d067e81ef4127200c305c983d4c227a1215001780474207d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x303067980084133e0ce1053c828a41ce6007903b0802ec00d20a9c8043c20bc0f7a00c30545832440da200df00718225401ce06e48041c093c19fa07bd049c8030c193e01d7013a808ec151600f506488337404be06d1006780344019a00df007180914112a06e5041680b8c1ad20ce1051280cb406060309079f8137405a60c4f023981d3c0e3a) (ReplayFast.packedGroup 1 0xaee052a0303067980f74004202d30739825040ec2027d054e8016c16a90069844a81dd4046601050081833f405c6))))
def a3 : List (Nat × Nat) := [(23,0x1fe0fd07c03801ac0c904c821c10807e03c81a40c205802b814006a018), (52,0x2820ff07e83e01e80f007403801b80c005b02bc15a0a904c823811008704001f00ec07203881980c805a028013408404101f00e006e035014008804001e00e0048014005), (65,0x1fe0fd07c03c01d00e006a83201800a9044021c0f207103301900c205802b814009e04802080dc06a028), (67,0x5001fe0cf064030015208704001e40c204802080dc06a030), (115,0xff06782f81600af054823810e02e), (142,0x1fe0d406782c015208702a010407e037), (143,0x7402dc1600a904c822010e028), (157,0x15406a01d00c205802a813406a005), (177,0x12e05701b80d603e01d80c005e026), (349,0x5e828213407f83f41d00cf05d02c015a0a9053026412c08e044021c0fc07c03901a80b405002080f807803b01c00dc06a03201800bc050027010003000c005), (350,0x16007001e40c205802a814008404101f80bc04401c009002800c004), (513,0x19c0b602d013808203f00f007000c004), (564,0x17007f83c01c00b605802a411c08704001c40d806102c015c0a004f01f80d8060020), (934,0x10007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea07383981ca0e407183881c00df06f03701b60d706b03541a80d2066032813606002d815c08403c81d80ea06e030810407c03801b80d406002f0140074012005), (971,0x1b40d006682bc15a0ab0548264110087), (972,0x29c0ce064831c10e06e02f014009e04a), (1006,0x64c2be836c1740a201d008803c01c), (1107,0xce05882a409c02c), (1332,0x33c1920b70548264110087), (1355,0x15406a01e40c205802a813406a005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32705c881324044e0e1507b88084418510083867e824e41726008300c480b9c06d20ccd017f81c7c108a10f880c4c0ab40eba07bd006182e4c032a010500eb80724030e018900b281bdc0e3e082f01ed80a541cc60b97049381b9202cb02ad03ae82e4c07a60457087c80594143a0839037d80a54172e00b480cac030c19220165037b8021c0e3d016585c98115c17a20a1d073c404ce01be06fa8041c1ef4127200c305c98327c03ae0a8b004180b9c06d202ff04208225413e606d08041c030c127207bd064f809d418c60cfd00eb8324417260133004781bdc048600830390404ce0f7a0cfd064f8075c01ea00cd0068803241516023b00ec80ab40eba0b9301e98115c17a210f9052b8401c1e920e9106568210c1072083f0422822bc17a60295017a80c9c172209ff0113819ac0dc606e701048242c1452077500858065c023201328017c43bc23921237000c8004c005a01eb00f38078403da075d040582024101a0cfd03de824e401860b93001781c8c0d560717032d819dc1642003f039a8264c105e08ab053480fcc07e20e0f037f8090c01ce010300eb808cc04d60db300e48283c1d7e025f00cd80654033e0411020b81cb409be04e101fb80efc080206ed011382bdc01be0adb056a8389c159e0acb03a482c1c02ca0895036c8032c03ee0ff50001800741e9e00a103c3802b41fa101658423821ec10ea02c1058080bfc16060b9703d883f4201cf082f03de8030c15160c91036c8037c01c60895007381bb2007f072303ae8203412720b93013f836cc007e02ab017380da41ea602ff018081cec10820845041b8225403360c13016580a540db2072d000380d3c135203e5000f825341d59003f85c9824e40e46027f06d9819dc0eba080b04048203419fa07bd006181bfc07f2073b01218067c02ca00db006f83ffc0dda0003044780b8c1c0a030301b780084228e00cb036c800fc04ee023107a88097a02cb0b93049c81c8c04fe0db301fc81cec033e06ff03de80724036a01ad033b8196c0e2e06ab067e8030c192201010119809ac1d7e0165044a8223c0a6e06d880b2c24e4018606ff067e8324404d60ebf01198040c0202072305c9809fc1b6603f9039d8066c0e5a08af00cf81ef4187e01c900da806b413ea06ab04068381c15a2074b056282c240cee065b038b81d7408c206d90265820a4174a040701df80ef402ca06ed088b808440f0202d5811383d5c1ed9016582658030c04d60ebf00bb8040c0486080b0404833f4105a02e304c680c0c10f60875016a8279c163e0b1b00018451c1ce6016d006882dbc02ca0f9d079f411860cee065b038b81aac018600cb0230814de0dda021103c08089c00e20f5707eb411860486075d040582024101a02e3070280c0c06de001f065a8343c013903f9837f81ef412720b930391809fc039201b500d6836cc13ea0677032d81c5c0d56075d0406833f40186113d090a81fe40e5a09f100d180f2401b600df007182d8c123606ed01bc8223c05c6032d018183384005604dd026b83eb414520959011982a2c0db20d8b04cf40f26034606ff033b8196c0e2e06ab039181d7419fa07bd006183244020a015d0119809ac12b20ebf07fa82dec12ba0b83051481dd400f20379005e82e64182e002b01088265c1929037985cd8004204ff0cfd03de8030c03ae023b0545803d4192206d9006480334112a003f008f81bfa007f089504058196c10120677059081c5c0d560e0704068038401be00e30376820b405c600b106b48257c065a0ce101138137406120dad057d8389c15960ad503a482b6c160e0aef06d781d3c19c60b1704c6807d40e59002f887784724246e00190009800b403d601ed067e81ef4127200c305c9800bc007e072102308090c011e0c9f038f809fc0dee02e701b4824ac1825027f80618093c227e00868047c075c04ea0c91012f8093c00d30f47037b400fe005e10ef08e4848dc003200130016807ac03ce01e100f6833f40f7a0939006182e4c0b7a0f53037b8093c0106071f04178021c03ae026b06d9807241ec20a0f06318097c007e00df007181b94111e00e6801fc1c7c0576024502eb808fc0bc6024302da817140b8201b100d5824e419fa01ed00f583d4c0dee00870082803fc105e05ad0127817640b1a10f1038981a940caa05bb02ba8173403ce01e10405820240b3205e700618163c0f7a0b9302e9817240b4605e502ee815ac1b5205950034816a40e3a008f0454805fc107a088f02bf81b441d1a058303728032c003a077305c88086403ee059102b68014c080e05cf05c3829dc170a0def001d800fc079201a902d2809fc0af6059b00008177c0ac6074d07a740aee0b3e03df02d04023e17260809040581c7c105e071d00bf80de40b06008f0372405fe115204cb0414826641e7e0fab01874023e0e3a05a902ca8175c0bc605b502e281704020a00ff038f816b40bb206f702c6843c40e2606a5032a816ec0aea05cd0406833f40b3205e702c78174c0b4605e502ee836a40afe06d107468032c003a0773010c807dc0b22056d00298173c170e0b81053b82e141bde003b001f806a40b4a027f02bd800040bbe0563015d82e5c1032081502b8802ec016a05a102b48023c00fa017f02c48161c0b62055c815dc43c4000205630368800740ada00cb02c883a341722057f038e822a40b52059502eb8178c0b6a05c502e0817640dee058d0389816ec0aea05cd067e816640bce058f02e98168c0bca05dd06d4815cc060602ff082680b7c117603c702c48254c0576059d05388044400fa040f07a78161c0b4209c302b38157a06f3071f038e822a4105e080b040482034172602e307028137c0606036f02088104c07ba03f7015d8132c13320f3f0187c0dec19c502bb8878800840e3a06d10613833540196094d045f83ab41e7e051101c48228419e900698119804140206082f037b843c40e2606a5032a819c40eba0cfd03de82e4c2246077500d18225400d206e5053c829dc145207a90064801e4017200bb05cd82e640575) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc305c980f4c08ae0bd1087c8295c139e0843041c820fc108a08af05e983c1c052a02f5021382e5c05d602c107578111c0a1a050301fc814dc04d6025f012183f820ab300df0375414de151600f50748803441202032704758118609920e1a81fcc030c192201010135829741f1e025e8160c33f40f7a00c300eb808ec151600f5064883a4401a2) (ReplayFast.packedGroup 1 0x5b181f08089c061202d306d682bec189e0e27056581d3c15d60749062b82b74160e07f506d7805540aff01ad057840fe6055a075d0406833f40f7a))))
def a4 : List (Nat × Nat) := [(23,0x7f83f41f00e006b026410e08403f01e40d206102c014006a018), (31,0x1fe0fd07c03c01d00e006b030015209904382100f207103301900c205802b014009e04802080d4050018), (52,0xff06402a413208703b812007e036), (65,0xff07e83e01e00e8070035c1800a904c821c10807903881980c806102c015c0a004802080d4050018), (71,0x2c20ff07c03201800a904c821c10007903a01840b00570240104070030), (115,0x5001fe0d6067830015208704001e40c205602080dc06a030), (153,0x19c0b6027010407e02f), (178,0x4d81d00d706482d815209904382100ec04e0240104070016), (191,0x3fc1fa0f807a03c01b80cf066830015a0a904c824811c08a04402000f804c), (196,0xff07403801ae0c005b02a413208704202000f206102c015c0a004e024010406a030), (202,0x14007f83a01ae0c005b02a413208704001e40c204e024010406a030), (319,0x5841fe0f007403581920c0054826411008704001e40e206603201840ac050027810406a028), (349,0x71c19e087), (352,0x2c20ff07e83c01a80cc06303141800b605802b81520a404c823010e08404001e40e2061028013c082035), (362,0xb804b81e00ec05702000f807203881b80cc064028013007c03001780b001c005), (391,0x7e836817a0ad050826412408a), (444,0x8b02100ac01e00c005c024006), (484,0x7c03c01ac0ce06002d810e08404001e40e206603201840ba05a02c01580a004f026812008203e01a80a003c018), (508,0xff07e83e01e00e806b83241800b6054826410e08404001e40e206102c01580a004f024010406a018), (560,0x3f41e40ed075039815a0a2), (667,0x14007e83c81cc0c005b02c015c0a4051023010004101c00d4060020), (684,0x1a80ae02a010407e037), (703,0x6c706d01840be04f), (728,0x64c2be85c029c0f006b83381900c705782b41560a9052828810e08003901c40dc06603201840a004f024011808403a018008803c01c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x103067e80b941c6a004b011383a340426020900a58242c19ea0a770514809f4072e007905aa802f417360769054e801240142009d000380dbc058d004b8082807dc14ee095d0514809f40f52007905aa802f400960b9b000881da40eab077d054e40ae6131209db0498833f40f7a113d04d1825640336020103bb83984170202270527805260292013680c5c075c039201b500d6827d41d5e026b011980574020209db00f6824c417260457050e807ac126e01e700f08062c0422022705c8818641abe089508068403c010602ff03738268c227a08af041482634134a0409015c8090c1042025f070c81434109e044a8373c08cc0422022703c08057412b2012b009782e0c02a60c9503b682f5a0c3307810108807b412620b93022b8287403d6093700f3807841ef20dbb04c4807dc040209a3089e822bc134a0c8701f88067c077a03d505ea80c44111e0a5d003881efc1fad031180f5807b41a2a104c80c5c24c408ae09db00f5824dc03da0b9304ee8223c1a2a0303017f8020c143602df06708207c1c32084f042583b740896084302868321c04be0cd5011f80616048a099e802fc00bc126611c904ed807b421de093105c9848dc00320045022b8287403d6093700f3807841ef20dbb067e81ef4127200c3064f806bc049e01d7013a8075403b6023b012f82a2c01ea0c91069f8337418c60243011f80224131200cd07bf8038401be100d08078020c134a089504ee844f41346095905bd829dc145207ab00cb8046400be0b97005b8061400e70b57028d809ea00bf00b100a8805540efa018b0015802da008b09db00f5824dc03ce01e100f6836ec19fa07bd049c8030c172609df064f8075c04ea01d900ea8074404760a8b007a8324418c609890064803441efe0d5f044a84034201e005f01b48333c05fe02d305cb80b8413ba021103c0827fc01be007305c881fdc180a0b7d070c801141096084d0188838dc06bd005f8807840341efe00cd00648277c01860c6304ed83de41b76093105c9824cc049e00e1006f8097c13ba024300448269408ba113d04d18256414520197008c8020c00be0b970172802dc0012090b03ba804e4078a05b981f78295c032b08ab07164020e106a081d076f4017e1262045d04ee8277c1726032d06708137c09ba081f07168386412ea0843076e400be246e11c9000c833f40f7a09390061843bc17260809040581d740026002d00f68078403ce01eb001780ab4010605b9002f80654020a01d70135836cc03920eaf04fa81f7c0c320671087881bdc0e3e0ebf041780f6c052a0e6305cb81b9401be06e703a9802d40a1a0e090390845ec223e0c3f0265820a41152017f0203823642269075383d780044038301c100df41b9e0dca071303528079c03c207bd006181b442262021900fb83f44171207b100df41866055a0b9301e98115c21f20a5704e782874108608af078381ca4084e019b0399416e6172602e701b483d4c05fe030104208225413e60f950368843c40e42034f02d4c032c003a1146802fc43bc23921237000c8004c005a01ed00f08079c03d6002f004180ab4101608090406833f40f7a0939006182e4c07f20671032a843c40dee0b2102d8836cc039209f500d6806d400be00df00718036c0dca082d044780b8c1c0a0e63005880cb406060ce101b780f8409ae002101fd803fc02060233013581b9c044e02d3018d80c5c05060e1b079f813ec048a0721012f8000c1ea103fb838982b9c1c5206a50545803d40da200cd018482bec1b5a0acb071381d2415d603c78583837d200bf10ef08e4848dc127200190009800b403da002f00f08079c03d6008301fc833f401860c9100808017c05c60b9705f64017e23921237049c8030c21de00190009800b403da002f00f08079c03d6008301fc81bdc19fa0c91013583afc0466015d008081ef40b6201c900da806b41b6609f507578202c0caa0809033882c84157e10f1038981a94055a075d040682e4c00be06e5010881e04044e007107ab82e440b5208410422820dc107a0895014a8368c0da2112301f080f6c0076071d02048101c02a60a2901fd8067c0e420451064580f1c084e0d85070d416a605060b910081827d421e207130352819540ce20cfd03de8030c17260303017f80b7c004205a9002683db4034607750514832540ec20e7282d4c43c4004207130352819540ce20cfd036880b6419aa0f390065800ec117e08bb045e83cfc228e0a29058c81c840f4a0b15022880e240ea20bcb042f81d3c0b4b0b0b02c0c2bd4063b0ac3056d8049e15920ae9071282b3200bf11c9091b824e4018610ef000c8004c005a01ed00178078403ce01eb004180fe40dee0cfd0648809ac1d7e023300ae80414020600ff03de816c4039201b500d6836cc21e207130352819540ce202ad02ba817340eba080b040482034172605e502b5820b4111e0e0507318368c0606036f01ed80084063a021103c08089c02a60b91014181fd402560b8504ae83db4024e0379006581dcc226e0619002981d8400be009702aec095c0169031d8878800840ada0b9301568398c07b605af02c481d74105a0da302cf80f84111e0573049c8030c0dee0cfd0648809ac1d7e02330081803fc0b2a0db304fa817040f7a0eaf02e280724036a01ad038981a940caa067102c6816e40ad2080d02cc8179c0b1e05d302e48168c0bba0da902de8160419c206e7018e80c5c05a6030b018480c340afa059304a08386c1cb6057902f08140c0b0e05db03a6816dc0e42111f01218000c187e019f02d4817540ac60e7302f18267c145208f30104816cc0b9e022702ae81fd40b49074d822881cae0832044a8373c43c400420cfd006181b4422620cd50065807fc129a0773079c8451c00a60f3f0390835ac0626086f01c4416c60e260ae707148202c0caa0809033882c840d4a02ad03ae8203419fa07bd006182e4c03ae027500ed808ec151600f506488021c19ba0ebf03688033401c200df0071822540dca082d01718398c01620da30670816c40605) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x769000840126005e11c904ed848dc00320cfd006183244020201eb049b843bc127207bd00228017c03ae0db30499809ac1d7e018b05cb82ec41112100f080680724036a01ad0757808cc028a0931022b8079c03c201ed07bc836ec17260989015c826940486019b061f8067c04be09a30286822bc009203bd06434012601960b970444808cc020a) (ReplayFast.packedGroup 0 0x25c06b419fa07bd00d1825640402095d05148089c00f2014b005e83f541736))))
def a5 : List (Nat × Nat) := [(23,0x3fc1fa0f8070026410e08403f01e40d206102c014006a018), (34,0x7f83f41f00f0070035818009904302100f206903081600a004f024010406a018), (36,0x1fe0fd07c038016c0ac04c82100fc07903481840b005002780f806a018), (37,0x5c026c0f006002d810808003901c40cc064030817c0ba056028013c09a04202080f807003701a80b404c02200f006002400a), (47,0xff07e83e01c00b604c82100fc07903481840b0057028013c06a018), (57,0x5e82c20ff07e83680fc07c03901a80bc05c02d814809403a), (65,0x6c028813208f0440218108018), (147,0x69c2fc8320090042), (164,0x2980cc03781b00be050027813408800c), (194,0x1fa0f807803801b80c005682ac14a08003e01e40ea035), (197,0x14107f83f41f00f0070035c1800a604c821810808003c81c80d206102e81600ac050027812007c03801a80c0040018), (202,0x7303581a20c90638218108057), (224,0x8b83780fc05f02d015809c01e), (348,0x1700a603c01d00d506002b013208604202000e406603201840be05d028013c09004202080e006a022), (392,0x7202c01580a9053022010807903881a406a02d), (398,0x6c42e88320090042), (483,0x34f9798afa0a202d008803c01c), (509,0x57d0a003201800af055828810005a024010407403801a80c004001e), (686,0x26c0b603c81d40d203e01c00dc04c016), (704,0x1bb8ba20da0640168090042), (722,0x1bb8b4a0da064028813c05a024010804401e), (724,0x30016808003c815408203501800b4040005), (728,0x16107f83e01e00e806b83201800a904c821c10007903881980c806102c014009e04802080dc06a028), (732,0x3a01cc0d806b032418808804302100ae048), (780,0xa704b81ae0ac053026410c08403c81c80e206d03481840ba05a028013c09003e01a80c005e01e), (883,0x141078035c19c0c904001c80e206603201740ac050027813409004201800bc044020), (917,0x7b03cc1bc0d806b835412c056), (934,0x7b03cc1bc0d706a826412c056), (937,0x37812c07e02f81680ac04e00c005c024006), (938,0xa0814009e0300100030010007)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2901e7c07dc06b3020b011340c0613b209db004180abc1c320821040d8104c09c2022705c8808041ab10131849b80da4115602ff018082104107a0895050d83bac13120e190611820841346035903d78103200eb002f0877824c4239209db00f68004413b20d1d04ef848dc0186093903de8006419fa01eb049b8036c06d209ed05c98078403ce02e906d9807240fbe01b1034f803d404d60c6300818040401fe09f508078403411560131022e826940486019b00cf8268c06b20ccf017f8286c172e02e104ee80f2c05a204cb0414802741ab20407041080f941c32100b077581f64106a0075010a84672079709dd07bc836ec1312003b0514807dc007a020b062c400ee1fbe003b069440d66134608ab0420820dc107a0eeb070c820841b3203e50206404c60b2a002f0877824c4239209db00f68004413b20d1d04ef848dc0186093903de8006419fa01eb049b8036c06d209ed05c98078403ce02e906d9807240fbe01b1034f803d404d60c630119804040b2209f502e08283c0b8a100f0806816ec115605ad02ba817341ef20dbb02cc8179c0b1e05d302e48168c0bca05dd02b5836a40b7a03f101f78020c055e03cb01e7838640b3e0821040d8207c0b4e041302bd8137c09c204d502c1827740b9e022705c880a0c0bc6035902c581ebc172e0571003a801bc0fee078503c381dec12ba0db904858159c1ab201a300cd80804025a01310514816d4134a057d04c48166c0b5607d903ed80f04112a0c05075b80e140b0a05df070d838dc14360589027d8176c0ada0b3502eb8157c053e056483d7c24dc06d202ff018082104112a0a1b048b81db6069e0cd481acc0a0c1722093701b480abc1c3200c303de833f40d3e00f501358318c0466010304fa8403c201a09db07bc836ec049e025f012180914134a0cc9079f8268c03460a790100828a413120895075b80e1405fe0a1b073980d640eaf029f016341a7e201e100d00648033420160865042a8219c10ba0df90333c2bc41602032f856e83e64160502f387cb82c1a05d3093701b4833f40f7a00c300eb809d415160c9104c483dfc112a0ccf017f80b4c05c202e904ee8037c01ca02e5070c8212c109a02af01af8117404a2096104d240b9619fa01d7007a8033401a200c9054582624201e100d04ed8219410aa081b040f821741bf20c05058080124160604bf058381d2404160b17056581d3c15f60ae1076840abe1092084b01634036e246e10ef08e4824e400320cfd00178276c03da01eb049b8004400120db303de807240fbe09f504ec8283c1266093104558079c03c20f7906dd8030c1726024f00d88017c020a026b075f8097c0486023f01228269408ba113d04ba80fbc134603cb01e08068c01b6064d0333834641abe069f069e8223c1cc209dd085a82c8a01b7093304ec8020c1c6a005b006f8036c13ba100b026f8077e10420412802dc0414126609d9049b8016c172e02f3005d8137c00f201d58209806ae1042100a802dc403c201a023300828040c1266093704ed83de41b760cfd00d5830dc14f20a770514809f4121607a90064801e416aa0775005d8016c00760a9d04c481d8c0ec20cf30739406ae126e09dd044780c0c05fe0ce1050d80dbc1a49005f84ec81ef4018600f50648834fc19ba00cd006f8402c13ba0821040e8011609be04128004c24cc126209d90455836ec0f7a00c305c98075c04ea01d900ea8077c151600f50648834fc19ba0989006683dfc01be00e108068403c112a09dd04188137c121e032d01978277c172e081f01848093c1c32100b012f8214c10c6085b00d58090c01120ff104d2802dc08ba113d04ba8002407de09a301e782c74078a019103ba83b4a0023002f08e48276c03d6093700f6843bc12620019091b81ef4127200c305c98011408ae001101b480abc0a1609f304f680b1c107608410421821ec10920ccf017f8321c1c32034f01708207c13ba021100248327c1d5e044b021382a9c1349004984ed833f403ae023b0545803d4044e004785c883432002310ef0017824c423921237000c8011408ae09db00f5824dc03ce01e100f683de41b760cfd03de824e401860b9304998017c00220f7f006d8038401be09dd044783454201a100f00418012405ca075706d9807241d5e09f500d68011c028a0233013583afc0eb2039700d1825641451075980d68276c1ef20dbb067e82624057209a500cf828a4031701f706304011e0f7a093900e4806b41b6609f507578403c201a09dd04ed83de41b760cfd006182a2c01ea0989006780344019a0d6905b282de420160855040f821741bf20c0500c580cbc1cee0b910264809dc0426074f075f8315c008e011b01cb4011e103e0c0500238132416b20e35013c41d5e17260931022b8020c201e100d04ee8223c143a09db067e81ef4018601d7013a8076403b6023b0545803d41d7e098900688033403160e1904248213c10960edd01638273c10760843017a80f54190e0327027c826cc099209a5087f8268a09f309db07bc836ec1262113d04d18256414520197008c8378c078a0cae80c5c207c180a032f05c88012e042602268024c2e4c1262045700418403c201a093704ee8223c143a09db07bc836ec065a0333018180bfc016204dd026b8207c1436036f070c8213c1096084d076e8273c108603d50643823741c6a0e1b03f48140c09f2044b0122813ec09160eaf04d2809d403b601d3011d8097c02aa014f0113802a40fea077d004c8000c12150011802f800bc126610ef049884724246e001900228115c13b601eb049b8079c03c201ed07bc836ec19fa07bd049c8030c1922010100818041403ae02330135836cc03920eaf075f827d4035a01b500c582224172e100d080782ec4111e004901cb8068c12b2019b002582574145209a50064801e4017a00bb05cd800440ed2025702868112c0efa084f054e8390c0ef2081f04808286c05a2009c81cbc24c408ae09a3089e822bc0996082904d28102404860821012f838640a1a0f768025c06d40095) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdbb07bc8276c03da01e100f3807ac126e001104ec822ac1a3a09df006d80da413da100d080780ba41b6601c90507827d40fbe01b1034f803d401fe023301358318c00ea013101708277401ba03e504c4810341346113d0265820a4134a0d5900cf806aa081b01a3053c828a207cb09f508078403413b208ab04ed83de41b760301022e82694033e) (ReplayFast.packedGroup 1 0x1b7082d04478339c06590075826f81ce2005f07bd049c80984039e09c500e4845fc0e850011891b8472400320cfd03de824e4018610ef05c9800bc1262))))
def a6 : List (Nat × Nat) := [(4,0xb083fc1f00e806002d8152099043021010007903081600a004e024010406a030), (8,0x1fe0fd07c038013208403f01e40d206102c014006a018), (23,0x12907f83e01e00e0064826410e07903801a00c20580280104070037), (29,0x9704b015c0ac02080f007603001780b404c024), (34,0x7f83781a00cf06502bc11c04e), (35,0x1fa0b0055023010c084036810407a02c), (36,0xb083f41e00c005802a811808604202000dc05002080e006a020), (37,0x17007803bc100071036014009e030), (45,0x2820ff07e83e81f00f407803a01cc0e006f03701a00c506002d8144099047022010c08404001f80f807603901980c805a02b814009c04d02080f8070035014008003c01c), (47,0x14007f83781a00c00430210100079030816809c04101b80d406001e), (58,0x1fe0f007782bc0e004e), (109,0x5801fe0f007002f815e0a9053021c10007002c015c05c020), (197,0x17007802000e206b028013c06002d), (213,0x65828810c08402d00e803c01c), (234,0xee06f034019e0a2047021810805a02700e803c01c), (239,0x3b81bc0d0067823811604e), (343,0x1b00b804c824c110018), (370,0x16107e83c01cc0e406002c014408b0430210100066032014008203801a80bc04001e), (377,0x19d8b7a0ba0510108074022), (384,0xb803fc1fa0f006f03701b00d005c0288132088043021010005002700c005a018), (407,0x6c62d382e814409e02100e804401e), (428,0x17007802000e206c035814006002f), (459,0x17807f83f41f00e806f03701ae0ad051026410c08404001e40b00560260120070035), (485,0x12e09602b815808604201c80e2066032016808404101f00f0060026012008803c01c), (487,0x17007802000e206b02800c005e02d), (518,0xb803c010007203881980c806102e81680a004d02100e806002f011007802400a), (636,0x2e014e0a603c01d00d5067031413208604202000e406603201840a004f024011808403a018008803c01c), (819,0x2be83681740a204f02700b404201d008803c01c), (847,0x51021810805a02080f406a01e), (939,0x6c035417009904b0220030015), (940,0x2e014c07803a01800ac04c821810808003901980c806102f81740a004f024010808203a01c00d404401e), (950,0x3141580a5051025406a024), (983,0xe806c031416e0a6051026411008604200d4050018)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf23022e820ec10820843016382644000a07290206801fc013e0087800b82fca01030c9f03d881bda00db123703de84724127210ef000c800440b160065007280724036201b3064f836cc0fbe09f503ae833f401860b930545803d4192200c9006780344019a0475015580b9c06d20f4701cf8096c04e602770537828cc044a10af05c8833d41e7e050b02828091409120671032a81a940e2610f1038f82dc412360b6b04178021c052a03610075836e407be03430107801b4031a008103f2807e40a02016900d441226048a039f017381ef4039201b1064f836cc0fbe075d0061817040e2a0659033a81aa40daa1001044a812241d1e020f003680d840686008103f2807e40a020f7303944020616ea02670101828a4025e008105a481d8c0ec200988244c1ba412d60a82823ac24e4018607bd067e803d4019a00d100678032419220a8b00e4806c403660c9f06d981f7c13ea0475013b83fdc215e0895024481704010e06f68244c1bec1d1e00e30374825ac1cb9047583ae8030c17260ccb012c8096c138a0c6307e283cfc0482024b00c3819440cda06a1037b81bd40d9a06fb022e82e4409960fd3051482ea4079a082f0455829bc082e03f5011a8048c078a01368072c33f40f7a00c300eb809d404760a8b007a83244175a0ccb012c8096c14de0a330112842bc019200cf006880334047a024107a382e441e860f3f044a827d40df200e5037b8021c01c600df038f821340dc900e587a3809ec01ca06ab05e883d2204f70ffb037a82f4401be06e28072c3d1c1062066b05c881fbc10160809053b82e3c17160b8d010180394145207ab042980ab407a6045705e881434139e0447012a8122c091200df03758085c08ea041b008c8323c04f60b568429c1bfc01c600df03768085c109b082d0171802c21063065b05e88401a0cd7066d033b8037c17a2066a8072c038401c906f9811d8089401860275012d81fbc04b20241011e842bc146601d903ae827141f8a0651033681a840dee06f502398242c171a0b7f037c81dd401ca0a29007483c8400da06fb05a580f34105e08ab03b281054024201388074c1b7c074600ea8072c039401d20cad07018085c0f0b082d0058400e60ee200388032c43bc23921237000c800440b160cfd03de824e40186006500e4802cc0b3607db0391831340f0a050b007e808ac10430c91085782076073e0cf483edc36cc0f7a093900e481f7c13ea075d067e8207c0d8a06ab038b8196c0cee07db007e808cc04d60d9b0870829bc1722101083edc1d7419fa07bd0061803d41922081d0064803340f66026103ed4207e1d5e0e8a840ec33f401860c9103d981ef401ea00cd00688033c0192075d0665845fc1e7e06c5035581c5c0cb6067705c8828ac14de07f38115824820b370db303de824e4039207df067e8030c0362059b0338819540d4a0713087881af40f0a1179007e809840456023d0120803d404b60a330064803341ba1059b83de824e4193e075d067e8030c0fe600f5007e808cc04d60a3308578096404b60c6302e080904049606c1038a819640cea06a902cd41fce0f7a093900e4806c4193e00b30155836cc0fbe09f503ae833f4019200cd040e8098404ee10af02e081fca103b00cd00688033c0192075d067e82e4c175a0ccb079f82e4414de022b08df811740ef607f3836081c540cb20675035481f6e1b360a2a8059c36cc0f7a093900e481f7c19fa00c30059819c40caa06a50389843c40d7a06f703c2845e4006b00fd0130800d404b500b38059836cc0f7a093900e481f7c13ea075d067e8030c0f7e026b0130809dc01ea0c910870829bc019200d1006681ecc17220f3f012281f64055a03d3022b83abc139e0447028381f6c237e0e5f08d8822bc17c610f883edc109409fa04b9052b41f660d8a06ab038b8196c0cee1179051541efe0eba0cfd03de8030c04b2025b08bf83cac1e9a023d012083fec0dfe06ab032d80934006a00fd01198366c14660ff4801ac09340482023d067e81ef4018600f5064883374019a009103d9802bc145200350115828ca01670939005981bdc20fa07848059c1ef412720c9f067e802cc0466026b0857827140f6305c1037d402ce1b6607bd049c807240fbe0cfd006182e4c01ea0c91006681ec422fe00b283d8c1ef4039201b1064f81d7404c2027708578170408060921036041706115611e48059c24e4018607bd067e803d401a200cf05458327c1b6609f50665827141f8a0f37079f81bec099203cd0417822ac242a04b9046f8467200cb10ef08e4848dc0032001102c5833f40f7a0939006182e4c03ae027500ed8073c04760a8b007a83244175a0ccb012c8096c14de0a330112842bc019200cf006880334012a11bf011e8090401220b9103f783cfc08e6046708d8817040556039f00598143c19ea0785022e801940ef601b700d983a6a0f0b118b08784019605560939067e80894146600c305c9811740ef607850618801940d8202f1879081ad200cb075d001a82f6405e20065066281b8c16f5078581558030c01de003508178177c0d65077b83ae80f341156121504d381aee183603f4834ec233c097105df83348202c101a0f9f058f81aec0c9e069d036080d5c0b93088d047f403be0eba02f100328269c198a048f0077817160f4e00ea82e0c030c04b20241011e8096c0eba0b9301ba816b4138a00af001a81af41e56045d015680f4c058e042304e7416b60ca2066d035081bd40d6e059b86cd8242a0b17080b04048203419fa07bd049c8030c17260661033e81ac40e360cb3039382c840e9e03e503818161421260a69039c8162c03920c9f00db83a2c0e85058b833e8202410160661059081c6c0d6207bd00618075c04ea0a8b07ae81b720b0b07bd0061803f4039e0571807a832441b6601c90064803340abf07df087240f9619fa07bd049c8030c005e10930174c036c0e860bd1037880b8601be019f8648804c603ae026b006ec45fc039100db867e81ef412720e8f04e28324c0de2027506c68038c01b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa29001c81cd4105a02e30199808240236003f0186812ac16b20941013c40176246e10ef08e4824e40032001102c58019401ca0db303de807240fbe09f503ae8202c1012080d067e8030c17260c9f00d9806c400da00fd0081808cc04d60a6f051980894215e0bad06658096404b609c5063182e440506024101288092c1e7e0cf5006882284010202ab017380da41e8e039d01cd824ec067e00eb0338819540d4a0713087881c7c0e4206e5053b820bc1e460295041d821041086087b067180f7408260c8f01c480fdc07fa027d038e84054081a007f068380cec16aa0901045f80174004204bb001c83d4a01d70369017380aac039201b1064f81f7c0eba05c1038a819640cea06a9039983ea40dd2) (ReplayFast.packedGroup 0 0xfe16e20b7900718037c049a00af0073828ac112a04c9025f806a40dda))))
def a7 : List (Nat × Nat) := [(26,0x9483e01e00c005402000f207503881a00c205f02d01600a004202080e006e035014808802400a), (28,0x9401a00700300148098048005), (31,0xb885002500ff07e83e01e00ed07003701ac0c906002b4152099043821010007e03e01e40ee07203881b00d006403081740b405802b01500a0048021010407e03a01c00dc06a030012008803c01c00c0048014006), (46,0x3fc1fa0f8070026410e08403f01e40c205802b814006a018), (50,0x3fc1fa0f807002a013208704201f80f206102c014006a018), (67,0x5c02c01520a604400d404a005), (89,0x16007f83f41f00f0070030016c0a804c821c10807903881a00c20580280120082035), (109,0x3fc1f00f0070030015208703c81c00d006102c015c082037), (110,0x1780b003fc1f00e006b832413208704001e40d006102c0140070020), (114,0xb083fc1fa0f8078030015209904382000fc07903881a00c20580280120082035), (116,0x13e07f82d80fc03f01d00d805c01e), (119,0x1c00df06d03581920be05b825811008703f01bc0cc05e01f80e806c027), (152,0xa083fc1f00e006b832413208704001e40d006102c0140070020), (207,0x3fc1f00e006b832418009904382000f206803081600a004101f00e0060020), (317,0x1920b6054826410e07903b810c08203f), (368,0x7f83e01c00d7064830013208704001e40d006102c014008203801b80c005e020), (372,0xff07c03c01c00c906002a413208704001e40e006803081600a004101c00dc060020), (376,0x2e00f005702a0100071034014009e028), (498,0x1fe0f807803801920c004c821c10807903801a00c2058028010406e035), (570,0x2c014007f83f41f00f0070030016c0a904c821c0f207103401840b00570280120082035), (580,0xbc85801fe0f807a83c81dc0ec07003701920c005c02dc15209604382000f807903881bc0da06a03401840b0057028010407e03a01a80c005801c), (687,0xddc57d051017c0ba04201f80e804401c), (696,0x1bb8afa1600a003801800a204001e40c2058028010808203801a80c0044020), (706,0x37715f42520e0060028810007903081600a004202080d4060022), (709,0x3fc1fa0f8078038018009904382100f207003401840b0050024010406a018), (717,0x16007f83f41f00f0070030015009904382100f207103401840b00570280120082035), (726,0x12805b02a00f207203501a00cc06401b00d4060006), (736,0x16007f83b81c00cf064821c10006102c015c0a0020), (738,0x9f02f813e07e01f80e806c02e), (740,0x5680a703381920be05b82bc15a099044021c0e407103301900bc050027813408403a011007002400a), (751,0x5381f00e006b03381920c005f02dc15a0a804c822010e07903901c40cc06403081780b0050026810407403501800a0038005), (821,0xc905b02a413208702b010407e013), (846,0x3e01e00e90730314150068), (861,0x7c03c01d20d8068032418c0a805382200d0048), (957,0x7c03c01b00d50678324150096044021c0d0048), (962,0x5f02c015e0a604381c40de04f), (991,0x5e02c00ff07c03c01920c005b02a013208704001e40e2068030817c0b405802b0140082035), (1004,0xf806b02a010007903a01a00b405802b00e80700350180078038006), (1005,0x2c00ff07e83e01e00e0064830016e0a804c821c10807903881a00c205802b0140082035), (1017,0xb882a00d003801a80c0052005), (1038,0x7f83f41ec0ee06f02dc0fc03f), (1039,0x16007f835c1920b704c821c10006102c01580a0020), (1040,0x5c02800ff07e83d81e00de06002dc10007e03c81c40d00610280104070030), (1048,0xc905b02a413208702b010407e00b), (1065,0x5b81dc0d605b02c015208703f01c40de06a033015808203f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x649059082bfc1c5e074f0147809d404760c63012a8097c0d260243009781a54067607f9028b814641e2e0a1300fa807dc136d033f844d82fe417e9033b85c88090c047e0245034a814c40a5e047301bf80c360d220301810081a1204fb01eb03418031c018209bf061e409560cca0681032581a3c1c56121500be81a54199a01bf8121832040d11012f834d804bc044d017d81e68359a025f089b034d827fc0d0e00bd8416800fe05c6001981c7802c2002311c9087782e4c246e093903de8006419fa0011001f824c413b6017d04ef8115c042e01d906d9807241d5e07df0107808cc215e012f005e8052e0ebe100c805ec33f413b6023308578030c13be026b0505833d4044a025b03f7809640482023d051981f7c029a0b8900df802f41e42039b04ee404be08ae0d2100da8020c025b09d9008bc22ac121d00bd8061809ac04b609df050580964047a09db067e808cc044a07ef00a68090414660b8f012a82e24170e0b8d04fa829bc05060ccb05c883cfc01a210af067a822841efe0bad04d28045c020a010303ef83de41b7610ef049881ef4037e0f2100a582774111e03a104f7809ec202a01a30097804b413120a29054e80e1400f2009f080981dac0ed200bc804fc1d8c0ec2009e813dc2694134601a901dd83dac0f4a0d6b05e58206c1092086a80ecc24c413be045700a68276c19fa07bd00618075c04ea01d900ed808ec151600f5064882eb419960259012d8282c14de0a330112842bc131200c90068803341efe0f7d04d2808f4048207ef05c88225419ea100d05c783014090e0255070c8276401c2084904278212c085e09cf01f380f5409f1021784ef8053413b60f7906dd833f40f7a09390061824dc03720db300e4827d40fbe020f007e808cc04d60d9b05ec8438414de0a3301128096404b60a0b05c8808f4048207ef080882e3c1b9e02548107c1ef4018600f5064881ecc0d3e0d3f06b0406e619fa00c3013a8073c04760e83012c8096c1b360bd90519808940ede023d012082e7a02fb11c9001f8276c00221237000c833f40f7a093900618017402fa026b013a809dc151600f506d98072414de098903ef806c4112a018786de81a7a02fb11c9091b800640022003f002e8053413b610ef0498833f40f7a0939006182e4c175a0ccb012c8096c138a0c6304d2808fc048202510125824cc08ba03690157806dc03ae023306d980724193e0f610537828cc215e01b300d88061c02fa09d9067a822ac073609dd00ef834f400ce075f05c5806e200cf09db0119829bc17220cfd0112828cc029a0f7906dd84054025e0989044a823ec00ce0d1f07bd4077e13b2008300ef8386200cf00fd03b88005c00720067054e406e613b208ab05c88269408ba02af04d18080c077603010219829c4119208b9070f406de13b60cfd03de824e401860a8b007a83244131200d107be822541c320c0505c88132c14de09a3011d836cc03920197007540176029a09db07bc836ec19fa07bd049c8030c126e005d007e8075c0466026b05ec8366c1b660c9f0870829bc1466022508578096404b60c6304fa82e440482024b080882e341226021680a6c1a8c201d005d84ed833f40f7a0939006182a2c01ea098900688017404ea027706d98072414de07df00d882e440d3e088704458350a00bb0cfd006183244127207bd007a824dc13b60f7906dd8096404b60c63012083df40496100d0807801741b6601c903ef803ae0362069e802ec33f4018601cf011d83a0c1b360a3304fd400fe0022123708e48006419fa07bd049c8030c21de0b9303ae8162c00ca00e506d98072413ea005d001f8040c0466026b0537828cc044a10af05d68332c04b2025b05c880a0c047a024103f783cfc01a201b708bf805340d560717032d819dc0e7602ab01b48143c01d6090b05c781174127e02c7000e80954000a0cf680dbc202c10120b930391831340e4202ad0505833d408a2044704508247c07b60ce3038f8322c1e420299053e81b92029b09f50119829bc0506026b066582e441e7e0cfd01128030c04b607ef012c80904047a0bad0857828cc0fbe10ef007281d740f7a117f037f81aac0e2e073b07fc8094c170e0b89022e806e4036e01b507908053402960cf5010781e740352012f054e8038c0ee203c880dcc264c0102073500dc83da2041f0717035582e340e760677032d81f7c1016080903768085c105a088f017180cc4036a00b10451828a4074207a500d1821ac0e5a03bb00c6c29c411720432801fc0174246e07bd08e4824e421de001900088162c00ca00e500e4833f401860b93054583244007e0f4701cf8096c04ee10af007581c8c189a01698285833d201d7081f053481b640e6a0895079081bb400db082d0541400fe246e07bd08e4824e421de001900088162c00ca00e500e4833f401860c9103d9803d40192005d06d981f7c101608090406800fc1fee08950036819c40caa06f705908038c01be06e50416802be05c603fb0199401b613ea00c303de833f401ea00cf0068809dc14de0b91079f83fdc112a10af0112828cc192207b3006680324151607df0877803940eba066b04188246c16e60b7701bc80204036e020d042980f4c08ae0bd101fc812c400da0091879081b7a00db0f49012282e44112a07b303ae82e4c01c600df067a823c40dc6006d00fc83dc41776082905d28140200db07df05ba8080c025e006c8040c06fc141e007f875781cd200db0a2b05b18083402960a2905a483eb40ee20b990015400fe246e11c9049c8030c0f7a0019067e803d401a200cf064882a2c00ba10ef00088162c00ca00e506d9827d40392080d05d68332c04b60f3f001f81c8c0dee0c4d039081b44055a050d03a68038c01be0cf50264812fc1c3604dd0372400fe002211c9091b824e421de001902c58019401ca0db304fa8030c0f7a0cfd007a8033c01a20ccb079f82e4414de022b012c802440482023d012d82eb403920c9103d98033401920a8b002e81f7c0eba117f0335820c404f606ff0355800fc0db1) (ReplayFast.packedGroup 3 0x1cec08fc03ce01e102ab81a040cfe068d0331819940c92064b059082bfc1c5e074f05c880cec0a4e0f1701bf80e1603ee068481a1c226c06850361844d8155c0d02067f03468198c0cca0649032582c8415fe0e2f03a781a6c051e068f0715809d403b6023b06318095404be06930121806bc0d2a07f900c083c5c0676022701a1c084c04220f1a80c0c0824173a02268097c1a6c0cca0681032581a3c1c5601eb03418226c04fa01ed0147804bc03920c9f034980f341156121500be809541486069500c0809c4048600030087805b2025f066503408192c0d1e0e2b034d807b403d60683019f81a24049e089b013e8079c03c20557033f81a340cc6))
def a8 : List (Nat × Nat) := [(8,0xff07e83e01c009904201f80f206102c014006a018), (12,0xff06082c015e0a604701c40de04f), (31,0x1fe0c105802bc15208e04381c40de04f), (46,0x3fc1fa0f807803801800a804c821810807e03c81a00c205802b8140082035), (51,0x5940a083fc1fa0f006002e01520a304c821810808003901a00cc06402e814009a04101c00d405e020), (54,0x7f83b816e0b005782a410e02e), (63,0x5801fe0df06702000c205802b014009c020), (64,0x2c015e07f82000fc06102f81680b0056028013804001e), (72,0x2e00f005b02b8100071034014009e036), (79,0x9a02d007803801a80c8012005), (87,0xafa140064030017c0b005782a414408e04382000b404802080e807003501800b804001e), (94,0xff06082c015e0a904381c40de04f), (117,0x14408604201840be05a02b810407a035), (139,0x3fc1dc0d7067832411c04e), (150,0x7f83b81ae0c9047021810804e), (151,0x7f83f41f00f0070030413008703c81a40c205802b81400900350180080030005), (165,0x218108023), (166,0x218108043), (180,0x7f83f41dc0de06b82f816e07e), (190,0x3e01d00e006b033c192098044021c0b0048), (192,0xb805381e00ce04001c40d605e028013c06000e), (195,0xb004302100da05a02080f406a01e), (198,0x1e80ec06e036c1b00d506683100a804c), (219,0xa003fc1fa0f00700300152099049021810807903b81a00c205802b8140082035), (220,0x2c20f8078030015008003c81c40d00580280108082035014808002400a), (223,0xbc03e016c09804001e40b005702a80e006a018), (236,0x16107f83f41f00f006002a413208604202000fc07903401840b00560280120082035), (239,0x7703781b00d00510264124088043021009c018), (263,0x5001fe0d7060026410c08404001e40c205f02d010406a030), (267,0x3fc1fa0f807803801800a804c821810807e03c81a00c205802b0140082035), (298,0xbc03e01d00e006782a413008704001e40b005702400e006a018), (317,0x15c07e83d01d80dc06c035c1920ba04f021810807c02e81680a804c), (318,0x160098044021c0f207103480e406a018), (384,0x15809803881b409a018), (390,0x1980ac04c01c40da018), (413,0x4001fa0fa06082600f207503881b406a018), (415,0x74030416e0a9044021c050018), (417,0x1fe0c1054826011c08703881bc09e018), (432,0x16107f83f41f00f007403801820a904c021c0f207603301900c205802b814009003801a80c003000e), (450,0x15809803881b40d6018), (462,0x1fe0fd07a037018209803c81d40e407103681a406a018)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf170509807dc03ea07f706c88074e0d22031500e8c20a4065101cf85c881a0c113605570340819fc0d1a06630332819240c960b21057f838bc0e9e068f071581a140402001d00fb81a441e2e08af029581534147a03f301d28335405f9006f834d824d40cca0681032581a3c1c5601eb03418226c04fa055700f680f4c051e0fe700ee8074c0476006f0349822ac242a0e5101f981a5409c204db00878090c0006022708e8805ac1392069104fa80ef41c6a03d48037c08ec03a601d100ee81a6c051e0935033281a040c96068f0715807ac0d06089b013e807b4067e0689075f8155c03ce01e1033f81a340cc60649059082bfc1c5e074f07f380f9c044e01b100e78097c0f26078d03c781e2406c2068501bf8298c07660d9101c981a1c00de00ad014283d5c1e2e01da8142c1a1403fa02850348826cc073b0021004e40d860d1e093501e9819940d02064b071583f9c0402001d0348822bc1c8e03f3034a8043c00060b3c80e7c08ec03ba069b00f581a0c1136055700f681a3c126a03d30147819940d02064b071583f9c172201b100e7807cc12b201f7034881a14067708af04148391c06fe03f3055280c9c0d2a010f0001805ac04f309f5050c8149a039f0b9100e9807740cca0681032581a3c1c5601eb03418226c04fa055700f38078403da067f03468198c0c920b21057f838bc0e9e0f1700e781a1406fe01db00fe80a140d2208290723826cc154a0695012ac0084196901db85c883db41906013b034a4073e0d1e03d30147819940d02064b07158080403fe069101ea822bc1c8e09f501f981a54021e0ec280d8c07ac0d06089b02ab8192c0cca0243019d80e740d2a0517028c83b640a420aa08097c47240022069b014783f9c126a10ef034780d840f7a07d500978076c03620275013b80eda036310ef00978076c0d3607d5034780a3c0f7a01cf08d08030c0d02067f03468198c0cca0649032582c8415fe0e2f03a782eb419960259012d8318c0d2a023f01208092c07920db300e48327c07f20f6103ef806c40d260fc1041780f341156025502708137c09b604d506cc808cc046a04b1034382a2c01ea0c91062b825040d0a00c900688033416e20b79079f806a404f20b91026581dd40246013705ac81d9400c3006105a840f260d3607d50340819fc0d1a06630332819240c960b21057f838bc0e9e01d7011d82a2c14de0a3307ba82e441ed901db834d81f540f7a00c30147819940d02064b0347838ac03da01eb03418076c04d6027506488327c07f20693026f805f40d0e0ccd01d1c037c0d1101db834d807ac0d0601ed03ea81ef40186028f012a81a4c193e01d7011d82a2c19220685044a8076c044e09ff015fc084c0d0e082d07a24076e0186069b014781ef403da01eb0341809540d260c9f00eb82a2c0d0a023b00ed806bc03ce01e103ea819940d02064b0347838ac1722021901d18097c049e0251034480b9c12be02bf04ac806040fea069103c180554115e0bcf01ec832f2057f00c303de81a4c193e01d7007a8033c15160c630340819fc0d1a06630332819240c960b21057f838bc0e9e0f6d062b81dd4057e0d7d026e81a1a0747069b010c82e4403d60683006180a3c0f7a01ed012a81a4c193e01d7054581a14112a07d5007a80344019e0c91011d8318c03ce01e10340819fc0d1a06630332819240c960b21057f838bc0e9e068f07158090c048a0695079f81fe408e6069104ac81dd4057e0687017180e8c065a04dd04af8315a025f069b03ea81ef40186028f087781a3c0aae012f00e784684085e09c5012c8096c18c6068901288092c071a03c9011d80724193e03f900d981a4c0a9a0255026d812c4128103c981208155c0d3607d50340819fc0d1a06630332819240c960b21057f838bc0e9e0a6f051980f22039f069b00e7808ac076f10af01fc40d8623920011034d80a3c0cca06810325843bc0d1e0e2b049a81a2c0aae036103c881e540f1610c303e981f3c0f920835042181a0c0d0a068701bf80b8c071e032d06f280edc09be04e303448031c0d26024f00d78327c12da027500ed807b404be096704ba80f760486069481b0c00440d16055708e481a6c051e066503408192c21de068f071583f9c126a036101ee8226c085e03f700628031c0182068906f480b9c1bca033f018280dfc09620e568217c155c0cca0681032581a3c1c56069b013a809dc04460225085782e4407fa0693041780f3411560117062e832f4082204b10255806cc091a0e3504f5827f413ea04018141814aa07fb069b079080d0a07f30c9f02e081a4a07ef068b044d8155c0d36028f03258199404b209f90121808fc048a0689034a831ac1bca087701c180dfc2422068505c880074243d03dd83458155c0d02067f03468198c0cca0649032582c8415fe0e2f03a783f9c0d3610df03418468422f202610115808f40482025b05198088c049603c9878b80cea06c3066503408192c0d1e0e2b07f3824d40d3601ed00f08079c03d60683044d809f4067e06890127804bc0f26078d03c781e2406c203c9013880f740d26082f01e6822ac242a017d04238290c0d2a048701218000c082e11d1020081a4207bb0277034d807ac0d06028f049a806bc13d603dd011380f9e0422034384d880d0a07bb09f500d7809bc04ce0935033281a040c96068f0715807ac0d06089b013e807b40aae0fe7010c80a0c12ce03d501ee81a54033600030348822bc148603bd01df838d4167202eb01efc0084060503dd833281a040c96068f07158485412ea122d045781a4207ab0b91033281a040c96068f0715814ac147a038301bf81a140402001d0348832d4115e0975034a40f260d3601ed00f08079c03d60683033281a040c96068f07158226c04fa033f03448093c025e078901b081e340aae067f03468198c0c920b21057f838bc0e9e028f06318095404be06930121808fc048a01af034a827ac0ff209f501a180e74044e023701168259c12ea08af0348810841e2e052d01c180dfc14e6068481cec09140739) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f834382e44009e001d00ff8013419060071034a8029c19690315834181a040cfe068d0331819940c92064b059082bfc1c5e074f0347838ac126a06850100807dc0d2208af01f980ef418ae02eb08264073e17220683044d8155c0d02067f03468198c0cca0649032582c8415fe0e2f03a78071c1d5e09f501418073c06fe052b028a8145c0a32) (ReplayFast.packedGroup 1 0x4f87f383c5c009e00a700fe80a0c0d2201cb0414806b40916032905148154411de0d068053c1a1c1722068307f383db4190601db034a805cc21ee0a5d001082e640605))))
def a9 : List (Nat × Nat) := [(39,0xe0616008003fc1fa0f607603a01c00d705e02d01600ae056828813008a044021010007e03c81d00e407103701b40d406603201840b0050027810807c03801a80c005e02801100780380180090038014008), (48,0x17102800fc06002f0158080018008), (55,0x1780b083fc1fa0f807803801ae0c104c02100f206903081600a004802000d4060018), (151,0xff07e83e01c008403f01e40c205802b814006a018), (216,0x1fe0fd060826010e07903a81c80e206d034810006a018), (231,0x5801fe0fd07b03a01c00d7063030413008003f01c80e206d03301900c205802801200800350140080030005), (232,0x3b019a0bc05802b415402c), (233,0x1d80ea05e02e81600ae056828813008a02600b0054018), (298,0x13405a02940f205501e00e006a005), (316,0x2000ff07e83e01d80d406082f01680a505102100f8074030817406a005), (322,0x9a03f41780b405802600fa07403881b407003501900b0030005), (351,0x3fc1600a904c021c0e206f02780fc05c018), (394,0x3a018c0b0056026010807203881b40cc06402400d4050018), (413,0x5502000ff07e83e01d80e806b83341920c606082c015a0a9051026012408a044021c10807c03a01840b004801a80b0030005), (417,0x1fe0c1054826010e071037813c05c018), (462,0x13405a02940e803c01c00d4064005), (465,0x16c09802080fc05e018), (490,0x26810007e83e81d00dc063030413007c03c81c40da04801c00d4030005), (494,0x1a809803c81d406a018), (495,0xe805802a414c08801a80a004a005), (499,0xff06082a413008703881bc09e018), (507,0x2f00ff07e83e01e00a904c01e40d006102c015c0a004001c00d4030005), (510,0x17007f83c01820a904c021c10006f034014009e018), (512,0x8003f41f40ec06e02f00da05d)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50d04fa81024014e002108a3803441e7e050104798081c090e048307104081e088a0c7d0158805d606e602fe8053c333c06e602fc8021c1a0c0d1e03d303ae819940d02064b0715808f41d7e025f034481ff40ffe02e7015882f3c12ee0839041b81a5407e60ccf017f8000c021e0021016f805b400830175004c400f6002211c9034d807ac0d0601e700f0807b421de068f049a804bc0d2e03d30340819fc0d1a06630332819240c960b21057f838bc0e9e028f071583f9c0aae033f044d81a2404fa006f001e81ef4008607e903f1808f41d7e0249003d8099c04ea027706d983abc044e09f5014182e4407aa0515028d8010416b6037f02938029c0462069500cd81a441052020704d9408c6089e041b027e808be089a01b1828382c5a014f00cb030d800741dc9004383de81a3c0d36093500f581a0c00de066503408192c1c56089b013e807b4067e068902ab8079c03c2067f03468198c0c920b21057f838bc0e9e028f07f380d84008600a7011380dfc04660235011d808b404620db304fa806c4038e069508888090c187e04cb0414826cc0a4e0207855282862038f068f01e9819940d02064b07158113c1c8e1215052b81a440d2603c503ba830520363089b033281a040c96068f07158032c0c36001d03b9803ec00aa0cb501c98037c0c260695034381fe400e302e301994010e0d02067f03468198c0cca0649032582c8415fe0e2f03a78078403ce036100f581a0c1136055700f681a3c126a03d30147838ac1fce0b91018a807cc03ee01f501bf81a44115e0e470414826cc07e6069505528043c04860003013c82652007b0011087781a3c2392069b049a804bc0d2e01eb0341801bc1136055700f38078403da03d30147819940d02064b071583f9c007a027101328099c04d20275013b8089c1722004303f1807cc03ee01f500d880c54067606908037c0f9c0d2604870026c13841ff90043849a819940d02064b0347838ac03d601ed034180cfc0d12067f03468198c0c920b21057f838bc0e9e01e100f380d8400f60249011e8226c04fa0557034b80f4c0eba0fe705c8808640086079303c781e240f6e006f01bf8298c07660d9101c981a1c017200bb003882e6c06f20b990026825dc040e0303014281a5404060021087b401be126a066503408192c0d1e0e2b00f581a0c1136027d02ab8079c03c201ed07f381a140082020100ff822f40a2a0691082680f54115e0c490027c101407e5004385c8824d40cca0681032581a3c1c5601eb00f681a0c067e0689033f81a340cc60649059082bfc1c5e074f00f08079c06c2007b01248226c04fa0557034b80f4c051e0fe700e383abc13ea028301ea814540a2e051905098010406fe0965053180ecc07220393029e8409c0172000505cd835b405450041834181a040cfe068d0331819940c92064b059082bfc1c5e074f0347838ac126a0685010081a44115e03f301de83aec2099003d8008847240d360935033281a040c9610ef0347838ac03d60683044d809f403da033f03448155c03ce01e1009781a5c0cfe068d03318192416420aff071781d3c0e8e028f071183afc009e00a701bf801bc0f26078d03c481eec0f6e03b306c880e2c07220393034382c0c160e0749056580d8404160227011a808bc00e2003d0021801040ff60afd057d81d2c1c520ac5056b82c2415ba09e7042c8209415e20329026581a44032e013481b0c1d44050e08bf045d822f414a10287862b8076e118a08c3004ec2c641625006f8877847240022012f034b81a6c051e0935033281a040c96068f0715807ac0d06089b013e807b4067e0689075f8013c014e037f00378155c07a60fe700e48071c1d5e07df04fa8259403b607e701b08097c013a069307fe820bc11561215026d8105c07e60695088880ffc187e00d981de802b61c6a052a804ec143412ca07df01bf81a0c11360557049a80f4c0cca06810325838ac0d3603e700da8089c045e0231004e8145c0a320a1301d9836440726054103438399c14ba094105cc8257a013b0683044d80dfc126a03e701d280cfc0d12055707f38198c0c92054d067880e4c0d0e0781052e801c4173200ad002082edc06060b69001080274050e00d881d2c155c0c96066501db8145c0a320a1301d983644074903b782a6833c4074b0393034381e04073b003d003840d8606fe089b02ab808fc048a01cf02938144c0a2e051902648284c1c3603b302a08399a03b710ef08e480044025e0697034d80a3c126a066503408192c0d1e0e2b00f581a0c1136027d00f680cfc0d120ebf005380dfc0aae01e700f080f4c0cfe068d03318192416420aff071781d3c1fce0f1700e78097c0a1a054d06788154407260687010a8089c045e023100ed81a4c036a0781052e828a400e20b99005681f5c176e039d01814076e0d02067f03468198c0cca0649032582c8415fe0e2f03a781a3c1c5608ab090a8136c07e6111101de8315a03a701b503c08296c145101cf811f84542014f069b00f581a0c113601e700f0807b40d1e093501e981a040cfe068d0331819940c92064b059082bfc1c5e074f0147838ac1fce068503b98029c222208af01f980ef4209a02e3017581a1c18ae01cb8105800f402e702270116827a2014f068503418226c0d1e093501e981a040cfe068d0331819940c92064b059082bfc1c5e074f071581a6c089e0e47090a8295c0d22069301e080f9c209a0227017180bac045a068707708315a009f10ef08e480044025e0697003781a6c051e0935033281a040c96068f0715807ac0d06089b013e807b4067e0689075f8155c03ce01e101e9819fc0d1a0663032482c8415fe0e2f03a781d441fce0b9100d88097c0a1a01cf03c981e3c0f1207bb03db80c5406fe0a6301d9836440716039300538013c0d2608ab07288136c09aa0c708053c192c0d0207e700fb807d40fee01d28027c1a1c06fe021905c8824d403d60683044d809f40aae01e700f0807b40d02067f03468198c0cca0649032582c8415fe0e2f03a780a3c009d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x121500e381a440d26023504ac4015601960a8b000e81dcc01fe023304ea8015203e70681033f81a340cc6066503248192c16420aff071781d3c0d3601e100f380a3c0d2e01ed00f581a2c0186004301b081f9c19760683034780f4c1c560b9100f9807dc03ea07f5034281a44112a08af0723820a407e6069505d28043c077a024300018097c132a) (ReplayFast.packedGroup 1 0x20782868043c077a00a704e582654004209f508a3803441e7e050104798081c1d5e0487011d831840d2501c7833281a040c96068f071581a6c1c8e))))
def a10 : List (Nat × Nat) := [(30,0x3fc1fa0f8070030410807e03c81a40c205802800d4060018), (32,0xaa82d00e803801a80c8048014), (33,0xbc03e01d00d704c021c100079039816009003801a80a0030005), (38,0x7f83781ae0cf064821c0de04e), (39,0xe806e834019a0c90630234110048), (42,0x1e00c004001c40d806b028010407003501800b4040005), (55,0x1fe0d7064830415209804381c40de018), (56,0x5f02c015e0aa054823810e02e), (78,0x1c0c1e40ea07201c80d4064), (83,0x3e01d00c005a02c01520a404c0220070028), (86,0x2000ff07e83b01cc0e406e02f014407c), (108,0x8003fc1fa0ec073037019a0c906282f014407c), (185,0x7802b010007103701b00a003501800b405400c), (186,0x7c03a01800b605a02c01520a604c0220070028), (216,0x70307f83dc1d40e406b81a80cc064), (227,0x1e00e806b835413008704001b00d605002400c0030005), (229,0x7802b010007103601ac0a003501800bc05a00c), (231,0x8003f41f40dc05e01e40ea035), (233,0x9702b80e406e03501980c806102f816809e04201f00c005e02d011007002400a), (237,0xe060e707201c80d4064), (249,0x17807f83f41f00f0070030013008703c81b40d206102c01580a004801a80c0030005), (259,0xff07e83e01e00ec07403801ae0d4066832418c0c506002d01600a904c022010e08003c81dc0e807103601ac0c205802b01540a004101c00d40600280100060028005), (279,0x70307f83a81c80de06c035c1a40c603501980c8056), (323,0xe060e403901a80cc064), (432,0x70303901a80cc064), (462,0x12e05701b80d603e01800bc05a00e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25f035a80fe604de0a0881eac47740d8206bd089e80f1421f60df108ea8224423ae0787050381ad2040f10ef05c980044040e019105ca80f24018600c500608443421bd03c9845b8448407920705087881ef40526113108978131c0e3a112b06b740f260aaa10d1045b844840eba0809044182e4c08be03f101f78204c07ae081701e6824bc12ae0349018a81e54113a089301ba80afc050a029300e2835d40d7206cf038481c2c0dc2000503b88005c0ee6010f01dbc1e0416a50315845b835dc205a0846815fc0d24116e045f05c980fc407ae081301f7843e40aaa10d108908202c11060375014280e94000a03150773832740e1a06c50437812940fa202be81d2c202c1012080d0853840bc204207bd012182a9c000e08570428821641dee038d85458005406e700cb04c740a16101a03c1014280cee0fd20e1a818ac0014116e112104058220c1726055504d48327410de086d02528211c0f2a02b103de80afc0d6605a9036140afe0f7a0771000b80afc0dae0243087b8451c1d4200cf081883112057f001703b882a2c0ee600cb059a8451c19ad02b1835c81b3c0ee2001708dc40a1608be08b7040582024101a088305c98155408d603c1021580a64084e1197025282a041c360e37023f83eda0323080b04048203411060b930330819f40d62071b065981c9c1fd20711059081d3c08be08b3002180fc421f20cfb006181ef4052603ef01eb8205c079a03d903a1824bc12ae073900d780d2404920c1303818093c04f2025f0135809cc04ea00f5066e832a403220dd70066809f60fc20e4c813cc1c44018608b3040582024101a05550121808fc048a073f023580f04094a0e35023f811e4039e053106a982e441d1a06dc8124c3fa4000a072704598117c172603f101e681ce421f2074300d782064102e03d70409833bc07de0711014981ef401860cfb04068220c0aaa06c9000b80924108e027903ba81dcc0e6206dd0236844f4099603bd039f826a41c6a114704378033c0a55027987f481b24002e0771038880a4c0f7a00c3067d82cd4167e0b3b054583244006e0377036e409261fd2001703b8800140e220cfb02aa81de410da0b350603803d408d603c102158033c01a20231871a814b2040f001104418155421de003d006180314018e00c1086f831ac21ae0702801ec20341726003d045b82e542242089f0530835dc1ade0e8102608131c00de10f1036881b940e3a001d03e1808c40492020701308098c151a11f30882843f40dee0771088d800da049310f1044182e4c0e46045501568361c058a041908a9408c6172a0293087e84402040f089f06bb822dc22420d6f0260801bc0e3a0c3b038f843c4101a0e810289806bc040e0721087a8090c0006019b087e8474403bb01dd06eb4081e11060555022d811ac1e1e0a81037b84074049e012f80e78097a00df080b04048203411060b93022f80fc421f603ef04098205c1c2a0dff04ab817b40c4a086d04d4400f610160809040682e4c0e4e0fe9022f822cc008603f10677843e41026081703a1824bc12ae03710002801bc0d92003d03b88005c1672077903b9830d41bfd006f814580a4c241d004386728477a007b072704598117c1016080904068220c1726055501f880fbc07ae0817049780d9c0e06024f012f8090c0e7e046b01e0812941c6a047f023c827f4039d00118877847240022068f034d824d41fce028f009781a5c007a006f0345832ec19fa00c30021809ac04c20275013b82a2c192211a1075780894215e0685044a807cc038f0ffd03494010e0186068f034b80f4c0d02067f03468198c0cca0649032582c8415fe0e2f03a781a6c051e0e2b012c8096c14160bad011e809040d2a044f05dd8010c0d22036103f3807d4146601c7011d808ac1d5e11a106748080e0962012b82558386a00df003d0008804bc0d2e11c9034d80a3c1fce09350325843bc0d1e066502ab8080c02560261013a809dc040e079503e981f3c0f920d9d034181a140d0e09f5003780dfc05c6038f06ef82e440506052b03ea8430c105a033301848145c14250207834d8468400de02248101c24d4018600c700608437c0d12038d028580726056201a9817380d7202570557087781a3c0d2e03d30340819fc0d1a06630332819240c960b21057f838bc0e9e069b0147838ac04b2025b05058090c047a0241034a8113c17760691002180d8403ea012b03c881f4c0f9206830343801bc05c6038f06ef806a40faa10c280d4c155c0c960665041a821f410ee0c8f07d782fea0257069b034781a5c07a6066503408192c1c56044f05dd81a4403ea07e70147828cc038e023701158468400de04b102558386c19d2048b024383604084206928021c1a5c0d36028f03f7809340fe2068906178122c090e0d830349400f621de00110347824d4025e069701e981d740cca06810325838ac2392069b00f6807ac0d06003d03ca81f540f9e07c9034581a140d0e055701bf820b405c6038f063a80ccc1cc6030905e68210c10fa0a13064780fc4090604370678400f6002211c9034d807ac0d0601e700f0807b421de068f049a804bc0d2e03d303ae80a3c0cca06810325838ac1fce0663032481a34007a068b065d8030c0086026b0138809bc04ea02770545803d419220db300e483abc0d0a00c9006780344019a07b304fa81f7c112a0b7505b882db416de0b7305eb8020403e6022705c8804ac1e7e07e300fa809140d2201a904578391c105209b3000180fcc174a08dd0087814041fe6016c80f9c0844057d012b84fa81a140d1e069701e981a040cfe068d0331819940c92064b059082bfc1c5e074f071581a6c17220219079f8080c0256019b034a8113c242a0975027e8295c02a6083f021281e040652044d034380c2c0361004383458030c1976069b00f581a0c03ce01e100f681a3c0d2e03d30340819fc0d1a06630332819240c960b21057f838bc0e9e028f07158010c06c201f308a28225400aa01c7034a844440486000304578132c1052025f01f982e94040d) (ReplayFast.packedGroup 2 0x45f045980fc421f203ef040980f5c102e03cd0362824bc12ae06c101b680014035e03d5031d80ec4075a0dff043680a8408d603c10215808c207ab06bd0459843e41726045f01f88205c125e036707e78255c000a036d01ec80f3407de080b04048220c0aaa03ff023580a6407aa04a501bf8225c08f20c7281ffc1b041dce06c301c08090c18ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x101d08b740bf61016080904068220c17260371044d80bf405fe0811040a824bc058a0a0d01658126c222a072081ffc07ac03da028f040582024101a0b9302aa847340d7a) (ReplayFast.packedGroup 0 0xffe051e080b04048220c0aaa03ff044f8191c0c72022108438441c1502))))
def a11 : List (Nat × Nat) := [(8,0x7f83f41f00e004201f80f206102c014006a018), (30,0x1fe0fd07c038418209904382100f207003481840b005002400e006a018), (33,0x1e00e906481e40e0069), (55,0x7403901c20d006603241820b0056026410e084030812006a018), (149,0x3c81d40e907203241520a2), (151,0x17808003f41f40f806e02f010007903b0160070035), (200,0x1fe0fd07c03c01c20c004c821c10807903801a40c2058028012006a018), (212,0x7b02f81700b7054825810e036), (227,0x7703781ae0c904c021c09c018), (228,0x7b035c17c0b805b82a410e036), (238,0xaa82000c205e02e01600a0041), (249,0x1fe0b0054826010e071037813c07e018), (257,0x1e40ea07483241520a2), (259,0x3fc1fa0f804c821c10807e03c81c00d206102c014006a018), (280,0x2000ff07e83d01cc0e406e02f014407c), (292,0x1fe0fd07803a01c20c005a02a013209504382100f20700308140090035), (316,0x1fe0fd07803981c20d806483141800a004382000f207503800d4040005), (318,0xddc57d05101740a604201d008803c01c), (322,0x1fe0fd07883a81cc0e106a832418a0b704c825410e048), (344,0x3fc1fa0f807883a01a80c005602a011008404001e40e006102c015c0a004802000e006a005), (351,0x3fc1fa0f807883a01c20c906002e415009904a821c10808003c81c00c20580280120070035), (382,0x7403841820a904c821c10806102400d4050018), (394,0xfd07883a01c20b0056028012a08e0450220108070), (413,0xea0730390144073), (441,0x14105a01d008203801a80b4048014), (454,0x30016808003a010407003501680a4040014), (466,0x1a80c005a02b0150095043821010007903080e006a004), (475,0x42014009e04401800bc04802000a0030010005), (484,0x3fc1fa0f807883a01c20c004c821c10807903801840b005002400e006a018), (490,0x7f83f41f00f007403841820a804c821c10808003c81c40bc058028012008003801a80a0030005), (508,0xbc83380e205e028013c08c02f), (511,0x7f83f41f00e807083601920c1054026410e08403c81c40d206102c014009003801a80a0030005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92f006cc0aac0de5009b806c80ffc040e01eb00f680a3c101a10ef05c9800440aaa042f03de81f54013608b70323808840c56089d088c839f4015e10f1089881bdc0dca04c5006f813dc1ba60c91026781c7c02020a5d02fa80c0c05a6094100da81c84032e0aa70001834241a9901b582aa811ac1d8100af844e8191c116e080b04068220c1726045f01f88204c102e081904238255c0606086d02f7817cc12de014e804dc081c21de001101ff80364085e07d503de807ac03ce01e100f680a3c1016088305c98155401360671032a81a940e2610f1005781c840486000300cb807fc112a048d008f81bdc011e0723022a811ec058a0349064e826a4094a07a50458822b40e3a071f00cd847440b6201cd00bb808e404e201ad00da8337412b20ebf05144023e0e4207bd044182e4c011e042d0249407fe0faa06d10891844c40b52071d05c8807fc06a6034d06974065e0e420003012181ef411060b93066981c8c011e01970368810b409261043037b4124e0e42024f012f809ac04e20c9108e88037c0e3a06e50226c20b41331042d8458822b40e3a0ba3038f4065e04860b9302d482a2c06de026b01658097c0556018f812781bda015f10f1021781f540f7a01eb00f38078403da028f04058202411060555022d811ac1e4606f700cb8129408fa047b023f811e40e3e07230127802bc05320c8f00c78354c09aa025f0135803d4192200cf006f8038c1e0a06e5020fc0b8c0657089505124063e0da2044d05458059e048a113e8057c220c1e4606f7022d8155408d601ed00f08079c03d6042f00cb8129408f607230127811f40e3e048106e4843c40e2606a5033881f540f7a028f05c980b241736080f040a802bc107a0895044781b4422461131074881b94003a00cb02d481c741722021900fb8040c02ba019300eb81e041dca0dfb04d08063c1bae015103f08190c02cd00af822d8220c0aaa046b0252811ec0e46047d038f81f540f7a028f040682e4c0606032b04cc83044015e071c8195c43c4004206d1079c833540b52042c80cbc220c1e4606f706e4811ac08b610f103ea81ef4051e080d05c9815541072083f0422822c4092608ad038e81c7c2246041f014c81234015e0723019581354032e04c9025f8109c0897050307ee4109e101a074d08028111a032f0005024982114107e046b03de81554032e052b00678187c01ea0327008180084012d032b80028211401a2032b007a8040c04d6019700d18097c012e050d00108111c07c3081901814068e047e09c080cbc202c1012080d064783b1c0a7a0447022580f84084e11928057c202410160671032a82c840faa07bd0147820340aaa024f00d78068c09aa008f012f8375c04d6019706488337401be00e30070802bc0dc904d583ea80a3c10160809044181554047e024500e78149c191e0b9103d38288401c603a1064881b940937023305514068e035e024f038981a940faa07bd014780344065600f500eb808cc04d60dd704ac8097c1d7e01a300d08065c048a03610580814c40e9e0b05028b81602091b0815015b80bfa083f0883079181bdc1b92046b022d843c40f7a080b040482e4c0aaa0cd3016481c8c173602a5040a8093c035e030300108107c1cca0c8f00e78023c04be0dd701358068419220f05006f811460636044f867081b92083f00d106a9803d4228e019301358063c04be041f0218c09140861009b83ea81ef4051e075d04058203400220883087782e4c0aaa045f0459843e407de0c1301f88204c07ae081704978255c0692044f02288408404860aa700038342410de086d02528211c09020895044783a44020601d70119809ac1bae025f00cd806741d96103f006580ef401360e3503ff814ac1722022701058264c04220e7e8105c04a4049e020b036f41146000a0ee7064e821bc10da0847044a8223c1d22026b02468097c1d96045102d481cea091b0243011f809142386048b85c883cfa08a3024f0765816a40df9044f8008843bc172608b3022f80fc4102e095701ec80f34103203d704098220c182603ef087c81f540f7a028f040582024101a05550235844f40782042b014c812941c6a0481023f811e410d607a90212843ec089e088f081f83a4403ae023306eb8068419a2052d05c88271c1142022704638136422e5044f889e81f540f7a028f087d8223c1d22015d00eb809ac1bae044d036a81b340da606cb00d1808441d7e041c8226c3a34088b0b91021bc07fc0a61042f80f5807b4051e075d044182e4c1aea0705022f822cc21f20c1301f881c340de60813040b80f3407b2024f04978255c0e12034900d7810cc227a042f03238088422150433838481c2c1dce024304368097c108e026f050482542085f0b930382822cc08be03f1040b8255c07b203cd040c80f5c102603ef040582024101a088302aa811ac0782042b0252838d408fe0479018f81096112a0d5301818211c08370325029940c7e0e0a113d038381c240d9e10fb03e78080412a202110150c1e0402f7092d01134036607fe020700f5807b4051e080b040680044110610ef05c981af40d72102f022f822cc018607bd01f88204c102e092f04ab80d2406ea0005006c8191c04421139044c813141822014f88b480a8201b306bd0459843e40d8a0b93022f80fc4079a06c100d7840bc102e09570002824bc069203d901eb8204c07de06b903ea81ef40186028f04058203411060555018f81b0c193a0ee701218043c10de086d0423816a40d66088d035a808440f02014f00bd808dc139211d1011381afc172200d8818fc1af411660b93022f80fc4079a06c1040b8255c07ae081301f7840bc1016080904068220c0aaa046b01e0810ac05320df10252838d408fe0479043580e54063e041904468354c0d6a05330108812fc09ca0fb4820cc1ae4080b0e61035940c7e227a080b04048203417260847087d8354c0a6604bf018f8386c06730339049240ffe040e01eb00f68004421de02fd01ff8030c21bd03ff80f5807b405fa06bd022f80ffc205d) (ReplayFast.packedGroup 3 0x1ad80f480054092609a50121806b4000e0097031680d4c069a062500b5827d4033609e30293406b61316029303de82a2c04d609a501218097c03ae017700a2824c408be08b305c980fc407de014d07bc8220c0aaa095701618245c12660375075f8093c0c4a09df023d83474087204a504ec827d408da0d5d00e68329c1346100d00d681ddc20820c848249c262c052607bd0498822cc13b6112104c482a2c03ae0b93022f80fbc110605550235844f4078204a507ed8268c1ab601a1075884024188903ff849882e4c07fe042d84ed834b403d60e19049b8226c1f0103ff8498822cc08be088305c982e54113e03ef07c083864040f0d5b06b14026e21de0b93000880ffc013600c30063803040e0a))
def a12 : List (Nat × Nat) := [(71,0x7f83e01c20d4064030015a0a904c821c10007903a01840b0057028012008203801b80c0028005), (77,0x1fe0fd07c026410e08403f01e40d206102c014006a018), (87,0x7f83f41e20e807083241680a904c821c1080710308120050018), (108,0x18009904b821c080036), (167,0x7f83f41e20ec07403241680b0051028013809904a824810e08403e0120030014), (179,0x14107c03d410007903b0160070035), (189,0x78033810007103701b00bc050027811806000e), (199,0x1900b603c81dc0ae048), (203,0x1fe0f807083501900c0054826412808704001e40c2058028012008203801a80c0030005), (209,0x8003f41f40ec06e01e40ea035), (214,0x15409a04001fe0fd07c03c41d00e1062830015009904302100f207003481980c2058028012007803801a80b4052018), (218,0x1fe0fd07883bc1d80e4070835414407c), (255,0x10007e83841900c00560254100079038815409004101c00d4040005), (259,0x8003f41c20d806803141460a0), (261,0xd605b02b80f207703901c40de066032015c00c004), (336,0x78033810007103701b00bc050027811806002f), (399,0x7803a01aa0d006703001580a9050026410e08404001c40bc0500240118080018), (405,0x1da0e805f02bc15a0a9053021c05c028), (412,0x3e81e60be05e02ec16e0aa), (496,0x74031c1600a9052022010e028), (511,0x4001fa0e1060826412408604201e40d2048), (514,0x6002b0150080038813408203801a80a0040005), (524,0x3001580a804001c409a03801a80a0040005), (525,0x10007e83e81e80dc05e02b414a08d), (527,0xed07402f815e0ad054821c05c028), (530,0x2000fd07d03d01d00dc06d034015a0a9053028013c0920470228110028), (531,0x3d81d40e406f03601ae0d504c825810e056), (534,0x3c01c20c9060826412408804302100f2069), (535,0x7f83f41f00e106002a413208704201e40e206903081600a004802000e006a018), (536,0xdc06c03541a409403c81d40a8035), (537,0x7c03501a00ce06002d01520a004a823811008404001e40ec07102f01600a004602000e006a005), (539,0x10007e83e81e80ec06e01c40da02d), (546,0x8003f41f40f406e01c40da02d), (549,0x1fe0f707503901ae0a2), (550,0x68033415e0ad0548280110087), (551,0x7f83201600aa053023809002e), (552,0x1fe0ed06402c015a0a6052823809002e), (581,0x3fc1fa0f807a03c01b80c005e02000f806d), (582,0xe805802a413209704a822010e028), (585,0x1fe0fd07403841aa0c004c821810807903801840b005002400e006a029), (589,0x14107802000e206c028013c06002f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6c5080e80bc40c76062103ea8142c236a06c3084b80ea409aa0637012182e4413a20ea5073683ab20a170f0f0901848240d6502f1881780a3c23e606b704fc831d404ee02f08282c11ac08da11b481dac40bc0506028f04598117c17260555087c80fbc07e206c501eb8205c079a092f04ab81b0406ce036d0281806bc0d6e03d504e2818ec075a02770242814f2050708b3022f8202c1012088302aa8227c0c8e0639084382a04094a101d01d9845bc0a86052b026081314039b04ef003740676038607d30147800441166045f040582024101a009b0441843bc1726055500ce818ec0c4201cd01418129408f6047f023c84074076a03a9026a821b40a160dff01d88225c11220c1f04978146c102e102101fa8233c097208c502824142e0c42063b0147822cc08be0b9304098203c07ea092f046780d9c097208c502828142c237d05338130827e20a0b0243084d814041a8d03a984598117c1016080904068220c1726055504ab80b0c101e081701d480ec407ea0dff0467818c409720e1504708237c104e0c8f02a740ed608f2101d023f811f4051e062100e6818ec0fa6080b04048220c1726055505da83f2c248e025908bc8150c191e083d0419809dc05320ed507928089414de0957081f80804102a06d50790802c40d95028384598117c1016080905c98155408ca046f02488140c1306095701528205c191e03f502a581534119e08e5025c407361166045f040582024101a088305c98155407de03f104098205c125e095701d680ec40a060dff0252821b408fe0505026a40676038607d30147800441166045f004d8220c0aaa10ef014180ed4094a047b0240811e4203a1099063a815040b160533041e8225c0a3610210121828e41d9e0275013b81e3c044601cd05c88066c033a103f02958149c080e051301a9823640a010533840582024101a0b9301d98367c1306054304368073c1bfe02590409809dc07ea0223046782e4409720f8b02994162e08be088302aa822cc094a0479080e811fc1016080905c98255c0586081701b680fd4119e04b904628230c11c208df02c580ecc0a9e083d05f48323a0b17080b04048260c0a8607a50520828b4039e09c70280814ca0a83045f044181554116604a5023c8407408fe080b0404843bc1726054101eb8205c09720957046582334053205818647814ca0a83080b040482e4c07ea0bbb0467812e4118608e1046f815040766054f041e83bea0a8307d304058202413060543076a8073c138e025908bc8429404ee0905081f40ed61166045f04058202411060b9302aa811ac08ca046d02378421c203a0983044b82244183e03b501b68140c19a60957028d8205c2042103f01fa8233c21fd028383e980a3c1166045f040582024101a088305c98155421f203ef01f88204c07ae081704978255c06ce036d0281812940902047f023c8407418ea0505026a821b41bfe0897028d8408414720ecf013a809dc0f1e022300e682e440506053d8293814ac11b20940828dc1dc41b360ecf0285c09841e11050583e98202c1012029902158323c0a5a05330903823e20a07046b0237813561dce121c80e1c00441166045f040582024101a009b0441843bc172601c301b88226c1826092f05e980b0c054a080f040b820541bfe0da701f880fd410da0fe9038181d0c096201d703de818ec05260621030182714180e0305013a811ac08560f35072b4075e1166045f040582024110605550843829fc18c901c38008822cc08be080d004d8220c0aaa10ef00eb8070c144e06c90253812b41dc60503031d80a4c09aa04e308da82a040986101d071c4140e21de0011004d8075c101a01c3036483b8c094e102f0513822cc08be080b04048220c0aaa1087054081294203a047b063a80ecc039e11d302a3809741fca0a2301308098c098611b303598340c23620edb0273c007401ab00d505474070e21de0011004d8075c08be080b0404820341106055500e18129c095a0ee300d081ef40c76029303e88138c1502101d00e7814ac0a5a1179012c8139c1caa08f101358153c098a0fea8271c202c1012080d04418155408ca046f0248840741306054b02a68139c1c7a08f1081941356113e045f04068220c0aaa046b074b846241502101d076d4068603ae080d00e183b8c095a04a7044f822cc08be080b04048220c1726055505438421c150204a5080e8120418ea03b300e78260c0a8e0fe50511812f4098e04c300d080a2c1db611570810840fc21fe03f504098205c1bfe086d04ab406861a0604c30406845e404b2103f0130809d4203e078f00e68066c03420edb08104070e0386029309224070e1fd2001703b88075c1166088305c98437423e60171013081c0c09aa01c3027181cfc04860003012e8474402d6024f039881d9c23e207428271c0a2c17260fe908f981c0c03ae08b3022f8202c1012088302aa811ac094a047b023f811e40e8609fd012780974048a121307894135611f211f480ebc22cc08be0809044182e4c07e20813040b824bc12ae0367026a8075c0d9104d588908227c062901d7887c82e4c1fd20743038181dc4002e000506778093c1d56025b012e8297c052602430122843740e7e0b3f089e83c4422a9009b80088220c21de0b9302aa8026c1262045f076e80ffc02ef098b00618155411060b9304988117c1dba03ff04c580a4c0f7a08b300bb807b403d603ef049b8136c112a088f04c4827741516014500eb808cc1a6204a507ed8356c08fa0e1904ec80844113a098b03ea81ef4126208b3026a826940336108f026fc2e44044d04db868a813661f020e18826ac262c0faa093104598117c11060b9302aa811ac227a04a504d18356c08fa0e1904ec83e04112a088f04c482774151601ad81008126a02ef0555044182e4c1262045f076e80ffc1316029303de8276c172a0177044e835dc1ade0f8104d183ac42091017782aa8220c17260931022f83b7407fe098b014981ef4116609db05ca8448413120a8b00bb8040c019603ef049b807940359) (ReplayFast.packedGroup 3 0x141c1f2c0ee600d7002b845e4123a04c700d14075e08d6046d038581c1c0486110280e1c202c1012088302aa83fa40e2206c9068081dc40f7a10eb01498424c242e0e85007e8090c048a06dd007a81cfc01a2046b076a814b414da04a480cec004408be0883087782e4c033a00c300638437c125e02c3044d80a9403ad019d8008822cc08be080b04048203401360883087782e4c0aaa01c301418067406e2089b049780b0c054a080f040b8205403ae0dff031d818840c06086d018281354191e0bbb065283f2a033b10ef00088070c0506028f04598117c0136088305c981554033a03b502828129408fa047b023f811e40d82))
def a13 : List (Nat × Nat) := [(77,0xff07e83e013208403f01e40d206102c014006a018), (106,0x9602b00fa04d01a80c005a024), (187,0x7f83f41f00e1060026410c08403c81a40c2058028012006a018), (206,0x3fc1fa0f8064830413208704201f80f206102c014006a018), (208,0x1fe0fd07c03841920c1054026410e08403c81c00d006102c014009004001c00d4052018), (214,0x2820f004001c40a004f02680c005e02d), (225,0x3fc1fa0f807803841b00d006002a013208704201e40e00680308160070035), (230,0x1e20ed07203841a00cc06483041600ac04c821c108071030812006a018), (235,0xfd070837418008403c81840b004001a8090010005), (321,0x4a42000fd07d03e01e20dc05e82b015008003c81a00b003801a80b4052005), (618,0x1a80b404e0254108035), (620,0xe106482c0144099049022010c084), (621,0x3841920b004c824811008604201e40e2069), (623,0x17007e83c01da08003881b80a0030), (625,0x1fe0fd07d03c41d20e4070837418209904381f80f8061), (627,0x9602b00fa04d01a80c005a005), (641,0x3f41c20dd05a0254108035), (642,0x1fa0f8070837415008404001e40d006102c00e006a028), (665,0x12907c02000f2068030815c070037), (670,0x2000ff07e83b01cc0dc06282f010e07c), (704,0x4001fe0fd07a03b01b80bc04f027012408a)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3710877802bc21e2080d004d8004411060b93013a80bec0c76029303108180c05fa04af07818138c06660455022d81c8c0e42060101218000c04e2026708e881c7409860eff006880e041ec90333831c8180c0c7608b7044d80dc4101a088302aa80b1415020815080e80c141c7205f104b740bee21de00af00ce8004401360275088e8226c06e210f1040582024110605550882846ec150e108706f0825140c1e0771000b81bdc0da2101d08bb81dcc12060a81038e8116c1aae0720813ac1c9c051e02fb03de818ec0c42060303ea80bf406660497022a8116c0e46072103008090c04ea0c1d05c88478c119a05010462812ea06670603017e818840c7607bd039380a3c1136037104068220c17260555060980b14058606f70156820540a06072301828271411a205f1013a809dc097602d905378231406fe0b91079680d2c0a4d02fb839380a3c11360371087884414128a0971030780e0c24460f1f03904067621de00af08788026c00220555035e803140ee2019d038281ef40526118b03e883a1422f2022b03688090c047e072108c882e44098a0a6f03934067621de00af035e8031421e2009b000880674113e02fb031d80a4c0c7211c108c1845e404860720817dc1af4018a10f102aa846ec150e0d9b037b8098405f60455022d81c8c21ea09f90145845aa05f70a87037b8202c113e08090843822dc11060555025282a0408f6101d039180ecc049e054300e780972033b06bd0062843c40e4e028f03e9845e41b360243011f809140e420f6308e5402be00220883087782e4c08be019d00578030c018e00c100cdc2f040de500af80ce8004421de019b017d812cc0792062b0306802ba05f7001104418117c03360c1300ce822cc10160809004d843bc17260555017d8129408f6047f023c80ccc051e054103de81f5421d605b1029f8323c0a760d7d04a0812c407e205ef040b821bc12ad054181478117c1106055504598129408f2047f0240811ec08fa0c13040582024172606f3038681c241ae602770790825440dc2082d017183384108e061b0258812ac1282062503e7815040d9d0625830f83c840dc2082d040582024044a0223005882e44114a052b043582ff4104a06ce830fc202c101208a305fb4186e1166045f04058202411060b9301f88205c07b2092f04ab80dbc10da04d5043580c24063d03338405820240e06071103a181ef405260cfd04e28324c1d1e026b06c68038c0de20a8b04168223c066606dd02a0c304414c902fb80088220c08be0c1300ce822cc0eba080b040482034013610ef05c98155408d604650236811bc09220349015280ab4101e0817064780fc407ea04b1070a819040c4a0503016180bec108e0779014b8354c0732028f008581f5409e2052f05c88088c04ee0bad07f1413c60faa024506658291c0917027708574042e1aea010b038340e661fd2010b03984066e033a001104598117c1016080904068026c110610ef05c9815540336028f01cc840bc0d72050503de8129408fe047901ba8191c0a820285840582024050a04c506a9814aa06eb045f044181554116604a5023c811fc08f606b903ea81ef4051e080b040482e4c21d605b1028981454191e05ed02f780dd4212e034b024540e660336019d0008822cc08be080b040482034110610ef05c981554073206470315817d4094a047f0278815061dc60c8f02f6817ba09e30011087782e4c033a019b01cc818ac0bea064704598117c1106055502a0814b40a5608d302628130c09de04f101f7843ec0c7e0e1482a0c004408be088302aa822cc21de0b9300ce8066c0732062b02fa8129408fe0a810323815040f7a07d301478202c1012009b00688354c01ea03a907518467c0c2704ef0278843ea0beb045f044180d240a0602ab083140e660a8207bd00cd81f4c051e019d0008822cc08be080b04048026c110610ef05c98155421d603990252811fc08f205b1028981454191e05ed02f780dd406960f3f05c88426c044604ff8115846fa0697024504668140406960353016140dd61166045f04058202411060b93079280a641daa095701618245c102e037501fa813fc1af608cf04e3417be07de03f101eb8250411aa053c82f6c21bc0586091708af416c6218e0a6f05c8843240a55039984598117c10160809087782e4c0aaa046b02378124407520c9101a480a94102e0ba101f880fd4073208cf025c8323c0b17054b0472815320a83019b03e980a3c033a001104598117c0eba080b04048026c110610ef05c9815541aea0771000b8366c22f201d70130808ac048604a5012d81c2c08f6047f023c81c3413f2025103798245c0532086b064780e540506051b88578153a0337019d0008822cc08be080b0404820340136088302aa843bc038603c9025683b8c0336102f035c81ef40526050505408129408fe0285044c813141aa611c1071c8068c09db00cf025ec2a4c04b10285835c81acc22720a8b0263809ac0346025880cdc00440136045f0459806740386080d087780f241dc604ad02538220c0aaa01c503de80a4c0fa2051b025281204050a01cf012c809ac04ea00f506eb8033c0a5604c7026283a841db6019b08e140a160022045f044181554116610ef004d80674038603c90256820341dc604a700e281ef40526051b0252811fc150207d1040582024172600d106a9803d404d603a90665823e4233e119908a5812f409da0e9904238457c10260917014280fd20a3707d104598117c1726046b023683bcc075200f505458033c01a203b508bc8408421fe050b81fa8205c0693092f04ab80d240a0503b5812180914150a06d681d4c03f404d60bad08df407160eba080d02aa835d40ee2001700eb82a04094a047d023f81c2405e20d9b014180a2c038a00d702958131c09860edb08844035e00ae075d06ba81dc41016080906a981b3c0ee600d704f2824740f0204c703708224c22c5028383ae835d4050601cf08bc40bc60f2a0cff08de40a0e0eba0d7503b88202c10120d53036780a0c14f5) (ReplayFast.packedGroup 3 0x6670895007a82a2c23a200d1038e8312c1366010f07244023e0aaa10ef039381c1405260cfd03de843ac0b6200e504418304c0dee033303908065c04860bad0001807fc04d60271013b8023c01ea0c9108e8842bc14de072300688038c0e3a0c4b05c883d9c0a790333887781c1419fa029303de8202c101208830199803d419220a8b00688038c01c206d1051083b5a06670727040582024172605550119809ac215e09c5012d81c8c04a6047b066980ab421960447014c80f6c191e071f01d083c840dc9029d838280a4c05f610f10235811b40666072100cb81c74053a024305d6809c423a10333838280a4c05f610f102358140c032d02fb88788030c018a1104813ac06741136))
def a14 : List (Nat × Nat) := [(71,0x1fe0fd07c03c01c20dc06c03201800a904c821c0fc07903401840b005001c00d4030005), (87,0x1fe0fd07c032413208704201f80f206102c014006a018), (107,0x4a42000ff07e83c41b40d006002f413c087038014009e04001a80c0052020), (133,0x1980c50600114080006), (205,0x1b00c005c0280132088043810006c018), (206,0x1fe0fd07c02a013208704201f80f206102c014006a018), (226,0xff07e83e81f00f107303841b00d006002a014008704201f80f207003401840b005002000e006a029), (314,0x3fc1fa0f8060826410e08403f01e40c205802800e006a018), (321,0x8003f41f40f807883701b40c0054027810e08003c81a00b004001c00d4060029), (322,0x10007e83e81f00f106e03681800a804f021c10007c03c81a00b003801a80a0040005), (334,0x7f83f41f00e106e83201800a904c821c10807903401840b005002400d4060018), (376,0x3fc1fa0f1068030015007e0380100062029), (381,0x1fe0fd064026410807902400e406a018), (409,0x2a814007e83841a80c806002b415208003a01840b005502401040700350180080028005), (420,0x1fa0e106e8324132096044021006a018), (421,0x7c03d41e40e906c035014009904401e406a018), (442,0x1fe0fd07c03c01c20dc064830015009904381e40e206803081600a004801c00d4050018), (460,0x1e00cc06282100e0045), (468,0x5041f00d405402101000790340160082035), (474,0x4001fa0fa078835017807c03c81d406a02c), (581,0x17907f83c01de08003881a00a0030), (606,0x7c030010007903a01a00b004101e00e0060020), (630,0xf806002000fa07903a01a00b004101c00d4060020), (632,0x2000ff07e83e01ea0f007483781a80c905a02a414408003f01e40e206802c0140082035), (639,0x17106a02a01080790340150082035), (645,0x1fa0e106e83601a00c90620264110087042012006a018), (653,0x17008003fc1f40f607802f810007e03881a00a0030), (709,0x4001fe0fa073837817c07e), (728,0x4001fa0fa07c03c01b80c004001f00f207103401600a004101c00d4060020), (758,0x7c03601800bd054028013a09904400e006a018), (759,0x2000ff07e83ec1d00dc06c03401920bc044021c0f8048), (762,0x3f41f00e106e83241800b4054026411008704200e006a018), (777,0x1e20ed06a83401980c9056028013208704201c4090018), (783,0x1b40bd055827811a087)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc630135803d4092700cf073740fde12b201f5008d80c96046a01368190c1a2c05170e6103424026e02ae008f033281a040c9610ef0347838ac1fce093500088226c07ee04b3004d818840c0606390192835bc1aee045905c884442013710ef004781a3c02ae03f70259800440136089b0442822cc0cca06810325838ac126a0555019080a2c051e0cd9089083a0423460513027d81fe4229608468190c023c02ae001104428155418d60689049a8226c07ee0ebd087781a3c0966009b045983f9c0c96066503408124c06420453022c81a5c0d2a11a304fc8090c000604c306bb8099c09ee0647080d80dfc094b102309024124e0d1e08b302aa8005c092604e3001180ff604c2003881fbc43bc0022008f00ab8026c11360885033281a040c96068f071583f9c126a069b014780fdc0c4207d50252811640d2a024305d68000c04e20267013b847440a820225034881a1407fa098d029dc20bc0d2504a5830181a6c0faa0621031d80a3c0136068f0459819940d02064b071583f9c126a05550192812c409560941025281a5404860bad0001809c404ce027708e88150404460691034282e4408da037f029e8312a094b063b04428155408d60fcb08668129207ef069b01478226c110a10ef0347822cc0aaa10c3063581a240a7605f102528114c0d2e03f7013b80894215e03fd0303c1a4c0bf703cd0862417c6110a064b0332827d408d6046d063481a540d22025301218000c020e09ac829dc22140aaa069b086180a3c08fa047b034981a5c07ce093d01fb4026e110a066503408192c0d1e0e2b07f3824d4013604b7019f81a240a76110f011080a3c0c8e062b031c80c8408a60459034b81a542222024f0121845bc04be062f01bf8099c234d053b849a819940d02064b0347838ac096e009b019f81a241136088507f3815540d36028f029d818ec0c420325024b8114c08b20697034a8093c04860003012f80a8c04e2026708e881a440a82068501bf8263409960a410415840920a8300cb08db40c960c76089b0442822cc0aaa098701f780fc4075a0631040980f5c103208470181817c411ba0cd504a082634064a0c83070a414ee0d3601e700f080a3c126a066503408192c0d1e0e2b025b8026c067e0689044d822141fce055501908125c08a60459034b81a54049e024300018097c04e20267013b847440d22053b034280dfc14c6098d06258132c0546082b00878290413921024829dc22140aaa069b08618226c0d02067f0346819940c920663032582c8415fe0e2f03a780074240a0c7504a281a1c06d60099003d81466079e0360828ac07dc044d0321844d8221411660e2b02aa8261c07de03f101b58204c1032084701818008419aa0321060880ecc0716039104c18124617420a7e80abc004421de008f0347822cc1fce0555034181dc402ae068b03de80a4c0fa201ef02488468422f210670121808fc1d1204bb823581a5203df068b03e8807ac03de1143034d4055e011e0fe7034181dc4002210ef0347822cc126a0555004d81244113e10d50130804fc02ae0057024980a2c051e029302718469408b204ba8271c46a40f9604d9826281a120977089f08778023c0d06009b0008822140d1e08b3033281a040c960e2b07f3824d40aaa11a502358465c235e04a5054081a442356047f0262827f40d0a11610253846b2092708850347822cc0cca06810325838ac0aaa0a39047c809640d2a0245023581164094a0a8108cb811fc23d90491834181a040cfe068d0332819240cc6064b059082bfc1c5e074f034d80a3c0fa6046588bc84684047a02410130808ac04eb025b0112828cc018b07ef01b04026e238a01eb034d4023e002210ef05c98220c0136008f04988117c1dba00c504c58030c0f7a0293013a806740966089d065b83e0420920e1903068182c11820d77024983852033b098b0061822cc08be088302aa8276c033a04a506ad811f41c3209d907c082254111e098904ee82a2c0827023307904067613160cfd04ed8030c08d6046d04d28268c175a10150135809dc131200f5053782254033902758047843bc0022009b00628262c052607bd00618220c17260931022f83b74029a0f79049b81f4404ea0eb508068386410ca08550433821741f020ff1044c82c7c13120e8501edc1dc40ede0ab0813ac023c21de0011004d803141316093703e880a4c0f7a00c3044182e4c1262045f076e822cc029a0f7902aa8276c21d602750252816c41ab6047f023c81464201a0e19042a83e041fe20b1f019980ec612420ab103b78244c14f60d648199c030c045604850744409d6011e0f79087780044013600c504c580a4c0f7a0dbb049b8053413b601b903e88030c11060b9304988117c1dba08b302aa827d408d604650236812441bae09a501d48268c04860bad084d803d419220a8b08bc8098404ee00c9006683dfc0f66098905ec842bc0a96051500ce820dc111a09dd07908244c13b201df05158104c0c9a0e3080cec3e041b7a0e188062c220c17260931022f83b74053a093700628067405260621013a40a761a96089b026c409d61106045f076e822cc0aaa093703e8809d4094a0d5b023e8386413b2085507c080ec4112e089101618262413ba04d5044f824dc13b605fb0790409d6126e07d1044183b7408d6050304d280b0c175a026103034067611060b9304988117c1dba08b3069c838641f020795044f8226c112e09db049b82624051e11ff08fd802be047e11788047c026c002205550877802bc21e2019d017d809d40e0a07bd01498023c116e089d00ff80a740666045b03908090c175a00030135809c401ea0a8b08e88033c01a206d1075081c74189603db04d9818fc1c9103db844e822dc101a055501e4812bc1c710333844e822dc0e0a08830609812940dee047b03918324c1d1e00e304ce81b9203ff07cd08ca8065e098a06d08047c02bc21de02fb013a81c14052607bd00ce843c40136001102aa81c9c19fa029d00478116c0e420197012182eb4000601ff0135809c40665) (ReplayFast.packedGroup 3 0xc170663032582c8415fe0e2f03a781a14228a0a8b00fb809ac09330c6301b0405760d3601e700f081a3c096e01eb0345833f4052607bd0459819940d02064b071583f9c126a055501f780fc407ae081902f881a5402ba098701818182c05be08dd001081264228e0e3f072b80866019e00d10265814f202bb03d3034b80f340d26068b03de82254111e068508a281a1c1516021903c08057412cd060b81f882064102603ef04c380c0c05be08dd0010833540c07098d071f417c60d1e08b3033281a040c960e2b01f880f4c0d2e03cd034980f5c07de068b067e81a6c0cfe068d03248198c16420aff071781d3c0aaa046b04aa80f04078a069104a081dd4064203f7058b80d84097e))
def a15 : List (Nat × Nat) := [(71,0x7f83f41f009904201f80f206102c014006a018), (77,0xff07e83e018208403f01e40c205802800e006a018), (87,0x7c02a010007d03c81a00b003801a80c0052005), (98,0xe0607703901bc0d4064), (171,0xff07e83e015008403f01e40c205802800e006a018), (174,0x3fc1fa0f807803841b00c0054826010807903481840b005002400e006a018), (203,0x1fa0f1076832009002c), (206,0x7f83f41f00f007083241800a904c824811008604202000f206802c014006a020), (247,0x3fc1fa0d0060026010007903481400700350148080030005), (255,0x2000ff07e83c41a00c80580120082031), (268,0x8003fc1fa0e606e033418a0ad043810407a035), (314,0x1c0c2f017007c03c010007903901c40d006402c0140070030), (325,0x6002b0130080038813408203801a8080030005), (334,0x1c20c906082a41320920440218108061), (400,0x30015809804001c409a03801a8080030005), (402,0xb883300d8050026812808800c), (409,0x25210007e83e01e00dc06002000f807903881a00b005002080d4060020), (472,0x15a02500b1054021810806801c00d4060029), (493,0x5680430210052009), (507,0x3c019808003881ac0a004f026811006000c), (510,0xbc81a00700300148098048005), (521,0xa083c0100071034014009e02f), (562,0x70307c03c015009804001e40e206802c014007003501800a4030005), (584,0x8003fc1fa0e106d83601a00ba050027812408a), (585,0x8003f41f40ec06e010407a035), (588,0x38185e01f008003c81a80cc06402c015c070035), (594,0x9a03f41820bd05602600e803801a8060028005), (605,0x1fa0e106e82600a8018), (620,0x1fa0f10768260058018), (625,0x2000ff07e83c41a00b004c00c4052018), (650,0x17007802000e206e035814006002d), (652,0x38185c01e008003901c40cc06402800c005e02d), (669,0x98047821c09c018), (672,0x13405a01e40aa04101c00d405a005), (760,0x3fc1fa0f807803a01c20d806a830013008704001e40cc06402c014009003801a8080030005), (765,0x1fe0ee070834019e0c904c021c09c018), (769,0x3901a80c906282c015a0a004702200aa005), (771,0xff07703841a00c904c021c09c018), (773,0x1f00c0056028813009204001e40e206603201600ae04202080e006a0220100060014005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c505dd809dc0e5e0a6f060082e4403fa0f2f036d40eb613ae088101b882f4c0e82089b038c81abc0d5a06790651819ec0cbe0557025b807ac067e02ff0702826ac18be070105cb820540dde024f01658283401be0005064d80d3c247e096901dc8097c2072026505de404fe0e8a07d5049c822040aae06c700f58248422f2026101158090c047e0245053781cf417220f0f022e81c04138a0741015680f4c17a60c8b04e780eb41e29003384408155c21de0b930008800cc113e0a87009f83734202e08b70556825f40a4a045f0339824c421e211bb088281bdc0e4607210843840740ee20017088d8093c048604a301d98151c1982025d08348184604c200368292c227c110208b704be83b7420d9013f801982a1c113e0d3904408155c21de0b9300088275c2032072503808434c0ee203ff009f80dc422b20c7f06df82f4c03d60611036d81bbc0e82052506938093c1406073c809fc00440066089f069c8406421a603ff000b81dc4150e0701087781c9413ae088100318248404c200a3009f8144c0a4a073d01218000c240a060d88b781cbc0be7077506ab41496116a089f069c8155c1726045d08cb845d4230e04c508ad4144e051208f8809fc00441a7210190869843bc00660a8703808018c113e03ff04908028c00ee0725045a8005c0ee209d707c6822040a0206db03b9804fc0e7a024300018355c240a0d3708b781cba027f001100198227c1a721019086980ffc21de072504eb82e4c08ba1197009f40ffe0f8a07cb086c404fe21de00110019834e420320a8703808434c00c60725045a8248400ae007701ff814040db6013f03b9845d405030281069941406150e0701044f822040aae037f084083414144603b3037781cdc09a6039305f3404fe1a721019039781dd421a60921002b804fc0e4a08b5000b81dc40cbe09d7044f822040db610fb02538111c01aa049d869c8155c22920b91076d8115e07060e0a8223c227c11020557076c811dc0766052508a740ffe1a7210190869843bc150e070100318248404c20725045a8197c13ae1179047c8096c048a1175012783c442292119b03a04018e0e4a08b5000b81dc413ae089f04408155c172a01eb0660827dc1a6a04d10681843ec22aa072f037781cf400460d57001b400ce11020557087782e4c00220063001980dc411360c6b0775837841b7e0945085481b440dca06570878846ec220a0727037b80074004610bf00f5800e40777071d002b830920067088102ab843bc172611dd01dd8195c0ce609310878844140e4e10b908f981dc4002e01eb039181bdc0066024f01308097404860721022d811ac20ca0a55041f8211408f2109481ddc22040aae0b93022f822cc1b6a04a1024f83b74155a047f023780d24173600a9010d80acc1bd20503048b4086e0aae0809040b8323c130603f101fa8233c097208e10088c237c0a9d00a984598117c172603ff040b8023e23be03f08031c34e41102055705c981d1413ae10190392847cc21a60701000b807ac23b6006301b88226c17a60dbf05e2825fc0e8206ef01c180df4049e0023001c802fc01460f91065a81cf200c70881069c8406421a611db03a2807ac172609d708f981c040e4a092101308018c08ae045d03a08346c0e79006383a2834e4203210d300f58220423b609210051801dc04c2001705c98275c23e6070103928155c00c6073d01218000c04ba120501278094c18ea0741037780ab407a60bd300118111c06da0487004c81cdc01520a5c8031c275c1a721019086982e4c23e607010047836240e8a01eb04408476c1242022b003b8015c04c2001703b881c640d5a072502ab80a4c042a06db003181dcc0e5e113d05dd80eec08e611f101eb8205c07b20741025c80b24049e07e50465813f4053e025d029382cfc0486023d01c18044417de0f1905c08086c1dd1021584408476c0e8a01eb02ab80dfc112e1081078683c44076606ef05c8809140726002301148097414ba021501278125e0e6e02d3872881d0200c70d39080c81dd40e8a01eb08ed8248404560057005f81c040e4a09d702ab81b6c1d8a020101c1808a413d20c7503778008c04220063010a81cdc1ca2102903bd40a4e110211db03a282114115e08ab039781cdc0eea009b03778084404520b91010083c340db5009b84408155c21020c75036d80e0c1d89008f83a2807ac110211db0490809840ee2072505c9845e4147208f9012d809140e7a024f0788811740e8206db01e983c2c1776072e8008c00440aaa008f004d80576018600c103458437c0d12088506354026e002210ef004781a3c1166066503408192c1c560fe7049a8155402ae009b034581ef40526015d025982274238e11430323818ac0c1a00a7073e817cc12de0687027b8374c09a6069303c080b4c04420501065b80fcc092e049d022c8251c0d2a026f05d641406099e062b02f9825bc0c8e0555031f82374128201b5075c8385205a704cf034580a4c0f7a068102aa8451405a6094100da81a54222211470236839ba02bb068b014981ef41fce09350347815540d360cfd00ae843ac0c5e04970229811640b620697034a8144c04860bad00018307404d6027105c8803d4151611d1006881a140d220c4b029382254077a050101a8826ca0c5f068b0875833f40d36029303de81a3c1166066503408192c1c5605550310818940d2a024305d68000c04d60271013b803d4151611d10111803440d0a0691062582e440c5b046d029e4189611660621067e8155408d6061b04a0816c20c4303d7025580fc20c3704b10307c0f0407dd015d8345833f40d36029303de81a3c1166066503408192c1c560fe7049a8155403d604b700f08079c02ba0497024e8114c08b20697034a8182c0c1e099904148132c1022082b044a80b7e000602ff018180b7c0042114701518033c01a200cd0166840920c1f069500018090c0d02067f0346819940c920663032582c8415fe0e2f03a781a44222211d100fa809c40931060b834581a040cfe068d0332819240c15) (ReplayFast.packedGroup 3 0x3cc19ec0cbe09d702ab8438c07d20079036d80dfc0772038f077c81bbc07d60f21039b820bc18ba10890423401e60e8a07d50135830e404ee0267033d819740cbe0679059081c640d5e06ad065182b8c0aae00cb03b980074180200fb0050848140e5e078f03da801e407720b39072680efc0f560ead04c140fa613ae0839045580fa407da0737017f818c6102a109c8317c0dc4113609ab04408155c058a02c3040a81234060a04b100108326c069e0941004b83274019e0a190296418ae0aae0017001c8481407720d9501c781c040a4b00230377407f617260881039282f4c0e82093903a283c3c08ba0a0d038080a94102e))
def a16 : List (Nat × Nat) := [(8,0x3fc1fa0f804201f80f206102c014006a018), (25,0x1fe0fd07c030413208403f01e40b005002000e006a018), (49,0x1fe0fd07883801820a804c82100f2069030012007003701a80a4030005), (60,0xbc85c01fe0fd07803b81d80e006c83241820b805802a4140099044021010007403881a00c005002080e006e0350140060028005), (71,0xd8068032418c0a804401e40d2048), (77,0x9603fc1fa0e006082c015e099038818009a04001a80c005200c), (84,0x10007e83841920c1054026412e09204201e40d2048), (136,0x8003fc1f40f6074839c17c07e), (159,0x7f83f41f00f007003241820a804c822010e07903001600a004101c00d4030005), (174,0x4001fe0fd070826010807e03c80e406a018), (254,0x1fe0fd07c03c01c00d506082e013208703c81a00c00580280120082018), (266,0xbc05c025c0ff07e83e01e00e006a83401820ad04c821c0f807903001600a004001c00dc06a029), (269,0x3fc1fa0f807803681b00d0064830415009e04e025c12408804381f80d0048), (320,0x12c07e82b010207d01a80b405200c), (329,0xb804b01fe0fd07803801aa0d1064830413208703e01a00c005002000d4052005), (361,0xff07703801a00cf04381800ac04e), (367,0x8003fc1fa0ec07403701a80c005802a414c0a004f026012408c045022010808003c815408203501800a0040005), (470,0x7f83f41f00e00648304152099044021010007903881a40c005802080e006a018), (477,0x129066032017a0ac038812006a029), (511,0xff07e83801600990300100062029), (547,0x14c07f83f41f40f107303741aa0cc064830415809904382100e0050026812008000c), (555,0xfd06082f41580a803601a007002d0148090018008), (587,0x7f83b81c00d004381800ac04e), (590,0xff07e83c41cc0dc06a83401980c105602a013208a04382100f8070034010007002d0148090018008), (640,0x25c0ff07e83c41c00d006082b41320700300100060029), (649,0x17807c01f40f2071034016006a029), (658,0x1c00ae03000dc052027), (761,0x9482100aa04d01a8090010005), (773,0x7c030015809804001e40e206603201600ae03801a8080030005), (774,0x4a41fe0fd07883801920c105e028010e08403e01800aa04001a8090010005), (775,0x7403941b00d50680324110048), (776,0xbc82a00700300148098048008), (781,0x7283601aa0d006482a4110048), (784,0x7383601a00c9054822010e048), (786,0x7f83f41f00f007083601aa0c906002a411008704001f00f207103401600a004802080e006a020), (789,0x26812807f83f41c00c105c02c0140074034018007003501800a4028005), (790,0x4001fe0fd07603981c20cd06282f010e07c), (791,0x9a03fc1fa0f807603601a80c906082a4144099049022010e08403a01040700350140060028005), (792,0x78038018c0a9053823811008704202000d0060028013c082037)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5700518355c167e091d078c815040e5e010f02638102c07e60c5b020383114081e0e210313818a402de0205014ac05841715015b836d81dcc019606c7000b81dc40fa20679033d81abc0d5a07190571838bc163e065d032f82c840eba003706d08009c0e0202ab070680a540e6e03d903c080f0402b600a505a78014c0f6a07b9083c40f0601960003012181504014203650042824ea072b0011087781c9401820095045a8154c0d5e1019036381dc4018e07d104eb82e4c08ba119701828436c20c200fd0130803ec0f26084101a28320c01a200f50148813d41532105b026881cdc13ca038983c081bba068b028d047c403ee0d5e101908778031c21b600a3003b8098401fa06c703b88418417260725022e8275c232e08b502a98005c07820899036d8032c0ee61165007d80a34190605ed08af80d14122e0389014f8217c10d20395059f80f14229a03ef01fa81d0409d203cd02a5841d40e6d00fb844c81b6c019610ef05c981c9408ba1197045a8154c0d8e07d1012c8096c01f201a3007d8143c073e091702a7810a409d203ee81e0c43bc17260725022e8465c0aa606c703e881abc0782029102898096c22d20c83007d8143c09d600d102a780e7c01f103c1822e822d40aa606af0491813d4027e04ad0266838f40e0207e9027d80aac122e0911071b80a7c09de028d01e0814c209df029f027d81fa40aa60259047c8068c07830eed02118034422cd030585c981c9408ba09d708cb822d40aa606af080c8005c0ee207d105ca827dc03d603ef01f8844f4242a06db086880f14078203d7040b81cbc22aa0737070d813ec060a02c903c982104198208fd026882e440dde03e9883880ee60f020b4c8182c1b6c019606af080c80a7c0852103b05a082a3c0a6100958357840640d8e001703b88031c0fa20719035681c9413ae0b9303a2824e403d610db08bc803f404c2022b0121808f404820245012d828cc215e0223011281cf4172207ef05c080a5c0db603050380803ec049e0793041d821041086074105d58453401a2009501a8c3234064d03058392811740e8a0b93015581dec0e6e0f21037780bb6105a02ed017dc0e6c1f710297839e81abc20320725010081dcc23de072e807dc1c04049e074105e984244191500c785c981c14214e098b0387815541106045f04598127c20ca046d01a481c2c0e0e0817008380fd407e208cf070a4030621de0b9300088155c110200fb00618031c018202fb086f83bac11360c6b085481c0201f7088102ab843bc172600110019803ec113e006306e68405c116e0aad04be80a5c06e20eeb01b681a9c126210f100ff81c8c0e42101d01218000c07720d9501c580e44130606f705d0840e4049e04a302a18151c07da025d01308099c07d210ab01828008406a2063d0277814aa06a3089f04408155c06e203b9045b8128c0a8e0543087383f940a5a035104b740fb61982094281b6c2e4c08be091904978369c102e0e18814bc43bc00c608b7080b83734113e058f04408155c0bca05bd014b843c403fe0723039081af404860003000b80db42316117901308028c01e6025d004b8093c1bce06f681b6c43c4002e077100018155c113e01ff0896827dc172204c30368845540e3a0a8d015bc041c1681029782bb82e4c113e0881045b825f4155a101702db837340b76055702f48171c0b4605dd02b5836a408be0d45064c8294c1b820edd04b18127c130605af06ad8120408fe0c5502d5838640b7e034906298165c0b860c8f02c980ee4173602ab04078205c102a00a902f080db4056e056702c68211c0b4203f501f8815cc0b96058902b281de4119e0e15014b818d40c66061d026282a440bc605d107f2815f4076a034b082a823d411e608f102688134c0baa0e1702c3824940b6605db02c18173c0b4e0319030b815bc0af2055b01f5840dc185a102081f5c38fc19ad0063844f822040aae0b9304eb81c940cba0679035681c640cbe067b035782b8c116a0ca3071782c7c00c60371025980e3c0e7a1181010d81f440bfe0771000b8181409e61121069a825bc22aa072f06ab8392a071f0b93050680df6102e09748031c1c640d5e06ad033c8328c0e4a08b5044f822040aae06c703e881dc4002e0063039e8090c04361061086d845e400ee00a30148803cc027e0cb50161c379c0e01021b838c81abc0d5a067906518000c0ee207d105ca807ac13ee08fd069a845542076010703974018e0e3206af0356819e4194606c703b881c94116a09d7044f8155c1e1e070100318418421b60261003b804fc0522063d04e2846140e81013f83e8813d4153204d1026981cdc0dde07810011c008c130100fb8019822040aae10ef05c98004400f200fb032b819cc12620671065c8195421e20727059080a44027e0371044d842f40e46021b039080b0c0c020267013b80df40772038b01c880e3c174206e5055580e061e42071e81bec03440702037d07b240fa60aae0017001c8481407720d9501c780efe0dee0367801181b92058710f103908000c0486089b01b880a44126206a703398195c11020b930628807ac067e0c5f070280bfc0dee06e505cb82054049e00df01658097c069e0265064e8297405330aab038f4086e11020557022d811ac1b4a02c3052a80a94053201fd823c842ea027f072703ea80a440ce6065702ab81af403d6118b08bc808ac0486023f0122829bc0e420b91022d811ac14aa01a30293811fc1e6100fb84408155c21de0b9300088117c116610c106da837040942049f076e82ab41ab6047f023780d24173600fb01b88226c215a0f8104c28140a01f708b3022f822040aae0b9300548086c13b6093704d28268c0566109b010080d9c1f920988803cc22041726074504eb81c940cf206ad038c819ec0d5e093903ea8328c027e0371044d82f4c0e8203ad00fe81cf40c02024300018098404ce0c1d05c8818ac0c5e0079038080aac1b2a0de701c0825a200f3088103a281f540e3206af0356819e419460371044d8098404ce062b013b842bc00f1) (ReplayFast.packedGroup 2 0x52f01af81e4c01a20a9e8078c028c0d5e101903638005c0ee207d102a0832d4151206db0068803c4064e040b83bc8279202e30e4501b283aa40a5d015b8357840640e7a0003012181c94116a055303638005c0ee207d1032f81c640d5a09d705c982e5413ee01eb00f2807a4043610f9086881b6c106e083d044981d040196077303778056c02e2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xfd814680a4400ee00fd045a8154c0d8e07d103578275c124604f5054c804fc094e04ad07718133409a207370380838f41c6e06ef03c080aac01e20e4501b280cdc02e2) (ReplayFast.packedGroup 0 0x102c3bd401420d57059f83c640ffe072f00868081423e20b8b019bc092c0e81))))
def a17 : List (Nat × Nat) := [(17,0x12e05701b808203701800bc05200e), (49,0x7f83f41f00f1070030413208403c81800b004802080e006a018), (60,0xff07e83e01e00e0060826410807903001600a004802080e006a018), (74,0xff07e83e01e00e006002a013208403c81800b005002400e006a018), (96,0x7f83f41f00c104c82100fc07902c014006a018), (99,0x1fe0fd0600264108060024010006a018), (120,0x12907603901c00b405802a010808103c81800aa05002080e006a00e), (125,0x3fc1fa0f807883801aa0c0054028013208403f01e40d006002c00e006a018), (126,0x2520ff07e83c41d80e006483001600a804c822010808103c81800aa05002080e006a018), (159,0x12e08003fc1e20ec0700340160070030010406e029), (173,0xff07e83c41c00d4054026410807903481800b00500240104070035), (184,0x8003f41f40ec075039816e0b5051028013209604401f006a018), (254,0x10007f83f41c20df06082e01600a004f027012408a), (258,0x13409604a41d80e006803241580a8050026410e08403e01e40ee07403801a00c0055024010808203c01c00d406002d014809004401800a0030010005), (269,0x2000fd07883801a00b004201e40d206002a810406a029), (330,0x16d03501980c805702a814c084022), (331,0xa204a41fa0f4070026410807103681900c005402400b4048008), (332,0x7f83841b80c8060818009c048), (347,0x12d042015409a02400a0030010005), (353,0xff07e83801820b505802800c0036), (374,0x3fc1dc0b705782b410e02e), (381,0x7f83b816e0af056829811c02e), (386,0x7f83f41e20e006a826410807903481800a004802080d4052018), (411,0x1c00d603c81dc0ce060), (418,0x17807c01f40f206802c010406a029), (424,0x7603141780b405802b41500a204600d4058029), (435,0x1900ae02400dc052027), (438,0x7883841920b805802a41320920450210090018), (446,0x7403541a00c904b822010e048), (448,0x2e00f00670320100071034014009002f), (452,0xe0057018009e00f), (455,0x1d00d506803241700a004c821c090018), (458,0x3fc1fa0f8070035415009904201f80f205802800e006a018), (476,0x96814009e0300178080018008), (479,0x1900b60570120052027), (480,0x4d01fe0b7053026412c07902a810407003601a80b4048005), (500,0x15806c028013c09a04101a80c005e02d0148080018008), (501,0x1c80d4066031408a005), (502,0x3f41e20ee06802e01600a905302200f2069), (517,0x4a411a050018008001c008)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77505c9848540e6e07f900f380784018e0939067e819ec0cba065f033c82c840e3206ad000080324019e00d100668032c0db60ed505808050c15ca008d012f8099c04d2027704ac80d8400f60105016480a7c01320021018180c9c103209bc8082c1c0413ae0b9b040a802e412be10e3006f8108c11de06ef026e82c5a011b023d012280d84133601f504ac8046c08ee0005811a804d20003045d06a481abc2032072f03ba8275c1ea60701039b824e40e8a0cfd033d819740cbe0679059081c640d5a0101018180084020a095f00de808fc047a0245004681d840eca10e901fb8040c06c20e7305728001403760ed504cd811dc000101bb856f82b6c15aa0e27055f836ac15820ac701bd80e1c15f20a450580838941592079f03cd82b4c15860ad905858218415e5008d8122808f4047e0939038080084020a045d06a4833f40376008d041280c6413360423023b8000401f101bd839b824e40e8a0cfd01f1406ee1272070100108041408ba0d49067e81abc0cf6065f011f808f4048a008d07328266c08ee04670000803e401be12290377400060eea0745033d819740cbe0679059081abc0e3206ad0081808cc12b20361057280014160207b90000825e2011b002103ba81d1419fa067b032e8197c0cf20b21035781c640d5a0387018b8108c01f2010301198256406c20ae5000282c040f720c95067081bba000b0adf056d82b541c4e0acf056581d24160e014303d0839cc16060005082c400ae21de0b9300088275c0e4a0095025b81fe4227a074500f5811740cbe002b030d8188412ea03ef087d8211c12820817040c80b240606042b0214832940835002b804a8004421de0725022e835240d5e1019025b844f40e5e077504eb81d1403d60f53038082e4c242a073703fc8079c03c200c10063824e419fa067b032e8197c0cf20b21038c81ab4107e002b03b181d840eca03f7004682e4409ae00c90068803341cca0b0100a182b9406c2023d075f801ec12e50143858282b0c15920acd071282b4c15b20adf056d82b541c4e0acf052282b2c10be086903a482bcc02330b0703d182c0a011b00c7049c81d1419fa0b9304eb81c94096e1215039b844f40d5e1019039781dd40eca03f703b081d8c08ba0d4900f583d4c0e0201e700f0819ec0cba065f033c82c84157e0dab056082b1c0e3206ad017a843a4020a0103004b83b941ce6023f012280d8415220ae5057c82b7c1c4a0adb056982b5415b20e2701ca8145c15e6079f03d1836b20057083f08778004413ae00950392812dc0e8a01eb07a981c0404ae0b93090a81cdc03ce01e100608031c12720cfd035784064011a0b91001580084060602e305cb802ee0dde009381088037c1409002b85c881c04172609d70392848540e6e113d039781fe408ba093903a2833f409ae00d10065839940db604bf0264800ac04be027701138084c042206ef017180cc40113031b0181400ae019a00d10067803240d5e1019039781dd40e020737049c81d1419fa09d703ae81c640d5a0679032e81c94047a024500448024c037610e30015802ec0232011b051481ed40efe0137854e803da01770135009b811dc078a040f0296400ae02860235005d82564044e0b9905bd80844005501bb811e81abc20320775039b81d140cf6065d032f819e416420ae3035681c9413ae02130113808dc168a03c5052b80f5c102e03d901e98250409ca041d03a08073c066a107b00de806ec08ce02cf06d84135e0e8a0cfd04eb80404020a0303018d8108c01f2023301138084c042204a7819881bba084700df0071828ba011b083f004a8004421de0725022e835240d5e1019025b844f40e5e077504eb81d1403d60f53038082e4c242a073700f380304018e0939067e80bd4020203030010802340b6a0107067c4040613ae02e305cb81bbc01be0a5d0080803e2011b10ef00088275c012a0725025b81d1403d60f5303808095c08ba0d4905c9848540e6e113d03978079c03c200c10063824e419fa06af080c817940b7a008d01f1c097c04d602670137809dc12b204a6817ac20fc0e4a045d06a48275c0eba06af080c82e4c019e00d100658320c1dfa0e65036d80c9c084602a501f18322405ea09768253c24e419ba073703a2833f40e3206ad033c8197401f200f5004b83b9421c600e103c481ee4000a0213051483c1c023207410191c06ec02a1025783928093c04a611e103a0404160e8a0cfd010280d94042600ff0871803e2011b074500f381c94096e045d0063824e413ae0b9302ee808fc048a008d00688032c19060efd04cd81b6c084602a506aa4023604ae0245011e808fc0e4a045d06a481abc203204b7089e81cbc0eea09d703a2807ac1ea6070105c9848540e6e01e700f08031c12720cfd033d819740cbe0679059081c640d5a058f02cc80c8c21c600f9007f804140466095901b082b9415be0adb056a8389c06ca0a9101ca8108c078a0b350002802342449042387348103e14ae03d704a040e560206023f06418068c10e204770233821ac0f4e02a5016480a7c1ce60dad03dc825e206cb0c23036d40c8e0b22023f02b682e4c0e4a04b7090a81cdc227a072f03fc824e40e8a067b032f8084c040a0323028b8400c06bf0d53078240c8e0e8a0b930392812dc242a073701098173c04ae05d901228175c047e05e3011e811741a92058900f583d4c0e02058d02d7844f40e5e05ab02ba81fe40b9a01e7049c8179c0ba606af033d8197c0b8e05a302b5836a40bc20c8300d1811dc08ce05bf07198169c06f60d53072d80a940b0e0569016480a7c0846042902b1816cc0b3a0e69052b80f5c103203d901e9815cc0606059f02dd80c8c062e057d02bd80d7c0b0606ef02b08037c0b29035f83d380cd409ae12270167408160e8a06db007ec308c040209b8804ac00440d5e1019038c81ab421de072504eb80304018e0b93036381f440ee20017004a822d4072a073d01218000c02b610db0830845e404c20057005180a44051a025d007e82104113206db006581dcc0409) (ReplayFast.packedGroup 2 0x6db026483b54097e0b0100a182b94026a0361058b83afc00f602eb01eb809a4020a0976809ac1c94242a0737039781fe40e8a0cfd010482564023603f70119808dc078a0a57040c80f6406060153018d81e24084600f68046c1d1419fa06af080c8040407be04d68000c275c0e4a04b703a2807ac1ea60701012b811741a9206af080c844f40e5e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9d703a2807ac1ea6070105c9848540e6e07f900f38078408ba00c10063824e40cf6065d032f819e41642075d038c81ab404ae002b000082e440a46008d0064803340196) (ReplayFast.packedGroup 0 0xae0eea))))
def a18 : List (Nat × Nat) := [(0,0x1fe0fd07c03c01d80e006a83001600a9050026410807903481800b005002400e006a018), (2,0xb883300d805c028013409400c), (21,0x3fc1fa0f807803a01c00d506603241600a9051028013208403f01e40d206002c014009a04801c00d4030005), (68,0xed07402c015a0ab0548298110028), (70,0x1e00ed07403801800b0054823811008404001b00c0050027813408203c01c00dc06a028), (73,0x7802b8100071036014009e04101b80c005e026), (74,0x1fe0fd07c038015009904201f80f205802800e006a018), (93,0xf007002b810007103601800a004f02080dc060026), (126,0x3c015808003881b80a004d01e00c005a024), (128,0x1c00c0054829c108080038818009e04101e00e006e030), (140,0xbcc5a705102780b6022), (155,0x30010005002080f80700300100038018008), (161,0xdd85a70510108074022), (258,0x3c01c00ac04001b80c005002680f0060024), (299,0x7403801aa0a004c821c0f2077030012006e018), (401,0x14e06701b80b6057028013c09400e), (431,0x2000ff07e83b01b40d5056828013c099049022810e07c), (434,0x12c07002b00e206002680f0060024), (529,0xe005802a814c08e030010407e037), (595,0x7703801600aa05302380c002e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24303a081c94096608b5033d819740cbe0679059082b8c0d5e071903568093c0376025f0135809c404e600f7066e830e40f6a0e4d00af805b402de07df091a40516018e0725045a812cc05ee089d03578406413ae0b93022e8186c12ea113d090a820640e5e073703ba8051405220cbf04918448409a20b91036d843ec0dde104d083881e4c0f02029f83b882d32028b00c702a982e4c0e4a045d04eb8465c044606af080c812cc227a072f03ba832dc078a08b504ba8205c05ee0145038080da41e460f53016381e4c0ee20017014f80bfe166a00f4817bc1f540f9a02d5889081b6a044700cf00688032c20ba0c8280a2c031c13ae01bb0392822d4096610f903a08051401f2020d8135827120377089d082f8438a028b06af080c81c940966113d039781dd41726045d065b80f1413ae08b504ba82064232e10f903a0822740aa600c7018282a54122a036f0010825bc09ee04f30268808840dde00df00cc803e40346014505e1400ae012a001103578406421de072504eb80304018e0b93067e824e40056073d01218048410820895044781b6c0dde00cb00d3806ec0332054103a080dbc17a501a7800e8032c048607010081c0aac05ce03c100818099c01f20f47012f4066601be024f089f803e20243073d0063824e40e8a0cfd03928275c1726012103c9820d403320bad0135809dc02a600f7011281c04073e0a69017381cdc1e4200b10377406661086083503c98090c0cf6065d032f819e416420ae3035781c640d5a072504eb82e4c096e01eb0106843e4023e00c900668032c0e820701036d8093c04be026b007b8037c01c206ef072680b8c1ce20ce080c9c0c2419c50121839e8090c018e093903a2833f40d5e101903928275c172601a705d6809dc215e01210380829a40e6e0f21003681bba02430745067e809dc215e026d0138809ac0e7a0003033d819740cbe0679059082b8c0d5e071903568064c02a60cdd00668032c0f1a07b5036d83934044606ef079081cdc105e03cd0455843b4082a072f00908041c02730199009c4088e0e7a082d05e8826340e82072f00af8041c02d901a78357840640e7a000301218031c12720745067e819ec0e4a09d705c9812dc03d601e100f38047c0e02020d00648033c01a200cd0065848bc0db6074101278097c04e20223039b820bc079a08ab087680fcc0e5e010f071f805ac11aa08d900d38266a0447026504eb8047c0e020745011180b8c172e02a58377809a601be0a5c8111c09dc04ce0265036d8275c023e07010357840640e7a000303a2833f40e3206ad033c8197406060cf300108026400f6022303978132c131a0783041681bbc01be0211016a4088e04ee02710135833f40eea010704ac82ce402da078f00af80b6c01ed020d85c98275c0e4a04b700f58047c0e020243035784064037601bd0171804040dde0737006f8347401f2114103a0406f605fe030301b780952037701030133803e404be00df0127804260dde0bd103a0400ae21de001100608031c12720cfd004a81c9413ae0b930015801f410820845041b82254111e0f23036d81bbc0e0200cb006f8287c0379007d839281174018e0939067e819ec0cba065f033c82c840d5e1019038c81ab413ae0b9300dd80324019a00cb036d801f40f260835041d8210c10f6061b031082c0402860ae500848088c0e020a69017381cdc041a02338119809dc04af00f70129c3d1c04b50223849c833f413ae0223039b80f3402a6025b04e28094c0e8202ad0126c121c1985015383a2833f404d6027700a9803da0447093904eb80934103206308084c24e40e8a02410084809640e5e0277005cc11cc1afe0f6a803ec031c037600cb036d8033401a200cf006481c9408ba093903a2833f40cf6065d032f819e4164209d703ae81abc0e3206ad05c983c8c1daa070105808050c15ca02570258812ac128202f5017b81cdc105e03cd0455843b4134e072f05cd80a94055a074101278271404d60269013b842bc044610e3020a8317408220b91005c821ac213e0c83003e814e4124902f7806581b6c0e4a045d049c81d1419fa06af080c8275c172602f7041c8204c105a080f01fa82eec0dde02c901e281cbc1e4209b5014f81dd404ee0e9305a240bde1272074504c6809340212072e817ac0bdc05d70815016240426048201f9008482fc414dd024d849c8083404ee025b04e283afc049a0741058880ab407a60e4f058c408360e8a0a330857808941e42020d037782c5c05b3030b01984095e1e460701049c81d1419fa067b032e8197c0cf20b21057181abc0e3206ad039282e4c0ff21215012b81cdc04b6026b013b842bc044a0f21087181bbc01ee02e3005880cc4061207b501d080b3e10d6023f83d5839320377093903a2833f40e4a09d705c9806ec0f2608350421803d40466026b012d806f40e0202ab01b4829a405ce050f01ae81cdc07360f210377406f6127209d704e281d04055a03d30851406ee0e4a045d049c81d7417260f2303808064c04b609c501298095c0e8202ad01e982f4c1916123302244064e0e8a0cfd0135809dc01f2015388578438a005710ef000880304018e093903a2833f4012a06af080c81c9413ae0b93025b844f4242a072f039b800ac112a088f036d81bbc0196001d0108808120057001103578406421de0725004a812dc227a072f03ba8275c0e8a01eb07a981c0417261215039b8079c03c2045d00608031c12720cfd033d819740cbe0679059081c640d5a002b03c9820ec1086087b043a839041376061b0310825d407de036f040c80f64078a030301fb8008405b20135006480344019a00cb05808050c15ca0b1701b0812fc1d7e03290135823bc21c600f6809ac1d04049e0939067e819ec0cba065f033c82c84157e06af038c81ab401ea010300c983b9419520361058582b9415860adf056482b6c159a0ad507128389c15a60acf056c82b2c0e920b07058182c040f3e079d05798041610d20a448015c00440d5e1019087781c94012a04b7089e800ac0e5d) (ReplayFast.packedGroup 3 0xc660e4206bd0121807ac22f10317844182e4c08be08b3024f811b40692030b840b80c1e07e203f50168c233c058f0e1501f58408421fe103e8139c155408b6046b084184194147608b3038f824c421e20727039181af403d6118b0130808ac138a10af079081bdc188206e48015c43bc002200c1006382e4c13ae0725035784064012a002b044e822d4096602f700a281cf40006016f01488336412461121039782e44098206db08aa8041c21fe00cb000e840ec07e60a8d03b882064014a01bc80b7c1abc2032073d00018090c0e4a08b5025980bdc13ae10f9044e8154c1726016f03808069c0556036901738047c0db6093b01838005c04360a390890817f405a2097280b7c1cf40006))
def a19 : List (Nat × Nat) := [(21,0xff07e83e01c009904201f80f205802800e006a018), (62,0x7f83f41f00f007003541800b0054826410807903401800b005002400e006a018), (92,0xb803f41aa0cd06482301000710340140098030), (129,0xff07c030016e0a904c821c10007903a01600aa04101e00e006c03501800b4048005), (130,0x32518841b603a), (132,0x70032415209904381800ac02e), (144,0x3fc1fa0f807803801a80c005802a413208403c81800b005002400e006a018), (154,0x1e00e006b030016809e04e01e40d406603201800b004f023010407803801b80d4048020), (156,0x14c066016c0aa050026812808800c), (162,0x1fe0fd07c03c41c00d506002a413208403c81800b005002400e006a018), (169,0xbc83fc1e00e006002c015208704001a00c005002080e006e020), (183,0x1fe0fd07c03c41c00d406002a413208404001e40c00580240104070035), (201,0x6d02bc15a0ab050826412408a), (204,0xf806002000f207402c015c08203c01c00dc06002f), (211,0x3fc1f00e006002a413208704001e40c005802a810407003601a80c005a005), (221,0xff0788380152087030010407e037), (222,0x2680e805802a414c09904401e40aa03c01c00d4050005), (262,0x14107c02000f206802c015c082037), (273,0x2000fd07d03c41c00d5030010407a035), (281,0xb883fc1f00c005b82a413208704001e40d005802080e0060020), (287,0x6ee2be836c14404201d008803c01c), (294,0x7f83d81ae0d5067831812c056), (297,0x17807f83e016e0a904c821c100079034016007e038), (299,0x1780a003fc1f00c005b82a413208704001e40d005802080e0060020), (308,0x9702b80e204f02080dc05e026), (313,0x1fe0fd07c03c01c20d5054026410808003c81800b0050024010406a030), (335,0x9681400600290100038018005), (338,0x12e07002b80e2060027810406e026), (355,0xe406a033018a084), (359,0x6ee2be82e814409e04e024811404201d008803c01c), (360,0xe906a033018a084), (362,0xff07e83c41d00e006801c00c002c), (364,0x7703ac1600af056829811c02e), (373,0x6c02e014e0a004c822010e018), (378,0xe906c02a414e0a004c822010e018), (379,0xff07e83c41d00e00680180082031), (383,0x180084040011008203c01c00c004802000a0030010005), (387,0xd806a03401980c90630220108048), (389,0x1b00d40680330192097044021c108048), (395,0x8003f41c20d4064826410e084030012006a018), (396,0xf806a032015008003c81c40b004801c00d4060005)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29106e681c8c21e2080d03688037c0e3a04c302368342c19b20fe502a381514096a0f0307dd814c4147a08f502a08099c04ba024f082281bda01bf10f1036881dcc003a072101218000c1016080d044e8220c0aaa0b9300838037c0dee02ab01b480b9c127603c10165840ac0ee20b42806fc1c8421e20107036881dcc003a00cb01218000c0aaa089d045b807fc049e00df025a83c0c04ba027101318099c02d6005102a0811c4098e0a3c806fc43c40da20773000e81554116e01ff027980cc4172206e505468037c01fe0b4103c7837b201c3088305c9824c408be0edd02508356c1c3100978441822dc155a0b93044e825f420ae0dcd02aa8031c101a080b018b843c40e4201ff03918090c000600970070809c401c6071d0236820a418960a3f06248043c1c3a0e4906a9812bc1366030302fc8448201c701070064805aa01c3024305c982eb404be09f7088c8063a019304c5045b82ab4113a0555023880694147e04a306a98414a012f00030121822740da200cb000e81dcc0206024f00cc8097c0dca026b01318099c105a04d1017183384065a00f9002981854012d002582aa8031c064e00c7067e8220c0aaa0b93001280324126209db04d28117c11660db5012183b740942049f04ef8356c08fa046d070c8276413460f81044a8223c131209dd010080844183a0227025b808d4186603ee8064c0094018e0cfd04418155417260317087881c9c0e420243000180d34112a00f7039180384049e00c9012f81c7404ca046d0458820a418960aa904cc83124021e0e1d072481c7c105a08cf037283bbc060500e183938220c0aaa0b93037b80aac06d202e70165824ec06820503055481c7c01c202110071824f4175900e385c98314403d6011e8070c1c7c0e4606e504168398c150601150066c239c1c2500c9801281554062e072108788041c17260003007b81c8c018e0cfd039380d34110600e300648033401c100f784058220c08aa0baf066980ab4193a036f0162403860e420243039381c4c0d4a06550338833f40aaa024f012f809ac04e2027700b6805ac02be0161023882aa40e3e0959007b81b94105a00e0807bc33f41e4200df00f08079c206a00f68070c22540e260ae707148202c0caa0809033882c840d4a080d03728021405c60ce1057d82b2c0e920b07007081ed403c70dad06d7806f618860e268070c03dc01c203fa8071c031c19fa0555001280c5c0e4e072101a68225421e20003040582e4c069e0b9100fa8080403f200e303918422c175e0cd3041f82e94193900e38390843c4020e077500018090c0e4e07130352819540ce20cfd05c980664049e06e5012f820b405c6026b01388099c04ee0cdd007a843a401f2016d03da81ee4167200e300af80584002e032d0514806f403c610ae81a7c1c84020e077500018090c0aaa034f039182ebc08e20ba701aac05e402d5034f812181c9c19fa0b9300cc8093c183a06e5012f8314403d602e30133806f2069b024308788220c0aaa0b9303688032c003a077301a681c7408da08b105d7828fc155a0723008180664069e0353844781b920207001d00658090c020606f681a7c1b441016080900cc8093c0dca025f041680b8c19c2026304238014c104e03138189821aa069b10f1036881dcc003a00cb00018041c22460329861181e3c168100258063833f41106055505c98116c08d610830832836dc1dba0a3b052a820e4107e0845045981c740e3e047f023c8195c126210f1039381c8c1e4606f70127800941aa60e6504358323c039e025f013b802140332021100678089c17220f048042c1b9400ef02e3066d400960e4e0cfd03688032c003a02010611803fc045a00f901138037c01c60213072e81b92000f002b087780044018200c70194801dc0522000703ca84702000f0883045b82ab420ae0dcd02aa82e4c010a093107bc80534126e09a504ef8117c04860edd02508127c1a8a0c9908258356c08fe04710236827641736100d070c8268c0566086507c08245c1fe2089904498001c163e098904ee800540eee0781015b82ac40ede0113001280cd6168e0036815bc1dc421e50085806380a34110608b705568415c1b9a055504048202c062e10f1039081af40e460771000b802140dee02ab015b820f411320893036881b9401960773019a81c740986046d051f8101c021e0cf9085880d541af5033583b98000c002e077100838355c168600370013c009c078102b783908090c21e20003035e8005c0ee20713035282024051a0291045b81554172602b708c5840f4066a005703688091c049600cb03b983bd41aae0b3f078c8131c0fda09ae815bc43c4000606bd000b81dc405220a1504fb8284419b206d105c881c7422aa00cb015b82faa010b024308788000c0d7a001703b880a44116e0555012780cd4142a09f7004280cc40da2083d03728032c0ee60da1002b8355c167e0051038e8043c098e0c08819ac280423150085835e843c4002e07710148822dc0aaa0a1504fb8336406621155038e81b941aae0da0803bc0ca420ae0555006382abc010a0317003b80ad60fa206bc8042c415c116e0dcd04418155417260931049b8269408be0243076e81284093e0d45064c8412c1ab6047f02368276417360e1900418268c0566081b07c080ad4122e0899044981354069e034d01a98262413ba0b29006581ddc002a078104bd82c94157a0ab3059782ccc15760ab9059882adc156a0b2b059681e3c164d0077882b822dc1b9a0555006380c5c0ce206a50389843c40e4206bd039181dc4002e02430001845e4142a01eb04fb8079403d206d1006581dcc066206e505268292c0dee0541005080aac010a03c10013800dc04c20057003b8318c1e32003b063640cc611260a608194c1554018e0cfd018c80c9e052209db0393822cc06371065018b40c661106055505c9809cc0632045f045980c5c1dba04a1024f8276c126e09a506ad811f408da01eb070c827641346109b051c83e040402027704c483c841a2d0319887880c640e4d) (ReplayFast.packedGroup 3 0x30e020e0b4107704025e1fce0683000b81dc4000602430340819fc0d1a066503248192c0cc60b21057f838bc0e9e069b03e9807ac2342117901308028c04560291012e84814048e024f0125831d40d12068705df8225c0d0a0773061082cfc0057010d01b04001e002210ef00608031c018610ef000880304018e0b93001581554110600070012822741b9a08b7082b825f4155a00e104068202c062e0097087881c840e46029101468000c048600df02628448414461051025a812a41e0604cd0236811bc0e3a00e3013880974049e06f7015580da402e2094a806fc415c0aaa08b705c98220c113a097d007080c5c0e42024300638025c051a))
def a20 : List (Nat × Nat) := [(3,0x3fc1fa0f804c82100fc07902c014006a018), (18,0xff07e83e01e00e106002a413208403c81800b005002400e006a018), (19,0x13407f82dc13209603c815408203801b00d405e02d014809c048005), (21,0x1c0c0e406a033015408a005), (59,0xff05d82c015e0ad054823810e02e), (66,0x1fe0c805d82c015a0a9047021c09002e), (75,0x2000ff07e83e01e00c1054028013008403c81600ae05502800e006a018), (97,0x158084035815409a03501800bc05a02400a0030010005), (100,0x1fe0fd078838415a0a9051028012408a03001740aa04d), (102,0x1de0d6067032018e046), (112,0x2000e106802641140860420180090018), (113,0x5501fe0fd07883841a80ad054828814009204501d00c005802a8134028005), (222,0xc960da0640168090042), (241,0x2de15f41900ba051016809004201d008803c01c), (346,0xc80540120082031), (347,0x6a02100e805c02c015409a0290120050018005), (393,0x6d02bc15609e04e024811402b), (396,0x3fc1fa0f8078038415009904202000f206002c014009004101c00d4060018), (397,0x8003f41c20d0064826410e084030012006a018), (404,0xac04201c409a04401e00c005a0240108050018005), (408,0x1fe0f1074038415e070), (410,0x54021808c03801800a404c02400b0038010007), (425,0xc805882a409002e), (426,0xa683500e805c02c0154088014)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9350235811640c360a3f052a8127c0c420a3b0240811e40f26083b0420825040d26003702598369c12aa081901ec81a440eea0057014880a34197e105101988134c0d0a104d034381f340ee200d2802bc1dd40d16064b033281a04238e0e5908a1813dc06420e3d06a9833b2006f068f033281a040c960e2b0459811640c36062104a0811ac0d160555034d833f40522003706a98073c00ae025903128028e04d60a66802bc1a2c0d360291034781164096e01e100f3817c2006f068b08a280c8417220f6b03484005e0d1606990347822cc0aaa0fe7049a8192c0cca068303b88005c0fa200a3005581a5404860003001b80a44051a00f7051f8015c1082087f00618323c20ce0a3d02958034413c10057834c81a0c1fce0017034a8090c000600f7045981554126a064b06da82ab40d2e0057044c84484095a1046807bc3f9c08da00f70086c1dd40d21005787f381a5400060243034181f44002e07710340819fc0d1a066503248192c0cc60b21057f838bc0e9e068503b98032c031e11a101308015c167e025d078c8043403cb024700d2c092c06c1018f87f38005c0d2a0243000181a140ee600f703b881a040cfe068d0332819240c960663059082bfc1c5e074f00f2807a40186083d00b88043c020e0fc70348405c60ee60b41059b805b402bf0f19002cc058406c1003787f381a540006024303458028c0d0607d1000b81a040cfe068d0332819240c960663059082bfc1c5e074f034c822cc0aaa117905ca827dc03d601e500f48030c03de10d1019881a141082083d03c681a1c155a00f7055481a4c006e0691026181024080e0c45071080ef4099e0053809282c5a006f00cb000181f44002e077100838355c16820b35001b8014c00b200f8807bc1a541fce0471023680adc0d2100ab83458028c0d0607d103b881a640d1e08b3033281a040c960e2b02aa811ac08b21197051d82954093e048103c9821040156029101468040c098a04c308428455401ed010386b783f94095a01b4807bc1a4c0d1e08b3033281a040c960e2b05ca8330412ea0331026980f6401bf06870069c1e041ae100ab83458028c0d0607d103b8807bc22f2106700d14028e0d0607d10340819fc0d1a066503248192c0cc60b21057f838bc0e9e069b0148807ac08c9009981158025e047a0241013a401ee00220007034c843bc0d1e08b302aa8221421820db5034a81a5c012e007b005180264052200aa804cc028c000e0011034c843bc0d1e08b3086081a540aaa088506da81a5c012e007b0259824d411360ebd07f38000c04860aad03258199420e60dd9063581a4c0546068906378093c018e01f101448097404ca02670137802640d0a037f02628406c09ed00c78347812cc0d2a08b3033281a040c960e2b02aa83f9c126a0c790279835dc0d0a04c10348845540f86001d016380fcc1032104d03b88030c1aae0d268051c0044000e10ef0347801ec0d3208b3086081a540aaa088506da81a5c012e0fe700018090c126a064b033281a04014600ab031e8188c01ee02710133815040d0a037f007181a4408da082904e6402ae126a089b075e81f1c0d1e04b3034c843040d2a08850459819940d02064b0715815541fce0cbf061d831e409e60d77026981a4c0d0a0b91026081a4422aa0781000e80b1c020e0a8d01f980f6420d500a38003800440d3210ef0347822cc2182069502aa822141b6a0697004b801ec09660935044d83af41fce0003012182ab40c9606650340841cc1bb20c6b034980a8c0d12078106378093c04be027101328099c04da026f0051802640d0a037f02628038c076604f703488151c1a15009983c0822140aaa0c6b03448226c1fce00030121824d40eba08b3033281a040c960e2b000e84814196a0099063a80ecc01a6038b01c880e4c13060ba1052e80b34128e0b970055820cc18ed00a3834a81a3c1166066503408192c1c560fe7049a831e409e60d7705c8813040d22115501638041c07e60ba704a3401ee0d3208b3086081a540aaa088506da81a5c012e089b07f38000c04860aad0325819940d36007b00f880a4418d6068901278097404ce0277006381a64110a0555034d8430c11360fe7034a8000c126a064b033280074240a094501d980dac0716039104c180a8c17420a41055581a440d26020101f3808a200f7069b034c822cc2182069502aa822141b6a0697004b8226c1fce0003012182ab40d02067f0346819940c92064b033182c8415fe0e2f03a7838ac126a00a303ea801ec01ee02710137809dc01be069102368342c131a0c4b0555812040f06082d008781a4c0302068700b683c8402c200ff80f08079c06c100df834a8041c01bd00f78121819940d02064b071582eb404be04b700f58093c067e0688806fc1a6c0d2a0681033f81a340cca064903258198c16420aff071781d3c0d320271013b805ac02da047100b082aac0d2603e704ac8089c044a01f90079401ee0d3607d5044d83f9c00060243034c822140d02067f0346819940c92064b033182c8415fe0e2f03a781554126a0685000e81dcc019600df0348811b4217e0aab034980f9c00f600a187e681a2200f7024f012f8098c04ce0277078c801440142022500fd801ec01e701e101b04037e01960773000e81f541136000300838308c01fe00a505a0815040f1e036b06ee4028e11360fe7034a8000c048606990442815540c960665063581a24049e025f0133809dc014600c7834280dfc14c603b3015180e2c0722098305d0829d2014706990442815540d3610c3044d83f9c0d2a0003049a8192c0cca001d0902825140766036b01c580e44130602a305d082aac14820693034880f9c1ba9009787f38000c0486088502aa81a0c002e0097044f8138c018611a108bc809840146025d09028093c0d120de705df803cc196900c382aa8138c1fce001703b88000c0d02067f0346819940c92064b033182c8415fe0e2f03a782e5413ee01eb047e8079403d20cc1064b835dc0662068502608133c0d22115503438030c162d) (ReplayFast.packedGroup 2 0x74f0347838ac126a04b700f58078403ce060b03c7805c4021e03f3040982064108e104d01818209c11ae02d7046d83fc40a820cd1005282f920187068b03428032c1fce0773000e8000c020e03290190402ae0d0a0471023681a44020e0c23002bc050418190037887780044000e007b000b81a2c0d32068f0459819940d02064b0715815541fce))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf7012c809ac04ee00f900f98089201ef0695034d81a2c19fa0291006181a440d0a00cb07f381dcc003a0003012181a040cfe068d0332819240c960663059082bfc1c5e) (ReplayFast.packedGroup 0 0x7bc1a6c05220cfd034a8090c126a))))
def a21 : List (Nat × Nat) := [(11,0x3fc1fa0f806002a013008403c81800b005002400e006a018), (27,0x7f83f41f00d504201f80f205802800e006a018), (41,0x70307503981c80cb033019009e04b), (43,0x9683300e205c028013408802d), (44,0x1c0c0d4066032015c0aa053), (61,0x7f83f41f00c104201f80f205802800e006a018), (75,0x1c0c2f017007c03c010007903a81c40d005802800e006a030), (76,0x1c0c2f012907c03c010007903a81c40d005802800e006a030), (80,0x1fe0fd06082f01600a9050026006c018), (81,0x17906002000fa04101c00d4060020), (85,0xfd070837415809803881540a003c0180090030005), (97,0x6002b013008404001c40aa04d01c00d4060018), (99,0x7f83f41e20e106a02c015209804201e40e004801b80d405e018), (105,0x3380dc05e028013c08c0300178080018008), (111,0xce05702600dc05e028013c08c0300100060018008), (121,0x1c0c0f207203881a80d2064), (123,0x8003fc1fa0f807803701b40d406803001600ac054828013c09804201e40b0057028013c09004101e00e006a018), (127,0xe0607903901c40d4069), (129,0x3fc1fa0f107603841aa0c905802880f8070), (134,0xcc04c006001a005), (175,0x70309602b00cc06402b81540a603c01800b404800c), (184,0xe060d405602100e806603201600ae05502200f006002d0120050010005), (210,0x1c0c0f207703901a80c8057), (242,0xe0607903b81a80c8057)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x37f063a80ecc0dda116d01c983e6a003706c5000d80b740db204fd046b81ddc01570f0b0600808040f1e023b011683c741a660e9f003dc0e0c0a4d000f822e80f0c110211dd014783f0c0536055705c9801ec011603f504718110c097208bf0465813f411a20e9d060c8303c001a0391043980ecc19ea054d08578148404ee0a3707ec400361046077904008201410060c8f01598003c001a06b7050b81b341f4e0c010100821a4045a0d3308524022e0aae08010402822cc11560cb10468812e411be08e107c9806cc087e0873024780acc10d2008a803dc117407860fc3014d822040aae0b93040082014100e113d07008295c108a08ab06588110c00f6037f01d980e2c072200a381598022e001e000d07d3401ee051e001f016e822ec1c22011505ff8319c0df60c01002ac09dc13f1001f800d8007c0d65001d82ab820141006046704c180ecc13fa05210439815340b160251000e4002e05360b9304408117405920fb301e183f0c0aae080504018201c03da01eb07008295c1f7a0669032783e7c0d6e08ab058f8002c0d820d79002883ec40882043d01e88323c19e2055102a68084c130604e504768296200a30801040280acc1c2203910439823a411ce0cf48014c3f0c0536088102ab843bc1726080104028200c100e0661033e81c6c0d620cb3039383e8c0e9e03c307d9811741c5e070305ef828c405920b1f01b88002c23ba06c90623800a4000e004305ee80984017e003703a182f1c0e72077d05a38300c177603f5039882114196208d1000d830ac0972037f046180ecc1d920a5904c1400de08ba03c3014d822040aae080104028201c049e025d005a802dc0486024501c98022c1b260fd9021d80acc10e60037085b830aa006f045d01e180a6c1102055705c983064196203b301fa8148411c6054d000ec23dc0a2100178440843bc17260727022e828c406e206c907d981c0c07860fc3014d8155c100a0803012c828e413f2025b012281d0c0a1a0d2307d8841dc0023098306f54001e10060661033e82014100e06b1038d832cc0e9e0e2f058f81b24188e0727022e80f0c1f46029b05c9820041c020d8f0455832c40e72001b03be835e40669000380088001c0d32055500ae8001c0cca06810325843bc0d1e0e2b000881a640aaa0fe7003d81a2c002e0037034a8090c00aa04b3005181f540522001d03c9820ec10fe087900a88323c0246069700018096404d60a8b007a81a14019e00d10010c13140a550003834580a440faa089d00018090c03d601e100f38182c098a11330010400760d160699000b80154014602910347812cc113a0fe7034a8000c048608b302aa8192c0cca068106da82ab40d2e00f3051f82aa4094600ab012c809c4003a04c500718354c09ee06910266814fc0191001d81378098c04d6068b03ea83f9c0006066503408192c0d1e0e2b049a81a14003a0773006582a2c00a210e903c48087401860b388055c1a640aaa0fe703458005c00aa00a30347836d40d2e00f3055481a4c116604a3051f82ab40966089d03258199403c201e701108087c015606910261813dc099a04d1029f81a1c0f0200c706a9803261052052b0204819141c4100c7834580a440faa0fe7034a8000c04860681033f81a340cca064903258198c16420aff071781d3c0d1e0e2b049a81a140c16001d03b98032c0f1e005100b8805640187010f04a7402ae044201e700f081a640aaa0fe70345803cc15520693014881f540d2a0003012181a040cfe068d0332819240c960663059082bfc1c5e074f03ba8041c018600f900648038c06c201790052c046c027900a38347812cc113a0fe7034a8000c1166066503408192c1c560555063c813cc06620d7703428455417220687034881f34003a00cb00288031c020e00a505a081a240a82077101b1837ca00ab069501218005c0d16069902aa83f9c126a064b0347819940d360cfd0148802ac0f260835041d8210410fe087906478054402460697002a80964014605b08091c11ec08a60a54802ac1a6c03ce01e100f5812dc0d160291067e81a5400060681033f81a340cca064903258198c16420aff071781d3c1c56055503058048c0d2204cb06258043c01f203610010833f403ee00548091c1a2c0d36029100f08079c0c1601eb025b833f40d2a00030340819fc0d1a066503248192c0cc60b21057f838bc0e9e0e2b02aa81dd4020e00f901b0807d400aa0123026580086174a00a700108124c228d0123834d807d4116603f70349811f4079a041102708105c044e01230192405460d2a068f0459819940d02064b071583f9c126a046d024a803cc0d22069701e980fc407ea01258258843fa0157068b034d80a440d2a0243000b819940c92064b033182c8415fe06990347822cc0d020e2b02aa83f9c126a068d033f836d4155a069700558225401e60a3f05548128c0d26048100928096404ee0f210343820b405c60ce1060880c241fe10125834983f9c0d16069b00798225405220cfd034a8000c0d02067f0346819940c92064b033182c8415fe0e2f03a7822cc1c560555049a812dc03d601e100f3805540d22082902658263418960c49020480b7c0f06082d008780c0c0f1a078f0343803e400420b3b010880d84024a015080aac079c03c2000301218041c01f2036101048256402360239013b808dc02aa014180b68060c04bd00f981218318c02c200f78138805b201e70291034a8000c04860681033f81a340cca064903258198c16420aff071781d3c08e2046d034881dd4020e016b00bc809c4174e104105d68318c0fd600f28055c1a640aaa068f06da81a5c11660aad034581a6c05220cfd034a8090c002e0fe7034280074019600ab051f82aa40d2600f7041e8223c0d0e078101088433c0d2a069b0345833f4052200c3034881a1401960fe703b980074000602430340819fc0d1a066503248192c0cc60b21057f838bc0e9e068f0715824d4096e01e100f38182c0f1e0171008780fcc080e094705c88371a01ef068b03428032c01ed) (ReplayFast.packedGroup 2 0x15836281cb40db200150055402d611020fb301e183f0c0536055704028200c100e08450457822ac196208d1005a812e41f620507046f8323c1f260eb302418260a016f000f022e80f0c110211dd014783f0c0536055705c98201c227a0e01052b8211411560cb1005a810e40882043d06c983e4c04860bb30857402d60aae06c5039a81cb40036))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb9304028200c0eb603c307d98117417be02c900058003c016e00b501fa8238c097208cb027e82344146a0c0f03bc8208c002a0fb1021c81104087a0c8f021a8256c0a99) (ReplayFast.packedGroup 0 0x1f))))
def a22 : List (Nat × Nat) := [(1,0x1fe0fd07c02100fc07902c014006a018), (3,0xf0074035415009904281c009003801a80c004c016), (5,0x3fc1fa0f006a83241820a804c82140fc07903881a4090018), (6,0x7f83f41e00ec06b03541820b605402781380970468214100071034015c0a0035), (7,0x2000ff07e83e01e00d506483041500a004e026412808504001f80f207103081600a004802000e006a018), (8,0x8003fc1fa0f606f036818209e04e024811407e), (10,0x10007e83d01e00ec06b03541980c105602a010007103401840b005602800e006a00c), (11,0x5e01fe0fd07c03c01aa0c104c821410007e03c81c00d006102c00e006a018), (13,0x10007e83c01ac0d506082d01580a8052828810007103401840b00560280134070035), (14,0x1fe0fd07c03741ac0d5069830416c0b0050027012e08503f01e40ae040), (15,0xac054029406a025), (16,0x8003f41f40f106e02f015a07c), (20,0x7f83f41f00f006a830413208503f01e40e005802000e006a018), (27,0x5e026c0ff07e83e01d20d5064830416c0b4054026412e08503f01e40d005802b812008003801b80d404c016), (40,0x7f83f41ac0ce063830416c09704281f808c016), (42,0x17107c02000f2068030815c070037), (61,0x8003f41e80ec06e03040f803d), (69,0x3fc1fa0f807803a41a20c9062030416c0a804e025c12808503f01a00c2057), (81,0x1ac0ba05b0278138097049021810a057), (82,0x14c03601ac0b8050027813408800c), (123,0xbc83500e805802a8148088014), (124,0x7c035010007903981600ae05502200e006a014), (145,0x4001fe0e106e035c192060), (146,0xe906a03301920c505482100aa04d), (160,0x2f015407c035010007903a01600ae0550238110070014)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0xbf841b802de1f4a06e5038f802d6042201af00898360a01570d9704fc4003e00060029014783f0c0536088102ab843bc001d
def a23 : List (Nat × Nat) := [(7,0x1fe0fd07c03c01aa0c906082a013207e03c81840b005002000e006a018), (85,0x7c02a010007903401840ae03801b80c0052007), (90,0xf0070033810007103401840b0057028013c05e007), (91,0x1fe0fd07c03c01c00c806082f416e0ae04c823810a08003f01e40e206803081600ae05002400e0060007), (95,0x1fe0fd07c03c01c00c806082f416e0b1057026410a08003f01e40e206803081600ae05002400e0060007)]
def s24 := carry4 6 s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits4 (runProg 6 (evenMask 34) (s23,get4 s23 0) p23).1 a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step23 {f : Nat → Bool} (h : Good4 f s23) : Good4 f s24 := splice4 h ok23

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s24 := by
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
  have h24 := step23 h23
  exact h24

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2343 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2343 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2343 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2343 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2343 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2343 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<2343 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 ∧ outRef (448+i.val)/2<2343 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 37, outRef (512+i.val)%2≠0 ∧ outRef (512+i.val)/2<2343 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<549) : outRef i%2≠0 ∧ outRef i/2<2343 ∧ newAt (outRef i/2)=i := by
  by_cases he0_4 : i<256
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
      · by_cases he7_8 : i<512
        · have h := routePg7 ⟨i-448,by omega⟩
          rw [show 448+(i-448)=i by omega] at h
          exact h
        · have h := routePg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<549 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<549 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<549 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<549 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<549 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<549 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<549 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<549 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<549 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<549 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<549 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<549 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<549 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<549 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<549 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<549 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<549 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<549 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<549 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<549 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<549 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<549 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<549 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<549 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<549 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<549 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<549 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<549 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<549 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<549 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<549 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<549 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<549 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<549 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<549 → wantedMask (newAt (2176+i.val))=get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<549 → wantedMask (newAt (2240+i.val))=get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 39, newAt (2304+i.val)<549 → wantedMask (newAt (2304+i.val))=get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2343) : newAt i<549 → wantedMask (newAt i)=get4 s24 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
