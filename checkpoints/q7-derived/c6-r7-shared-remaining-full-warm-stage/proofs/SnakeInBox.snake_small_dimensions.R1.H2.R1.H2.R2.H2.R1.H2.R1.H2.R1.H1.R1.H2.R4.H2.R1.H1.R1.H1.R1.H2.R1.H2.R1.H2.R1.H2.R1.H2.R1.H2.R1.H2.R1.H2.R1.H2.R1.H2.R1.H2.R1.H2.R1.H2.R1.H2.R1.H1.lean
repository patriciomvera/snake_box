import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  | (i, v) :: t => (get4 s i == mkLits 128 v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits 128 v)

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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x25fc40919ec3fe101867919e09532534397253c94e49092340cd03350d2033e0ddc7c10dd92330b342ce19342cf0b9c2d61ef029a1ef87b81ed47b21ec41f607dc64a07f42601ad466909741021ad01651ac067e03500d319d00d219b866c034066b03f015d112c40b02fc0be0fe40bd else 0x2d280e42d0c0e22d080e12cf9264496d252491523717048fd1718a42160459222f48cb164c9ec16508be23209e7155898020e883915a497d25f056b20e097a20dc97925e075625d8965496924448d89e610944261a7843210a042c27b46c0114d24348d43cc19543db0f343cf0f4c67f) else (if page < 3 then 0x33bcb4f0e70ceb33a927c49c1267497924848e8b610d543560da035e0e18b7949ed26f491d2390bac2ec0be82f331fcb4e2d30c1d3070b472d18c253084c18305d26e494d24648e023008d024308e82692dd426c2ce410a042cb7d2df01870614b720610b702c400ea03a40e72d2c0e5 else (if page < 4 then 0x38992934a4128a4a1527f49cd26a4985257492d23d1790cde17945ec179c600180860117fcdb2330c59b358459c32ecd8c3578da01560c77366057315bcc7d15c4d2931d8d283624c7a349d27e492923c2d9843810fc43a2e18cf52e0ccf24a2128449f5271497d23b2cbc3e40f803e2 else 0x3924ec627e8d6c27d09f73598d6726a099c26889a726952994a4528b4a0126b496124c48f8911248891a245c93d38f893b24fce3f38f4875236c8dc23a4cd023748e43328ccd49e0c421fbc8552148854217cc852174c82214c85e320c7982ff477e39207922fdc7902fd4e1d1e44bf6))) else (if page < 7 then (if page < 6 then 0x19806911a386904330f5d432c58a12f84c113084c841d10484175045110cf833e08f800fa441a4128f54411c3000458afc37fcb04380cea84a7d29e4a6d24028eca462920d9b2924d9f360529d4a692954a4928c4a1d28149d526c498d259493523f35e4a1e2830a172844a263928e4b else 0x44d51064518a2128a107b41e507d43ad07a41f90ec27609d4274c9ad26c49a926c09ab26d49aa26b894b25808a82279007208c80f204c865219086340410d03fdc7aa1f7d0f543d0fb81c487131c5071e1c607a2433d0dc1aa86a71b586d53e40f8e1b610db3e34f8c43650cd197865f) else (if page < 8 then 0x31b0c583164c64317d01645c0c364668bc02f04bc72f10c0c463916c45f8b913e6cb8f3e60b943e5d17f3e5917c45b4b5a45c4b5e45b8b5d45ad16a42a8ac82b18ac12c24b0c42c51212c34b0f450ca5229c109629c9112445113b29d509a445513c451ca3e292d08b4414a4c4235107 else (if page < 9 then 0x43c119443b919538650ae37a4de73798da736e4dbb4274dbd427d1b736fd1b94778dc046e91df46a8da442491ac475d1ab4758d7d35f108141fd08342010844208d593524d523528d4e35c4d6e35c0d113464d1834b10514141053413d05245ccd0233fd1ca4724c9f3280cad3299033 else 0x3c04f053c08f083c10f073c28f033c18f09455920e3b6514a479d20c485cecf3b40ed24788ec144dd1d94768eb54480e993a78e9b3abceb24498eb13acceb444a120639b0e6e446111a46f511739c911d4701202482510944291ae397d10c46c11fc442d1af4820e3538d0e4d43bd0ed)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x38f11f547b8dab47a0d9236011db4750d2447211b146991982f5917a2db8b382b4d15a295114d2904a2444e513344a510d44010f343910d8431c4e241590440fb52a24aa12b1458d16447d916547dd2143c94f213c80f1f3c7115b45791ef457115f47c114c3bf8efa3be0ef73bd8f00 else 0x2c08afd2be4aed2b98ad62b54a682994a60297c9f626909a02668999265498e26348602168856214084e211484120f47d51ee879b1e387851e0477a1dd87751dd076d1d7c75e1d5c7411cdc6d01b386c11a2c6841a0c417104d21e3c9ceff486d21a4864ec94860ec53a99210398d205) else (if page < 13 then 0x122448511fc4db11dcf100edce800ed8dcb0ed43b332bc3b02f343ae2a9c3ac0ea83a80e9c728135c3a23c3c2b939f82b837282b70ad8c9e0ad0bcc0ac4aa60ab89ce0ab42ac202c2ab1c984d60a94ea73808e0037f4db53590d2b33e4cc83200c3330a8bff2fccbef2e38b892d58b54 else (if page < 14 then 0x27089c126fc9be26f4887221487f21f487b21e087421c486d21b0868200c7ff1fe07f71fd87f41fc47ee1fac7ea1f907e21bf46fa1bc46f01bbc6ee1bb46ec1b906e11b746db3c486463a0864437b464018fcbcf2ca463a18e46361cb44a712984a412844a0127449c126c498125c493 else 0x5bc15b03540c002c40a402880a0192418f03b00df03300b6029c05e4b992d64b40e783714dc234f0d3a34e0d083418d05340cc95324cc90323cc8c3124c443104c3d30ecc382eb0b9d2e70b9b2e60b262c90b212c80b1d2a5ca932a34a882a18a842a0ca7e29e49c9271c9c627149c3))) else (if page < 17 then (if page < 16 then 0x1f249591f20a3324a87501d3883520d073d22e48b81d0c82d18d463117f05661590591163c5991140d8f28e05a028d85963390944182493617f85f809c0263096c3200c48309095837f0dcc2570c1438f0df43710dbc14f05303220c3c0b302c02b20aa82a309c425f02940a30510142 else 0x421d0393e8512542d50b03f01018405500f40d502d40950093df8f7c3de9014403500b3d34f4b4004ffa3d00f913e20f863df4f7b3de4f563d28f8b3dfcf773d70f503d18f323af47d61f686d21b44b8b38b0b8a3af8e583878c283634c2b33d8d882f98be52f6cbe12c6cb191f287c4) else (if page < 18 then 0x434d0d645e50d545e10d445dd1fa47e520447f91fb47e119f46851c3464118f46a51a846311b446cd18d469d0fb44bd12443a50e84411103439510f44390e644050b441d9075422506f425109341c509b403904e413500a3f491494009000410103e42810993ff503b424508c3ff103a else (if page < 19 then 0x19845d421d83c00ca032a1c742663814bbd2f208a021acedd19503bd2b24ad11bd4f9c2748b061c004a82734bae1340a8017b439d13488ab1cb8e9a3a700d635502e32eecfb7131871505d0eda318836a007d07824288101e5875d44c113244c51d148550fe468d0df43850e046211ff else 0x2af82fd430865625c819c0758d3d2224e7b325cdc726f0d4b31183c20f8d0ff27bcbb90f786e90450ede209c3e11c283eb3bf06f4047011b0bc8d09312c61f3b6c3dc2240c9a329c88f09bcfad0f18d9c0f503303ebca9820106ea3f8c0fb341cac0045c5e93e782c1044cbc62b3c2e1))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x1a6c34a3a34cb428385b03a40bd008686a9015c1203eac8ed0924e420f1c8124108dd83bb03c92a0875b244000d09eccc91bec64e3c8ce8b2804bc91a0083e3fbc79427885ef132c02910ac2062834246282c5b33fb8fea0f48693278caca27ac79336684de1da05da35d82e60b1c37e else 0x361cd22348ccb831c0bd32f54df93c992e44b892df4b752d94b512d14b2803837a0df0378899d22d42df06d41a026ece983ba00281cbc5c8194864f0b4c5bc16b47602aa8a0f35e064c42bce870d702153a18a1d0b1469918486252a7cbe231b42832bd443e107c8e32ab4e91284ca92) else (if page < 23 then 0x26288d108dc8193fb091e373021b1cac4463c2c6ae1b50e502f28e601888620187461c186c619186028c0a282890018004000c02d00b0025009002219707a5018019d06941a701c406a01a006701c006e01c806f0a5839f00cc0463ae4e1438589b8183462d163456215844dc28c8a31 else (if page < 24 then 0x44803431e474819451c720c0ab7378010332604b701cc7391a4890112e8c4f31388462a040b808800bb01106f731802da2030aa337b887731a8851215cd2612002e43cbc3853dc074a25b0f6b05e06340d484b83e24f710e40d1f006081518b8bc22b08dc1351cbc5134c01e1a88dd5 else 0x1d8c4b22ee036203200bc2f0c8163658ef42784ab82ad09373a30e8e31bc0ba228cabb0630aba1b0caac237c4362a884200cfca8b3768aaf026836310c496f18a47191c680c10638c6e1268ca5317820438442190954aa41354ba9155cba131acf7809507593a8c31f3e985e13a8856a))) else (if page < 27 then (if page < 26 then 0xbd0f1d2d4470f3c540e0222c5df3eb8e7538c0e4024e0f9d3f2c8982e3496229ec6e3348060618106643bb8d041c5c98b3430b6400bcbfc2d20d4d1e5ce832ef80ce3a901c31654e7d263c302192c2a818c00b9195c8fb17748fc17783ea0fb0de12754bf90c041b306dc9003f4c933 else 0x225426e137475526042481d2458e20145be0b400b5010cacb0bc027708083d8080ca123a582e53778e46084021c0704279058cd752dd90770b3078a0afc5a111490ac2fe89631c448213910e473b8874b2cb8ddf0f9833700c84aa3fe0a8f3a2894224d4751250c94024b093102002c6) else (if page < 28 then 0xb6484808e07a4106c3df10a8ab920882ba374cab237700662bc827d154c54c4874bbf3ec0e6604447ad027c0850804aa90c84939035d2e80a5418d35810a90360d132ad4bab1be0a563b50b652a1c2652470037277c19a19f4e9f03d4d15430c0811334fe920b82720c7815124a438a else (if page < 29 then 0x3ac0453d090bc3494e7642e0cc042ecc7331f06273eecb162c54a7729e0b172cd4c122cc90ba3cb0ff92cccb3105d8115024c250025827306e89e5356870b219c5483f08f3a1fcd0031c886e71c946e8107054e06c8ad22284acc09e03592b3860738bcaae2bc111f37584e01384182 else 0x740059078839216ec5b6031c08b07980ca07a81e935045b81fc85b707c01f20168e81093c5ae07bc48607801dd08b41e1234c5b1078c3d008280aa02c8d0e3868e1816f50053dc80c9261800f0b8096902a00de02a406142f41b43270d48311c0760fc405f3a5c54a2cd0f763ee8bcb)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x3700c40134ee41204762030cc7411e0f3009282f5123c7ec01f81af0b244832a540cb3b98964122089111f447612a492f23e45a73c6ca3c16a05a617c41c51bf80ab31a008918405cf02600970364af42620b3d26245ce23d85d921e8ed512bc2fe25c00830f28e7712ec4b90b20584 else 0x556543a552d529528d4e6527d43e51bd331500552a50314154cf93394d014aa53a53774d594a14ea54eb4d3131b531547151794644d194c64d15463513956452153ae5335416544951354fd3aa4e6152c55595604f114c04fe939c53d0a9408986de3f9049612f03ef1230f31200486f) else (if page < 33 then 0x50e53034c9d4be4cc956753e94134cb54954d1d31a4c993c2523d554526d3364f9147051b52f74be14bd4fe53c0542d50c4f755314c113134cad3a6530d323505139d53093a250494684e91433531d4ca549d4e84e493be509145f51fd5624de942a4d293484e3533a4cdd4a24cfd526 else (if page < 34 then 0x4d654f053b93054c1945355a53a84d6954d532d4c14c614e7547d3844fa13ea54713ec4fc13e952a53ef50254b752a13ba4f7138a4ebd3ad541d4f34d254f153f5525535d4d653614e54f413254fc93db511d4b852293b754913da4ee530050c5499521947c54a1438520d3b35001435 else 0x5b0572358996365c896ed5e71745570d7a755d55865d3d73a57ed5ef5d6960b5ac964c57e95fc5c4566b59a95e85a0d5fe57f573f57cd60259a576c5b9973755d95f95b0960158455f255f16425b3558b56c95a356715e55e45776599d60359916f55a1937f4fed3f3553d3e751b142d))) else (if page < 38 then (if page < 36 then 0x629d94f65c17d365c57fb65318a360e18aa62ad88462c97d963b17e261997e1619d7da5f6182e6535827609991c62858d4602981b62bd77357c56735b9175b588566058697495e2d7975aa96705a417155ae556d587d5ea5ae172858e96af55d160458795f75e4d6685d456ea5b957ad else (if page < 37 then 0x61d59445f557d6649990e5fe98b35f097d761417dd61e18225fd97c360d9962659d8e662e9876622d82a64f57db644188a61f98ff606586565597f261fd90161e97df608596a5fb18205f8191161f17c05f3582d60c583a60f97fe64258ac6519895647d83563f97cf65a196163dd908 else 0x66a5a2d6931a59694da546c09a3169d5b1566b59d568bda2e69499e06be9a8f66099f166bda9b6d599bb65f199e67a5b016cd9a3067399ab6c0da26693da0267159fe6671b4f66d99d06675981681d86e62dd8b461d18b6645d808647980c640186861a58735fa994364358796529887)) else (if page < 39 then 0x6a1daf46bd9afd6c019f767d9afc6d5da3a67e99de67d5b2e689da396c15a0c6689a106a09a6168859a5677da29665dad468ada3f6669aa66ab998a6b81afb676998e6bf99856a7da4468f9b4b6621aa268f1b0a6b65abe6b69b216a259ef6ce99fd68edb086631a3d672db186921ae7 else (if page < 40 then 0x6c11a6e69dda5166359896a69aea661da886d21a3768e1a4a6759999673d9db6725a9c664da45691da5069c9a576961a4168cdad0688199f6749b146b89ae46b3da5d6901b396a91aed6989aa86b85a676b6da556a11a836995af86721a366c59ad86b319ec67a19f86a29aff6b39a35 else 0x6dad98f68d198369199dd69fdaf56c659eb6a159e46691a286795a49))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x6f80ea03cc1de00a000e0414000034000803f01a500101f105180da02e80d902e004e020810307d419400740f60094002062c1f3043400d06281d200e411704c40bf02f01e902ec188086c102061c058045411403bc113044007204900ce08640fb04a4127047020e04a0121004011d else 0x5141c504681950084139059c16201bc22000681a308801da04f822005e8140036c19003281b4016c22001b4220033002404cc155020419e009c096088010e035404806b81b00880066088004a01b802603c422003c80ec0880220001800306bc1d505380df057c07e042c0c2087c1a2) else (if page < 3 then 0x52822006602200674184005010405f012c03f4220065819108801ba082013f07fc04f00800ed043c06202f80cb07340c702ac125088020403741ee007c04208801dd05c016b061821605c809e015812600f40d307e822004d809b082c1bc02c00c6080c12e00c4220058c215051003b else (if page < 4 then 0x88022001d0220088014c088022008802200880220034422000c8220088004002b801b018c03e0148220088022008800b6070005d02940f801340890880220053413b08801c9012c220088004905f810c08800dc08801bb03a0083088022003c018200ac09f088010907181a40880076 else 0x880220088022008801ab0880220088022008802200880220088022002282200880220088010608802200880160014022003f820d088001205f41ad06d8220088022008802200880220056022006e422008802200880220004416d0880220075803a088022005a81760770220088009c))) else (if page < 7 then (if page < 6 then 0x88000f07ec1cb071c0ac07302200880220088022005bc22003b822008802200880220019c22001a016908800370880179088007c08800b905481a8088022008800bd05c42200230164088022008802200880220088005e04a8220088022008802200880220088022008800550880209 else 0x88007a088022006242200880220014422008801b1088022002140e70508220068016e067c220088003c039805f08801590324220088022008802200880220057422008802200880019088022008802200488220088022001141c40880220088022007940ff088022006140440130220) else (if page < 8 then 0x2b400a02341d103d017b08802200880220088022008800a20880220088007b03e82200880023088021a08800a30880119017022008801c10880220088019708800d60880220066822008801b205cc064088022005a0220088018308802200880220088011b088013d04582200880220 else (if page < 9 then 0x6301a908800a1041c1ef023c1f703941fc0880111088022000542200850218060022000b002908801f900e00900280220088001e01dc2200880080088005408801aa01cc19b07401f008802200880220088022007b422008802200880220088021208801380880220088021e08801e2 else 0x390217026819902501c8073c1f806b0220042018e04e8220088022001c014106d40f7088022003141d7088007106e015b07c80a6073816504dc0cd0800005076415a08802200880220088004607d0101052014300880f9088016c082821107281e30880175084c220046022007b0220)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x25c057038c09801041d4033c15c070c05304b4205000414f070821c081c20c00b81bd04f014b03880e101e408e0584018005c00c01f40a404d40c400a8151079c0d707980e0063c18105d0220024417f08041fe088002d087400700d0220022c12b01b00c808802200880220088003f else 0x55808807f40b402cc060042803503a403302c80aa01ac06a0254206054000b026418d01fc0b7051c1340350078011c0a701d41d808081a7010c1db088022005e012301a415408800b10880036016808602d40c308801df07a0093024811f04bc130037812007a81e404781a10360061) else (if page < 13 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088013200bc05900c0177057822008800d2088000908802200880016004c22008801530300192064c01c021c1a6074c15708801b306dc220059814903ac065 else (if page < 14 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220 else 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220))) else (if page < 17 then (if page < 16 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220 else 0x88022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022002bc220) else (if page < 18 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220 else (if page < 19 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022007d8220088022008802200880220088022002a022008802200880220088022008802200880220 else 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x8802200880084088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220 else 0x880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022006702200880220088022008802200880220088022008800c108802200880220088022007802200880220) else (if page < 23 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220 else (if page < 24 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200448220088022008802200880220088022008802200880220088022008802200880220 else 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022002742200880220088022008802200880220088022008802200880220088022008802200880220))) else (if page < 27 then (if page < 26 then 0x88022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022007842200880220088022008802200880220088022002a4220088022008802200880220 else 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220) else (if page < 28 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220 else (if page < 29 then 0x88022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088020f0880220088022008802200880220 else 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220 else 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220) else (if page < 33 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220 else (if page < 34 then 0x880220088022008802200880220088022008802200880220088022008802200880220088022003d422008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220 else 0x88022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022006fc22007ac22008802200880220088022008802200880220))) else (if page < 38 then (if page < 36 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220 else (if page < 37 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220 else 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220)) else (if page < 39 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220 else (if page < 40 then 0x8802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220 else 0x88010008802100880220088022008802200880220088022008802200880220))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x16a07501e80d7a80f406a015ea03d01a8097901a809402bd406a03300ada80d4066025ea0350198097a80f406a033e406e035019cc816407201d00d80660220097301b80d4067d80dc06a0339784b65e1299702b807c03001780a804c00e9702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00efc05e027007d781bc05e02bbc056027007cb42532c03600f006002d01500900192c05600f006002d01500900192c05601b007803001680a80492c05601b006002d01500900192c05601b007803001680a80192c05601b007803001680900195a0ab01680ae540aa03500e805c02b011002aac07602f015d581ac05a02bab01d80b4057ac05e02d015f602f01680ae5006801c00c00520260120022500a801c00c00520260120022500a803400e00600290130092500a803400e00600290120022a40d2029004d481a4052027a9014809c04b4809c04a0099302980cc02e014009c044006a701b80a404fb80a404e007dc05e029013d2819406a025a501a809400b9406a025002d280d405a025d405a025002d280d4052025ca03501480975014809400ba80b40520258b025806c01e00c005c0240069701b805c00f5c06e01f00bca815406a0159501a805400b5406a015002d501a807402ba807402a005,0xf090eda0eac0e7e0e510e230df40dc60d980d6b0d070cd90cac0c960c800c1c0bb80b540af00ac30a940a670a5109ed0989092508c1085d07f907ca07660737070806d906ab067e061a05b6055204ee04bf04900461043403d003a103740347031802e902bb028c025f0230020201d501a80144011500e700b80089005b002d0000) else (0x1940aa04d022e2812408a005c502a812408b54092045002e502a812408b34092045002d5026812408b4109bd0426b41097d0425b41094d0010004101f00f007003001050018008002080f807803801850018008002080f007003001060810407e03d9f02f80fc04001f80e805c01efc06e02f00ffe03b01b80befc08203f017c101f80bc03f7e04101f80de080fc06e01f8203f01b80be080fc07602f8203f01d80de780bc03e010007a03a0160072f40fa03d01ade80f406a02dfa03d01a80b7d01a80b403b7a04101e80d7e810407a0358203d01a8076080f406a02dbd01e80ec06be80ec06a02d8203d01d80d6e40f203901af901c80d4053e408203901af901c80dc06b3709acdc25b37094f903b80e406f3603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d8070037019009802d3605b01d807c03801b809802d6e07701f80dfb80dc066027dc06602700bcd425b35094cd016803c01c00d406402400a4d016807401e00e006a0320124d016807401e00e006a03200a4d016807401c00d406402400a4d016807401e00d406402400a4d016807401e00e006a02400a5a81d406a025,0xe2d0dff0dd00da10d730d450d170ce90cd30cbd0ca70c910c7b0c170bb30b4f0b200abc0a8f0a620a330a0509d609a8097a094c091e08ba088b085c082e080107d207a407760748071906ec06be068f06610633060505ef05d905c30595053104cd0469040503a1033d030e02e002b3029d0287022301bf015b00f70093002f0000)) else (if page < 3 then (0x3540ba055029dd02a814c08b5206901c80b40540298108025cc0ae055029db02b81540a74f0a4d3c2834f09bd3c26b4f096d3c2534e06701b80bc050027812808d4e06701780a004f025011801d4e06701b80a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801d7c09e04b007ef027812c08f4d0a4d342834d096d342534c06601700a004d02501100194c06601b00a004d02501100194c06601b00b805002681280194c06601b00b805002681100199a06d02e8137340da04d022ed02e813408b9a05d026812f6817409a04bda04d0258116e8134096045cb035813c097ac0b604f025eb02781340976c09e04d025d2428349097d2425b49094d200d0058028012408c044004520190058028012408c04400452019006802c014009204600452019006802c014009204400469024811401392069024811f4812408e009d204902381168c0c60330138090047021001a8c0c60330158090047021001b1c0ae04f023e702b813c08f8e049023801eb812408e007c7027812408f3c092047003d7027812408f4406201900a804c02401140858a05502280172815408a005c5026811400b8a0550268116a813408a005,0xdd20da30d750d110ce30cb50c9f0c890c730c5d0c470c310bcd0b690b050aa10a3d0a0f09e109cb09b5099f0989092508c1085d07f907ca079b076d073e071006e206b406850657062905fb05e505cf05b905a3053f04db0477041303e503b60388035a02f6029202630235020601d801a9017b014d00e900ba008c005d002e0000) else (if page < 4 then (0x7903881a40cf610abd842ab610a7d8429b610a4d842836109bd8426b61097d8425b61094d8010006102f01700b00500105801c008003081780b80580285801c006102f01700b00500105801c008003081780b00500105801c008003081700b00500104081840ba021e1030817c0430206102f80870817c0ba021e106f81840bfbe06102f813f0817c09e01fdf030817c0af840be05700fe102f815c09fbe06102f816f0817c0b6057fd06e81f40bb5c06e01f00ba05a02a0130039f40ba055026ee81f40c205dfa06102e80770817409a01dfa06102e8137081740aa01dfa06102e8157081740aa04dfa05d02d8157e81840ba05bc205d02d8137081740b6055ab8526ae12dab84a6ac0d603b01780b0057029011aac0d602f01600ae052023005aac0d603b01780b0057029005aac0d603b01780b0057023005b5c0be057023eb81dc0ae053ee057029811fb817c0ae053aa853eaa14daa8526aa141aa84d6aa129aa03500e805c02c01540a4044aa03500e805c02c01540a4014aa03500e805802a8148088014aa03500e805c02c0154088014,0xc9f0c710c5b0c450c2f0c190c030bed0bd70bc10bab0b950b7f0b1b0ab70a5309ef098b095c092d08fe08d008a108720844081507e707b9078a075c072d06c9069b066c063e061005e205b405860558052a04fc04ce04a0048a0474045e03fa0396033202ce029f02700242021401fe01e801d201bc01a60190012c00c800640000) else (0x7903b81d40d30207903b81d7dc0f207701bfb81e40ee057f207702b80dfc81dc0ce037f2077033815fc81dc0e6057f503c81d406be40ea05501af903a819406bf40f207501af903a81cc06b710b0dc42ab710a7dc42937109bdc425f71096dc42537004001c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e207103480c7c40e206d034f103681a4063e207103780c7c40e206f034f103781b40d36e07701f80de06a033013805dbc0ce04f017ef035813c05fde07103780bfbc0e206f027f1037813c05fc40de067017f1037819c09fc40de06b027db428b6c07601f00e006d03501900996c07601f00da06a0320130059f40da04d016ed032813405bc40da04d016fd03881b405bf40e206d026f1036819405bc40da065026ed035813405bc40da06b016f103681ac09bd207903480a7a40f2069024f90348124053d207903881a7c81c40d2029f20710348127c81a40ca029f20690328127c81c40d2065f206903380a7c81a40ce049,0xc2f0c010bd20ba30b740b460b180aea0abc0a8d0a5f0a310a0309d509bf09a90993097d09670951093b092508c1085d07f9079507660737070906da06ab067d061905eb05bd058e055f0531050304d504a70491042d03c9039b036d033f031102e302b502870259022b01fd01ce019f01710142011400e600b8008a005c002e0000)))) else (if page < 7 then (if page < 6 then (0xe405a02b014a0a20420093941520a5012d4829410a025ad054829404bca0ad0548296b41520a5042da82b41520a5de05f028013e096047007ae014009904b0250110018d8050026412c09404400636017009904b0250110018d805c02801320940440063641720a104cdc8284132095d905c826412f7209904b82575816c09e04b824810c016d704c825c10f6e09904b821e7c132097043ea02d01380950490210029aa09904a80575416a09904aea826412a085d504e826412b980ac04e023411408400663029812c08e044021c00d020790308106040f2071030c081f40f20418103e81e40c30207d03c81c6fa179be85c6fa161be84a6f808003e81e80e806c02e00f3f40fa05d01efe81f40da03dfd03e81b40bbfa08103e80f7f410207d02ede81f407e03e01ec0e406a02d5e42e3790b0de42af790aade429f790a6de4293790a0de426f7909ade425f79096de42537807c02000f207603a01a00b17807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f207403401600710207903480e6040f2075034c081e40ee069,0xd100cba0c8b0c5c0c2d0bfe0bcf0ba00b4a0af40a9e0a4809f209c309940965093608e008b10882085307fd07ce079f0770074106eb069506660637060805d905aa0594057e0568055204ee04bf0490046104320403039f03890373035d03470331031b030502ef02d902c302ad02970281021d01b9015500f1008d005e002f0000) else (0x1fa0c105e82d7f417a0bb056fe830417a0bbf806002e416c0b405400e30417209901ce082e4152099b905a82a4133820b905a8267041720b5054dc82dc152099c105c82dc133820b905b82a7d817c0b805b82c812c036f605f02e016e0a604b00dbd817c0b7059029812c036f505a825406bea0b505280d6d414a09501ade82d414a035b905a825406b7a0b905a80d6d416609501ada82cc14a035f205d02d01660a204900cbcc16e0b3019f702f81600af055023805ddc0be05802bc14c08e0177602f01600ad0550290119d80bc05802b41540a40167602c015a0aa0520230059d80bc05802b414808c0167682b414a02dbd056829405b5a0ab05280b6b41560a5046de82b41560a5ea05d02b81580ab051022ba81740ac055828811402abb05782ac057d60af05682aeec15e0ad055f402e01600a90530290111700b005482981480880147402c01520a60520220051d00b805482981480880147402e01600a90530220051d00b805802a41480880147482e4152029e905c82a414bd20b9054829f9816c0ae054029c144026e605b02b814e0a2043009adc14e087013d7829c10e027e7057829c10fce0a9053821edc1520a7013f382dc1520a7b7054829c10f5e0a9053821edc15e0a9053dc82d41520a5b405602a014a0a20420093901680a80528288108024,0xf410f120ee30eb40e5e0e2f0e000dd10da20d730d440d150ce60c900c3a0be40bb50b860b570b280af90aca0a9b0a6c0a1609e70991093b08e5088f083907e307b407850756072706f806a2064c061d05ee05bf0569051304bd0467041103bb038c035d032e02d802820253022401f501c6019701680139010a00db00ac00560000)) else (if page < 8 then (0x1d80dc06803341940c40266e034019a0ca0620230099d80d0066832818808c0267603701a00cd0650230099d80dc068033418808c02666832c18a08ded066832c18bd60cd065812fac19e0cd065ec03401920c60620220091d00d006483181880880247403601a00c90630220091d00d80680324188088024748364192049e906c8344193d20d10648317a41a20c9063eb831c10e047e706b831c10f920c7043811f9c1920c7043eb832418e047d7064831c10fce0d7064831f3c1920c7043f3833c1920c7d906a832418baa0c50428117941aa0cd062ea832418a045e506a832418b9a0c906281179419a0c9062ea83341920c580030417c0bc05c02c01410006082f81780b80500102000c105f02f01600a00204001820bc05c02c0140040c105c82c4083820bd05c81070417a0b9050e082f41720b1c105f82e4083820bf05e81070417e0bd05ce002fc1740b6057027807dfe0bf05780fffc17e0af04fff82fc16e03fff05f82dc15ffe0bf05d82bffc17e0bb05bff830417e03fff06082fc13ffe0c105f82bffc1820bf05bff830417e0bbc005e82e81680ac04e00f3f417a0ad01efe82f415a09dfd05e82d415bfa0c105e80f7f41820bd04efe830417a0ad,0xe0d0db70d610d0b0cb50c5f0c300c010bd20ba30b4d0af70aa10a4b0a1c09ed09be098f09600931090208d308a408750846081707e807b9078a075b072c06fd06ce069f0670061905c2056b051404e504b604870458042903fa03cb03750346031702e802b9028a025b022c01fd01ce019f0170011a00eb00bc008d005e002f0000) else (if page < 9 then (0xf10748394153e20e90728327a41ce0c9054f883a41ce0c9f407603a01ca0c40520192000e106f03701b00d00504001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183801be0da06b033813c05eff06f827c0bffe0df067817ffc1be0cf04fff837c1ae05fff06f835c13ffe0df06b833ffc1be0db02fff837c1b60cfff06f836c1affe0e106f817ffc1c20df067ff83841be0d7fd06e835419bfa0e106e8177f41c20dd04efe83841ba0cdfd07083741abfa0dd06d8337f41ba0db06afc03801b20d606a03200b1f00e006c83581a809802c708364192099d906a8324133c20d906a8267641ae0c904cf083641ae099d906b8354133ec0de06c035c1a40c602b6f03601ae0d206302580adec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b7b835c12e057d7063825c0afbe0d704b815f701b00d50690310128054f406e03601aa0d204a0153d01b80d806a8310128054d506282540abea0d50628257741aa0c504afa83541a6095d5069831412bba0d50698257741aa0d3062f9835c1a6053db06a834c0a7e60d706a834f6c1ae0d5069ef034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777833c19608f,0xed00ea10e720e430e140dbe0d670d100cb90c620c0c0bdd0bae0b7f0b500b210af20ac30a940a650a360a0709d809a9097a094b091c08ed08be088f083907e307b407850756072706f806c90673061d05c70571051b04ec04bd048e043803e2038c035d032e02ff02d002a102720243021401e501b60187013100db0085002f0000) else (0x3f41da0bd03efe83b41ba07dfd07a82f40fbfa0f507681f6020fd05e81f6020fd06e81f6020fd07681f7f41f60bd03efe83ec1ba07dfd07d83b40fbfa0fb07a82f7f41f60f5076ff83f41f607bff07e83ec177fe0fd07d836ffc1fa0fb075ff83f41f60f3ff07b82dc0effe0f706b81dffc1ee0f303bff83dc1e60d7f807a83c81c80d405a01d3f41ea0d505afe83d41ca0d5fd07a83cc1abf40f607a03cc1a40b20394001e20ee07603a01a00b0f107703b01d00d005801c2000f107703b01a00b00384001e20ec0740340160070f107483440e3e20ed07481c7c41da0e9058f883bc1a2071f107783a40e3e20ef07681c7c41de0ed058f883bc1da0e9ff07782bc0dffe0ef06781bffc1de0cf057ff83bc1ce0afff077839c19fe20ef06782bffc1e20ef037ff83c41de0afff07883bc19ffe0f1077839ffc1e20ef075fe83b419a0adfd076839415bfa0ed0728337f41e20ed036fe83c41da0adfd07883b419bfa0f10768397f41da0eb056fe83b41d60cdfd07883b41d7f00f007483981c80a80347c03a41cc0e406402a00d1d20c905481a7c41d20c9054f483941920a9,0xcfe0ccf0ca00c710c420c120be20bb20b830b540b250af60ac70a980a690a3a0a0b09dc09ad097e094f092008ca089b086c083d07e70790073a06e3068c065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c601970168013900e3008d005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x7a40d1e107077c1bddf02f7741b9dd02e7640b1d706b7541a9d502a74c1a5cf067734199cb065724091c706371c08dc5022704081bf05f6fc07dbd05e6f4079b901c6dc16db505a6cc165af0576b4159ab0556a4151a70536941499900c65c12d9504a6540290007f83f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d035c1ac0d506a034c1a40cc06583290107e83841830107e83c41830107e83c41c30107f83f41830107f83f41c30107f83f41e30007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fdfe0fa07b03b81bc0be03f7f83bc1be0bfff07b83bc17ffe0f7077837ffc1f60df05fff83ec1de0bfff07d83bc1bf0007e83e81e80ec06e02f2000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e7e837417a07d,0xf3b0f250f0f0ef90ee30ecd0eb70ea10e8b0e750e5f0e490e330e1d0e070df10ddb0dc50daf0d990d830d6d0d570d410d2b0d150cff0ce90cd30cbd0ca70c910c7b0c650c4f0c390c230c0d0a15081d062505f505c5059505650535050504ae0457040003a90353032402f502c602970268023901e2018b013400dd0086002f0000) else (0x3f41e20c103e81c4083fa0e106081f40c2041f106f83040e205f020f883341820710268107f41920c103e8124083fa0c506081f408a041f106283040e2045020fe83c417e07d03880fff41c20bf03e818407fe20cd05f81c409a03ffd06482fc0fa04901ffe838416e07d03080dff41e20b503e81c406bfa0e105a81f40c2035f106682d40e204d01afe832c16a07d02580d7f41920b503e812406bfa0c105a81f4082035f106082d40e204101afb83c415a07703880b7c41be0ad038817c05be20cd05681c409a02df106582b40e204b016fe832415a07d02480b7c41820ad038810405be20bf05681c407e02df105a82b40e2035016fe832415607d02480afc415a0ab03880b4057fa0f105481f40e2029fd07082a40fa061014f8833415207102680a7f41920a903e8124053fa0c505481f408a029fd06082a40fa041014fb830415207702080a7c41820a903881040538a0c10548114082029fd05a82a40fa035014f882d415207101a80a70416a0a902080d4053fa0ad05481f405a029f105582a40e202b014fe838414e07d030809ff41920a703e812404fe20b505381c406a027fd07082940fa061012fe830414a07d0208097c41820a5038810404bfa0e104a81f40c2015fd06482540fa04900ac02100ff81fbfa07cfd83ebf20f8fb83dbee076fa83d3ea074f881c3de0eef781bbd20e8,0xfaa0f610f180ecf0e860e3d0df40dab0d620d190cd00c870c3e0bf50bac0b630b1a0ad10a880a3f09f609ad0964091b08d20889084007f707ae0765071c06d3068a064105f805af0566051d04d4048b044203f903b00367031e02d5028c024301fa01b10168011f010800f200dc00c600b0009a0084006e00580042002c00160000)) else (if page < 13 then (0xae04c00b8031580980160062a013002800c5182600313002300c7f024c0fdfc07e009f8024c0e1e0070009f0024c0c1c0060009eb01580279c09302767013802790093024640120027800930206001000276c036009d700b80275802c009d4024c0513009300c4c0060027fc08b03f7f01f8017e008b0387801c0017c008b030700180017ac056005e7022c09d9c04e005e4022c09190048005e0022c08180040005db022c06d6c036005d700b80175808b0165600b00175008b0144c022c03130018005fe83dc1e207d03b81c7f41ee0e103e81dc0c3fa0f107081f40e2061fd07783840fa06f030fe83c41be07d038817ff41c20d703e81840affa0e106a81f40c2055fd070834c0fa061029fe838419e07d030813fc41be0cd038817c09bfa0f106581f40e204bfd06b832c0fa057025fe83c419207d0388127f41c20c903e8184093fa0df06481f40be049fd078831c0fa071023fe838418e07d030811ff41e20c503e81c408bfa0e106281f40c2045,0xb8c0b5d0b2e0aff0add0abb0a990a770a550a330a1109ef09cd09ab0989096709450923090108df08bd089b087908570835081307f107cf07ad078b076907470725070306e106bf069d067b06590637061505f305d105af058d056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 14 then (0x33816c04e01b6602d8098036c805b012006d6c04301b6002d8080036fe05701f805de00ae03800bb8015c0600176b02b80ac02ed4057015005d9c0ae02700bb3015c04c0176402b809002eae02180bb0015c0400175b02b806c02efe05601f8059e00ac03800b3801580600166b02b00ac02cd405601500599c0ac02700b33015804c0166402b009002cac02180b3001580400165b02b006c02cae05600b8059fc0a803f00a3c01500700147002a00c0028d60540158051a80a802a00a33815004e0146602a0098028c80540120051800a802000a2d81500360145702a005c028ac05400b0051fc0a303f7f01f8047e00a30387801c0047c00a3030700180047ac056011e4028c09146043c0020008ed806c023ac016008ea0146028fe04c01f8031e009803800638013006000c6b02600ac018d404c01500319c09802700633013004c00c6402600900189802180630013004000c5b026006c018,0xad60aa70a780a490a2709f809c9099a096b093c090d08de08af0880085e082f080007d107a207730744071506e606b7068806660637060805d905aa057b054c051d04ee04bf049004610432040303d403a503830361033f031d02fb02d902b702950280025e023c021a01f801c9019a016b013c010d00de00af0080005e002f0000) else (0x23809c00f3805c00f1404a0058a015002c500680162802400b2802400b500480168c0470e00785002c3002c600598016c00bc00bc08ddf890c237e8bcffc0f003f01c3f81c007e0307803800e0060fe06b01f80ade00d6038015b801ac06002b7f03500fc054f006a01c00a9c00d40300153581a805602a7f03380fc04ef006701c009dc00ce030013b5819c0560276a03380a804efe06601f8099e00cc0380133801980600266b03300ac04cd406601500999c0cc0270133c01900700246b03200ac048d406401500919c0c802701233019004c0247f01f8087e0070021f00180087ac056021e70138087fc0c003f0103c01800700207003000c0040d60600158081a80c002a01033818004e020660300098040c80600120081800430207f02d80fc036f005b01c006dc00b603000db5816c05601b6a02d80a8036,0x9da09b90999097809570936091508f508d608c108ac089708830870085e084d083d0825080d07f507c6079707680739070a06db06ac067d064e061f05f005c1059205630534050504d604a704780449041a03eb03bc038d035e032f030d02eb02c902a702850256022701f801c9019a016b013c010d00eb00bc008d005e002f0000)))) else (if page < 17 then (if page < 16 then (0xfc07602bfc076033f407602bfc07a03be2041018f101880a6080c4053c406202d82031016e202d014f101880be080c405f880bc053880bc05b5808e5011e102080870808403b0404201dc202100fc1010807ef80fc03f7c03e017db02ddd80ee7c03f6c077d807f440a362031a1010d1018d1010e2021a2009c401308026880371006c200dd004e200f8401fe009f006c7803e780bc01f3c03e00fbc03e00f9e00f003de00f003c68036680b401b3401a005b401a0059600bac017a00b89004c901480264802400b4802400b24012007a4012007,0x6a0068006600640062005ff05de05bd059c057b055b053a051904f904d904c604b3049204710450042f040e03ed03cc03b703a2038d037903660351033c0327031302ff02ec02d802c502b2029e028b02780267025402410230021f020a01e901c801a80187016701520131011000f000dc00c900b800a300820061004100200000) else (0x27c13b2e093d0058028011c08c0446882c744143620a1b1044e88236c411b4208dd1047d8823e8411f1e08dcf047821ebc11e0879f047821f3415a08dcd04e8236b413a08dcd0468216b411a085cb045c6822e64112085c7053821f1c12e087a704b821f1c11e087a7047821e5c11e087a504a82169411a085a3043c9821e2c10f4608593042c582161c10bec0ee073d604b015fb03580afb819c04fbc0ce027de067023f7037819f4819c08fe6073eb035f28196d814c097ec0be05bba05b025dd02d814ef81740b7c40a2049c2051024d102681268813c0932c0871c087ec07602bec06602b,0x732071d070806bf06aa06950680066b06560641062c0617060205ed05d805b6059405720550052e050c04ea04c804b3049e047c045a0438041603f403d203b0038e036c03570342032d0318030302ee02d902b80297027602550234021301f201d101bc01a7019201710150012f010e00ed00cc00ab008a00690055004100200000)) else (if page < 18 then (0x39418a0a5f50728297d41ca0c5ed0728297b41ca0c5e90728297a41ca0c5f50748397b41d20e5f3073f98397ac1cbce0e5db069832f7c1b60cbf10708347c41a20c9e10688327c41a20cde106883374419a0c9f1068833f841a20cfd106783274419e0cdbf05d82aefc1760b3f106082c7c41620a9c105882a7c41620adc105882b6c415a0a9f105882bf041620afb105782a6c415e0ade1060828784142099c105082670414209da104e82678414209fc1050827e8413e099df05f827f7413a08ddd04e8256f413a0959d04a82376817409e04e0248115b60bbdb045dd822f6c12776093db04fdd827e7c1173e093db04edd8276741173a093,0x7ca07a8078607640742072006fe06dc06ba06980683066e065906440622060005de05bc059a057805560534051204f004ce04ac048a046804460424040203e003be039c037a03580336031402f202d002ae028c026a02480226020401e201c0019e017c015a011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 19 then (0xfd07883b41680a50510210049f00e004001e40ec06803081780b005001c00823c10e04e0174d016804101c00d406402400e8053801920c704c021c10006e03081700a002000c003a9c0c9063826010e06e030815c0a001800772832415a0a905302200514e064831c18008703701840ae040004fe83c41d80e806802c0102079030f4035419a0c904c8220091d00d806a83341920880247f83b81820b0057829811c02eb1054810005d0007f83f41d80e6072037017808703e7682d014a0a204200b4049700b405002701320960440210030014fd07883041780b80500103f41c20c105e02e0160040f105c02a414c08803480a3fc1fa0fb073039010ffe0b805b82c814c09601b780380102079020d402181080289804302100316c08604200db2010c08402470832417009904b0220031d80dc068031018008c0260102e20e004001840bc0580280082a40db06a81c80b40540298108025b00d506082d41400990440063fc1e20c105180bbc41920a30147f83c41d80e806802c00e1fa0f107703a01a00b00384a015006801c00d4060029002ff83d81b60d806b835412c0569602b00d803c01a80c005a0290066e83601aa0d0064831812a0880247883241700b0054828c111b00b7050026412808800c7883241520a605202200512805401a007003001780a400f0007f83f41dc0ec06f037017607e03e7e83b01aa0d0066832411804ca703380dc06d02f01740a004f026803b901a80cc064021008802400a0030013a01820b00548298148099b803c010007d03881a00a004d0187e82c015a0aa05202300590007883b01a00b003c81a40537807c02000fa079034016006a029f306982cfdc1e60b3f507982cfd41e60d3f707a83cfbc1d60abed075832f9c18e0a7ef073829fa41ce0a7e9073831fbc1d20e7,0x14b0144d13b613871316127211e71191111310a3104d0ff70f940f650ee70e910e140dbe0d680d120cc90c730c370c080bd90baa0b7b0b250ac20a5e09ed098a094e091f08c90873080f07ac073b06cb0675061f05c9056504e704840406038a033402c3026d02090198017601540132011000ee00cc00aa00880066004400220000) else (0x10006082ec1700b00500102980cc03601ac0b80500278134019ac0ce063828e680b403b81d007e03c01c00dc06a024bc03e01ea07903b01a00b003801aca40a00300100038018008b405401d00d003c01c00d40600290120050011ac086042015ab810c084017780218108070ce043021009dc00860420183001520a7042010006dfe0d806b834818c09602b7e83e01e20dc06a034019a0c105e02d011807c03a0133801a808003e81840b0055028011006a02000a5501a807d03c81840b00550220053c01da0ea07203301597807c02000f206802c015c082037e806a83401920a7044021c091f00d404001e40e806802e01600aa04401c0053a01aa0d006482e01600a9044021c090028e806b83541920a604b022010e0480034001fe0fd07a03981c80dc05e021c0f9fa0cd05e02c015a0a40167c035010007903b01d00d005c02c0154088014e706482e01600a9044021c051a80b404e02541080148003f41f40f4078835419a07ce906482a00f206901467832414c096044021c00d9e0c605302581100870034b419806c02e014009a0440066a0218108054cc04302100995303901a80cc064021008bf41f00f407803801b80c005682ac14a08003e5501a80c003c81700b004402000d4029fe0f105f02c015e0a904380bbfc1e20de068033c1920870277f83c41bc0d0067831811c04eee05f02c015e0a904380bac00e004001e40c205702780274019a0ad054828011c088e006a02000e806102e01600aa0500220080029fa0d5068033419208c0368176820b403a00f007003501200538019c08003701840bc058028013c08c0200076683241600ad0500238111800860420102b010c0840167403601a00c905c02c01520880438120051fe0da06082fc1380920454b01c80d4066032010806c02200f006002e0120037803801a808103c8153fc1820bc05c02c0140040e906c832414c096047022010e006bc838010006102e01600a0020d00580280116088e004001840b805802800f004001d00a0033a01aa0c9063029812c088043812000dd00d5068032418c0880247e83841820b805a82c00814c06602a00d805c028011005000c,0x18a9185217e117b2173416c3166c15d515a615771548151914ea14a1144b139a13031292124911d8117510de10540fd70f590f030e6c0e090dc00d5c0d130cbd0c670c030bd40ba50b4e0ab70a3909d60973091008ba085608000769070606a2060b05b50586055704cd047703d3038a033402c402600224019a011d00c700710000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0x4b815c07102780f805e0269702b80dc03e01d80c005e02d0077f83f41e20ee07402c015a070ee06f033c1940c60275041f008003c81d00d005801c50018008003e810407002d0104001e20ec06782c015e070e806c032418c0c40244a015006801c00dc05e0290047f83c41de0e605b029c1440860135101aa0c9032015009004502100132418c0af053025810e006cf06682c014009d0470223b01d40bc05d02c015c0ad052028811808a017d2019006802c015409a04900468032418c0c404401e40e2069e006a01f40f206102c01540a00440100053b01760b0056829011802cdc06682f014009d04a4001fe0e106e034013e0608003f41f40ec06e02d40f93405a01f40f203c01a80a4048014ec06e03101800b10260102f00f804001e40d005802a80d40537007802000e206b03401400616808403a01100780380120050018009c80d4066032016808403a011007803801200570037c1ac0ce04e818409f820b103800a2580ac03600f005a02a0124001fe0f3077036c1ae07eff07e83c41dc0d005802b40e140060020008203e01e00e3a01b00d70678324110048a9052828810c08401a8097901680ac0528288108035016ed03041740a1049022bfc1e20ec074034016007903480a6f00f803c81c40d006102b80e006f6007f837c19e08003081600a0020d505c028013209604400628e04201100480140060024a416c07601f00e006e02600b7c02a010007903a01a00b003801800a404c0089483e010007903a01a00b0038a403200d006102a814009a0490044a41f007903b01d00d005801c78038010007103601840b005702780c005e020fd06d030417a09e049022bf41b40c105e82e813c0920454a416807401e00e006a02400a4a015006801b80d406002d014809af00f804001e40d006102b80e006ffe0f106082f81700a002078828c08203f01bc001fa0f106802b40f2069014fe83740c205dd706482dc1520a004c806280079030810407c03c014d801c008003e81840b004d0105801c008003081780b80589602b00d803501800b405400c9602b00ea06c01a80c005a0150067f83c41ae0d0064828c05e00f,0x1883182c17bb1758170f16ab164715f015a7154314d31462140c13b6131f12bb125811ce1178112f10d8108110100fba0f490ee50e690dd30d7d0d4e0cf70ca00c3d0be60b900b3a0ad70a8e0a1e09ad093c08e6088f082b0794073006bf065b05c4056e050b04a7043603c5036f033302cf02a0024a01f3018f013800d400630000) else (0x6c706d016b631a741a8054d3e0d402a69f067013b4f19d419804cd3c67506401233b8320091bbc1c0060ed60fe03f6ee363ec634fe9e33be9c33ae4a311e222fde102f4da42bed68043021000c004ff07e83841b60d00500183fc1c20dc06783040c10007f83841b80cf05001835016809c04a82100aa035b803c0100071036014009e030017cb01fa0c105e82b00d8030016809001941028013c06002f01000300114102800c004000e0060023fc1ec0b805b829812c03f01b4001fe0f1076033c160070ff07e83d01e20bb05681f28a04201100480140060027883241700a905300a2f20c004001040780380180082580ac03e81340780300168092580ac036013408203501800b40492c056013409604501e00c005a0240065001800bd04001040700350180082800c004001040700350168083901680a80528288108035014ff83c41820b704c8102c20f804001e40e806802c00e2e20f804001e40ec0740340162500a803881240700290124001fe0f107083701b60d80507f83f41e20ee06482c015a0709483380dc05e028013c08c00e9402a00d003801a80b4052008ff07e83c41d00b005782b40e16107c02000f207603a0160071680ac03a01b007803801a80c005a02400a0032520ae037013c07c030017809be80fc07b03901a80cc06402d0108074022bd81c80d40660320108045fe0fd06d03041700b0050027012408a0205e41e00e006402000e206803081700b004f024f6037019a0ca0620133e80fc07b03901a80b403a00f007002400ab803c010007103601a00a0041ab03580ec06102c015c09e04900b70035810007603081780b00570280118040016b803c010007103701b00a002f80030416a0b005682a4140040ff07883a01c20b005781c2f00f803e81e40ec06802c00e2000ff07e83c41d00c105e02bc0e0040,0x150314de14ac14871462143013fe13d913b4138f1377135f1347132f131712ff12e712cf1290123a11f1119a114410d310550ff10f9a0f370ee00e8a0e330dea0d860d220cb10c330bc20b5e0afb0ab20a4e09ea0993092f08cc0868080407a1073d06a6064205b8056104d7043f03f6036c030802970200019c013800e2007e0000)) else (if page < 23 then (0x17807c02000f206802c0154082035a703380dc06102b814009e046017d2019005802b814009e0490220023f41d80b505802b415208c0167e83841ba0ba04f02481157007e83c01da08003881a00a00308003841b80d006482801320609402a00d004101b80bc052008c105182640512e08400c005ff810c08403f538210050027a9053821004fe20e9034cc8224091fa0ed036db40e406a0330190084022ae81c80d406603201080454703901a80cc064021008a8a07203501980c80420114fc0e406a03301900840229581c80d406603201080452703901a80cc064021008a8e05a01d00780380120054fc0b403a00f007002400a9e816807401e00e00480151c04e02100b804401e009003c01400600246013008402c011007002400d00500180091004802100a004401800900280120060025bc084022009002800c004b68108044012005001800933021008802400a003001256042011004801400600245c084022009002800c004a683900e806c03401940880249782e80f403e01e00ec06402a840280110060024010005001c00c00400165a050018008001c00c0045840a00300100038018008bc81400600200070030011710420110048014006002000b350420110048014006002000b2d0420110048014006002000b290420110048014006002000b610420110048014006002000b4f0420110048014006002000b790420110048014006002000b550420110048014006002000b5f012408a009002ac915a4124012b2408a04302100140060025680450210014004e860f203970307503981c806a0330193a11c0c1d40e4035019327188c1740b601d00daf416f41500a2014008af316f4144022b785a704f007ade164c13801cb4c57d04e0072c915f4130018c9c62505d00eb26188c17403a,0x148d141c13ab133a12d71281121011ac1148111910ea10bb108c105d103b10190ff70fa00f490ef20e9b0e440ded0d960d3f0ce80c910c070b7d0af30a9c0a4509ee0997094008dc087807ee0797074006e90685062105bd055904f50491042d03c9038a035802ff02c0029b024201f601aa015e012c00fa00c80096006400320000) else (if page < 24 then (0x3601920c6062029812c088043812000d5a011400a00300138a055026f302d815c0a8053828805e0299602b00e204d01e00c005a0248003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb075039c1cc0e5072038c1c40e006f83781b80db06d035c1ac0d506a034c1a40cc06583280d2ba05702b01560a204500bc05b0006082e016e0af0500102000e106c035c19e0a00305301c80d4066032010806c028013808800ddc0de068033c19208e043813b6018e0b8050026411008700c4a419a0c90628210048014006002000bf00a803c81d00d005802b80e006e03501800bc05a029f805401e40ec074034016007003701a80c005a0290137c03c010007903a01c40d806802b8140070030d805b82a41400990438063b01b80d0066832410a04cec06e034019a0c40428132980cc03881700a004d02200b7b01b80d5068032418008c0260102680b403a00f0070035016805000b28056829410a06801c00c0052008aa03500e805c02c015409a014002d9204902281080120050013241600ad054028011c08803e81c40da028fd07603841a00cd06202300997905601b00780300168090019d80bc05802b411602c8003f41b40c105f02c014009e0490228081fa0e106c034019a0c103049823c09c02eec06e034019a0c40568132e00f004001c40d005002680b6e00f004001f40e206802800b6f00f803e81e40ec07103401600ab820b905b80a00312c05601c40d803c01a80b405200ccc056027011a08a0426402b809e048007e802c015e0a0046022010f2c06402b00d804d02400f006a030014de01f007903b01a00b005501c00d76819c0c105f827012408f045021a500a803400e006e030014801e500a803400e0060029011d3819c06e028011808600ed706482e0140099044021c031ae0c905782a4132087d706482dc14c08e044021eac15206b03480ec07202f01680b005702a010802c012fd07a036c1b00d706a83100a98c06602b012008e04201100480140060027e83b01820b0056829011802cc445bd051008b601ae0cf0648310110048fd06082f81700b005001038011a08503881b40c1ec0d806b835418c0c504b02540adb00d5066832418c0880246b83241820b704c8220031e40ee07203501900ae04201100480140060024b815c08604201c409e03e0134001fe0e106e035c132060,0x1ac21a451a0619e31980191c172416c1166a16131589152614c31445139412e3124c11f611a0114a10e6107610050f940f230eca0e400ddd0d790d300ca50c4f0c200bca0b660b020a910a5509e4099b095f0909088b081a07aa074606ef0698063505ec059604e4048103f703940362030c02b6026d01fd01a7015100bb00570000) else (0xc505a02a014a0a201a80a75c1aa0a004c825011008700c74035c1a00c904c822010e048bc83380dc05e028013c08c00ed105c02d013809904b021006a018002dc028013209604400d4030015002f4035c1a00c90620220091fa0f106082c015a0a404600b2000fd07d03b017807c0308176000fd07d03b01aa0bc03e5e01f008003c81d00b005701c00dffc1e20c105c02bc140040fd07883041700ad0500102c00e003e81e40c2055018fe83c41d00e105802b40e1fe0f107603a01820b005781c2c983300995406a01f40f206102c0154092014002f7030417c0af053023805d0006082f816a0b00500102900d606603200d005802801300920078003fc1820bc05782800814e08401b809e000ff06082f01600a004f8102000ff07883a01a00b0037813c05ff00d604001e40ec07402f01600ae04601c005a000ff06d03041780b8050027012408a0206b03380ec06e02f01600ae04f023008402d3705701b807c030017809801d0007083601a00c105c02c01400920450180081fe0e106c033c1820a00304001fe0c105b82a4140040a403200d005802a8140092008002d381fe0f107783380bc050027811801d3505b01d807c03801b80c802d7807c02000f207302c015c070035b260e00428180045d00c105c02a41480880147883241700a905202200514806401a00b0050024805400b4806401a00b0057028012400ffa0ec075836c1a00cd06201333c18e098024811c031dc0db068033c18c08e02776036c1a00cd06202300992805401a006a0300148098011c0c1cc0e403901a80cc0649402a00d003701a80bc052008ad008a02480280130007e83841be0cf06082e01600920450102a4112018e906401c40d2048ddc0c805d012007401cdf06401840be048fd07083341880ad0266802c014e0a0046021eb4022805200a004cb01fa0c806082f40e204d02400d40530007883b81d80e80385801c008003c81840ae04f006f0833c16009f0460222c00e004001f40f206102a8140041fe0f1074033c182070a0020008203e01c00d406001d,0x1790173a16d7167416101593152314cd146a140613af133e12e81292123b11e51182115d10df108910320fb40f5d0f2e0eca0e590dc20d370cad0c490bb10b5b0b040a930a1509b10940090108ab085507f1078d072a06e1068b063505d10578051404d5044a042803ec03a00364031b02d20293021501cb0167011e00ad00640000)))) else (if page < 27 then (if page < 26 then (0x2aa0cc03601700a004d0220033fc1fa0f6077037817c07ef005682a413208804281c00a8045b505682a414c09904400a2000ff07d03d81bc0af03f7803a01b00d006482200e00480228017fc1600af05502a411c0870175801e00e004001c00b005702780834017a0b005682ac14008e04478035816c07903b81c3e01e00e9073035415a0a904c822010a068f007482a40f2070034d801c0080030816c0b0031da06802e8160099049023811808a0446d02e8142099049022bfc1600af055029811c02ef0063821c0e0047a0030010004101d80e006e035c7060021c09e0470206002dc15e0a404c810005164c1a8054b7857d06d81840436f0afa09e04e01840438a0b405602941440248003f41e80ec06e02ec0f9a741b40d402d0153a016e0b00548290110028bc03e01ea08003c81a00b004101ae6832418a08602a53819c06e035817809e04d02364012002400a0030013f41e20ee06802c00f2069024f603701a00cd0460214098045f606f035c1aa0c604b015bf41e20ee06802c00f2069014fe83c41dc0c905481c3c41b00c906202a41100489a02d00f205501e00e006a024002f0307801c2c205002680b40520200070022ac0d603b01600ae04f02300dc03fe009904481c2a80d402e01600aa05202200d73017a0a504682280192803c812406e02f0148092580ac01e00c004800b9a02d00e803c01c00900475406a01d00b805802a8124028005d605a01d00e605e02c015c0aa04601e00e006e0350127002000c205802b813c08203e01e00e00614107002000c205802b813c0414003e818408203e01e00e00616007002000c205802b813c041ba0d405a025412408400a6a02f414a0950490053fc1e20e106c033c140060ff077837c1700b7053025806d700b0054829011007903481273017a0ac046822810800ca0813c0920300178080018008a081c409e0300178080018008a003000f206102080f8070030ff07e83ec13c09c049022b30098031,0x1682161e15c81558150214ab142e13cb135a12f712ae122411db1184110710be1068102c0fc80f7f0f290f040ec50e790e300dd90d9a0d440cd30c970c330bea0b870b240ace0a6b0a2209cc095b093608d20861083207ce0785072e06e4068d061c056b04e1047d041903b5035f031602c0025d01fa01a4014000dc007800220000) else (0x3fc1600a304700ba8c092009d806a82d41520a004c8062820fd07882a014606803080e006a029f105180f406b2906401a00b0055026812401128054028c0d003701a80c005365414601efd07883b410c0840165001e20c005182000700350180082580ac01e00ec06002f0168090019e20a30068016ca024811408604200bc052027009002800946040a603300fa06c02a814009a0440066a03301900b404201d00dc06a03301100780380120054a00d003801a80b40520260044d016807d03a00e006a02d0148052500a801c00d405a0290130022920f803e81e40ec06802c00e2000fd07883a019a0b00384b015807d03600d405a0290064001fe0fd070833c19a0a003060828c0f2071034ca00d003701a80c005e02d0148023e015007d03c81d80d005801b80bc0520089481840a0030016807401c008e406a033019009e04d025810807402200f007002400a9401a007002f014809000f2d07002000c205e02e01635819c086042012408fe20c906082a41460999602b00de03c01800bc05a0270120032f00f804001e40ec07402c00a6580ac01e00c005e02d013809001e00ca0828c03f3406a82d013209501e00e006e035013809002f0007f83841b80d806b83401414609903c81a40937807c01e40d005802b815407003701af402c01460880147883341600a301658028c0f2071034f8828c0f2071034c001fa0fa07a03b01aa0c105e827812408a03e4b815c08604201b809e03e01b80c00534804c82240d00580280113fc1fa0e106f034019a0a00306e82d012a08402a80525c0ae01d80dc06002f016809801dc80d4066032010806600a0030012fc1700a705002641280880420063bc1740ae05602ac14408af807803001020610207f83f41e20cf05802b40e15c0ac05400c73815c0ac02700c6b8158031014fe83c01800a8018f883bc1800a803f00c7c41de0a803f0104063e00c002080c6d010807902a811007803801a8090018008002ea03300e806c02e01600aa050026811002800c,0x16fe16c216a0164a15cc159d153914d514b0146713f61385135612c912b412431193112f10be105a0ff60f9f0f3b0ed70e9b0e2a0da00d3c0c8c0c350bde0b950b4c0ace0a6a09ec09c9093108cd0891081307d7079b075f0723068b060d05b60553050a0499042a03ba0364031b02c50296025a022b01ef01a6015d012e00970000)) else (if page < 28 then (0xa782b00d803c01800b404800ca603300d805c02a814009a049016d2019007702c015c0a605002481100112e05701b809e03e01800bc0556104f017807c02f010007c02df00d404001e40ec07402e01600aa04401c00526c0b603c815c07c03801b809802d0007f83041700af0500103f41e20c105180b21810800b8003841aa0cd04c8183fc1fa0c105b82c015a0a00204001fe0e106b8324140060d404201d00b805802a8110048014006002000b6007001e40c205c02c0140083bb8afa0da0510278138092045016804401e00e00480156f0afa0db00f00732515f41740a201d008803c01cf683f7c41b00c906302a4110048f1068033415a0a00470223f811e08703f01c40dfae0a604c8238110087023801bbc17e0ab05102280554807f03c41a207e03401600a0008002c2014008802f0168090040014007002000b2805401e409204101480900110006082f016a0b004c8103f819e0b0050022010807e006d801c008003081700b00319402a00f206801a80c0052005ed4703ed408702a812408a04201100480154806401a00b004f024801f4019e0ca06302380c205f02bff83f41820bc05c02dc1600a09402a00d004101c00d4052005fd06c03541a40c404a0153fc1fa0c105e02c015e0a00207803a01b00c606201c0091e00e805c02c014c08803800a3c01520a704381c008203ff007002040fa079f0070033810007103701a00c205e02c014009e046f606f03601920c004c821c0ac040c002481000137007e83b419a08003881a00a0030c002000180097807c03c018007903401840ae04001c00df380dc05e028013c08c0300100038018008c00548294080035012fe83c41d80e807082c00e1aa0c90320150090045021008802a012005001bd01b80d706a8310128054df051ca410805502680d404800c0040017741b00d506282801320960440063f41b40bd056827812408a9402a014606801c00bc05be20a3004fe83c414604d006f882c014600f003f8828c07e031ff058028c09e00f,0x170416a0162f15b1154d14e9145213e1138a134e132c12e2127f12281191112d1079103a0fd40fbe0f680f120ec90e660e1d0d9f0d150cb10c5a0bf70ba00b3c0b240ab10a5a09f70994093008da0877082107be0768072c0688061805e90578054904be043403eb039502fe02a80293022201b2015c010500e300a7006b003c0000) else (if page < 29 then (0x7203501980c502a8016b403981b00d606a834019c0c904502200ae04f0240028009aa0c90520288128092046022810bfe0f207883bc1c80a2da06b03501a609202b8156000fd07883b01c80dc06802f01600a203e01c3fc1ee0ea07202dc145d40da067032c11405b027ff83f41f60e6072028b6819c0cc065822809e04dea06d033019608a02d813777164c14404201164828812408a044e76326810b3a192c0859d8c960c00210103268300084040c9e042d4066031415a0a90528113a81b40ce0658228095c80d40640314108044f207503981c80a2a2049022810c084ea06d03381980cb0457203501980c50420113901980c806282100892805401a007002f014801f3012408a043013000d7906402a00d00580280124070030014802000b4806b831c10e06802c0140092008a4038019007903001600aa050014802000b2c03901b00cc06402d010807803001780b404802200f007002400c0055602a00d806801e00e005a02901200300117807c02000fa0790398160070037c9a0d602b7402e01600af054828812408a04380a2a414e08701b00bac982b014409c016008803c01cd006082c0144099049023811808ad50668290128088042c001e20e806803341780ba05802b815a0a2046022809a02caf808b9904480a3a015009902a0130090028d0058028013208b01474035415009902601200516102f00f805e02000f805aa00e406a03301900b403a01400780399806c02e014009e04d02200c005e0200060022000ff07e830416e0b50207f83c41820b0057829811c02e8003fc1820bc05b82c0152040e4066032016809e04d025810807402200f007002400aa703380c205b028013c09a0460077e83841820b80568102e008003881b80d8068010dc01e008003881b80d8068fd078830416a0a90500102c008003081780b80580280106000ff07883b01d00cf0587f83c41c20d704c8183841aa0b50548264031c20d705b82a4132018a403200b00500278124088007,0x16bf167615b5154514fc14a6140e13c5136f132612d0127a123b11ff11da11b511761144112c10d6108d104410080fcc0f830f3a0ef10e9a0e510db90d480cbd0bd70b4d0adc0ab70a3a09fe0998092808df0820080807e60790074706f1069a061d0586052f04cc046803b8034702fe02a7025001fa0196013f00f600ad00640000) else (0xce06401b80d006102c015c09e04900700233010e04c0027f83f41f00f107403841800b805802a413208704201f80f206102c013409204101c00d40500180045690560288138092016008803c01c0095001800b605702b010004101c00d4060020a003fc1fa0f107403381800b605802b810004e02080e006a0300106803341700b00528280132096049023811008401a806000b800b8050025811008403c81840b004d024810006a02400c002000b0007f83f41f00e106803201800b4054026410e08404001e40b0050024810007003501800a4030008c005602000d804101c00d405a020002ff83f41e20e8070830016009804381e40c2058026812408203801a8060011fe0fd07c03c41d00e106002e41680b0054826410e08403c81c00c2058026812408203801a8060011fe0de06b832416e099043815a5210007e83e01d80dc06002000f8079034016008203801a80c0041fa0f10768130059780a004001fa0f8078830015a08003e01e40d006102e816008203801a80c0041800a804001a008203801a80b40520200045841f00c005402000f206802c01040700350148080011a808702a0013fc1fa0f207883a01a00b005101c2900ff079835c1aa09904381a00b0056028012401161060020008203801a80b4041fe0fd07883a01c20c005802a010007e038013409204101c00d40500200044001fe0fd07083401680ae04c822010e08402b00d405c018ff07e83e01e20e807083001720b004382100f206102c012408003801a80a0030008ff07e83e01e20e807083001680b00438210100079030816009204001c00dc06a02800c0023f81fa0f807603801a00c004001f80f207603081600ae04f026012408203801a8023f81fa0f807883a01c00c005b02c010e08404001f80f206102c015c09a04902080e006a02800c0022c20ce03701780a004f02300be800ff07e83c41d00c005b02c010004e02080e006a0300178083f81fa0f807883a01c00c005c82c010e08404001f80f207003081600ac04902080e006a02800c0022680b402080ec07003701a8090029fc0fd07c03c41d00e006002d8160099043821010007e03c81c00c205802b013409204101c00d4050008fe07e83c41da0c004001f808203801a8080018005cc056013001a005ad20d40490153f41d80e807283541880ad0548193f41d80e807283541880a40325841800bd04001040700350180083f41aa0bc050027413208cc605782a412c088043e002b01000710268104070035016808000bf00e004001e40d006102c01540a004d02080d70817c0b404f02100e804401c009002800c0049603a01600ac054829811006c01e00d406002d0140032e816c0b4059821c06e035fd07883b418009804001040700350100060018005e405a02b014a0a204200d400b800ac04001b008203801a80b404000c002ff83f41e20ce05482100e005e02c015c0a004f02481100480140070030010005fd07903c41da0e60517002000c205802b814009e0300178080018008ff077035c1a00cf043813bfc1e60d706a831813209602b7f83f41e20ef076035419a0a204601f00994f067032418008804382100ec06e02f01600ae046022010006a0240108060018008002e7032418008804382100ec06e02f01600ae04602000d404201800ae602d010807403301900b8050027813408804201c00dc06a02d01100780380140090028010005ff07e83c41d00cf05801c37715f414405a02100e804401e00e6a032018a0ad0548294089d00d706a83341920a2049022810f440990490228113d00d806b83541920a20508248114048,0x28f02866283726f7267725ec25132455237d223c21bf20cd1f8d1f2a1e511e151d151c8b1bd91baa1b3a1a951a31193f18801774164e15421402139e12d2119211210fd40f300ef40ec20e520def0d7e0d280cdf0c550bbe0b280a760a20097c0919088f0790074706b0065a05f7056d0453037b024801f2017f012900b9007d0000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0xaa03500e805c02c0154088035002f202fc1700b405802b01520a2050027013208704200d4050018002ea02e01680a004e026412c088043821006a0180024001fe0fd07d03c41de0ec06d835414407cfd07883b41d00cc06082c015209904382100800350148063f41e20ed05a029414408401a80a7f41e20c10580260118035012806000bd40ce066032c11404f026ff83f41e20e806082c0152099043821009a04001a80a0031980bd0560234114084a4035019008703401840b004d0248022f20cc03601700a004d0220032000ff06082a414009802000d8031ac0ce056012408e02c9483e015808404001e40d806802c011007003501800b404800c00400178019c0ac04001840b005702800c005e02c0100030011fa0dd06a833010006c03081600a004d02200800190007f83f41de0ec06a83041600a004c01f008002c00c4001fe0fd07783b01aa0c105e02c014007c02070035010007403081700b0055028011006a020002c001fe0fd07883bc1d80e406e035414407cbc03e0100079039816007003701aff83c41820b0054826010e02e00c7f83c41820b005782a410e02e8003a01aa0c105802a41320870420100050018fd07883b41d00ce06603041600a904382100cc064028013409204001a80c005002100c6a82fc1700a705002641100870420062000ff07883b01a00b004302100820318003f41f40f8076033418007c03c81a00c205802801040700350187e83c41800a805182000d006101c00d40600290104001fe0fa077035c17c07e8003f41e80ee07503981c80dc06002d01580a204302100fc07c03b80f3f41e20ed060021810808002680e006a0290106002b010006c026810407003501680a40416007f837c1ae08003081600a0020c0040014009a04101c00d406002d0100038011e20e807303941600ae05682a41320880430210051fa0f1076830010c08404000e006a0200060017f41d80d0066831013a04cbc82a0108079034011006a02900a002000bdc07e03901c00de06a033019008402e0114a42000fd07d03e01d80d504001f00f206803081600a004d01c00d40417906402d00e806802c014009203c01c00d4010005a404d01900b403a01a00b005002480f007003500400169013406402d00e806802c014009204501e00e006a005b003f41ba0cd03c81840b0050020c001fa0fa07c03b019a0bc03e01e40d006102c0140082035d4066021c098049022d042000fd07d03e01d80d503e01e40d006102c0140082035fd07883b4180087040013008203801a8082000fd07d03e01d80d506001f00f206803081600a004d02080e006a030b003f41ba0d504001840b00500268082000ff07883b01a80d005801c00a802ef807b83c81cc0d605b01e7541a00b8058028013208c044021c0310007e83e81e80d506602b011a08a04201f00197807f83f41f40f807883901aa0cd05802880f807903401840b003801ad241fa0ec07203501a00c806002100f206102c013009204001a80300100059a02f416807401c00d405a02400a7f83f41f40f1072035419a0b005101f00e1ae0d505c028013208700c7f83f41ae0d506502e814009e04c821c031800ac04001b008203801a80b40520200066f02f814009f04c823810e01e,0x24e82477239f22fb227021b2214220c5206f1fb11f681eea1e861e151dcc1ce61c351b911adf1a4719a3191818a7183717d4173c162315a61528144f13ab1354126e11d7114d10dc10450fa10f0a0eb40e290d9f0cb90c140b620ab00a3f09800937087807ee0708068a060c05b6053904a103bb02c8025701cd017700ed00630000) else (0x7f83f41f60d505e028013c09904902301156008003fc1fa0f4076037018209904382000f806102c0140041fa0cc06082f411a08a0424001fe0fd07883b01aa0d005e02c01520a004c821c0f90007f83f41f00ec06a83341820bc04c821c0f807903401840b005002080d6000fd07882c01500790348130093f00d406602a010e08003c81a00b004c02080e006b6007f83f41f60c104e026410e08003081600a00209702b80e204f02080dc05e029f806402000f206802c01540a004902080d4010005ff07e83c41d80e806a83401980c1058026410e08403e01040310007f83f41e20ef07603541780a004c821c0f9700a205002641140880430210031700a004c824c1100188003f41d80dc06803341740b805a02c01580a50510280138099047021c10807c02600d4030005f105f82e01680b005602a414c0a2050027013208704200d4050018002e082fc1680a9053827013208704200d4030005d606702d809204701b4001fa0f106682c00f2069024ca41a00c1058028813209204602280a003001000300113606302d814c08e044021c10807902b80f8070037013006000dfe0fd07c03c41d80d406683041780b004c821c0f8079026010006b2807f83f41f00f107603341820b605802b01500a004381f00f207403401840b004001c00d4052008fd07c03c41b80d406803341820bc05a02740f80740266a02d013809504200d400b2906c028013209604402100880350120060018008002ff83f41e20ef06683041780b0050021c0f80409403301500870340130070035014eb033815004902380a3a416c0ae054029c1440840144001fa0e906683041600a804c821008003501600a000bfe0fd07d03c419a0c105e02c014008703e0102000ff07e83bc1d80cd06082c015009904201f008003501600a000be20c105c02d81680b005702b01520a204402181080289a02d00f207301e00e006e0350127f83f41f60f107483241452c05601ac09a03501800bc05b2808003fc1fa0c1054028010c08403c81a008003801b80d40110007f83f41820af0568280081b00a004c824c110018ff07e83c41d80d506803301820bd05802b0144099045021c10807c0387f83f41e20ec06a83401820bd058028813208c04381f00e10007f83f41ec0f1074834418c0be053027013208703f7f83f41f00f107603541820bc05802a013208703e01e40d006102c01000700350148023e01c00a804001e40e806803081700b003801480900110007f83f41e20ed07303701aa0bc051021c0f9fe0fd06e83541820bf043fe83541780ad05002741334c06601840b6053028013408800cff07e83c41d80d506082f016009904381f00e0040ff07e83e01e20ec07403541820b005682a013009204501f008003801a8062500ff07e83c41da0c105802a014008704202000fc068030816009204001b80d40580290046983381980cb045013c09bfe0fd07883b01d00d506082f016009904381f0081f00b605702b015008003c81a00b005501c00d4052008ff07e83c41da0d406082c01500a0049022810807402e01600a004d022010006a028ff07e83ec1820bf04e02481150007f83f41ae0d506503041600990438100031fe0fd06b83541940be05d028013208700c4d816c07603a80f807003701a805802ba80bf05c02d014e0a004e026411008402a80d4031a00cc06082f41600ac051026412408e04502135816c0ac03c81dc059ac0ce057012408e02e,0x271f269525c9257324c123ce235d22b9221421b0210c20411fa91f391ef01dbc1cd71c401bf71b931ae11a15193d17fc174b16f5164315ac153b14f2148f13dd1346126d11bc114b10f510910fc50f610f180e330d750cc30baa0af90a610a0b09b5094408a007ae06870631058d04dc03d0036d02d5024b01cd0129009200490000)) else (if page < 33 then (0x2c00ff07e83d01d80dc06a830413208704001f00c20580280082b00e406a03301900580060027f83e01e00e006a0300152099044021c0f206102c012408003801a8080010005ff06b83541920c005682a413208703881bc0814807f83f41d80d506002b4152099044021c0e206f03401600a004c0248100010005fd07a83a81cc0e406a828bc81dc0e4067833418c0a904b022010e04ed505b82a41400990438063e01e00d406002a414008804382100f206102c012408003801a802000b7007802000e2068028013c05ff00b404001e40d005802a80f00700350148016f20d505c028013208804201a00b0050024811006a02400c0030010005fe07c03501700b0050022010e08404001f80f2068030816009203801a8060010005f005602000e206c034014007802d0120033fc1820b005782a411c08703780bbfc1ae0be050027c10ffa0f807a83c01da08003c81c40d005802800e006a030ff07e83041520990438210080035014006000b3605b01e40ae03e01c00dc05e02900b5e02000fd07d03e01e00dc06b02d815807c03c81c40d006102c014009a03c01c00d40532c05601c409a03c01a80b40537009b03c016c08003b01c40d0064028010807c03801b80d406002700b002800c004d4066032010806e035019802800c004d1066830009c040bc04d01f00d506002a014008704001e40ee068030810007803801b80d40312c05601ac0780300168090019bbc1fe0fd07d81c80d406603270307f83f41f607203501980c90007f83f41820b7050026411008704201000300148003fc1fa0f406e036818209e04e024811407cb682b005800600258029c12c07f83f41e80ec060826410e08003e01c80d406603201840b0054028013008003001680900092807f83f41e00c105402800f206802000e006a0290040016500ff07e83c01820a805001a008003801a80c4052008ff07e83d01aa0c1056826410e07c0207c03c01aa0c1054021c10808003c81a00c2058028013408803801a80b40520180040017541820b704c821c0317907f83c01820b005602a010e08404001e40e206802800dc06a02c0148023fc1fa0ec06a83041600ad04c821c0f8040f005402000e2068028013407003501680a4011ae0c9050026412808700c7f83f41e00c1050010006202c014ff83e01e00c105b02c01580a804382000f206802c01540a003801a80c0052008b003fc1dc0d0067831811c08003081600a004e0107f83f419e0cd065830416009c04c823810e0408003fc1820b705802640810007f83f41d80d505e02b414009e04c821c0f9e00a803c81a4093600a403fc1dc0d0056023810e08003401840b004e02480b0040008a4035419a0c503401600a00490047c03501800ac05402000f206802c01040700350140083fc1e20ef0540138051fa0cd06082c015a0a40167f83f41f60f107482a4145580a803881a009a03c01c00b405202400600225210007f83f41f00ec06a827813809204502000f807903401840b005002680e006a0209403f815007e03c81a0082035002ca0150079034010406a029002ff03c41700b0054828010e08403f01e40d206102c013409203500c0023a01a00bd05c02c01580a9050026410e08401a80a0030005ff07883b01d00d006082fc1600a904c821c10804101a80a0030005ff07e83e01e20ec06e035019a0c105e02e01600a004381f00f207403401840b0050026010406bc80b8056029c14a0a2050026411008704200d40300058003fc1fa0ec06a82f014009e04c823010e07c,0x280e274226df25e02549243c23e6235c2306222121bd212620401f341eaa1e3a1df11d401ca91c2b1b111aad19a0192418e817f51791172b16c516201588154b13fd133e128c120f10f610ad0fba0f300e990e430dd30cd40c2f0b980b410aa90a6d099409230872082907d3077d06e605cc055b04f704120354027c014900980000) else (if page < 34 then (0x7e83c41aa092045021810a04c0037e83c41aa0cd0428133f41d80d5068033410a04c96035815c0ac03c81dc0ea04d02100dc06a0300030012580d605702b00e4066032015809a04201a80c000c0049a04b81ac0b405702b00ee074037015809e03c01c00dc06a0290137f83f41ee0f1076835c1452805702b015007903400e006e03501480235010a0540036702fc15c08f042fe83c41820b504c8103fc1fa0f107603a01aa0c105e02800f80700206002e016e0b10548298132096044021c10806802c014009204001a8060010006002fc03c01d20e406381a0093f00f507383901a80b403a7e83e01e00c105c02100fc079030816009204001b00d40500180047f83f41f00f006082e010e08403f01a00c2058024810006c0350140063f41820b8054021c10807e02000d806a02800c4001fa0fa07c03b01c80bc05a02cc0f8074ff07e83c41820b8054821c10804001b00d40500188003041600a803f010006c02800c7e82e010807e03c81a409204001b00d4050018ff0788304132086042010006d5007e03c81a409204001b00a0031f00e006a03201700a004c825011005800c7f82fc10c08402080fffc14609903c81dc07e036a403b01b80d5066822c0d0058028013009200886042004ef20ff07e83c010c08404001e40d005002000e006a0180044a01fe0fd054026410c08403c81a008003801a8023fc1fa0f40780354150099043021010007c03c81dc0d005002000e006a02c0047b03781b00d7069024c0add80dc06a83341920ad0267601f00e406d03501980c804c0160017b01b80d5066832411804cee06f033c1920c6043813a000ff07e83d01aa0c105f82f013c09c049022810e07cb003fc1fa0f4076033418209904381f00f206102c01400832907f83f41e80f006a830413208703e01e40e206803081600a0041b003f41ba0d503c81840b0050020f803580e004f024811e5c0ae03681ac07c030017803af01600a404d01fe0fd07c03c01aa08703c81dc0d206102c012408203801a80b0030008002f4035416e0a904c821c050018bc03e01ac0b604001e40d0058020804ed815c04101f808ffc16e0a904c821c0ee03fff07702c015e0a9047021c07e02ea401a00b0050024810c011fe0fd07c03d01e00ec06e030017808003e4d016807401c00d4048013a403b01b80cd04601a00b005502801300920460047602b014a07c03681a8098035016009400c004b003fc1dc0d0067831810e08003081600a004e0105802800ff07e83e01d80dc06a03341820b805802b413208704001f00e806102c014008203801a80c3d41680ac0528288108035016de01f00d605b02b0100079034016008202cff07e83b01aa0c1056827813208703e5801fe0fd07603541820ad04c821c10007c03081600a0020fd066830415a0a40164a01ac0ac05401a00ac03801a8022c00ff07e83d01b80d706a830413208704001f00c205802801040316008003fc1fa0f406e030417809c04c821c10007c03081600a0020,0x220b219b215220fc204a1f981ebf1e691dde1daf1d731d2a1c931b871b311adb1a03191e188717fc175816e7165015ed157d14f314aa145413bc139a12db1236113710e1108b100e0fb80f620eb00df10d180ca70c5e0bfa0ad30a7009f209b6096008f00899080f07b80713067c05d70496043303a8032b026c022301b200d90000) else (0x3f41820ad05202140da02cff07e83c41a00c105b026410a0790348138093fe0fd07883581820b605402140f2069030813c092008ac054013405000da4033019009204502180d005802b8140098049bc03e01a80b604001e40d005802b810406bfa0d50608274132085d606a02d80f207702a5b02b814e02e013801ffc1ae0c104f826411d2c06b02b815807203301900ac04d02080d400c004a804280a000d0007e83e81d80e006d033017809c03e0173b81a00cf06302380c205f02b813bf41f40f1077835c1a00c906002dc1600ae04281f80f207003401840b004f024810006a0180047e83e81e20ef07003401920c005b82c015c08504001f80f206102c013c09204001a8080030008ff07e83c81e20ef06802c01520a20387f83f41a00c0058026410a079034818409204001a8080011700ad05482981100850145802a80fd06e835019a08003b81d00c205802b8154029fa0f8078035c1800b705002140fc07903401840b004e024810006a0180047e83e01e00c005b028010a07e03c81a00c2058027812408003500c0022e00fd076833418008003881a00a0040bc03f41f00f106b035019e0c806002dc1520a004282000fc079034016008003500c5501fe0fd07c03c41dc0d606a03201800b7058028010a07903801840b004f024810006a018ff07e83c41de0c005b82a414008503801a00c205802b813c09204000c0038011aa0c905b828013208500c7e83e01e20d706002dc14008503f01e40d006102c012408003500c0023f41f00f106002d814008504001f80f2068030816009204001a8060011fe0f106b834019e0c6047013bf81fa0f8078030417e0bd054826410a07e03c81840b004901a80a0030008fe07e83e01e00c105e02a413208503f01e40c2058024810006a0180045c41fc0f805c028013208804282000fc07903401600a004901c00d40310007e83e81e80ec06d83540f95c0ac03880c7f41d80db067833411804cce03901a80cc064027010800c004f005c02d81680b005702b01520a004f026410a07903801a007803500c0023f41780b0056829011806d0167f03f41f00f006082f015e0a804c82140fc079030816009204001a80600112805b02b015006801c00d405e0290047e83e01e00c105782a013208503f01e40c2058024810006a02800c0023fc1fa0f8078030417a0b705882b815009904281f80f206102c012406a02900c002000d5a41580a204e02480c202c010804ac982e815c0a204f027005de0085038001bc019c0c105b82a013208804001a00c205802480bc050018003fc03c015c08604001e40e206802c014009e04901c00dc05e008003ff83f41f00bc05b02b41500a004e826410a08003f01e40d006102c013809203501780a0010007e0610007e83e81e20e006702f816e0b0054828814209803f01e40c205802b812408c03501780b403000e0044001fe0fa06d835c17c0b703f7f83f41e20cf06082f817a0a904281fbf41e20c1054826010a02c00c7e83e01e20c1054826410a07e03c81840b004902000d4030008bf05c02dc1600a9050026411a0850140062c982e816c0a204f027006dae0b8050026412808800c54014009a03801a80b405202601000380110006082c015007e03c810007203500c4d81fe0d606a830417e0bd05b02b013208803b00e006e02f01600a4031fe0fd06f833c1820bd042cd81fe0d506082fc17a0b604c82200ec05701c00dc04c0189602b00d804d01e00d405a029f807001e40ec07403401840bc05c02c0140070020,0x27fe27a8271126602624258c250124b8246f242623dd23382309227e220e20db1fa81f2b1e6d1e171d651c731b8e1b101a0318dc17dd178716a215bd155a14681383129d1239120a11b4114410520fef0efd0e7f0d9a0c810c0e0bb50b860abb09e308b0075306ef0672060f054404ba0461040b03810303021d01c7010800a40000)))) else (if page < 38 then (if page < 36 then (0x16007003401940c605b023810007903b81840be05802b8083e81ec0f407503981c80d205902880e5fe0fd07d83bc19a0a004b024811c08d0456b01c80d406603201580840060027f83ec1de0a004f825811d0007f83f01d80e206e01fe0fd07883b01d00dc06a83301900c005f02e41580a9051028013208804382100f807002a011807802800c001bfc1fa0f107603a01b80d505f82880f8070a003fc1e20c005b02b015208703c81840820350180082820fd07883a01980b004001c00c205c02c014009a0440100032c983681740a204f0270084022c9859305d028813c09c0115c02d014009c04c825811008402a80d4031e20b805a02c01580a9053028811008401a80b40514007f830417e0ac051024811408404001040700350180080009a80b404a823410805501aff02100fc004ff07e83e01e00c105c02d810807e03401840b004902000d806a02800c7802100e00048003fc1fa0f8078835017e0bd05c02d01600ac054828814009c04c822010e08403c81c00d005802a814009204401b80d4050018a80510210050004980420060009fe0fd04c82100f2069024810006a018004fe83c41dc0ec07082c00e1fc0fd07c030015009904281f80f206102c01240820350047f03f418009904281f80f2069030816009204101a8023f81fa0f1076035410a07e0265001fc0fd078830015208504001f808203801a80c0041d80bc05682a410a02cf005701c001e007ff07e83e01e00ed06002140fc07903481840b0055024810406a0180047402dc1600a904400d405a028012c001fe0fa07b03b81b40b704e02140fd4808003fc1e20ec06402140e006802c01500a004901880b805802800c0022900ce064026010a06802c01240840188003fc1e20ec06483000fc041018ff83c41d80d006482c0152070fd07c03c41d80c804281e40d006102c015409204101a80c4011f00f106483001680a404c022007002800c4a01e20ec06a02f010a06802a00e006002c0047a03701aa0c904c82140a9fe0fd07d03c41dc0ed06b833c14407eda06802e8160099047023010b4806703201500850340160092028b005201fa0f4066032010a07903401840b0054026012408a04100c58025210007e83e01d80d506002000f807903401840b005002080e006a0300105801fa0f1076033410a07903081600a004c0228107fc1e20ef05600b80599c0cc06002b00f207203701b00cc064030814009a046022010406a03001780b00100060025802900ff07e83c41900c005402140fc07903481840b004902080d4060008c0040014009a04101c00d405a0200070023fc1fa0f1074038416007001700b3581980b603c81dc099800ae03c81b80c204101f00e006002f013003b5816c0a803c81dc0512c06702b8158072033019009c04d02100d406002d0030013f81fa0f8078830410a07e03c81840b004902080d40300089403f81fa0f106082a010a07e03400e006a0300044a01fa0f106082a0130085034010407003500c0023fc1fa0f6078837819e0be03f7f83c41de0980170062000ff07e83e81ec0c105f02f413c09204501f80bf0007e83e81f00f006a82f00f807903881a00c2058028010406be00ac02080c7fc1fa0c105c02dc15a0a0,0x24a523e6236922df226f221920621fd81f261e5a1df41d9b1d111c6d1ba11b4b1b1c1a371a08186c1830180117771721166315b2154f149d14541418133312c31245115210d4106310000f350eab0e130dbd0d400cdd0c6c0b930a9309ee09a5087f078c07020692064905b2056904aa03ec034702a2023f01f60151008500560000) else (if page < 37 then (0xfd07883541500600140063f41e20e106a82640c1fe0fd07c03c41c20da06b033819a0cb05a02b015209c04c821c10807903801a00c805802a812408e04201e00e006a0300148060018004ff07e83c41b40d906b034019c0cd06583201680ac054828814009c04c823810e08403c81c00c805e02c015409204101a80a0030004d606702d80f20770277703781a00cf047021c09c047f107483641a00cd06302d01580a9051028013208e04382100aa03501680a0030006e807202c01580a9053028811008401a80b40514e06b033816c07903b81c80dc06402f015c09a04901100480140060027f83f41f00f107083501800ae05602a013208e04402100fc07903401800b0050026812408203500c00129c0ce05601ac0a004d02300bc05800ecc04201300097908003f41f00e106a03401800a804c81e40d006002c01540a0049022010406a02900c5201fe0f107082b013206803001600a004902200b0011fa0f107403901c20d606a03381980ae05602a413208704201b80d806002c013409204101a80a000b9c0cc05601c80dc06c03301900a004d023011005800e00600180099c0cc03701b00a004f026812808c04400700334019c0cc05802b81580a2050022811008604268031c1600a0046022010ffe0fd07883841a80b0054028810807e03c81a409204101aff83f41e20b005401c009c04c0147f83f41ac0c105e02c01500a003c81dc050018d005f82e01600a70500274132088043821003148070836413206802c015409a0490047f83f41e20ec070834019a0bf05802800e0060a804200a0009fe0fd07883801600600288127401980b805802b014e0a004c82281100870420063f81fa0d406802c015008403f01e40d006002c012408003500c4001fe0fd07883001600510248102f210007e83841a80d004c81d00d006002c01540a004902200500112907f83541820bf05e82d813208803b015c0700370130062000ff07e83b01b80bc04f027012408a03e56026006a02500c0017fc1fa0f106a030415209904201e40c004902000d4031fe0fd07883841820b805002481100600207f83f41f00f106a030415008403c81a00c0058028013409204001c00d4031a808402a0012500b605702b015006801c00d4052008ff07e83841b40c105e826410ff00a804202000f206802c0154088035014802000bfe0fd07c03501500990430210100079034016008003801a80a4011c00a204201800099c0cc0288126000ff07e83c41820a904c82100f2069026812408003500c7701f80de06a033013808402e01100480140060025841f00f005602000f207103401600a004d01c00d40600060027f83f41f00f004282000f206802c014009204001a8060013fe0fd078821409204000c0026980fd07883b40c2055028011005800cd406601840b0050026811008603500651026012408a043006000d44086042010e8810c084011fe83b01d00e506a832415a0a903251022810c08402d00e803c01cff07e83c41de0ec072028810c08403e01840ba04db6057010407e00bff06b828013e08701fdc01e00ac04001dc0e407103401900a004d0180018009fe0fb077828013e099047021e000ff07d03d81e20de06781faf00ff07c03781b00d70630258100079034017c0b0038d605b01e40ee043,0x2568251224c92314216c212320c01fb41f1d1e371cea1c6c1c3d1b231a711931185917c2172b16d5161715a71510147913fb1364133512d2122e116310f210190f5a0ecf0e860dd50d4b0c590c2a0bac0b490aa509cd0991096208a307ff0733067506120594051704c10492046303f3039002ec02b0026701b5015200ee003c0000) else (0x9403f81fa0f107082a011807e0340100070035004001ffc1e20ef07682a414809804280a0031fe0fd078838415209e04c02140f206902480d40314807f83f41e20d5050026010a0680300160092018ff07e83c41aa0980428180080018ff07e83c41aa0a904c82140c004000c7f83f41c00b005782b41320600207f83f41e20ef06a834015009904281a00c005802480e00520189602f4158071026810406a0300168092900ff07e83c41da0d5067832013208503f01a00c00580280126900ff07e83c41c00cf05482880fc07003401800b0049004001e900f107003440d006002c012400f4807f83f41f00f106a826410a07e03c81800b005502480d4052018ff07e83e01e20a804c02140fc07903001600aa04901a80a4031fe0fd078833c13009204501f80c004000c5201fa0f1070833813008503401600aa04900c0023fc1fa0f1070835015209904902200c00540204b015806c026810406a02d014ff83f41e20e10548264124088030010000c004ff07e83e01e20e106b033c1900a004902280fc07903a01a00c005802a81240800380047f83f41f00f106a033815009904281f80f206002c0154092035014806000fe20b101700b2000ff07d03d81dc0bb05b81fbfc1fa0f807883841a80ce054026410a07e03c81800b004902000d4052007e406f033019009e042017808802400a0030013f41e20e10428154092045016001a5010007e834019c0c105b02c015c0a8050026410a06802000e006a0290047f83f41e20e106c03041400920450180081fe0fd078838419c0cd06082b81320850307f83f41f00f1070035013208503f01e40c005802480d4052018ff07703801a00cf0470180092047003d201fe0fd078838015207003401800b00550278124010007ff078838016e0990300103e01e20c906002d015209804402140700280128062000ff07e83841a00c1058028013009204501f80f2077030010006e018ff07e83c41c20ce06602c013007903801a4092046022006001c00cf806b033019008003c81a00b00550280124082035003d5829c0d606701d80e406a03201780b0057028013c08c04201d00bc04401e00e004801c00aa483fc1fa0f807883a01c20d406702a413208503f01e40e006002c014009204101a80a00300068003fc1f40f6070833815c08f04281fba01cc0b005702a414808804280bc050007d6067012408e007a403fc1fa0f807883b41c20d4054826410a07e03c81c00c00580280124082035014001b5819c0cc05702b00e406c03301900a004f026812408e04402080d400c004e405601d00d0065026811007803501800b4019fe0fd07883b41c20d4054026410a07e03c81800b004902080d40500188003fc1fa0e105402800c005102480a2a814e09704b01fe0fd07883b01c20d405702b015009904702140f207003481800b0050024811008203501800a2900ff07e83c41d80e1054026410a07903801800b0055028012408802800c7e83b01c20d005402300aa04902280a2000ff07883b01d00da06803381960b0045012a5c0ae037010406e02f007001ff41d80e1068033418808502657d07f83f41f00f107603841a80c0054828813208803c81c00d006002c012408003500c001ffc1fa0f1070830415209904902200c0040ff07e83c41a80a904c82140f207003481800b004902000d4050018ff07e83e01e20d4054026410a07e03c81800b004902000d4050018ff07e83c41c0099042818008002800c7e83c41da0a804c01a008203801a80a4030008002c001fa0e106a8340132060e006b018009e049023cd816c09704201d807c03801b80c80310007f83f41e20ec06a83341600a004e026411a08703e01c3fc1fa0f107503901a00b004c01e40e0069026812c092018,0x2a9429e2296528c1281c27ac272f26bf25f4257624aa23de236d229421c9213f209a20031f9f1f081def1cfd1cce1c6a1b781ae21a72197f18f5186b17a017231664160e156a148413ac12fb11d410a010220f980f5c0e420d500cb90bd40b5609ee08fb087e07e60782071f05f6056c049403bc033f029b024401fb017d00be0000))) else (if page < 39 then (0x6a02a00f207501a80a29010007e838418009903401800b0055028012408c040fd070837418004c0207f83f41c20d5060826410a0600207f83f41c20d806803041600a004902280c0040a403f41d80e106b035019008503401600ac05502801240114807e83b01c20d006682140d005802a81400980490047f83f41c20c105b826412408a03f01dc0c0040ff07e83b81ae0cf05f02dc0fd0007f83f41f00e006b028013208503f01e40e2068030016009204001a8062900d505682a413208503401600a00490044001fe0fd070035c1520a004c82140f2068030010006a0180045201d80dc068033410a06802c01540a004c0248023d01c00dc064826410a06002a5001c00d006782d81600a90500264118085040018008203c01c00c00500188003fc1fa0f807003681ae0a8050027013208503f01e40e807103401800b004902000d40310007f83f41ae0c105b828013208503f0102d283c01c80da060028813c07903b81c00d406903301900bc05a02b810407803801800bc02c00eddc10007f83f41b80da068033819a0b805b828013c09904281f80bc05a02b814009e04c023010406002f01680880300170090028010007e806803381700b705802a414009e0460228110086014003bfc1e00e806b033819a0c4054826410a07e03c81c00d406603201780b0055028012407803801b80d405a028ff07e83c01aa09904281c00c0018ff070837c1ac0b604b824810c016a483a016e0b0054828013208502b8118050018007002000ffe0fd07803a01ac0c904e026410a07e03c81c00c004601c0060011fe0fd07803a01ba0d706a02a413208503f01d00e006903001600a004902200d4050018aa03f41c20dd06a02100f2058026012406a005b803fc1e00ef04001c40d00500187f83f41d00e106f83401820b0054826412408a04382100c002800c7c03c01c20c10548264108079034816009a04902080d40314806b035019c0c803401600a0049002e702b815807103780b2580b805802b01520a604401b009a03c01a80c005bfe0fd07c03841a80c0054826410807903401800b0050024811008003500c003000b7807c03001720a904c81e40e806802c015c080035c005b01e40ee0570207f83f41f00e106a03241800a904c821c0f206803001600a0049022010006a01800a0023fc1fa0f807803841a80a904c821010007903401800b004d024810006a018002c001c20c906082e016009904902200c0040c00420100009fe0fd07083041700a9050010006c02ca483e01ae0d4050026411008003c81a00b805802a811006a018fd07802a410807e03c81a409204001a8063fc1fa0fa07603681aa0c104f024811407ca482100880350168050010005ff07e83b81d80d0067833018c0ad05202481140870270128059fe0fd07002a413208403c81c40c0058024810006a0188003fc1820bc05b8280132040ff07e835819c0c8054026410c08403c81a00b00500248100070035d605b02b80f20770174a01e00a804201c00d004101c00d7f41d80e1068022c099fa0e106802a013206002a01000512807f83f415009904982100f206802000d40110007f83841ae0d004c8182a0108049004c001f00d606a03401800a804201e40d006002c012408003500c7f83f41c20dd06082c0132092045021c0813407f83f41d80dc06b835418209c04c824811c08a044021c0f807901c00d4048018002ff03f41f00f107682140fc079030016009204001a80629c0fe07883bc1cc0df06701f80ae050023001e9010007f03f41d80d004c82140fc06803001600aa049fe07e83c415208503f01e40d206002c012406a018fe07e83e01e20a804c82140fc0790300160092035,0x29d7298e28dc28932823278c26cd261b25842521242e23a322d7223221cf20dc1fb51f2a1df41c3c1b7e1a2419b41944188517ad169415fc158b14b313f51377132e1289117d10d8108f0f760e770dec0dbd0d400c740bea0b600afc0a310980091c084407fb078a074106d1063905e205b304e7045d0343029201fa014800a40000) else (if page < 40 then (0xff07e83c41d00c105802bc0fa0700205001fe0fd07883a01800a804001f80fa07002080f00700280104b015807d026810406a02d0127f83f41e009904281e40d20490200063fc1fa0e004c82100c004001a80a0030005bc058029013407f83e01e00d505b02a410e08003c81d00e006102c012407803801a80b40400180040017fc1fa0f106802c00f206902480b8059f00e004001e40e806102e01600ae04f01c00df3010807d02e014009a04401a80b4028008002fc03801ac0b605402000f207403081700b004f01c00a2000ff07e83c41d60e80387f83f41e20c104201e40d204c024810006a018ff07e83e01e20d4060826410807e03c81a40c2058026812408003500c7e83e00fc07c03c816009203500c5201fc0e106881f80d0058024801e900fe07083440fc06802c0140092005fe070837c0fc049023801ef210007e83841a009903a01a00c005802a814009204400a0022ac14e07f03f41c20df06b02c013207e03c81c40b0049020001ff81fa0e106081f80f204001c80d40592805401c409203801a80a400b4807f03f418207e03c81a00c005802a814009203500c5201fe0fd07c03c013008503c81800b005502480d40314807f83f41e009804281a00c00580248100031780a004001fa0fa07c037018008003e01e40d005802080e006a0300105202000ff06e035414009803401800b00500248062900ff07e835418209803401800b00500248062900ff07e83e01e009804201e40c005802a812408203500c4001fe0fd05002600e20400188063fc1fa0f0070835c13208504001f80f207103401800b005402480e00615607b83580f205e02c015c08c016b805202800fd07803841ac0d406882a410a08003881a00b0055028012408203801a80c000d4808003f41e00e106b035013209204502180e006803001600aa050024801e900ce066032012408a04301a00b004c024fc03381980c8054021410007903401600aa050024810406bfe0fd07803841ac0d406082a013208503c81c40d006002c015009204101aff83841ac0d406082d815009904281a00c005802a01400920380187f83f41e009904281c00c005400c7f83f41e00e106b830413208503c81a00c005802a012408203500c7f83f41c20cd06082f41400920450183f41d80d606082a410a0560167803580f207703800dffc1fa0e106b8304152099049022811006000c7e83b01820b0056829010a02ca404a01fe0fd070835c1820a804c82140d006002c01540a004902080d7841ae0c105b8264110018ff07e83c01c20d406002c015209904281f80f207703401800b00570248100072035ff07e83841aa0c004c82140c004000c6002dc15209904281c40800310146002dc15a0a904c821408002e0147083541700990428063fc1800b705802a411c071037813c081000708300132060024811c080007ba05c02d81600ae054828013c09c04c82140f203901a8063fc1fa0f007082800c0051024d202500ff07e83c01c20c1054026410a06803001600a004902000e006b4809403fc1fa0e106082a013208503401800b0055028012408003801a80c2500c105b02c415006801c00d40520089404001fe0fd06b030416c0a805001a00ac04001c00d4052008a403841ac0d4068824811408603401600aa05002480229010007e83841ac0a804c82140d006002c01540a00490147f83f41c20d7060826412408a03001025010007f83c01820a804c82140e006802000e0061fe0fd07082a013209204501f80f206002000e406a018,0x2800278326b7265325d6254c23fe238122ea225321a2214b20b41fcf1f5f1eee1e701e1a1d4e1c821c051ba11aef1a3d19a518bf181a178216c31652156d14fc13d512e21257119910a70fcf0f5f0e870e0a0da70d5e0cc70c640b7e0b280a1c099f092f08bf087607f9078806ca06670581048e04100344029201d3015600b10000) else (0xa403fc1fa0f106682a414409804201c00d0058028013009203500c0016f20ff07e83c41c00c1054826010007d03801a00c20580280134092018002ff83f41f00f1070030415209904201f40f206803081600a004902000e006a018a404001fe0f807883b019c0c105a02b015209c04c82100f206803081600a004902000d40500180040013fc1fa0f8078838015007e03c81840b005002480d40312807f83c41820a804c02100d003801a8060011fe0f106082c015e08e04380b804ffe0fd07883b81bc0d006783341880c1050024811808a03f01300817907e83c41c008003e81c40c205802801340952807e83c41820b6054029011e08703400e006a0290045202680fd07882a014408403e81d00e206802c014009203801a80a29c14807f83f41e20c105b02a014409904281f80fa07903801a00c205802801300920280047f83f41f00f106783041500a004301f80fa07903801a00c204902000e006e028006002000f4809a03fc1fa0f106082a013208704201f40e807003401600a004c024810007003501400625010007f83f419c0c105b02a0140068027010007002c0148023fc1fa0f807001f80f206902c012406a018,0xda40cbe0bcb0acc097e08cd083507c506ed065505a304ca03a3027d0156008a0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2576 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (7020+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7020 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7020 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7020 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7020 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7020 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7020 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7020 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7020 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7020 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7020 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7020 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7020 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7020 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7020 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7020 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7020 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7020 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7020 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7020 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7020 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7020 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7020 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7020 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7020 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7020 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7020 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7020 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7020 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7020 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7020 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7020 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7020 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7020 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<7020 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<7020 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<7020 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<7020 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<7020 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val)<7020 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val)<7020 ∧ rawSeed (2496+i.val)=rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 16, refAt (2560+i.val)<7020 ∧ rawSeed (2560+i.val)=rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2576) : refAt i<7020 ∧ rawSeed i=rootMask (refAt i) := by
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
      · by_cases he35_38 : i<2432
        · by_cases he35_36 : i<2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases he36_37 : i<2368
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
        · by_cases he38_39 : i<2496
          · have h := seedPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := seedPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7020, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2576) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7020, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2576
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfed007a803f41e4e0749039b8179c09a602d302498114c15920d950261c4a1c0e8103c9805f817dc0bba0f288157c36dc0d8501f580378191c0c8a066d033581a9c0d4a07210578839a4163a0c1f03488500427ca0717095f823240e0a00ad00fa84a34258a12f50157804bc154a0a6f022d40abe00de13e50a00807d40d22128d096284bd40c8a066d033581a9c0d4a07210578839a4163a064703b582ff4257e0705005681c5c11920525097484b9c25e202af03068131c09f204fd08d840abe00de13e50a00807d40d22128d095f81c14015a12c5097a819140cda066b035381a940e420af1073482c740c8e076b05fe84ba425e212e7038b845cc05a208b104648307c0a4a026906de830bc0252012703a081d3c022a03c9097681184086e0ac9053c836d411ca136080fac1a44257e0705005681c5c116206470353819b41d0609e9091584fdc002601f5091d80dd41e0e095f050a831a40e9e06f1013b8329c0046124080fac1a9c2456069109fb8004c257e0705038b823240986012f034881a9c245613f7038b82324257e070500098130c052209190160843ac0a4a02af00fa4130e015a06470322819b40cd606a7035281c8415e20e69058e8307c194e0aa5022dc1bc425e606da8157c1a9c2456069109fb8004c13d200ad038b822c40c8e06450336819ac0d4a07210578839a4163a0c1f013482464051602af013d809dc0e9e0e450817810ec05ba00070216827cc08c6045b03f38287c08ff0c550378407d6015a06470322819b40cd606a7035281c8415e20e69058e8307c0a4a026907218049c18620749007a803f40e6e08db02498114c098e03f702528217421e206db00cdc023c1ab9006f82928500427ca026901618505c118e006f0057802fc0fbe0287014d80a5c053a02a706f18282403c20c0500df807d401c60a7503dc81fdc0fe607e90640834b41dc608db06ab846ec159204c7023f846fc025204a5073c83d24283e0f8103768135c1c8a019b016e80afe1e760cbc80fac02bc118e026902fb817fc03ea0833041a820c4057e012703c1843fc21dd02bf8418820d410660525015f84694159213bc815fc124c09f211a880fac16ec0bfe05dd02fb802fc118e0c1b0292807d40f72078706be8326423ae1235093480e5c1162037507f2828bc11b60d5701dd8389c08fe0381072982124065605a1017f407d6118e0c1b0292804a4024e0f2708eb848d424d208b101ba83f9416de0a2f046d8124c21920e53016e8210c10920ac904d48479c1ec9006f89f280b0c280202bf06d2801bc0ed60da100fa80a740986060d088c836f4185e012908a381c440e2a06070433821dc228904c380fa80a9c053a02bf003781dac1b420da50a0b8231c27ca02c3029285004056a048302618355c228e070f03e18282203eb006f015f83694282e13e501618500404d20287005681bdc1dfe060d088c807d41e1a070f046d8124c21f6071300da8301403ca07c308a481c5422a2111b80e581c42223313e5030681dac1b420da506de830bc02520711038a8181c11aa04a3023084524222f0867020143bfe057e140109f2809a405860287005681bdc00de076b06d083694282e08c702928130c056a01f5078681c3c11b60493087d8131c15920713025381c44180a079d077f81f0c229207148786c07d427ca0269016185004051e02bf0143802b40dee04dd048c801bc0ed60da106d281a0c1aca141704638149403720a0900f281f0c0f561149038a8044c0396135100e781c441c23101509024130e0ed60da106d28231c05860525046f8120c19720e8b0262812940e2204ed03ce8458c22c2071503e184532056b0d650292836f4185e0711038a8128c159200858276846ba00df02bf06d281a0c282e0c1b09f280b0c2802026909988267409860297014e80a7c054e02a9076b8179c0c1a0c3100938180c0ef600f9007a81c4c0e1e0453046d8124c129202b50436802141e4e1071003781bda056b0da5015980ad4018a01df0366841dc1c210ed78463814940b5a08df02418355c098a070f024b8323e0372091783ca8187601ea014c82d6c36941aca08c70292804a4024e00f9007a81c4c0e1e08db02498355c098e0ac9023f839e40e22010d076b81c52098702bf04ce84cc41b4a068306b28505c118e0c1b09f280b0c0a4a1401013482464050e028f0059802b40dee09e7016d813741586032501958255c08fe101506cd80d4c1d42097f048b812ec09860523030e8323c03ea05ad00f081f0c0f62107107864323e2662076104ce83694025201110303827040e210917837b826740d0602db01b280e740dc609570998836941aca0269068981c440f46011100c7807d40b5a070f046d82904094e0c8f073c83bfc122e07150218810dc0e260ef180da830ae000a0ca082d6c4cc41b4a02c3050481f0c1de10111899881d84133a0da50341804a4024e01110086803e40596071503898219c1e0d02bf86b28505c118e13e5016181494280202690a0d820cc106a0831090f844540cee0685031381944222e1219058f82c141cd2075f015f80a1c051e00ad03408310407220e19026e822bc115204f101bd84464143e052108f581a2c223604a5071d8043c0f3a111d033f40afe10620d650419820d42432111703428487c053a02bf0306846f40252012706de830bc11aa04a306158180c0d1e0461053c8100c0c22086704328503c28220688815fc0a74052600c5097e81a2404520797015f816b41aa912fd83428231c0a4a049306ab82b24090611bc815fc0a9c053a0293015f8231c0a4a01b90114807941b8a02b702738508c11be0483065c81744098a0abf017d84bf2284708310419820d4243206850292846f4185e04a30564811a40d1e141d88798148a2837141b086cc02c4016600ad0869c436421a609508a0dc359405860269014380a5c053a141b08eb81e1c283a05e703068049c0c0600f9007a83c9c0d1a068900628114c11b604930a10c2efc0cf9141d88eb80a74283a141f83448507c23ad) (ReplayFast.packedGroup 2 0xaa5096281fcc1b9606db0168828a4002e085503bf839ec025104d38134802bc058a0287014980a440a4a02af04638134c11be060d0241832e41aae04c5025281cdc092e0495037881b6c0fd20a79800c82af209a700af013480b14050e029101578231c053a0297005f8191c0c8a066d033581a9c0d4a07210578839a4163a0c1f0292804a4024e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x865051f84d8c0be2136e8653c01bc0c8a066d033581a9c0d4a07210578839a4163a064709f2850040d2201f5026982ff424560269005780b14050e029d01488307c0d86) (ReplayFast.packedGroup 0 0x5f1858e8307c0d220dbd0617804a40e82074f025184bac258605ff03fb8171410ce))))
def a0 : List (Nat × Nat) := [(55,0xff07e83e01e20e003f01e40c2058028012406a018), (66,0x1fe0fd07883b81da0d706782880fc07d), (136,0x5201900c005c029812c08804201a00b00500278124080018), (205,0x12905a01f40e803801a80b4052014), (250,0xff07e83e01e20e003f01e40b0050024810006a018), (343,0x12807002a00d006002080e006a005), (346,0xa403fc1fa0f1064030016007e03e81c00d00580280124080007), (351,0x16007f83d81ae0d5063025810006102c01580a0020), (484,0x5202680fd06081f40e806802c014009204101c00d4010005), (557,0xff07e8380160099030010005c02c), (575,0x10007f83801820bc050018008002e), (609,0x1c00d60670180092047), (617,0x7f83f41f00f107002640fa07903401800b0050024810406a005), (726,0xa403fc1fa0f1064030015209904381c00d00580280124080005), (760,0xb241480a003fc1fa0f107003401900b0054828812408a04282000fc07d03401800b0050024810407803800c0048014007), (782,0x14c06601b00b80500268124018005), (1163,0xa603300d805c0280134092005), (1340,0x12c05601b009a04101a80c005a005), (1557,0x15406a01d00b805802a812406a005), (1607,0x14c06601f40d80610280134092005), (1619,0xff07e83e01e20e005401f80f2058028012406a018), (1800,0x4001fe0fd07b03c41d20de06782a414407e), (1899,0x29814807f83f41e20c0054826410e07d03801a00c20580280124080005), (1912,0x2a80d403e81d00c205802a812406a005), (2153,0x7f83f41e20c105c02a410804001b00d4050018), (2156,0x3fc1fa0f106082a410807902000e406a018), (2187,0x3b81bc0d0067831814204e), (2189,0x19c0c0030817c0ae040), (2430,0x14807f83f41e20cd054826010a0700340160092018), (2574,0x4001fe0fd07d03c41dc0ed06f035c14407e), (2575,0xa403fc1fa0f1054828813008403801a00b0050026012406a018), (2576,0xec06e034019a0c404c0130058018)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4dd0620813c406f6038103e18147c146e067d022f8018e128e0bba8025c500427ca02690037836ac0112122101f282ab4050e0ba7002581b34117e13e50a00801bc1b56008901f2809a424420aad014382e9c015a06f7048c81c64273e028f026e8012c0d9a02f5066c81b8c00f2025f012d809940ed60da103cd802cc1836115b018680c3c10aa0d65048e8332c19d6071300da8301403ca07c30273818240b92048100308018c1cde023b02f58146a00f306cd042a81c64049e1349083682d840442071108e481c3c227204f1027b80e242381004b8a0084f9404d2006f06d580224244203e5055680a1c015a0ba7037b81c6417760265012f8012c26d605d103898139c0f860c048025c500400de13e506d58022407ca0269091082ab4050e0ba7038c82eec04be0259013280af4044600c5048c802b40dee139f03b5836840cba063701478012c0e1e007903e1821dc03be0c0500df81c4c05a210fb080e813e423620d950401c30bc0e29007989f2836ac0e320bbb012f8096404ca0263011180314015a06f701348139c141a114b038a81c4c036a0c0500f281ec4032a0049003c8061209cf076b06d0836f4185e1157038a4012e03720a0903cb80794056e07dd03ec8012c09ce08170417820ac10060a9085d3c02cc0a5208c504588409413fe099106f882e3c0706039509ca42ab61b5602a7015482ab40d26068305dd823140cfa02f501c084ea4139e0b6103448093c155f07bd050442ab6055202a7014e81dac1b5603b5038c83684177606cd09b5821540e260c65012782d84044211c9038781404212e1367008784142076b08350419814a4118a0375045884094076a0df105c7803240702038301bf813fc072a0a97089a82eec227606c90127841b4044206d5036982a1e10ae113881f2c4f9400de0dab0a00802242442026901f2802c4016600ad033d81adc1c5606c508b4844b40d6a08b1029481acc2246132101c884d7c23021107027881b040d62051f05dd824ae04f20aae81f2c4f9400de0dab0a008022424420269014380a44055208f501f281a4c0cf60bbb03fa82ab40cfa024f000b845fa11eb0269014380aa4053a029103b581c640d6e0d0b06d082eec155a0a290127824ac0efe06cd000b82d84044206e30094822dc10aa034303878235c088b050105ee40f96280213e50134801bc1b560287015480a44011212210294822c402220bbb01f282304117606b1036484e341c96112b099040f962802006f09f2836ac04d2028701548022424420291008882eec116205290153820d41066076b06b28409407ca07f505568093c002e0b61015884ea403be12330365818b40cae0db305d382ff40706112881f2c14a4204a1401003784f941b560269014380aa401121221014880444177608b10418820d4106606b108b4844b421ae085501c081acc076e112103f581af4223e024f04cb82d84044202b3889c81aea022308b1029481b14207a13828044c01bc280213e5004480acc016200b30056804440d0610df04a84044627ca1401003780224056600ad0059802c41836045d06d284cc4133a06f704f381d8405b610e704ce80b6c26620761060d836ac064a032b047a84394059608670431841c417be0711038980f94088a011100da803e42659045d829482314204a11de8159c36ac04d20287014b80a74054e02a9022e81a4c0d06095108eb82eec0a5208c501598093c1c1e07eb09e3819fc10ce10628159c1a0c0cfa03810462809a416c202b101598088403be068903e182174139e0a87017c832d40106068d06188329e08a610b8822ec09a41b560287015480a9c053a0c1b020281c641b4a133104ce82eec0d9a045d03de837141412107b015881c3c1c1e1153083b411761b560269014380aa40e320bbb03668267426620da5015380a74049e025105b080ac40442107700ef81f0c20dd0405815480a4418360529046280dd41162099106f8827fc171e0fe501c080e0c072a0bcd05dd844ec0d92062f04cd8093c2692106d044d808840daa045d03698218c204e08cf020242f36116208c501ba826440702052906f88409423ba09ed038381bcc0dba0787082e82a560fce0d4e8044c01bc280213e50044811a6016200b3005681adc21ba09528044c36ac04d202870148802240d26067b08eb81fd4127100898134836ac050e029102d3814a4262210c5041d835941072046907338177c055208b100448134c0f8a08c1045d82eec0d621233049c84c8405b6103701b580e0c1ef505a7838c81adc27ae13308044c36ac04d2028709888431408d202a9015380a74052e02910294822c4204a04d305dd81d3c0fea0a290127809442692093904138169c0562022109348079411ae060900448500c0b37086305f5402260fea024f015982ab4002a09390527822c40a5205df03b68427420da01cb09c583914205e02dd02cd829a4011206e103188414a0e9f0bbb0294820ec1aca0839073381ac407020c550359841b40fd606bd01278218c179904d388ee840fc0d890469815480a9c053a13110094817c40e9e04d30458821e40f8a08690460807d4049e134905dd80ac4152a01e5036a811a424e9074f898881a4c0cf611d703fa8391a0be31311035b84cc41a160e468269c4c44053a0127009480aa4054e02910294822c4204a01f505dd812740fea024f09a48391c05620221093482a5403ca140302348218c119e1274824ec22c40a52083b041c8359423b206b1007c803d40ef60381035f81aec1b9203b704e783e8408a6049d01ca80c04190604d10286407d60522131108ee81b14207a0e468037c500427ca006f03dd81efc101a124b046382324118606c3038b81b6c016202c5076f401be0a4a140109f2809a400de06910322819ac0d4a07210323819b40d4e0af1073482c74183e01f5005780b14017e0287014d80a7409a6122b05fe84ba4194e08c702f881834090612eb026281d0409f204fd096084d920be308c709748191c0c8a066d033581a9c0d4a07210578839a40be1) (ReplayFast.packedGroup 3 0xe5836d80ac401c600e5045f81f0c01aa0705016d80db420e202ef03a48001c194100d5806880354135a06f08186c02fc015e0dab013481f7c1bc602b10547847740f0e03c906828038a057b00af06d584c6c151e02b106f181a9c055e122a8025c4f9400de0dab0a00809a41aca004b0348819140cd606a503908191c0cda0af103aa81c5c1cd20529045882c74183e02bd03b584db417fa136909af81b0c0e0a00b103fa80bd6004a0a28815ec1a441aca122b099184fdc0477091903fa8022605220dc28025c4f9400de0dab0a00809a401120833041a8488407ca0aad014380a3c015a004b034981a0c0d020529046280e441c32))
def a1 : List (Nat × Nat) := [(37,0x7f83f41f00e003f01e40b0050024810006a018), (49,0x78038010007d03881a00c205e02c014005a020), (55,0x3fc1fa0f807883800fc07902c012406a018), (60,0x2e00ff07e83d81e00c005b82a410a08003f01f40d005002000c005e02c), (68,0xbc82a00f206801a80c0052005), (106,0xee07002c0152087030010407e037), (114,0x1540a003f41dc0e006002a413208804382000fa07403681800b004902080f007003501800b0030005), (136,0x2500ff07e83c01820a804c82140e006802000e006a008), (250,0x17907f83f41e00c806082a014008403801a00b00500248100070035), (285,0x3e015008003e81e40e206802c00d4052005), (345,0x7e83b01b60cf0540230098028), (350,0x5c02c012807e83c01c00a804201f40f206802c0140082035), (378,0xf805402000f2074034016007003701800a4010007), (390,0x2e01600a405002680fd078038010807d03c81a00c20580280124082035), (474,0x17007f83f41e00c1054826410a08003e81e40d005002000d4030008), (514,0xbc83fc1fa0f006082a413208404001f40d0050024810006a018), (546,0xfd076034019a0c905e82140fa04c), (558,0x3fc1fa0f807803041700a904c82100fc068030816009204001b00d4050018), (564,0xfd05402100fc07902000e406a018), (590,0xff07e83041600a804c821c1080490228100058028), (617,0x4a01fe0fd07803041500a004201e40e006802000e006a008), (627,0xa403f41f00f0064030016e0a004281f80f206803081600a004902000d4030008), (717,0x3b81bc0d0067832410e04e), (723,0x12807803001500840248100070035), (760,0x17907e83c01900c005402100d00580280124080038), (935,0x17007f83f41e00c906082c01500a004382000fa0710340140080028), (1025,0x2900d606403000d00580280124080007), (1146,0xfd07c03c01800a804282000fa07903401600a004902000e006a008), (1173,0x17107c03dc10007903a01a00b0057), (1347,0x3f41d80db067833410a04c), (1354,0x9401a006e03501780b4052008), (1367,0xb0038010007d030816009a031), (1491,0x3fc1fa0c1054826410a07902000e406a018), (1510,0x2500ff07e83c01820a904c82100e0068024810006a018), (1619,0x3f41d80d5066832411804c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76b04708149c04d208b3070384a2409ee0da1038984b4419220441096c413de11c2052709448381c016208c90812813dc058207f5048c84edc0522029d09c7413de106a08b3041984b240882052704648409411c212890058820c407ca02b5096884b1c25960e4906ba843ba056b08c9029382b6409fa0ac880edc012c11c2052709f28084c0422020b00878231c098a04fd052c84bec251212908087c49fc251e067a8042c01bc106208350419835940096052709f2809a40586060b03108043c03b608c7015a81a140d061219045a831040d0200ad014380a74237a0c2f025182b24010a068e815ac076c118e010f09f28012c0c42060b0161801bc243e076b0459844541b421147015a8380c06da018f014e81c5427361151038881e74229a114e80edc043c27ca004b031080b0c00de0831041a820cc1aca01db033d81a0c243200b1048c822d407ca029101ffc392c0cfd01db80878012c27ca060b0161801bc243e076b04598076c0d6e0da108a3824642292029d04014076e009608b3008784f940c42060b0161801bc243e08e10293809a411921025088580a1c0522029d01508076c07ca1233068984b2a07cb08c90252836cc09fe11d280edc2324204a121f04188359422d210d708d585024280e0d1308bc4043e27ca004b0310801bc11c20527010980f94118e04c5027f8043c0d0612fb045a83142021f021309f28012c0c4208e10293801bc07ca08c702628125c198204a1030f82a1418c60e8b060d80844243e076b088a845741b420711036681b8c0f6207ab03de8076c255e010f0062805840b460dfe81f2c084404260621090f823840a4e10d1033d81adc0bd208b30464845f4098a117b027e810e41a69006f86b28012c11c2052709f2809a400de03e501ff8306c118e04f7032981a0c23ae08b5062081e1c2472068100598146c1506029d028684f2c0c1a0c3f03464146e0d0608b503148194c0a4e12ba8286c475c0546029d09e58507c0d1a00f5027dc07041efd04f784638306c11c20527045984a2415b6098b091d836940cbe133104ce81c4c000a00f9099b84cf4024e079903ca81e4c031e087b038784d2c0d9a0ee3042f80fdc1b1a04f1874380d0a07ff03e500378012c27ca02690988811a407fe065303148189c0ca2068308eb85054163e01890148804bc160a028709e58335c055a0c2a81ffc4c441aca08e10293809a411660e07094484c3c119210eb081280ffc0582060d014380a44052e029d098a8430c281601210094820e42716010d098682b5c280503ff82938238425120e07098782324204a1237045982b6c04d203ff01458466409260d2105e18474c15920441028c84c7c246203b681ffc232411c208b3056d84c440a4e0269014880a5c053a10c30a02848c4154a0fc901db83b8c249d03e58037835940096052709f2809a40586060b031080f9407fe068308eb822d4188207870340802b4050e029d0093803d4283d03ff84638170c1836062103058359411c208b3071380ffc016600ad07f28434c0dee0e53099880b6c20e205ad017781c4c031e059d00da803e4136903ff82e182384118e08b307138306c0c4205e50161835940a4e026901438143406ea1025027b8384c21a6095f06348285413fe0fe503c3813ec0a0204f101c1813fc1f7a099708e983a941556115f028b810f4103e0edb08ed8133401e60601047280ffc1df9050d814f80a7426620ed704ce413de04d202c3014380a740c160127014b822cc118e05c30310817940a4e037507098257c01920383027f83c9c1592141881f2c4f940586006f013484c4408d2028701f280a44282a068281f2c4c4427ca004b0310817940c1602c30037823840a4e0269014380a44052e029d08618049c024203e5035b81b341dde08c30222c3424148103e589888430c107213150459823840a4e08c9081284c34093a03e5024a8318c14820381048080edc090e051104788143207cb08c9098881b2c21e20f9902528474a02431311009380314154a0f270926401be009608e1029384f940426020b003780f94118e04c50660813fc09fa01210341822d4076e02fb828c811ca024308c700908082c04260a85063183a2c0a4e0fdb0470822cc1c0e1289017d811cc0e2a0713099881c3c0d9a0711037181164000a00f903ca800640f460e9c81f2c082c0422021304708149c04d2124d033d818ac0caa06b7093f822cc262e08c909f48070401f20f910262401be088a004b003780f94118e01208222c0844016600ad086a404860416021307458149c1fb607af03d484754024a0121095c40f960426020b0025823840a4e006f046381314092e0c63074583f6c040e0201010884f9407ca068304a88475c1ea60689033e81a2c0fca01b903ca803d41e9a0e1e81f2c082c0426004b046382a1418c60e8b029383f6c183613e502f280b0c04220d650470822cc1c4e125d017d83b3c1d9a10d4817dc489c27d1006f802584f940c16020b01088084c11c2052709888493412a6067b0315819540d6e08c909f483f6c098a0c630986806e401ea13e70248813e40d6213ef030c810f41c9a059d02104012e00de004b0072c2034101e07548025c4f9400de0dab0a00809a4009600af014380a6c05460291014980a5c053a02a70154803940ed60833041a806bc0d220645033581a940eaa0c3703fb82eec151e0b1d036d82d8404420b8d060f82ff40e6e02fb09b5847240e920501084b84d9c021e030f846781d0205f70737032281dac10660835033581a94186e0b1d05fe8307c0db60287014e80a440d860a29072582f4c0efe06f10094822dc11ae044501a1406be106a0833041b802fc015e0dab03ef8378c180a01e10504806bc037a02b10547819240cde06a90391832cc0d26112503a581ce4163e075f074181e0c05a20e31018784dac05f61183036e82914193207ff01c4c1f541d11030f83628005c1b9500e5805f802bc1b560269015e8306c061a0691035381d5413d2122b03fb82eec151e078701e484d2401c9) (ReplayFast.packedGroup 3 0x76e19120e9f035e8056e092e010f82518302a010b02110109802bc0a4e0ed307fa401be009608e1029384f9400de0833041a8487c010a01db00878306c118e015b034184b8c25ee08b50620848e40d1a0681005984b840a360d5880adc043c118e0c1b00378021403b6121f041a820cc0ed60d650025823840a4e13e50134822cc1c0e1289094984b6c15b612df031b819740e2a1397058f84df4053a015b099d813dc252a02c1030681714177202870052818940dee1151038881e7426a21015025d814840732039d0889843b4235904f7824b81254092606cd0387807041bf9010f80378021403b6121f002584f94021e04f7097b84b940d1904f78058820d41066))
def a2 : List (Nat × Nat) := [(37,0x1fe0fd07c03800fc07902c012406a018), (55,0x7f83f41f00f103f01e40b0050024810006a018), (66,0xff07e83c41c20c005802a010007e03c81c00d204902080d4040008), (114,0x7803800a2049), (135,0x4001fe0f107603a019e070), (144,0xa404d02500c805a02a010807d03a01a00b005002480e006a02d), (173,0x8003fc1fa0f1074033c0e006d), (215,0xb8058029014009604a01fa0f007002140fa07903401840b0050024810406a018), (237,0x5042000ff07e83c41d00c005602a0100070024810407003501800bc05a0280100030010005), (346,0xff07e83c41c20cf06081f40e0060), (381,0x10007f83bc1c20dc06802fc140060), (391,0xe006883340c004e), (452,0xddc57d051017c0b404201f80e804401c), (498,0x1fe0fd07883841820af05001f40e0040), (511,0x12805702a013006801c00a4030007), (546,0x3fc1fa0f106803001600ad05401f80e0031), (632,0x3b01a80c806282f01600ad054823008802c), (637,0x2a80d403e81d00b0055026811006a005)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b3046380b1404d200af014380a7411c2052702d48120c088204c5027e811ba0b5308e1029384a241c0e012902d4816b621de011303a3416a611c2052709448381c0b460493095b84aaa0b470a630418820d41066137509b9845da03cf00f709f2801bc058a0269005780494050e029d014880a6c010a00bf00f3819ec0f1207f30972846340d1a00e303e184be203cf00f709f2801bc058a0269005780494050e029d014880214009608e10293822cc1c0e1289009981e240fe60aa505148079c0bee04410648811bc09fa050108d98499c25ae12cc80f3c049c0252077f0966843ba02671387035f403de27ca006f0162809a4015e0125014380a44010a004b007b81f14118e0133033d8370c23ad013389f28012c00de00850092803dc118e1311045e8230c1192086f043481f1410e602c50134802bc050e029d0148823840a4e128900988370c154a1235093683b8c24ca00fb05e5849a201ef02c50134802bc050e029d014b802fc11c205270099803dc0cf211d703c380f240b46141f00f3803d40b7e012682d1c1e1c0bce060d07944079e23ae0787033c8306c283e00f500938177c090611b502628007c12fd00f7809980b1404d200af014380a74052e029b005f823840a4e08b3070384a2415b601e702dd81e240fe605b302e2816fc213a00e30093804a40f620f2702de848d414c600f709348124c089a0c13056483ccc1526127b06a14079e183608e104598262c15b6052709448381c017e02c50057809a403ce05ff02f3818340a1a012700948180c1e4e0607091a8298c24d2049302268348407ee0c13056b811bc15260d93043283d94255a0d430308849cc2535051b824f8132a03cf08e1029384a241c0e08b3005f80b14015e01c102868079c0a3604fd056b811bc08821342828dc24f41592048309a1414360f6e07b900714079e11c205270944848d4116601e70249813f424d204f78928811ba03cf08e1029384a24246a0c1b04598262c15b60e0708e9824f41592049f02418049c02520a63007d803dc1a8612690799820f4089a0d2101fb8304c08de0a93022c821941cb205e1093c40706183608e104598262c15b6052702ee80dd416de0fe50729848c40776038f01ca8265c16ee1253023980cac0a3205a104bf8474a026702c50134802bc050e02910099819ec201a11d68099c4c44058a0269005780a1c053a029104708149c11660e070944804c40fe60dc30552848d4026605ff03068499c02520a630301849a4089a0c13056b83d92026708e1029384a24058a0269005780a1c0522013103f98370c246a131105528381c116602a1014e80a6c017e013300718499c0f5600fb0079849a41dc60d2106098474c1592045907b2830f40da90133898882a940bee02b50093804a414c605f507b28350c18260fc88098c4a242622124d035f8001401f212428092c021400de004b0470808440416012500f381f1410d2086f04638230c117a127f033d807040d7e129d094f8063c02ea0133009884a8203cf01250105808440426008500378012c11c2052709f2833041d1604c505428128409da04fd052c80704183612fb045984a2408e605150958821ec107e01db095984aaa03b7083704188332c065203190957845ba0383127f0952819ea024b020b00258149c042613eb0042801bc11c213e500ed8306c118e0fdb02628318c09220497027e8079c024a11d70344819f4250200f503ca8006402a2015709fd4049611c2021104638084c1a5e020b076c8207c0a4e04c5027e8125c09220cc1025382a1418c60e8b07ed8081c040200bf0162802bc04d208b3070384a241316125d0237811cc088204590286807040f5e07b703c38049409ee0f1d091a805641ac5050d83b6823840a4e128907038084c041608c702628125c09220cc1025382a1418c60e8b07ed8081c040202110057804d4053a01750098828fc051a10a108cc8428c241a126308b5849bc04ee065a80e0c1db403821263079081cc416f6073480e0c49a4246a00f300e0804ac100a12a907c083d941a1e113703cb826fc1f6d01e781098082c11c20527046381314092e049106608129c150a0c63074583f6c04220c1b069784fac116a098b092e811cc1076045509a381a3c23ae0f53034481a2c25020795007a81e8c021a125e80edc0844010a13e50037802fc058a00af0025809a42622124d034b849fc0cf61259035f8381c11860005007c81b040d620793000c84c9c1a060b2305908177c051a0dfb00c14021627ca006f005f80b14015e004b0293809a40fbe060b02f2818840bfa0085014380a6c052e029d01538038c147e0a7503dc81f140fe607e906c1817bc024e012908cd83c9c03b6050d080a8146c1dc604b500dc8147408b201e6828dc1fa40fe607b908db846fa0a1b11ab068981ac203b707e903f981f140f72062103ef823840a4e11d70926838ac073201db030a8218c09460d13080f40e660f8a0d6f07a44076e11c209b302f28149c1f02061b0768402160096006f09f2817f40c4207df005f80b14015e08e10293809a40426021100ed820dc10620085060d8231c19820e8b026282a14094204ed01cc820fc09ee029b01468188c2562087b0459822ac25f504f781628038c14ea07e909f940e661996032902d480c62010b02110109817f40c42060b03ef802fc058a00af09fe845a4026a01f303c18467c0f8a008480edc08440426004b003784f940bfa00af02938076c0ca606290313819440cf6095108eb82c7c118e0787058283f6c1dd60c5e80edc08440426004b003784f940bfa062103ef802fc058a00af04708149c1a6608b307158076c118e0fdb07458131418c60a8504c5849741e3a01b901cc81ebc0f72012508f78038a073300af09f280b14009605fd01098188411c2052706998076c118e04c503ef808441c560fdb0542822cc13160e8b0631849741e3a05e5077483bea03b702110109817f40c4207df005f80b14015e052709888476427fa008503e28230c117a06b1035981e4c03b5) (ReplayFast.packedGroup 3 0x10b018d00f980a6c051a0085083884fd421510085877881d2a00df004b09f2809a400de00af016280214024a0287014980a7401ee01e7060d8231c0b5201150306817dc0bbe0483097e8318c0d12067d09fd816fc257901158418820dc10660835090c81e0c0d0a08e10094846f41b7a011502518115c08060867097c834840d1a0a630344416a6118e0835041980b1404d200af014380a74053600bf04708149c1c0e128902d9816a40b7e05ac82d9c22cc15b6052703db81ee40a1a00e701ba80e5c07760501052c8287a0b5308e1029384a241c0e02c50134802bc050e029d02d4818340b5b012902d6820c4106a083304708298c0b460493095b839220b53))
def a3 : List (Nat × Nat) := [(55,0x3fc1fa0f807881f80f2058028012406a018), (66,0xa405042680ff07e83e01e00a9050026410e08003e81e40e807003481840b004902080f00700350100060010005), (146,0x7f83f41f00f103f01e40d2058028012406a018), (152,0xbc84001fa0e106802a013208403a01a00c0058028012406a028), (153,0x5202000fd07083581a80a804c82140d006002c0140092028), (224,0x7f83f41e20e106082c015209904201f40e006002080d4050018), (237,0x1d00e605802b81520a40440214050007), (460,0x2000ff07e83c41a0086042010406202c), (635,0x29010007083701a00a004c81a00c005802a8134092008), (646,0x50018008002080f0070009), (653,0x8003fc1e20ec07583a01a00b0), (721,0x5201fa0ec07083581a80d006402140d005802a8140092008), (729,0x14007f83f41c20d005802a413209204502000fa06002080f0070009)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x129005682b5c17020fdc8079c4f940096006f000680214019e02c104598149c04d20469014380a44055210c5098a82eec107200f3007b84a2415b601310918840b41b860c5509908093c246a12330110803ec18260f208079c4e141166012700968110411ba0c4309bb823041ec900cf84598149c0c96067108ee81c640f0e05c909c28049c025a0751022080434188607428042c003400de004b09f2809a4042602110105840840d56064b0324819bc0d5207230659819c40d260b1f03af822cc1cd20b1d060f80214015e02c5005f81154224a135509da8048c026a018f014e80a3402560d050079828fc01c607ab03eb81f6c040207510089809dc0e0e1351045c81bcc019e0e8900c3c05dc036201868100c1a4c26aa052709a682e02025711250325819240ce2066f035581aa40e460cb303af839a4163a0c1f0349822cc195a13ab052380dd40ea203250089809dc0e0e135101838471a0247004b003780034010a00af022a8048c0416112503498149c27ca05d10079804aa0247020b0325819240ce2066f035581aa40e460cb303af839a4163a0c1f0349822cc0426052700918110411ba0de709a78047e089e046e8079c01bc010a0d05010581a4c001a045509da84494106213e5005f80b14015e064b0324819c40cde06ab035481c8c1966075f073482c74183e0b1f056f8012c11660cad08108081c0402021101098149c04d2011f007d803cc0e72044d046c8348410ae0c1301fe82b5c14b20b8101fb82b6c08b206dd03a181d440932048d03ce839c41cb2013d09ab81c1c06da1359045c81bcc26b6135d0626404ae0c9606490338819bc0d5606a90391832cc0ebe0e69058e8307c1c02012b03a18044c11a6131303a8417460416069309da844941062064b0324819c40cde06ab035481c8c1966075f073482c74183e08b30656840840422052702fb84eac148e037503a8832340226083f0420804ac01e6073902268236427620a5b056b82b6c1c660ba901dd4115627ca006f0042802fc058a00af01058192c0c920671033781aac0d520723065981d7c1cd20b1d060f81a4c2042000d00258149c04d211dd04f680c8c0b9205a900e2804ac026a029d051f80a3421420707013b809ec01a20751037981154170204ef067b407160d2608b30293809a4088208dd06f382f7c08de128903a881c1c038a074b013b800141be905a98293847740b9209ed0057822cc0b52028d014d80a8c147e0dad02e884c4c2512075103a580434000a074300c08114608a20ad682e8c47740ec209ed0656821ac11a60dd3085681d0a0b9300f9007a816f60e960deb039c416a623ba076104f6832b419be0475013b804340e0e0743016d80c2c1381047583a8810e408aa02dd0216c136c085903238105827b423ba06930459832b40ce2102101088084c148e037509a280c940646073904228212411b20ef28042c082c0d26102109fc84caa001b006f00258149c27ca02c3030580034086a00850910811d40d260683045a84f1c0b5a029d01548049c0c0205a882d6c1a0c04d20287048c802b41ece067a82d4c1a4c1776024f033e8088409cf0c130344411d627ca004b003780034086a00850161809a408ea029d012f80a1c1232028f0059802b40c4604e705d381c640dee0bbb09cf81b3400f2139c8273c1b140d6e0bbb070981ac208eb004b045984f940586006f0006810d4010a12210305811d4016200ad02d482e9c09ce06f682d4c213c0d6e1169035a830bc093b13a50360411d627ca004b00068182c0586006f021a80214244201270300822cc0ed60527013480a1c0552049d01da81c6409ce0da105dd84554185e06cd038881c5426d608d3022b810e40e260475051284dea093b0269014380aa4052201290459820c4106a0833047a804441776049d0816828a4049e077f05b0808841c92059d82268236417b5049d84598213c106a08330293845a4235606b106178234c08ae085501c0823040d820c0701db810e4071e045d85bb811d2086b02c30134802bc017e07df02fe80a1c03eb0d05056040216001a004b09f28182c0586006f0134802140d0611d703c3807d4024e029d014382464016602d180568438203eb0693030081ddc0ef600f503448304c0cfa01e7806280486044610648042c003427ca02c300378012c04d208b300428063c053a0287048c802cc015a04690715811740dee133104ce80b6c20e202ef03898167418b900858025822cc001a13e5030580b0c00de026900428170c024202870059802b408ba06f706d284cc4133a107100eac049c031b00f90389404860c1602a9020281c641b4a133105dd8049c01ea06cd0300804561826070e8042c012c1166000d09f2817940c1602c300378149c04d2131102348049c02520287030080a44052e02a90862817c4024201f50042810f408961037007b811d408ae045507e384e2c021a1402807bc22cc10f208d9024e83f24205a091e8042c049c1166052707b583c84089a08d9060981ac40dae102d06d180fdc10de1025081540036009613e5030580b0c00de05270105840840ce20693060d822cc010a0831089284fe4015e00bf03ef817f41a0a00e3009a803dc022a043d022580b44125e02ed023a81c1c001a045509a9404560096006f09f280b0c0c16020b081081a4c1836008509fc802bc0fbe05fd005f8341401c60135007b809a40536028d0311807cc031a11250325819240ce2066f035581aa40e460cb303af839a4163a0c1f03a5806d4238a0e0b00ea804540c0200f3094b81ce2022b074b00da8192c0c920671033781aac0d520723065981d7c1cd20b1d060f8182c0256018703028044c0c2e0751021c810d201ef11250325819240ce2066f035581aa40e460cb303af839a4163a0c1f046c8234c0e72074303ce83804233a00f3067d81b72010b020b0325819240ce2066f035581aa40e460cb303af839a4163a0c1f002581a4c1166102109f280b0c04d211dd04f684cac015e00bf03ef817f41a0a00e30077804d40109) (ReplayFast.packedGroup 3 0x9ac04a40bea012b860983d9201e7078701e44033e009608b300428003400de13e5013483594019e02c10079836940c72065f0998826741d06010d009580a1c016600ad037b80b6c20e2094b00ea404ae26620da5006780b04054602a905dd81b34022601238093803f401ea01148089c22cc0a4e0441046e84a2408de133509a54043627ca026902348289c0b4d00f389f28012c00de000d00428033c05820d6504598149c04d200f303c581e1c26220375046283104080a0fe505c78264413fe028701ca80e0c015a0635007bc18cc0cb6111105e7403ce27ca004b003780034010a00cf0160822cc0a4e026900798306c06ea08c50620810141fca0991099980a1c0a02))
def a4 : List (Nat × Nat) := [(6,0x3fc1fa0f803f01e40c2058028012406a018), (66,0x3fc1fa0f803f01e40d2058028012406a018), (103,0x2900ff07e83e013208403f01e40b0050024810006a018), (121,0x29013407e83040fa07403401600a004902080e006a005), (123,0x1740b60510278138092045021006c004), (134,0x3f41f00f006002a010808003f01e40d0058024810006a018), (137,0xaa03fc1fa0f807803841920a904c821010007903401800b004902000d4030005), (138,0x3f41c20c406002b4098040), (143,0x8003f41c20d8068028013a060), (144,0x3c015808003e81c40d005001e00b404800c), (145,0x14807e83841900c005681a00b00500248100010005), (149,0x1fa0e106b033819a0c4026012408e02c), (154,0x2900fd070835819c0cd06403040fa06802c01400980490228104058008), (195,0x15406a01f40e805b02c015c0aa044), (198,0x1a80c00248114080005), (226,0x3fc1fa0f807803841920a904382000fa07903801800b004401c00d4030005), (234,0x5201a80c806001a00b00500248100010005), (243,0x3c015808003e81c40d005001a80b404800c), (250,0xbc83c018008002080f0070020), (360,0xfd07c03c01820b804201f80f206102c012408003901a80a0030008), (401,0x7c03c01c20c104201e40d2058024810406a018), (534,0x7f83781b00d706302580ee056), (538,0x3f41f00f007081f40f20680308160082035), (552,0x8003fc1fa0e106782800c005d), (558,0x4001fa0e106f03601a00ba050027812408a), (570,0xff078038418c09904381dc0e0056), (590,0xe106082dc1500990440158050018), (627,0x3f41c20c40568260098018), (718,0x3f41d80e1066831010a04c), (724,0x7f83f41f00f0070830015209904202000f207403801800b00490238104078035), (726,0x2f010007f83e014009804001f40f206802c010006a018), (734,0x8003c01c209903801800a804c), (740,0x1000780384132070030012408a005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75f073482c74183e0695088a81c6a00df000d010881b1c042613e503ab80b0c15de0dc103af819d40c9e064d033982c7c0e4a06ad035781a5404d20b6b08f08012c0e3600af005f81f7c00f210a70384801bc051a029b01538038c147e0cdd06f18339c01a601bd0744401be001a0695010881b1c04260b6b0853803ec00de086d09f281d5c058611e1002581c6c0fbe08770067813cc09ea073b01fb81c24015e020b03ac8231c0c9e064d033a819cc0d5e06ad039282bbc1b82075f073482c74183e0e83013b809ec0ea60ec3016e810dc12b602eb042682e2a01f7000d03ab8012c0e3600af05b58082c0eb2021103638231c042613e501618193c0c9a0675033981abc0d5a07250577837040ebe0e69058e8307c0d2a0ec9075f4033e0e3600af010581d64042206c704638084c1fb604c5039d81e541d79006f800681a54042206c7010982dac214e070903ab8012c0e3607df09f2802fc015e020b03ac8231c0586064f0326819d40ce606af035681c9415de0dc103af839a4163a0c1f0134801bc0e760f1d046d81324019e0277076580a340e8a029b02548038c0fd206f48067c00340eae004b038d802bc16d6020b03ac808440d8e08c7010984f940586064f0326819d40ce606af035681c9415de0dc103af839a4163a0c1f034a81d4c1d860f06803cc1d5c15de07250356819cc0c9a074d00da836fc1eb1006f800681d5c0096071b005782dac04160759010881b1c118e021309f280b0c0c9e064d033a819cc0d5e06ad039282bbc1b82075f073482c74183e0695080583b0c06da0ec88025c2dac04160759010881b1c118e064f0326819d40ce606af035681c9415de0dc103af839a4163a0c1f034a814b41162037507ed8402c0e75000d89f28012c001a07c704068203c1012080b003781a4c0d16068902518115c09260d21043a8474a00df006f040582024101a052704598033c00f200fb03888354c0e1d00fb8406822cc2726080f01f280ad4258e12288067c20341166139304048203c0f8207bf03dd8149c04d200af0162802fc050e029b01488039c01c60397046480ad42452064103338124c276211d301dd8129406d60375037581bfc16e212a2803cc20341166139303e38149c25121313003782024101e07bb003c848ec07ca0ab3015a84a8c0dd606ff039f8021604ee0d4c803cc20340f8e1245046384c3a00df080b04078149c00de0875045981a4c1fb606888037c08440426080f04068149c272612a3046383f6c1d1612288006c012c0a4e13e50134801bc001a0085003c81a4c05820129006784f4427a600af005f81fdc01f50129834980b0404d2029d012f80a1c177600af0059819f4021b0e1303414033e23ae069301608149c04d200cf0057802fc0fee13c9007dc0a1c0d1a029b022584f2c279a00f983e18038a019f069301608149c04d20683045a84f2c0b5a13c7034680a8c0552024f0002803e405620180803cc0214001a006f00258149c27ca026904598033c00f200af0162802fc050e029b014880a740552010d068281434147e00fb054782eec16c202210094804bc026a0441046e811bc0a02044d0096404d61062083504198049c026a01b182268236410ae0cbe809ac315c1c91012f829384c4c170208d90280804b6239206d28094c0b14015e0269014380aa4151e022105b084d24054a029d0418820d4106608b30293804b4025e01290220823740bd604710944811bc08b2013302778113414520521072481cd40efa13c28097c20c4106a083304598149c026a044b06f582b5c025d0135814380a74106208350419804cc1452077f0724843bc089a08d909b3404b6015e08b30293810e41bce131309e282fbc11b213ba807dc22cc0a4e112509aa803ec08720de705f78044e1b7a07428086c02fc058a00af0427820c4106a083302fb804340fee0a8f05dd82d840442011301ba823142756139b09d7830bc1c9210ef09e0811340b6613668089c04340226012d03c481e0c22d1012d8418820d4106608b30293804a4025a043d06f58310c025f12ad0724404b610620835041984ee4271205a28089c4e9c2765010d8427820d41066135509da803ec275613a6803cc033c106a083303b580214001a006f00258149c27ca010d0058802cc015a138109cd82e9c0e26071906d081bdc05821397070184e7c26fa0715014e8097c17720bbb026e84e8c00f209668086c033c0ed600850006801bc0096052709f2809a4021a071909d0836840582071309cb80a1c053a137c8086c033c106a083300428003400de004b09f2809a4270a010d014e80a1c051602c109b8833b2021b0835041984e1426f20269007d80b04050e1221014880aa4076a1390807dc20c4106a0833029384494277e13b48067c021427ca0269006780a7401f600af016280a1a01f700cf012f80a74031e004b045980214001a006f09f2809a41aca00fb038c818e40cbe133104ce80b0417760e83014382464021a06cd0059802b4022608bf04f381bdc06561071038984cd401f2070f007ec3a1c182500fb80678097c025e029d0025822cc010a006f09f2809a401f602c105dd80a1c016600ad0997811a201f711dd05e681e1c08d204d28067c0214001a006f00258149c27ca02690067802bc058a00bf014380a6c054602970154804d41a0a050d009682a3c17760b610110806c4183602010093804a401f60f27007e803e41c0a0307836b8081e182607328100c22cc088208dd07d8811c42512046f098c8364c089a134b077e8394a0363029104598149c036202010934803ec089a08d905b9804a204030dc3007e81ac402570c13035d403ee116605270934837ac089a1235056b82e0401f6012a80d8c0a441166012706918110411ba0fb10238811bc2632013106c9811341f920e528096c02bc050e029b028680a440a4e11dd098d817240b52012c809ac02fc11660527007984774151e0bbb05b08088424d2044d046c82b5c17021319009a81e2c26220375046283f940b65013582fb804d4024d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6c6807dc00340d2a071b04588478416d6006f09f281d5c0586064f0326819d40ce606af035681c9415de0dc103af839a4163a0c1f0741809a4119210eb007d80dd412be0c6705c780324070606df07ef81e4c003211e70058816fc12321067014b80a741e4e1068807dc00340d2a071b04588478416d6006f09f281d5c0586064f0326819d40ce606af035681c9415de0dc103af839a4163a0c1f0741809a40d8e0469048c8004c0522029d07d38370c154a0dcf00dc81f9c190206df037a821841bad006f800681d5c0c9e064d033a819cc0d5e06ad039282bbc1b82075f073482c74183e069501088082c0d8e075900378034c232211ce8069c00340c9e064d033a819cc0d5e06ad039282bbc1b82) (ReplayFast.packedGroup 0 0x4a60476))))
def a5 : List (Nat × Nat) := [(6,0xff07e83e00fc07902c012406a018), (37,0x7f03f418208403f01e40d206102c012406a018), (55,0x3f41f00e003f01e40d2058028012406a018), (60,0x1fc0e006a021c10007e03e81d00b005002480d4040005), (66,0x3e015007d03c81a00b005701b80bc052008), (103,0x10007f03f41a00c004001f80f206902480d4040005), (105,0xfd07c03c415208503f01e40c2058024810006a018), (124,0xa0030014208002080f0070030), (125,0xfd07c03c41c008403f01e40b0050024810006a018), (126,0x1fa0e106a03341900ad0548294098044), (134,0x3f41c20b80568260080018), (137,0x14807803381900700340160092007), (148,0x7f03e015008003f01f40f2071034016006a005), (149,0x3f41c20c405682a0098028), (216,0x3f41d80e10668214098045), (259,0x3f41c20d406202b40a804c), (387,0x3f41c20d4062015009802c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2cf05d94034e13160d65092e81db4103e00c909348153c0aa20591091a809b40366058900798034c051a0293014f80a9c029e014d00f28201c02060c73087b8072c232606d48079c1db40f1a079903d381ec40f2e087b00ef81b5420fa06cf034c8195c0d9606c90423807e427e20b9709354034e09b2058f0934848d40366057505fd815bc13160d65092e81db409be059302a48207c0a8e00c902b3815a40ab6058102cc815f40ac60ddb02b98034c02060c7301f5815c41096084d042380f640a760541043d8157c059a0c8b04428221c1146089d02aa8141c076e0d170728814e41222091301cb814640a8a056502b58152c0aae057b029a4034e24d2123500d980324029a0e4f090d8064402ae01f70639832ac03ca0195087b40326129a004b8330818ec0eda0cc28006c4f9404d2000d034a81abc0c9e067507418012c0f6a07c703e082034101e0809040581d5c0eb20745039d822cc24fa049302268032426020857046380fe410f6040108e9403260e9a064f0326819d40ce606af035681c9415de0dc103af839a4163a0c1f05b58478410c60dbf00028375c0dbe00c5000c82c84165601810037c0ac40091004b80068193c0c9a0675033981abc0d5a07250577837040ebe0e69058e8307c0d2a13e50134801bc009600c903b582ff401a600f3005780b14050e029d015484f8c01ea0759054782d840442073b09b9843ec0e9900f5833a819cc0d5e06ad039282bbc1b82075f073482c740c9a064f03b582ff427c608b3060f814ac24fa074d09828124c09fa04f7039d403ce001a004b00648034c0cea0673035781ab40e4a0aef06e081d7c1cd20b1d03268193c0ed60bfd003784f9404d2071b007981d64058200f5014e8097c050e0bbb09ec405d61c2606de807ac14bc0d2a13e309ea84a240e9900f38037800340e36052f00258032401a60675033981abc0d5a07250577837040ebe0e69058e819340c9e076b05fe81a54116613e50470849f411921309098081d3406ea130504af8311402ea01a90280810e408e6075309ef8307427b611d306cc82404260d00d381088082c0d8e130303ac403260096000d034a801bc1166064f0357819d41d0613e5013482dac23c200c9005780b1401a60287014880a5c053a02a90807803cc27c200f503ac83414151e0bbb0128808840dbe0dd5009ac26a40e7500f5814e84f840c9e064d033a819cc0d5e06ad039282bbc1b82075f073482c74183e052b093e81d341b7e000509ee4034e23c20b6b0327819340cea0673035781ab40e4a0aef06e081d7c1cd20b1d060f8084c0422020b036381d64118e052b093e83f6c18c6074d039d81b7c1b7e000503cb80064165613fa8064c003423c2006f034a84f940e3600d3007a81d6405820129046280dd41c26095d036f803240f260223000c8419201eb000d00378034c0e3611e105b58012c0d2a08b3057781c940d5a0673032681abc27ca02690470849f4119210eb03a68491c27aa0dbf00028049c031e029d00c080ab4123100d3838d8478416d60695045981abc0422020b03638291c0eb2037504c18049a0097006f00068193c0c9a0675033981abc0d5a07250577837040ebe0e69058e8307c0d2a13e5013480b0c0c16004b007a81dac17fa00d3005781f7c0bfa04350143847440a560621014d80a74118e11cb053a836f40fd206df03a281bd4092a0a728069c012c001a069504598193c0c9a0675033981abc0d5a07250577837040ebe0e69058e8307c27ca071b0069804d40b8608c508a080dd422860b8e8069c00340e36052f033a819cc0d5e06ad039282bbc1b82075f073482c740c9a064f03b582ff4009613e501618307c119200d303638442c12320291055284bfc025f0855036f403d600de004b09f2817940c1602c300068193c0c9a0675033981abc0d5a07250577837040ebe0e69058e8307c04d211e1007a802bc017e0f2b0143403d6001a11e105b5801bc009613e502f281a541166064f0326819d40ce606af035681c9415de0dc103af839a4163a0c1f038d803d40b860375009380b44025d012781ba8232412be0c6705c780e0c1fbe0fe0807ac003423c2006f002584f940c1602c30327819340cea0673035781ab40e4a0aef06e081d7c1cd20b1d060f81b1c08d20919014880a74154a0127036f8180401ea0079860981cea009713e50161800340c9e064d033a819cc0d5e06ad039282bbc1b82075f073482c74183e069501088082c0d8e07590470814ac009600d302fe8473a009711e1002581c6c0fbe00ce8037c003427ca026903ab80b0c00de007900de802bc0fbe0287014d80a440526029d015380aa414120c0500d781cec21fa074c80dec01e400de13e5000681d5c0586064f0326819d40ce606af035681c9415de0dc103af839a4163a0c1f034a83a0c0e3608b1007d81d64026a08c501ba84504171e038108a181b7c0162113f05dd404d6001a071b033a819cc0d5e06ad039282bbc1b82075f073482c740c9a064f03b582ff427ca02c3060f81a540d8e00b1048c80a441c960aa5037a81b7c07021130807dc00340e3613e503ab80b0c0c9e064d033a819cc0d5e06ad039282bbc1b82075f073482c74183e052d04648034c0d8e110b048c80a44054e118f055281ef418ca06df050481d34092a11cc803cc01bc27ca000d03ab80b0c0c9e064d033a819cc0d5e06ad039282bbc1b82075f073482c74183e026905b58478401f600af03ef80a1c00f2029b014b80a74054e02a90079842bc1412030d053a81cec1e3a0dcf036f84074177d00fb80068478400de13e503ab80b0c0c9e064d033a819cc0d5e06ad039282bbc1b82075f073482c74183e0695038d803ec0eb2012901ba804bc016202d08097c1a54058611e103ac804a406ea08c5045882dac0c9e064d033a819cc0d5e06ad039282bbc1b82075f073482c74183e0e83013480a1c20ce029f015280aa4206e0a2f078382eec0e120b6d042181d4c0dbe0277054681d141b8e012d039d806e40442061c8096c233c1351) (ReplayFast.packedGroup 2 0x10107c8408060e5606b90393809b4037b01b30002806be002601a983c281e54031f010106f24034e21d6054d05b28149411920d57060182acc1162046902a184fac0b0e000d05b1835940b2e053d08ec8080c041200c9046f824f414220cbb076c8262c0922049707ba81294094e053f092e834340b0600d3007ac10fc130a084b042380bb410f6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1199039881ba40e6a03d9014681e8c03960c78812fc1c040dda07470011809dc006e023b814880a3204270b63063d408460f2a01b300028063a041708c9035f81aec0366) (ReplayFast.packedGroup 0 0x14ec084407d6))))
def a6 : List (Nat × Nat) := [(6,0x7e83e00fc07902c012406a018), (37,0x64021c090004), (55,0x2580fd05601f40ba03c01800b404800c), (60,0x3f81fa0e106202b40fc04c), (100,0x640210090004), (105,0x1fe0fd07c03c41c00c1054026410808003f01f00f207003481840b005002000d4030004), (121,0x1f00e0068033816c0b005702b014008804382000f207403901980c806102e01600a004d02400e001a004), (122,0x3a01aa0d006603241600ac05002641140880438210090018), (125,0xfd07c03c41c008503f01e40d0058024810006a018), (147,0x3f41e20c105a02a41440a004c821c10804001a80a0030005), (150,0x33c19a0ad054828011c088), (151,0xfe04682140fc02c), (154,0xfe06802b41520a004702200fc04c), (186,0x7f03f41c20c105c01f808002c), (199,0x6a02100e805c02c015409a02400a0030010005), (212,0x35010807402e01600aa04d0148090028005), (215,0x35010807402e01600aa04d01a80a4028005), (222,0x1a808403a01840b005502680d4052005), (256,0x3501980c805402100f206102c012006a005), (261,0x7f83f41e20ed06a03301820a8050024811408403a01840b005002000d4050005), (264,0x35010807403081600aa04d01a8090010005), (265,0x3a01ae0d0064826410e048), (285,0x9483e010007903b01d00b0038), (303,0x7c03581a80b605702a010007903a01600a803801800a4048008), (334,0x7c03a01ac0d406803381980c906202d815c088043821010007903a01b80c205802a814009003801a8090010005)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38103c9800640f46004900b6807ac0122016300f2832d4028a0e28821cc0a1411be0953010981adc156611950464822c40d7603fb035f803d4092a103281fdc1e5404da01b3008080ed61ed2028c8142c1c34129a105d035c4064e16c60d6508ec84cc4019208c70458843ac06ea08df071383f9412be0a1504ad8394c0706084907a5804f623d212348069c003416c60d6505b2814940afa059702c88034c0502013d046380ed407920d5703868267411be0cb904b78129409220495037180f940d9a07e5042680064089a07850938404f605060281014282d940a4a13eb05b1835940b2a0573021c81d840eca076703b481104053a06390386826740d6e021301018004c04120785050881c540d9a079303f68113410ea086f045e81b8c08b207130227800140e1e049306058128c094e071100e581e8c08e2010901f58294c07f60c27042580f64141e0e5900b083674027a019300b581f6418920185001b805e4004609948238c1e4c16420dcd0237c07740301045983c982d8c087e098501f38212c078603c5017680f5c1cde000701698106c083a0b2d07858141a08af099d02518129c0e2201cb03d18367408ab0e9100b04113e042207128226c1b340f26099d03868084c0e2a0b63029283a2c1aae096f049d81c440e1e049102528129c039603e5037180f640f460d9d00b083a3c0f860b25007a8112e02020712814ec0a0c050a0b6306b282d940a4a08b105598300c11920d5704b78262c1db2093b02488125c092a081f02528129c1a22125d02258080c0026020903c28113401ea0213014e81ccc0e6a06fd039881ba41cfe01cb03d18008c07d6003701ec82a9a053b07850009834440ed2076703b281d8c0f2a0211036b81c040e7a029d0376411360f0a0013068881da40ece076503b181ca40e4e06fb036881b9c0f2a029d83d18008c221a003703ee81f6403ba0155002a80194053a014e8225c20ec092a0b63045882324131606b9007a8082a0883076903b381d940ec60b65029284fac10ee086b0438821e411be08db046a818f40cc6070d04a681ca40d720727010082acc1ee202030009808240f0a0795037d83e34055a072d00e5810f4092e0495036881fb41ab600a7002a8440c070a00c3005b83154076e0eb1037380e5c132e0fb7004c8027c0fa2000b06b0410f60e1a0ab3037d843ac0d7207290292840cc1f2a0c61060581b44070a0d1103738129c1ab607a300b58015400ca008f06a5827d402c60fb7068e83eec0fb20d48821cc150c05060589014081634050a055105b28149427d6058705b1835940ab6058102cc8158c0a7a0ddb08ec84cc4019202030104822c415660c030464843ac11be054f02b48355c0a9a096f04c583b6412760a1102b3849a40922049707ba8207c09be04a502538151c0a7e059302a48344424ba0583041d81db4042600f502b8815bc246a01b305fd815d407fa040101f58212c109a084701ec814ec0a820e3302af81e64059a0c8b04428221c113a055501db80cdc1ca20e77029c80e5c0a32054502b2815ac0aae040582bd814c208030103072740ff60e3e06d9039f843dc23f2079700ab827f201a7000d05b18359416ca052500698231c1aae03b501e481c34133a070f046f8084c0f2a093d038a81244092a06cd000c80f94109a12710058800c4061a02c081f2c1c34130a03eb073f81c4a079303b502928231c1aae0b6306b2822c421d6037507f28257c142a0c6701c180f241316093d0729812441eee0f7c81e4c22c406ea0a1501cb8257c07060c670634843ac156603b502928231c1aae0e8b04358237c18ee094d039481bec0e4e06d1037382db405ba0f6f005680ab40fda07a3039683ddc04ee0c0b004c8129c188d03b582928231c1aae0b6306b2849a4266200c9045880dd411be0fe504c5824f41ca60f7707b74034e16ca052509f58003416c60d6502348034c0e160637032e81a740e1a133104ce81adc11be021301018004c04120785050881c540d9a079303f680b04087e098501f3825ac109603cf01eb80f64078603c5038781c441cde0e55040f8133c061a0875045e80bb40dc60007020d81e8c1d320b2505958141c0a160e1503ee81f64018e0497072040c36133a070d05b282d8c11be098501e781c44087e096b0292828440d9a07ed099881e4c0426071503c2832ec01ea04a503e183a640dc502c183868237c133a1331029281c4c04da0005010881c3c09260d570605821bc117a04a3025381b8c0e2207a300e580b04051a02a1059180584021203d901f540b060e2201cb038781c4c133a1331038680b0402c203d900cb80fac07820b2100c140b060e1e071309988064c03f20b2508ac80424129100d3823482d940a4a13eb000682d8c1aca08b105598300c11920d5700698097c0582093d076c824ec13160497024a8137c099e04a50253849741a2202c5000981e1401ea0729037d81c9c0da206e7016883dc40f2a07a3001183e34006e072d00b5807a400aa01cb00b1807941406013f0594403d616c6098b007a40b460e5206fb039381b9c1ee2002307c6800dc0e5a0291063540b16131606b1035c81e4c130a0f11092d40b060a4a08c906ab8300c156608b109f5821ac10e208df031e8198c129a0729035c81bec0e4e0f71000981e141f1a072d013b8072c055a02b50146809bc207606d103f68356c03d2005500f28325c141e07d901608125c175a0385028380edc1d620f8e8160c22c41aca05250874847cc1816050b01c18143c1e020c82815ac0a44054e003703de8325a055b08c900118314c1c3606e6812fc1da40ece076503b182d940a4a08c906ab8300c156608b105b183594040208df049e83b641276098b024a8207c094a04a7092e8344410760213012f809b404d60eb9036b81ccc0d7e0701039e81bb40e8e0c0f03c980064040607a3001183a640396003703ee81f6402d6005500328058c053b0fb7068e8352204bf08c9024a8080411be098b06b28497410760d1102488082c00260785012f839fc0539) (ReplayFast.packedGroup 2 0x525038781e54089a09d5021f8261406e60cb704268211c07ae03c30194839bc003e0ea104bf8132c18da0f7901be832a419c9044d838781e540e26000500d98040419fe09b48220c359411620375082e8389c1fcd0145800680a1411be0525023481adc12a608b10464843ac042606c1021c8124c1c1204cb035e812941f960fbf00e581acc070a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3eb01e082c8c0032001f0366824b4108a0dd6824cc1bdc13ce048d81b68256a08e707130002806cc020209b50238c07ec140d037d84ce8197c0c7208c7046f82d8c1aca) (ReplayFast.packedGroup 0 0x4a981538058418120c9704d580f640f86))))
def a7 : List (Nat × Nat) := [(105,0x1fe0fd07c03c41c009904201f80f807903801a40c2058028010006a018), (122,0xe806a83401980c905802b01400990438210090018), (158,0x6a02e01680a004e026412c08804200d4030004), (162,0x7f83f41f00f1074038015009904202000fc07c03c81b80d806102c014008003501800a0030005), (201,0x7f83f41e209904201a409004001a80a0030004), (303,0x1fe0fd07c03c41c00d406082a013208404001e40e006903081600a004802000e006a005), (322,0x3fc1fa0c804c821009004001a80a0030005), (334,0x7f83f41e20d006082a013208404081e40e006903081600a004802000d4030005), (342,0x1fe0f1064030411c08402400dc052027), (346,0x17907002a010006102c015c09e0380148098048008), (352,0x3fc1fa0f807883a01a80c0044021010007903801840b0057028012008003801a8090018008), (354,0x4001fa0fa07a03a01aa0d006602c01580a8050022010e08403e0120050005), (360,0x10007f83f41f00ea06a83381980c806082d81600ae054026411408704001e40e805802401000700300148090030008), (390,0x3fc1fa0f107003541800b004c821010007903481840b00500240100052018), (446,0xff07e83c41d00cc064830015209904201f00f206c03081600a004802000d4050005), (474,0x1f00cc04001e40ec07403601700b0050026811007000c), (484,0x1fe0fd07883a01820a904c82100f2070024010006a018), (498,0x1d00e4068033018c0c00440120080005), (509,0x1f00cc04001e40ec06c03081600aa05002680e006a005), (510,0xd6067033015c0ac03901b00cc06402e01580a004d01a80c000c004), (512,0x3901a80cc06282100aa04d), (514,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d035c1ac0d506a034c1a40cc06583280de), (540,0x3fc1fa0f807883a01980a804c821010007c03c81b00c2058028012008003801a80a0030005), (542,0xff07e83c41d80e806a83381900b0054026410e07c03c81c00cc06403081780a004d024010808003801a80980480220090030014008), (544,0x1fe0fd06803041600a904c822010804001a80a0030005), (549,0x1a80c00268114080005), (550,0x3501980c003c81b00c2058028010006a005), (551,0x6a0300108074030816009a04001a8090010005), (554,0x67032418008804382100ec06e02f01600ae050027811808804001a80900420180070030010005), (555,0x3fc1e20ef064830011008403b01840b0057028011808804001a80c005e02400c0030010005), (556,0x2000ff07e83a01aa0d0064828814009904382100f807402400e006a02d0120060010005), (567,0x2a80d404081d00c205802a8110042014), (568,0x5541c008003081780b8058), (569,0x70035018008003c81840bc058026810006a005), (582,0x7882dc1520a604c82200d2028), (588,0x1e20c00548264110084034810006c028), (596,0x2f214e07883a01c00d006703341920c0054822010e08404001e40dc06102f01600ae0500278120080035014005001c005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x120d0851848041dea04fd017b825cc0686084d03cc80fac0206014c827ec48d40eda126908ec8231c019208df05b182d941cf203d502008207c109a0847065b80ca412b60cf9017380be410f6109903cc827f4124504f7846f8231c0a4a049502658283c03661235090983d5a09e70b6500648237c0426076d0934834a4041a11d90463809140fee020500ff82d8c059207df029280b4c0db20319024880f54109a03cf04ad81b5406da04b7864b807cc23e103d5893480324130a03eb0200848d206330e0902658129400d902d383fb8032411be02c903ef802bc01760ab70075807cc17ee0de3000d806cc125a09d9091a4071e118e08df05b182d941162037504c583f94186a095b07298213413aa03eb02f9823fc1c9d000f80068032411be00d305b28149427d603af00078231c1972093d07458355c094204a502488125c092a126900e38080c041204f280e3c231c01920b63016481f7c015e093f00b98266c0fde0ab70938803ac16ce031908e182af202e700c9049f8231c11be0b63016481f7c015e0213004b81b240db206d503f48325c03e611f1064280b6c0616036d07398034415950097806480b240fbe00af055b849c403e6084d06f182614036612348007c003401a603af05b28149427d600c9046f82d8c059207df005784934040607f3010482844001e049306ab8302c10ea086f045e8128c009e0ded08638266c13de09eb055b8004401d201f306f1807841e4a0c9700e8827c418e6043b066383ec4036603f904298394c1b120d7106b3800da009f04a70251812840926124d03f98032411be02c903ef802bc0a4a083d03b68084c00da0097079e8013c1d26013a804bc02bc059207df055b807cc1bc6014b004b826940277026d091a401b6059207df005781b3c0d32062d032b81b240db206d503d18072c192e01f30153807e401c60c85061c8058c016a00bd006b841f402760a4c8027c1db4107a07f3016481f7c015e00bb055b800441e0600e90075803bc02e601f3014d832940f4e07af002783c941a7a003703f180fdc077e0959072a8295c0a16081f00458426412260801004a801b4168201a1840282e8a012f076d041e81fcc059207df0057802ec156e00110075803b401de01f3014d807841e4a0d3d01fb80efc12b20e55052b8142c103e04d900458426419460913004b805960dd600d980e581bba012f0ca5004b81c740e7e092305a0809dc209a006d03d381ff42155009783d18072c03a6071f08fc8147c01b210aa8007c0034019208df0292849341422020901018034c075e0b63016481f7c015e0b650934813cc117a000f04cd827bc1e7e0ab7079e8302c02e601f302518129c1bc601e104f5806cc028607a300e5848d402ca09f101ea82612001f000d05b28034c075e124d010180824019208df02928284409e608bd043a849a427d60b630057820f4001e043f04c280f9c109603d701e1828bc05da0959016980b3c0836041d01bc8142c0a0e0e73025b8030425a6038c8007c03240426076d03f982d8c059207df0057848d404da01b306f1807cc03f602a700fe8038c1dee0c85055b834f4016a00bd016d8025c0d9e069903168195c0d9206d9059e8035c001e0a4d00e3805dc03420cab01ec813d6020603ea8279c49a40fe600c9046f82d8c059207df0057824f412760e8b02488125c1e7e04a50253820f40eda0213076c8207c09e6043f04c280f9c07b203c5079e81b540d9207a308d081ebc24c104f383b6849a4019202c903ef802bc246a040100d980fac1bc603fd01ec807cc03f20ab7036a82df40d9103af80648237c16c60b650292822c411920c0304c5824f412760d57024881254094a126901d780dd412620fe5092e803d4246a040101f58212c109a084701778248409df0e3301ae8478a075f0b650292823241aae126900648237c127604a5049e81254092e0b6304588262c180607df09268344404060209017e8266c13d6125d03cb84b741b020d89059a40bf60a4a08c906ab849a4019208df049d81294127a0495024b8124416c608b104c58300c059207df0057820f41076076d0109803d41db2123502008207c04da01b301f58378c07fa084700f980a9c03d60e3308f2834f425ba0f6d01dd809dc06d606ca8069c2d940a4a000d06b28034c0ca6068703148254423ae0683046f8399c11920145012580814058e024d0122808340cf60f5301b78124c1c1204cb034581e8c075e0985022980ef41d0a084d07ab83adc0d1e0329017e813440cfa0975028181e4c02da0ad081d7c1a0c11920951033d83d4c0a4a0493070481a2c0f460687046f8132c0ca60d6503148399c23ae068d013680014075e038107e581f0c115e08a90641813260a0a0a0f04d3825dc098b010901f540ebe23ae068d0002809b40a4a068304648124c1c12068b03438237c09960951033d83d4c0ca60d6503148399c0cfa0793000c813140f8608af04548320c0992077504d38283c0a160505052b8423c075e0c328264c1e8c23ae0687074c82cdc0d1e01090639413160cfa068304648149418820e0d07e581a04070a00ad054f40dbe0cf608c90329818a40d0e0e67046f8475c12a201d704ea8261401660bb701b782134108e03cf01e981a040652068b0347809dc003e07a300e5825fc12ea02a100fc80a3403ca0c9701378283c0f86050307fd821ea03af068903ca81a3404da000500d9804041a010145833b81a140ca2062903138194c163e0b05073481d7c1192068707338237c23ae095105b28149427d60c03049e83b6412760d57034581244092e0495047681294094e0689033e819fc028a067b093882134130a03eb020081a32028b07a303f281e540406020903c282c5402720fb700ab805b4166a014f00eb8058a01a70b6502928003416c600d3012580b1c049a024501068064c050a08df00a28231c0882099d010981c5406fa049307048132c0e2204a5037181e8c093200ad013b812a60952096d0389412a60e2201cb04ce8237c04da0005014680a840951) (ReplayFast.packedGroup 2 0x1299000d8332c129d01038934834a4041a11d9046381fdc040a01ff01258032411be02c903ef802bc16ca0525041c820ec09e60495027b8378c03e602a700fb807bc01c60c8500608040c0a030ff90636822b409fb08a706414040e015e00e3006082adc16ca00c9046f84764118e0525024a8132c094a0e090109849a416c61235013680a342142))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe6f06f1807cc01c60c85055b80304219a00d105e381424129e0e5304878244c0a4f036d043e80d9a09e709ef0863837b40fee099b005d82adc1e7200eb007682d1c17ee) (ReplayFast.packedGroup 0 0xa57))))
def a8 : List (Nat × Nat) := [(7,0x1fe0fd07c03c41c009904201f80f807903801a40c205802800d4030004), (39,0xff07e83e01e20ef07503a01c00cd06002b81580a804c823010e08403f01f00f206603201840b0050024010406a004), (54,0x7c03801ac0ce06002b815807903701980c806102c014008203501800b000c004), (75,0x3a01c80e006803001600ac054828811008704201e40c2058028013409004101a80b4050004), (105,0x7f83f41f00f107002100fc07c03c81a40c2058028010006a018), (108,0x1ac0ae030817c09e02e), (129,0xff07e83e01e20e0066030013208704201f00f207103481840b0050024010406a004), (157,0x1a808403c81d406a004), (162,0x3fc1fa0f1060828813008403c81c00d2061028012006a018), (178,0x1ac0ce05701840be02e), (185,0x7f83c41d40e8072038019c0c005702b015209904382100f206102c014009a04802080d4050004), (208,0x29c0ce037014008600e), (227,0x1e20cc06483041520a204c82100e20690240104050018), (235,0x35019809803c81b00c205802800d4030005), (361,0xf107403801800ac054822010e08403c81c40c2058028013409004101a80b4050004), (382,0x7f83f41f00f1074038018209904382100f207003301900c2058028012008203501800a4030004), (396,0x10007f83e01e20ec07403801ac0d006002c015807903701980c806102c014008203501800b000c004), (439,0x8003f41f00f107403801980c1051026010808003e01e40dc06c03081600a004801a80bc050018), (471,0x3fc1fa0f8078838018209904201e40e006903081600a004802080d4030004), (490,0xe807203401980c60440210090004), (596,0x3e01e20e8070033819a0c906002a413208804202000f207603701840b0057028012008003801a80a001c005), (603,0x1fe0f1070030016c0ac054821c10007903081600ae04f02080d4060020), (610,0xe8068032418c08802a812008a005), (612,0x4001fa0fa07603a01c00d40680324178098044021c10007c03a01b80c205802a814009002000c005001c005), (631,0x1a80d006082c014a0a204c825412408e04502100aa035), (633,0xe806002c015c0ac054822010c08404001c40dc050026812008404101c00d4050022010006001c004), (634,0xe8068032418c08802a8134090045), (635,0x3fc1fa0f1074032415a0a905102100f8064030817409a004), (638,0x7f83f41f60a104e026412408a), (640,0x4001fe0fd07883b01aa0d005e02c0152099049022810e07c), (659,0x7b02f816e0b20548264126036), (661,0x10007f83f41e60ec07303901c00c005802b41520a204c821810808003e01e40c205c02c014008203801a80c005e020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4a5001b8014400ae09ee82ecc237c0b860b6303ef81494042605d9078e81b4c0e6a0c0b055b8128c03e605df864b81cc20bb30785000981fcc11be05c303ef814940f2a05d702488125c1e7a06d902d184b541d3206d501e78261407d60401036b4168e0b860e8b049d81b54094a05a282ebc1fcc0fbe0c0b049e81294094605d5036c83d8425a905d583f981f7c01760ab7079c803a401d601f3001b8014400ae06eb02e9c325c0ddd05d1846f8170c059207df005781744118e0cb90745824f4094a05d3079a81e54137505d3824b8237c059207df005783c7404260795074f81b640daa06c9064b81fa41d3201f300fb81dd423e2121d085381b5a0ba308df02e18254c0d76021303ca817360b7e06c082e1c230c092a093c82dfc1f7c0a4a06b1055b83a7c03e60497064b840641815059f846f82d8c059207df05b2822c411920c0304c5824f412760491024b81254094a059f03f98004c0f0a05b3041e8169c06ea05af04bf84924124105b384dd827ac13de099b03ca81e8c0b5b0b35055e4169e0f0a07f3024a8125c11be02c903ef8084c01ea05a7077181cc40dd2073502d4c1e4c1d3105a783c28004c0fe602c903ef81e5400b606d9036a8168e1d3206c8802dc1fcc0fbe00af005d82af401d601eb002a82cd414160de3001b806cc00b606ec82cfc2d8c11be08c904588262c16ca093f092e8084c07ba0375061a8400c12b503dd83ef81ac40d7a0d07035d81b0400320abd00f58325a074b02c903ef802bc16ca052502cb825340e4e079501d28149c07ba07f303c28167c0da20581074f83ce4118e049707458302c0e5204a505d84167e0fe600af05b28149411860495068982a8c14f60a11039481b9c10ee07a307f482b341571058183c28004c0fe60795029281b4401760ab7074f83ce401d200eb024b800dc00a2053186058015c0a5f04a5037340f7616ca06b9046380f740fde07e90296c1b44154606e681eec1ae416ca094d03938149c214e06fb046383a2c0e5206a105b1802bc0a4a03dd024a82a8c14f606e7025381e8c01a20c8508cb807cc16d210af019480bdc1ead0527816481f7c0e5604f781368001401e103dd85b281ae4118e0e8b039481c9c0f2a094d035081da40eca076303b082d8c015e0551016481f7c0a4a059902b981b4401760019055b83a7c01d601f3024b801441bc601e1064b824f418160a0f00d9806ec035a014700e881cb410ee04a50395815740dce0f0708f9800ec23ea0b51041080f74023503a5839381e54129a02c903ef82d9411620c03039480b4c0fe6078501d280dd409d207a3074c82ccc0e5a0de30783813ce0366072a8274c23241ea206e681d2c1e14002607f3060181ca41192072703ca82534059207df00578149404021037037d80ab4006e01e904fa8325c215e07a3039681b9c210604a501c98318409d20f428156c2534055a0023043081b9a05a708b105b181ae406ea095b0424828bc05de072b0003809b401e301b300808269a001f000d05b18034c059207df005782d940a4a00c9046f8003c040a07f70122808341a5211d90463803c409260e09026581284094a01030169813cc13d609ef017c821741e6e0e93073c839bc246a026d01d282de407ea01f3014d807841e4a0c9701468136e03a603f90285827c409b608530488810ec217e0e5281fac0b240fbe00af007183214018210cd006882f1c0a1210db04a78394c121e052681d2c2174092608df016481f7c015e0ab701d2807cc10a60319879280fe205f3052504638124c1c1209eb046f8132c094a09ef03d181284059207df00578266c156e01f3014d80784192e01d304f8831cc198e03bf0136839e41cde127101468136416ce051f08668465a05a7000d006980324001e020d06948476401e2010305b28237c118e052502498132c094a04a10704809140fee020500ff8092c16c602c90057820e40eda021301698217406320e93091a809b4074a0b7901fa803bc03e6029b06f183c94051a01b701fb80efc1cde0505006080b9c05f20ca3084c813dc0a57030b0246413de0fee02c903ef8480424ee04b980f98325c0c8606ef05a482d1c190d02e784638237c16c6092d061982134182202e706ec40fd6118e0493042e82de40eda0525070482d8c059207df00578038c190a00c1005e8273c05f202f70737814141e4a02a700f780a34213210a1090083bd4241a10a305a482d1c166607a3098e40e9610ba08df046381494092604cb025281284093e0e09016481f7c015e0ab700f980a6c03c20f2501468175c07f203f702ec8174c077e0e59073782264111e0505028f80cfc0b9a0ccb01d240c6610ba08df046381494092604cb0252838240fee02c903ef802bc0bc605d5027b8378c03e600e30642803040bda0e2f04e782234113204e5056380bdc18da026f026a8243c0a3e0613023640b4e019208df010981db4092611d9046381fdc16c602c903ef802bc0a4a0319005d82adc05a600eb00f980a6c1bc601e1079282044097203bd01df848d404da01b701fa80a32097303eb01fb821340f320ea681fac032411be021303b684764118e052502498132c09420e0905b1839bc24e20505052b82134108a030b051c80fac1bb21201061980b9c18220799042d80fd4140a038d08ff81e3c0fc607cf039f819a41d51010384638237c16c60b6504588176c06ea098b07f2830d412b60e5302cf82134108a03eb06eb8334201e3000f06948083423b208c701228034c0fee020500ff8092c001a00c9046f82d8c059207df005782d940a4a126900e38040c1bda10c7090a8485c09e60491024581254097203d504cd802ec156e07970938803ac01e2015900f980a6c140a0b67048482fdc1bc601e1074d8006c141e01b300dd806b4103e0ccb0619848d4129e0373021f8133c196e0f4101e280a3402a2007304168026c013e07d300668292a09e71217090a84764118e07f700648237c16c602c903ef802bc0a4a0e090265827ac094204a504f781e8c09e60f37027b814ac1cf1) (ReplayFast.packedGroup 3 0x2f0c05640dce03090194833840696033901d08400202b3079503fb81da40ece076503b180b240fbe00af00688321401de015900f980a6c190e0de300f083d540ee2077303ba806ec035a01d107608385c02a105c7805781f7c059205b3046381e540fee076903b381d940ec600bb000c82adc0b9600eb0077807cc00a60fbb06f1807840b8e01bb00d6807441c8205d9867981b9a0b670ead036840e96059207df005782d94074a08df02cf8170c0ba207f3000981e1400ae08c7065c83a2c127a04a5024b816cc04260f1d03ca83cf40b4606d8802bc1e14002607f3046f8170c0fbe052502ec826ec13360795079f802ec156e0f390605803a401d6))
def a9 : List (Nat × Nat) := [(7,0xff07e83e01e20e004c82100fc07c03c81a40c205802800d4030004), (43,0x1fe0fd07883a01c00cc064830015009904202000e006102c014009004101c00d4052005), (45,0x1c00d405702b015007903601840b0050026810406a02d0148090018008), (120,0x70035010007403081600aa0500268080028005), (129,0x3c419a0c906082a414409904201c40d204802080d4050018), (172,0x7c03801980c005a01e40e206c03301900c2058028013c09a04101b80d405e005), (342,0xff078832018208402400dc052027), (361,0x3c41c00c8060826410e08003c81a40c205802801340900350140080030005), (371,0xf106482a4148099046021c090028), (380,0x1fe0fd07c03c41d00e006683241800ac054828811008604201f80f206e03081600a004802080d4060028), (396,0x16007e83b01a00cd06502300f206102c0140098041), (466,0x1f807f83f41e20e0066026410807e03e01e40e006903081600a004802080d4030005), (494,0xf107783801ac0ce06602b015008003f01b00c205802080d4050005), (506,0x5002000ff07e83e81f00f307603901800b405802b41520a204c821810807c03c81d00c204101a80c005e02c), (604,0xa083801ac0ae0460220100071030816009e04c024010806002c014008804001c00c004800c004), (621,0x2000ff07e83e81e60ec06e034019a0c9051026411808604201f00ee06102f815809e04c), (628,0x7f83c41900c1054821c09002e), (633,0x1a80c8030817409a048), (635,0x70035010007903081600aa05002680d4040005), (659,0x70035019007903081600a004d024010406a005), (661,0x7882dc152099044021c0d2028), (662,0x1fe0fd07883a01900b0038012005c02c), (663,0x1fe0f1077832009002e), (664,0x4001fe0f107603a019007002400ac04e00f), (704,0x3fc1fa0f107403201800ac05402000e0050026812008203801a80a4040005), (719,0xff07e83c41c00cc064830413208403f01e40e006903081600a004802080d4030005), (721,0x1fe0fd07883a01c00d005802000e006102c015c0a00300160080018008), (723,0xfd07883b41d00e006703301920b005702a014009904382100f206102c014009004101a80a4030005), (724,0xe004001840b0057028013c06002f0168080010005), (726,0xac036014009a04101a80c005a0240100038018008), (729,0x640300158080038813409004101c00d4040005), (735,0x3fc1fa0f107403801800ac05402000e006102c015c08203801a80a0018005), (737,0x3fc1fa0f1074034015a070), (739,0x7f83c41c00c806002a411c08703c81c40d806603201840b0050027813409004101b80d405a005), (742,0x3fc1fa0f107403801ac0c005602a0100070030816008203801a80a0018005), (744,0xff07e83c41d00e0066032418009904201e40e006102c014009004101a80a0030005), (745,0x2c00e006b02b810006102c013c05c020), (746,0x70035819c0c005702b015008003081600a004d02080e006a02d0148090018008), (747,0x8003fc1e20ec07403801ac0d006002b015008003801840b005002681040700350148090018008), (748,0xff06402c01540a9047021c09002e), (751,0x2c00e0067033010006102c015c098020), (752,0x4001fe0fd07c03b81d80e807003541980c806002d01600ad054828013208e046022010e07c03c81c40d806603201840b0050027813409004101b80d4050005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x653033c818a41cce068d0136800140b960b7908da8007c05ee0e6f01d280304099103a580578038c01df00ef065a40dbe1dda067c80acc170c02b2030583c9819f2038f04930329819e40c52068707338237c23ae0951016481f7c16ca0525046480514038e0a3507048132c049607f701228176c0cf6068b025083d4c0f46030502e780e0410ba09cf074980bdc0d1a0e6f0136800140a0a0a0f04d3825dc0be603ea8182c18a40ca60679016481f7c015e067d005d81e4c0032004900f580244192e0cb5034783a140d1901038007819e40cee06850328818a40c4e0653058f82c141cd2075f000681a1c1cce08df08eb8254401a602c903ef802bc16ca0525034481e5402060ea308dd80564049601ff010280914041a01d7033d82614118e084d01e780f4c07ae03d9026580ca40d16068f01828127c05ee0c9700e580be6162a02f380fc8331202b30ea302928170c127a0c0b033e8231c117a04a3055b819ec0cfe05e103454040e12a2067905b28149411920145012580914041a036f0043c3d4c0cf5000f806980b240fbe00af05b281494001a0b6300078056411b6049301d28040c237605fd0125807fc040a02450106834a403f608c707048132c094204a5017c82174096e008704de827ac13de0f370136800141cf20e6f02e582de407ea01f3014d8378c03c20f25064b80a34241e04da8043c2d94096e085d046d8124c0a4a08c702658129409420e0905b180b240fbe00af0109814ac05ce001f017980bdc1cde0087039f81bac0e7a06ff0762809b40c1b02770305c0a6c05190087816481f7c015e0087037781bb40dc20c9701368182604ee0aa08043c0b240fbe00af03d18021c192e01cb00f9807e402c200e3064280f64018200d101f5814140a12070101e08283c04de0f588043c0b24015e07470381809b4000a00d106428465c01de029b00438181e012a028c8302c1da40ece076503b181e540bc605a5006b813da096f0b6304b64035e0f4602c903ef802bc192e01cb074c807cc03f2016302868035c190902f985b281494092608c70704846ec11b60b63016481f7c015e02f907768084c0a5606d5025b81b6203f70493046d82d8c059207df00578149412a602130360818041186085d07048132c0d7a04a5064b8072c0d6605c700fd80a9c03f207a30749838a402c2026d000280f64051a03eb00cb8180e078201828300c3bb40d6105fd82498236c059207df0057814941aae05c306058231c117a04a302e681e140bae099b04f5827bc0be307a302f64175e0a4a049306058129c09460d57045e8231c10de08db02e180b240fbe00af041e8084c0bae0e9302f884b540dd606ef064d82ada0be30785000980b240fbe00af02f881b5401760793055b817b40bf300e90075817de1a76003682f8c1e14059207df005781e8c0bda06d9036b8325c03960e9901368001403f602a700fc805840eee0d3d02f7c065c030505ed83c9817ae159a0ab682ebc1e140026079502eb417360b8606b104a981e4c042605cc8081c124c11b60b63016481f7c015e0b65029282324038e0d570695828d41c1204cb01228040c094a09530714838940d7a06b30109809b4000a07a303608325c039601fb0153807e402c2028d01ec8065c07d605f300c140e96092608db05b180b240fbe00af05b2814940d42094d01d2816040bca024b03fb80914041a06b904638382409960729025281b9c0f4605e7042e83a4c0e56052b037d80344190a119700f982da41e4a032901fb80bdc0bd30109072b4172e01760019055b8172c134505e7877681b420bcb0493046d814941aae05c3060581f14118e08bd03688128c0d7206e703c982adc0e5205e183c282b3a0b03094d05b281494116208c9051a81ae4200e037501dd80e04201103a583508124c11b602c903ef802bc16ca052502938114c038e03a50102808340b6606b904618132c1eae03c7075b40e960a4a01c7046d8355c0b8602d38463816040d7101c78464817e41aad015980078003416c600d303ef82d940a4a059101d28092c03fe020503fb80914041a0d2901698237c038e05e10461812541c1204cb02508129402b2095304dd827ac13de0f3703ca81e8c241e0de300fb82ccc0a03077500a64056611be08c3029281254099604a5070481fdc16c602c903ef802bc04260159035d81cd40e6206e9064b8072c0f4601f300fc80584190a03d900688261407d606fd0399804241cb60cca80acc237c042605250265812941c1207f705b180b240fbe00af02e3805640dd604f70853810fc1d8a0cb700f980f0c215e0f56827bc0b240fbe04f7039e405660fee052507048237c099604a501098171c10760839016481f7c015e015903778325c03e600e30060814040b4b02c903ef813dc0dd9015983fb81da40ece076503b180b240fbe00af03d180564192e01cb02d24056604260b6302f18429c13aa070301b9805620bc702c903ef813dc0e8d05c783b481d9c0eca0763016481f7c015e06c1035e81acc192e01cb02e34169603e602a700fc816920bc308df012582d8c059207df005782d941dda06d304cd8084c060b08df069480834048a07f70102807fc059207df005782d940a4a0ead036c81ac4118e05e102488178c109a032904ad80c141d4105e384c280fac1cfe06d682f0c1da40ece076503b180b240fbe00af07048132c0daa04a5064b8072c0d9205c780f980a9c03f207a302d2c038c190a0c3900b18035e016a00bd006b812f6026e0e1680e3c237c1a52020d03fb8092c059200af05b2822c4119205db00e38254c0d760213025e8125407020feb092a80fec0d7d04bd835d8254c015e00f5035881afc01760019055e80244196902d38106809140fee020500ff8092c16c602c903ef802bc16ca052504a681c9c0d72052701698231c214e06fb02d9812541c120729025e8132c094a06e703d18034402b2119702d2833e2097b0525035c8231c015e07df016481c9c0b660495070481ca40a4e0b63043b821ac10e204bd02e382de40bc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xab302a78159c1aca055b02ca814940b32056302cb814f41bb613eb01e4824f412760ed906018170c0a8604690926812441eea04a502538137c0ad2054702a880f540a7e0549092e8160c0b26084b04268211c07a603d9041d803d40a7605410719815c40abe056f091a81e64191602cd0136806cc17f6055501db82214110e08a3044e816240aea0397028c8145c066e0e510283814e40aae057b02c7815140aca091105fa4003e0a4a000d05b28034c015e07df01648003c0cf2068704a88475c11be010302498071c23760159012580814048a020d033d8231c0996036f042e80bdc08a603bd075b83d5a05ef0525033d8231c1c12068b03438237c099604a5033f81e8c094200af03ef80b2402b2) (ReplayFast.packedGroup 0 0x69c237c1316126902c3843ac0a9a))))
def a10 : List (Nat × Nat) := [(7,0x3fc1fa0f8078838010807e03e01e40d206102c014006a018), (67,0xff078830416009804380b8050018), (105,0x3f01e80f007601fe0fd07883a01980c906082c014009904402100fc07c03c81c00c204802000d4030004), (107,0x38019c0c003c81c80dc06603201840b0057028013c09a04202080d406002f011004801800a), (119,0x14105a01e40aa03c01c00d4048005), (172,0xff07e83c41d00d0060026010007002801040700350180080030005), (253,0x7f83f41f00f1074038019a0c906002a014409904201f00f206e03601980c806102c014009004101a80c0050005), (361,0x1fe0fd07883a01900c005882b0100070028013409004101c00d4040005), (377,0xb083380dc06b02f013c09a046), (380,0x7030b083a81cc0e406701b80cc06402f013c09a046), (386,0xac04c006001a005), (439,0x30015809804001b008203801a8080030005), (466,0x6002d010007902a81040780350180090040005), (603,0x1d00d50668324132048), (606,0x72033019009e04d025810807402200f007002400a), (635,0x70035019c07903081600a004e026810406a005), (640,0x14c06601b00b80500268030012005), (704,0x7f83f41e20ec068032018209904201e40d204802080d4030005), (722,0x70035015c07903081600a004d02080d405c005), (739,0x7c03801ac0ce06002b815007903701980c806102c014009a04101a80c0050005), (741,0xf106002b410007403881040700350168080028005), (742,0xff07e83c41d00e006803241800a804c8210100070030816009004101c00d4050005), (747,0x3fc1fa0f807883a01c00cd064830013208703e01e40e006102c014009004101a80c0052005), (753,0x7003581a807903081600ac050026810406a005), (754,0x7f83f41e20e80668320180080038014009004101c00d4040005), (755,0x3201800ac04001b009004101c00d4040005), (756,0x3901a80c806282100aa005), (757,0x6002000a004101c00d406002d0100038018008), (758,0x6002000a004101c00d406002d0100038010005), (759,0x2a80d403b81d00b005702a811c088014), (760,0xc0040014009e04101c00d406002f0168080010005), (763,0x25812805602a007803801800bc05a029012003c018008), (764,0x14105602a007803801800bc05a029012003c018008), (766,0x1fe0fd07c03c41d00e0066832418009904201f00f207003081600a004802080d4060005), (768,0x3001580a804001b008203801a80a0040005), (769,0x2a80d4066832418a07402c01540a4014), (770,0x3801ac0d4067030015c07903901b80cc06403081600a004d02080d4060005), (771,0x2f00f804001e40e805801c00dc066027), (772,0x16107c02000f207402c015c070037), (773,0xa083e010007903b01d00b0038), (774,0x14107c02000f207402c015c070037)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfa301458320c047b026f028340726016206d1046a81ca40f46110d03ec81fb41f6e086b0579839940c7a0663058f82acc0df610eb0464822c41aca0b6307ce80e1406f6038305d683eec00a20227001d8305c1bba0b0103af8398c15c60af503ad82bac161a0cd506698265c15fe02d9083080bc403920e15039680464022e02cb021e824141845011b836881fb41192052503738129418aa096901c280c4c175a0487024b8318201a710eb046482acc11620d65000682d8c001e057f0292815f40b2205730064849a411be098b00698120c08f2047d0234849341cde0ab5008d8125407020d13052083154076e0e750284831b4093e038f01ca8283c04de12350200807641ca6088104498459a03b30381024a8493416c608b104648032411be098b041d815d403b2023d03db80d2418e20347042c8374401ee078f013b82c64051602910610819640af71127058e40d26249a0047055280d24052208590145809dc01ed023d81c0812541192023d063880d1c10b20dd1007b81e3c0fc605e1058c81c740cca0af9058e815c615d204c98732847aa047b124d000881fb4008e0349042c803dc04ee05e1014581bac052203368023c011c1ba101d98321819a40d4606ef071d82c6414ca0b1d042c847aa023704c90006803240ae6059102be8003c0afe00d30241811a408fa047905b1822c4119208df04c582acc1aca023d03d881edc0f5607bd00ee807640236094f07298430c1f620291021d810fc13e20d31091a4046e1aca0e6f092682d8c116208c900648237c13161269087582acc0a4a056f0919806240522015500b580154011e0535091a8046c17550535841d82d8c116208c9046f8262c1aca0525021f8071c092e0e9b00a68133c078a055f01f68117e108e0e32808dc032411be12690200815d41f0600c9046f849a4080205750900809b40eda124d00088426402360497074d8173c140a014f040f81e3c0fc6082d05c281462023700c9046f849a408020575090081db410760b630458823241316052505648131c0b0604a7073c838cc103e0847008d809dc04e60633034d81bfc0dc2016107db8065c12460275807f832aa02371201032181cfc0d46070305168058404ea011a811ec00340192057302c8815f4001e057f00698120c249a046905b1822c4119208df04c5849a415660d65011e8266c129e0e53000881e5c0fda088107d880b340876043f043d827c4246a02770136806cc051605e1014882f04066f0023001a408f60a8e000d0064815cc0b22057d0007815fc01a604830926843ac1aca047d055a814fc08f20e6f02c9811a40aa2054305b1822c4119208df04c58161c0a9a0ab302a78159c0ab6052502cc8158c0b2e053d06ed820ec0ade0549010d8122c092e04b5074d81614047e0541011e810fc099e058b02af838cc1e260863042f8211c1086056902b080fb40a7602ed01e280b540836041f020b815740a6e05770283815b40ad6038501bd80e9c143e0553019b815641e860521028e815140ae204d9048a8117c11c6058d02a5815e40aca0534811ec11a4001a00c9046f849a41566000f091a8100404da01b3011e81b2c0aea06d9013b81784051606d5015380f3c10c6116500f1415d616c605f2811ec49a4246a01b30136810040a4a08c900068032411be0b6304588262c0ade076d041d8493408d210eb055983594001e001103cb8173c047a03cf04318270c07da0e3301718322c12bd023f85fc80c6c18a606e0811ec49a40f2e01b301368207c1a22076d041d84934001a0b6304588262c0192061307198211c0af603ed021d808f40aea05e103198196c0d3606e1037c808fc259d023d839f81bbc047a05188309c322c059a087f04438228c113a050708178243c0a46046d8524811b40b1301cf039f415ee0366026d068881e940b12006702bd4086e0a4a08c900648237c16c608b104c5815bc24d210eb055983594159204c700e38129c1cf2123502008207c04da01b3010d81b2c0daa05e1036c817ce07a6043b01f64178604ee01cb08804086e24d201b30136834441076124d05b1822c4119200c9046f8262c0022079702c1838cc0f4a021b02c48019c0af605cf807f82cec0299006782e781bac0dfe003d07db8008c00c3006700304173e0396013900f18163e03f2016282c4c344404da01b3010d82d8c108e03ed021d81e5c0dde070300118286402aa005500a683edc01fe057a810dc086c044e057a82c1c322c059a08a3073a415ee0022076d05b181e94108e03ed021d814640aae0575837582f940dfd055780e58078c054e01f900f4807bc0516016305d2800d421320829090081e4412450519838f8190c0cd206a3037781c0c12460023013a82f8a0993000d0064815cc0b22057d0007815fc01a604830926843ac1aca047d055a811a411be1269046482acc1162052502648125407020d13052083d6c1cea123505078294402060291015381edc21860aa50a018281c18e201cb042c84e2c15aa102e8264c00340192057302c8815f4001e057f0069811e41aca047d07378120c249a0469046f849a411920ab305b1814940992048b024b812d41d36055703db81ef40aea122d028c8266a0aeb124d02348003416c608b104c5849a401920d65041d81db40ade123307c980a4400aa1235014380a24099e051902af81b3c0d960e33050b843e4108e0843074a415be107608b106b2821841f0a0c5482abc493408d2000d05b1822c41316126900648359402061235021f8133c1f620e5302af838cc10c608610688814640aae06ca82afc1e641e210557836a83dc41f1a06d902aac285c0a7302a7064b41466001a0b6304588262c087e0fb107298133c002207970788838cc1e260847042180fb405da041b028380e14074e0049029080a4c09b704d9014441326249a08b104648262c24d20ab306b281494159204c7025284974038e123501fac3e4c05ef07b700814071e119205250263822c41aca0faf07ad4040e0366098d05284034e16c608b104648034c0191) (ReplayFast.packedGroup 3 0x8bc3e340e5a0f15013b8072c0516110500e481eac0fba07d9008c812940a4204e3018d80d34007e0c1706ee81d7c1cc61049057a8045c15d60e15057f40c6e0e5a072903b481d9c0eca0763001d84ad4182e011708254046611aa072903968072c156606fb013b823241f3a038306b2814940dce0d1d018d84ad40232011707d5810f2039301e9005381e540df6076503b1827d403c607a303d0806ec035a0147037382ca4094a007701a68027c007e0b4f006f4046e11aa07290435802c40da20d5f00478015402d607ed04588046c0f460d4b00e440d2611aa0729043881b440fda00b1055981bec0e4e0663031e823241162052502458125c1ee2093507c680e140e5a03b70758809dc072a))
def a11 : List (Nat × Nat) := [(35,0x3bc17e0ad055828811402d), (48,0x9682b80dc03001780a804c00e), (51,0x38019c0b605702b00dc06b03081700b0057028013406a03001680a404000e), (105,0x7f83f41f00f1070033018209904201f80f807903801840b005002000d4030004), (129,0xf807002000f206803081600aa05002680d4052020), (139,0x57d0bc055829c13609704a42000ff07e83e01e40f107603981c00d506883381940c806082f41740b605802a0144099047022010e08403f01f00f207203801b40d406803201840b0050027813409004202000e006e03501800b405602601200880300120060028010005), (141,0x1fe0fd07c03c41d80e406a83441900c105602a013208703e01e40e0068030814009a048021010006a02901300900440120060028010006), (227,0x7f83f41e20ec06a83401980c1056026411408704201f00e0040), (236,0x7e83e01e20ef075038019c0c406082fc1740b605702b41500a4051027813208704201e40e806803081700b005002400e006a004), (269,0x3fc1fa0f807883b01c80e006603041580a804c821c10807c03c81c00d006102c014009004001c00d4040004), (286,0x10007e83e81b80bc03e01e40ea035), (287,0x7302d815c0a80538288108029), (314,0x15406a01940b805802a814809a035), (379,0xf807002000f206803081600aa05002680d4052009), (411,0x12805401a007003701800bc052024), (420,0x17809603fc1fa0f807883b41aa0d106603201820ac04c821c0f8079034016009004001a80a403000c), (506,0xf807002d815c0ac05402000f206803081600aa05002680e006a029), (559,0x1a00c706082c01440990490230114087), (566,0x70037c1b40d6067027813a061), (612,0x33b164c1740a204f0270084022), (621,0x2f00ff07c03dc1e608003c81a00b0038), (652,0x7c035816c0ae05401e40e807203501a00c805802b00e006a03001680a400c004), (666,0x2980ff07e83e81e20e606a83301920c1056026410e08403e01c00b8050026812008000c), (668,0xbc838010006102c015c09e020), (682,0x7c038010007903401840b005702780e006e020), (683,0xf8070035819c0b605a02a00f207403901b80d406803201840b805802b814009e03801a80c0052024010003800c004), (687,0x4001fa0fa07a03541980ac046822810807c), (695,0x10007f83401980c105802bc158099045021c108040), (696,0x34f164c1740a204f0270084022), (698,0x35c1a00c9062026410e048), (701,0x56905d02b814409e04e024805c012), (705,0x8003f41e20ec07203401980b0056028811a08a04201f00e000c), (708,0x1be0d606701840be04e), (711,0xb083380dc05e028013c09400e), (743,0x7203300e806c03401940b8055028013404800c), (752,0x1f00e003c81d00d006102e01600ae05002780e006e020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4c702a8c1c44094a07a30371414ee087e0795046f82d8c0a4a00f5023c811f412b2054302638160c0a760f57043d824bc108e093282a1c1fb40f2a08df024b83a6c126a04cf00638141c1e220a0f043d80534108e0541808280fb20a770c6d02c183c4c06af035701bc40dde26620019046f81c3c0e26044d01368125c044a044f03c281adc118e11b88069c3594001a0b6300078149411620ab304648034c058e0541029d8125418ce037701ba8150c11be098b02898394c12a60fb103c2810fc24590513845880e04076e02c708198153c0fea0dc30148807a4050e0a510144809bc0e0202770281814240e8e0a0f028980b7407a6043b09018281a0a9f06bb035f8153604da000500d98040413ad054384a6840cc0401053b816382324156608b106b28003416c60543046f8262c0a7609bb04cd8253c1ca60225005683ec40876043f04f8826f404ee03fa829dc003416c608b104648150c11be098b087582acc1aca0525041d815bc0a7e053b022080dd40906001304af8285407060f6d07ef838cc1242084702a5c334407d5053b8006811a40a75053f846f8232411620525029f414ee227608df018d80b1c0a76001303c28370c1f260291036b81ccc0e020a17011283d8c0e8e010502ba414ee11be02c7035d81ac40d7e02250136806cc0872047d029d4150e063602c7046482acc11620b630292818f40cc6094d039380a140df606d100588004c0fea07850156808941abe0291002a836441ec60287050b830340e560105013781cb4076e0437063e82e64059e099682a0c034c058e08c9045883594001a0b6300078032424d208df04c58150418ce037701ba849340fea054302a4c22c418ce03750926823240a4a038101db80e54071e0377062a8125415660d65041d840cc246a0a51008180a440f6e0aa500198005c18e20859007b830840a8f0631032c81516224e0bce82a0c003416c608b104648032411be098b0875835940a820375024183f9412be0e5301c183db401ea0e33091a8210c23d10541800682d8c116208c900648237c13161269006980b1c1aca000f0234849340a820543872983ec4087e02f7891a80bdc24590541892682d8c116208c900648237c13161269016382acc1aca052502b780fd4246a053f807a811e408fa0e6f02608046e087e083b05b1822c413160c6d07b6838cc10be0847042184ca407da02ed02238045e083a050a8069c2324156608b106b28003c0a4a000d00698045c11be048702348046c092a038106898170c14820c5501db811f4094e0f5b028880e5c1cea05090507809bc037b053f04a9826ec037a09bc829fc14ec00260785029e839fc0422057507e4846641445053d837681c040e7a07e7001182a7414dd053b835d81afc000a0e7f0080815d403021195015180a2a0237000d008b8121c08d20b6304588232411be098b006983594001e031b008d8254c1376099b07298004c0f0a0aa507d883644083f043f04de4046e001a011702438034c0b0e000f02be8107c02350487824180f22083f04970245812440a4a08c9046f8003416c608b104c5815bc1076031b0559835940afe059102348107c002607850919810f4087e00f5023c839bc1d3604cf02af838cc108e084301f680bb4078a00070594410f60f0a052504648237c16c608b104c5815bc1566123301488030c0e66026d073f810f20187078509198019402aa0013068881d940ec6083b058f80c6c11be076903b3823241aca052506c881b5c0dda0701057d838fc00460ae901c28030c016e0e6501db80e3c072e0b01057181d6c161a048704fa801740fb20cd50253837741cc60ae7057e82bfc035a0e6b00a7804dc0e7a053781e7814ce10c604068243c2bec15d20e65058082b8c0eb60b0d046f81e940f46079f039e8377c1bba04a301e78398c080e0ae7073583332083f046902a88150c1aca10eb024883a840a7e048b02928232411be0b6304588262c0ade0549041d8151c0a9a0ab302a78159c0ab6059502cc8158c0b2e053d06ed815cc0d7606b103598435c0416043f007a811e4096a0fc5073783a6c0b0a054102c98133c0b16055f071983c4c10c608470421815a40d7a056101f6814ec05da0f7100828001c0836041f020b815941f1a055d029b815dc1f4a056d02b581b04232a038501bd80e9c0396058d02a983a9417e6055902bc8152c0a8a05328105c4dfc0415011b806981d94001a0b63045882324022e08df04c581d8c10760b1f0292815bc06360ab306b28003c159201c7049e8131c0906047d0253811a41a220583008d838cc00260785091981e9410be0291003280724069a026d073f83644087b028b02ba84662069b076903b3835940dae06ed038082bec00460ae9068e801741cca039701db80dec07060349858082e4c19a5031b83ca83aea039308c902c183f62023706bb035881af421ae06bf000c809b4036604010108815d40f6e05e103604045e01a608c9045880034129a0117024a8319c2066011981ba80802022f000d006980a14156606fb015681e14002600b1039381e540ed20af3073281d940c7a0763033182c7c129a076703b08232411620d6505b18003c0a4a06d103f68357c014e005506c881cac022e056f00e381b9c092e093501c2802dc132203b701ba80e3c072a039707d182c041f4a0ae30476812840eb60ed90586824141206011908868334c059e0eb1063e821941fae072c808cc1bec129a07a503d180b2c0e520e97008c4045e001a00d3039381e54050a001303c2802c4001e0ab3037d80ab40da20d5f06c881cac00aa00a701488253421d608c9045880d241f3a0383008b80dd4142a0c77078380e5c02330b6d06f981cb2022f000d036881c9c01a6028503f681e140162000f055981bec055a0d5f002a82324129a07950009836440e56029101a483e74070a0bad011380144209a008f087583eec06f608d50394821ac034a006500b58029c0eca063d03b18198c163e076903b381d841aca0b6302928046c11d608e7047483dc4022d) (ReplayFast.packedGroup 3 0xafc4cc4133a08df03ca81b34003206b703c28156c00aa016b03f6810fc16c6052500af824bc000e0b290082815d407da03e7038a80f3c07ae03d9023e81c4412b207a300e5831b402ce00c7055d4057e266206b703c281c341aca0525037b80d5c02be055d87dc831b20ab7043f05b1828bc05d2084b0003814ee07da045781e282ca202bf070d021f8237c133a133105b18302c0426098501f381c5407b203c5013b8115a029f005500f4805540d9a06b703f684cc40f0a070d021f81c3c0f2a08df04ce818e41aca0b630292814ec0f8609f502a98125c126a00c702a8811e41f4a0a0f00a68053c03c6010500af80fb40ab303cf03884154612760e8b02a84154e1592))
def a12 : List (Nat × Nat) := [(97,0x1fe0fd07883a81a80cc064830416c0ae05602a014008a04382100d8068030814009a04001c00d4052005), (105,0x1fe0fd07c03c41c00cc060826410807e03e01e40c2058028010006a018), (139,0x10007e83e81d80dc06a831412a07c), (140,0xd406603201820b904c82100f206102c012006a005), (141,0x4001fe0fd07d03b01aa0d006603241820b0056028813208704201f0090018), (167,0x9483fc1fa0f807883801aa0cc06002c01580a804c82100f807003081600a004802000e006a018), (175,0x4a41fe0fd07c03c41d80d506483001580a8050026410807c03c81c00c2058028013409004001c00d405e018), (222,0x7c03901a80d006703301920b605702a013208403c81d00dc06803081700b004801f00e006a005), (228,0x25210007e83c41d80e406803301820ac051026412408a04201f00e00500180080018008), (261,0x7f83f41e20ed06a03301820a8050024811408403c81840b005002000d4050005), (379,0xff07e83e01c00d4054026410c08404001e40d006102c014009a04001c00d4052004), (397,0x6602b001a005), (420,0xc9857d05d028813c09c03080e8044021), (422,0xafa12e08003fc1fa0d406082d81600ae056028013c06e0308150080030014808401c005), (427,0x7c030017a0b905b02a0070035), (443,0x3fc1fa0f106a03301920c004201e40c2058028010006a02d), (527,0x1b20c904c8218108054), (542,0x3fc1fa0f807883a81c80d406603241820ac054026410e08403c81b00d006102c014009004001c00d4052005), (555,0x2520d5064831410802400a0030010005), (579,0x1fe0fd07883241820a904c82100f2070024010006a018), (649,0x10007f83f41f00ec07003301920c105b02c015a0a804c821c0f807903881a00c205802000e006a005), (665,0x3b81a00cf065031810e04e), (667,0x3b81a00cf065032410e04e), (669,0x2520d806a83401920c6044021009002400a0030010005), (670,0x6a033816c0ae05401b80d005401f00e0052008), (671,0x7f83f41e20d506603241820ac051026410e08403e01c4090018), (672,0xd8068032418c088026812008a005), (673,0x14c09604001fa0fa07883b41cc0d806a83301920b0056028814008a044021c10807c030814009a04801a80b4052005), (674,0x5d02b814409e04e02481140840170048014004), (675,0x1740ae0510278138092045021005c004), (676,0x3fc1fa0f807883801820ad04c822810e08404001f00f206803081600a004d02000d4060004), (677,0x3a01a00c906302d01580a50510220090024), (678,0x7c035010007903401840b005502680e006a005), (679,0xf806a033015008003c81a00c205801c00d4050005), (680,0x1fe0fd07883a01a00c005801c008000f), (681,0x2000ff07883b01a00c005801c008000f), (684,0x1920c7060021c09c040), (685,0x9483541a00c905c0280132087042012006a02400c0030010005), (686,0x4001fe0fd07883b01d20d506482f014407c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x525023481adc0f0a017704618267c0f4a0863043081c440dc607e706e1806240522016b052880a2c058e096f0520811f4094e0185038a80774039602d783bb817bc02c1018585d0840bc06b202d7064a8227c1ce90177899881c4c0d6e078501368004c04220005032e818e40c6e065f058f826740e1a069d03858124c11b60d65029281b340f2607ed055280624052201e9002a82ca414a2028b008480b1c0aea0f33038a8077410de08bd05298309c0dc60a0f00c2805dc032a0aff00f182bac0fba07d905748398415ca0ae303ad82c3419a6088d06ee815ce016e0d6a80eec05ac03120713026382b240aa604a70388827d4039601dd00b08065c0309056580698236c1aca000d05b18003c0a4a08b10559823241316038702b581594069a094f0729826f4015a0fb107f2809b40876037504f88254c04ee0785014580a441f69034d800680e1c0ad60b63046d823241162098b08758124c1aca0525041d8158c06f6038101c183f3c069a044101ba8120c090e0a15017782a5c1a32032d02e08210c08920fe281a6c22c4001a03870875815ac0ac6038307e7840bc0702038503b282d8c11b608c904c581d8c10760b1f05598124c1aca05250234815b40f0a0573036b81c040f2607ed055280a4400ca0747050b80b1c12de04c70564811e4094a04a7039e808fc0dda07a302ab80d3413e9057383c28004c119204930136832d4011e0fd282b6c1ac40d7e0019013682b54196a102f014b846540515056b85b18236c119208b104c582acc09260d650292810fc08a603bd025b82e241f620479023e8394c12b20f5702b1815d4109609c705178133c074e0569878a814820acb000d00078034c070e0b63046d823241162098b055983594246a026d02b2837b4242a121704a78394c015a089104408224c11120fb107f2810ec06ea09f10926809dc05160291086181e040acf11ed058d41596246a000d00078034c070e10eb0464822c411b60d6505b18158c07020383056a8159406ea0483050a80bbc1a32032d042582b0c002e054a82b2c034c1162000d000780e1c0ac6038105b1811a40005056384648124c11b60d65029283f2c1f820fb902654158608f2002b823e839520007124d041d848d404da08db0464822c4131610eb05598124c1aca0003016381fd414a20291014980a5c054e0ba507e981edc020601df00f083f54036e01ab01c280dec07060ad50817800ac0022062d032b81b64163201cd077c400ae0f5e083b06b2832942132008b058c82c7416120b0d03ad82b8c005607c90400801441c69002b83b682c041c7609ab00e6829340e3a03cf04318409c1b750003892681db41076123501368236c119208b104c5843ac1566049306b2814941aae04c70564811e4094a04a707e5808fc1a22038501bd80e0c1a2e0ad508178000c0f5e07a903db8155c01ee009503f0800440056062d032b81b241f0600ff058c80a2c036e0b1d014a838d400bb00dd002e4025600ce029100328023c0516008b013b8025421ea073e8033c3444174a003502608008c00ce06c882abc1db410be02d904c780bb200cf0023013b81b940c620659014582cfc052602970028841340116080100224012604da01b3007f8004400ce008f00248022a01ff06cb036a817840db1006780d98344404da00350260813740dfe06cb00d98344404da006702ab803fc254d04dd8011817840dd504c183778008c0e0500038688849341076026d04648124c1aca0fd301488015400ca008f014583e0c0022109904f9832941946008b000182c64163a0b09058681d6c15c60227003481ff4100206ff06fc81b82044f1201072e82c0416220277071d401261a220055065280a440516120103cb80124209a0227068d809cc0a310387846482acc11620493046d835940a4a094d006480a140df600b103c280ab4070e103303688357c052204c101ba83fe41e0e04bb051981cb2098307850058823240926103303688357c011e029103f68114c00260ab3037d8198c16c608db04588262c1aca052507d480e0c097602c705148285c04de072d04e384c2c10be0c82825dc0e0c119208b102498236c0a4a128307d640e1e156606fb0156803240f0a001300588253421d608c9024981cac04da021107ea80e1407020cb503688053e011e0d5e8069c3594001a0b6302928034c0e1a133104ce81c3c11be014f046181254070e048304b78084c09960e09038a81294094e0711037181e8c0396047304c2812fc07b207c304d040e1e029e0495006984cc40e1e079504ce800340e1a065f031c83594001e0525023481adc0026078501c380b1c0fea0dc3014883644050e02890389809bc097607c304568229c202104bb80f481254118608df02928156c097e04bb023c811f412b20c6d028580d5c141e0447026e807941b1a046b0291412fe087e08df05b181494130a03e702658212c07860d8f07ab40e1e266206b703c28004c08d20495046181e540e1a08df04ce8359416c6052502e1829040aa60479023e8127c1a120e7904ac8370c103e008f06c8827d40e2607c3021f83d5c099e0c6d02ad80e1c071603570497839cc000e041501a7c0234069e04cc80a7c034c2662070f03ca800340e1a08df04ce82d8c001e06cd01bb810fc029e02c703f880894097e08c7024183764042600f501be82134108e03cf038a81f0c0f0a0711074c8325c0dc60ce100f5816ac140904bf8366808940fe21331000c81e54001a070d046f826740a4a0469035b8370c0f0a0f63071f80414018e03ed01f380f5c0982047d00afc256418d9014f80068034c0e1a06cd01bb810fc2662070f03ca8237c133a0d6505b18053c118e0cb90241832dc1bb204a502518129c042600f502a880f0c109a03d9037181c440e2a07c3093881f9c0396078506ce4053e001a00d3038681b3406ee043f0998800640e1e0795046f826741aca0b6300078149408d206b703c281fb40066005500a7821d4117a06e300af8125c097e0935022c80f9c00fa045680afc057c0e19) (ReplayFast.packedGroup 2 0x493046d82d8c001e0525038980014030a08c70241825bc042604cb070481c54094a04a7038881b8c0f46057701538302403ba0013000c8007c0d9a085d0173415de04da0a51014384cec015a035984f380c9203bb01cb015080a9c02c209ab01ec813141645018582b284cc40e260005013682674001a070d032f8034c092608db06b282d8c001e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x45301de812dc17120cb7023c811f410960847023481adc12b202ed06eb8004c0f0a0c6d04e38295c000e06cd0063809bc0fda09f280c2c1594133a1331000681c3401a6) (ReplayFast.packedGroup 0 0x1858998800340e1a00d302498236c16c6000f029280614087e))))
def a13 : List (Nat × Nat) := [(1,0x1fe0fd07c03c41c00d406683241820ac054026411008704201f00f206803081600a004001c00d4030004), (21,0x3c81e20ea07483981920a2), (36,0x7c03901c00d606702d81680ae05602a00f207203701a00c205802a814009a03c01c00d4052020007003000c004), (46,0x12e05701b806e030017809803e00e), (51,0x2500f806b02d81680ae05602a815007903a01a00b003c01c00dc06a029012003000c004), (74,0x3e01ac0ce05b02d015c0ac05502a00f207403701a00b003c01c00dc06a029012003000c004), (105,0xff07e83e01e20e0066026410807e03e01e40c2058028010006a018), (127,0x7c03801ac0ce05b02b00f207403401840b805802800e0058020), (167,0x9a81a007003501680a404c008), (175,0x2000ff07e83b01cc0e406a82f010e07c), (187,0xff07e83e01e20e006a03341800ac054026410807903401840b00500240100070035), (194,0x3fc1fa0f807883801800a004c821c10807e03e01e40c2058028010006a018), (238,0x5e41d00e00680338192088043821010007903701840ae055028013c09002400a0038018005), (275,0x188c1ac0ba05b01e40ee03a), (363,0x1540a7035019c07703a01b80bc05802b81540a004f00a003801a005), (422,0x7f83f41f00f1066830413208704201f80f807903401840b005002000d4030005), (423,0x2680fa07b03d01e60d205b82d00e403c01c00d4048014), (428,0x1d00c005c02c0152088042010006c028), (451,0x1fe0fd07c03c419a0c8060826410807c03c81a00c2058024010006a018), (605,0x7f83f41e20d5066830417a0a204c821c0f8070), (607,0x3fc1fa0f107603a01aa0c9058028814009904381f0090018), (608,0x1ac0b60570158052027), (622,0xf8070033815c07903a01a00c205c02c015c0a003801b80a404e020), (683,0x1d20c9053028013e09904a022010e018), (688,0x1e40f107503a41920a2), (689,0x3fc1fa0f106683241820bc050021c0f8040), (690,0xff07e83e01e20e0060826410807e03e01e40c2058028010006a018), (691,0xda05d028813c09c0450218108042011002800c004), (692,0x8003fc1f40f807903b81cc0d605f02d80fc079), (693,0x7f83f41f00f106a83341920c104c82100fc07c03c8120080018), (694,0xf806a032416c0b405602a014009c04c821c108079034016007803801a80a0030005), (697,0x12c05600ec06a03001780b404800c), (699,0x17807c03a01800b0054826411008404001e40d005802b8154080035)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cf043180fb4078a052302d8c325c2051032d824a802bc0fbe0497016483c74249a0f3d032b81a640c5a076d036782b140db20eab030b81b5414d60c97013582ac2012f07df005780b241e3a0495024b8122c0922043f046f820f416c6098501f380f5c109a03cf01ec80f140c2e08c7030c832e4012e0f3d02d881b640daa0f75064b80cb403e6036d08f84025e118e083d016481f7c16c610a7004b84234053611f0830cc0b240fbe00af02528129c02e60f3d036c81b540d920c9700e583b1a0c2f07df005780b241e3a0495024b820f40a4a124d079e81b640daa0c970291c07cc1dba00e303d7803041ebe0fa48206c122c16c6043f03098237c10760839041e81494042610f3023c812d41d360f4308d78148c103e04cf02068290c1ca2046302668232c19c60f04830ac0b240fbe00af0292846ec18da0f1f055c4184e11be083d07dc8261407ce03d70302c0f0c1cdd0511846f815d4042608f3023c8256207b7000d00078034c07520585016481f7c015e00c901ed8143e092e049502f340f6e001a0727041d820e4107a02c903ef802bc0a4a0597046380f6c08620f1b026f8138c09ca1015076c8338c099605b307fc814440a1e0d8d03e68217c1e01043183fb81fa40a5e04c681edc00340a4a0597046381c9c107202c903ef802bc16c608770435823540e5203db014d80a9c156e10af00f08325c0da20c150396831f4059e043103f481b9c094a030901a5824a419c203a1019883dc41e090431841d820e4015e0f1b06428482c190503db82928165c10ee1071037d823540e520727041d820e4059207df005780a1c051209db0135809ec0e5a02dd021b824dc1cda03db063683c6c1e3e00c103f7828fc0da2120b06c640f6e10ee0b630396831f4059e0437016e821ac10760839041e8149409ca1015064183e2c114a11f7065e810c4181603db020b816cc0bf70eb707374165e059207df005781ae40b3207f300f48469a0b0b02c900c2811140b0a076903b381d940ec608df016481f7c015e0525041e820e410760b1f02bf8231c0906021302fd846ec09960e0902528129c0b2e029b01538038c190a0de300f0802d4018200bd03ea8283c1022050502718139415fe0ddd05758398c15ce0af7075582bf20bf702c903ef802bc092e0495078e83bb41d5606d682cbc0b24015e0b7f014380a240e6607470133809ac04e6060482bfc0b240fbe00af07f98153c1d5607f303c28176c1dba0edf007480a441bc60ee1036b40ea601a6000d05b18003c116208c902bf8236c131603a902c682534087e03bd07d8832dc1ca6095306f78165c1281058d8249822c416c6052502c683fdc087e03b105f482e220753000d05b1822c41192057f046d8262c01a602c903ef802bc001e03a904a6826f416fe0291014a80a9c03c205ab01ba824c41fcd05ab84648236c0926052507a4822c4131607df04a9816ac08f2047d02f9827c4192e01cf04f58128c0bf60def06c5825020bf708b10729839bc1fca03ab028e417ce12a608b105c3810ec129e0fb102dbc35cc1ca505ab82498236c1192052506ab8132c1c1204a504f5827bc03960fef04f882e1c129d03a982bf8124c119200d3000682d8c001e052502d580ea4246a05c102ed8120c0afa05b706ab4176e201a06be82e0c0b24052201e90664842ca0753000d00078034c0afe05ab041d82d8c116208c9046d8262c092602c903ef8149404da0eab05bf80a9c1e4a10b300f0816d40b820479023e825641e460a5701c180ec4075204d508f48243c05b2118682e0c124c21660f2501368236c119208b1016481f7c001a0b6302928355c099605db02fd812840b82038301d880ea409d611e9028f80b6c0bc3090f078a41706092608db02928278c0a0a085b07f8416d611b608b105d0840bc06e203b1000483f44139105ab824982324116202c905b1803240e560527013682dfc052202a70792842cc0b32037508678401406c2038307e741666201a06b882bfc2324116200d3000682d8c001e057f02ca8253411be043f04c583ec41ca60def04a082dbc1a82059783f7835dc059207df0057835e41b1600e701488284c2196028882cac232411620b630292820f41072083b02c68237c087e059302488125401ea0479074d82564099e055f071983c4c108e084301d880fb405da041b07d24164e11be083d0464814941fd60479023e825640237011b01c0831b20b2308df041d820e4107a08b105b1814941742102f02ba8084c075603b101678106c08f2106107d2848fa0b1b1037045880b240fbe00af05b181bec0b0e03750783828bc0e5a084304258276c04ee02a704be8325c182a072902c5c2354135d0587881b81bec019202c9005781ae40fe6078501568370c1452029100f4809bc13b610af084181cb20aff02c902bf8161613760eab04de415fe088a000d00c28237c11920b63041e815e406ea048302be816dc0b5e093d024883dd4065a084d01f5816d41c9d057d824180dd411be08c9045880c9418660849060880bbc06ba089d07e7415e6059207df005783fcc0a9e07f306e180a4403d2028900f0815940bc61175064b809e4039e039108c5813da0acb02dd01e9810ec1e7612028222c0b2424d20eab091a406160e4e052700644034e001a0b6300078359401a608db02b2818e40cbe070d04ce806140f86087504568229c19060445021f80ef4096e0b89065b815d408fa03cf023481c541e1e0f09038880a9c058e0c968222c2674001a070d02498236c16c605250389811140906096f0109838240e2a0711029c815da088b071304ce84cc4001a070d02498236c1aca0469035b805dc03320715016b80a441b8607f5022240b5e0d6e078503898001404da0525052880a2c058e0d1305208154c0e2204a706848072c1b86018900b580b5c13e90411849e825bc0fea0089804480a1a033307850002809b411b602dd01e9810ec0aea0213047980f04245e0f31016380a2c14820d09073c8370c0312018300cc8104413c9018582b2806141339) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4cb04f58230c192e0605876a8266a0ba308df01ed81dbc0d3e0d8906b6824fc1b0e0f450566834e4118e07a506c28360414020b4a81edc237c1f720985063980f4607a20604804bc0034001e00d301d481614059207df005782d8c0a4a03db021f8184c0c2a0497024a81034012e0eed036c8185c0fee07f303008120c0ba10617824b81254059207df005783bb406360f1d041e8185c1bb20cb701eb80f3c078a0e9b036a83d7c099e0c9707598141a0c2f02c903ef802bc0c02078506e183b7401d20291085784f3a012f0495041e8025c0fee07f303f781fa423b206c90291c12941971009783ef802bc05920f1d024a8125c087e08df041e82d8c0a4a00970241811e4096a124d079e81b64065a) (ReplayFast.packedGroup 1 0x30dc231c09060dd90704827ea079b04df04a68237c0fbe052507dc8261407ce03c30737839e4079a))))
def a14 : List (Nat × Nat) := [(68,0x7c02a010007903a01a00b003801a80c0052005), (75,0xff07e83e01e20e0066026410e08403f01f00f206102c014006a018), (105,0x7f83f41f00f1070026410807e03e01e40c2058028010006a018), (141,0x2000ff07e83e81d80d506803301920c1058028813208704201f0090018), (194,0x7003501980c804201e40c20580280120082035), (204,0x3fc1fa0f8078835c1a80cd06483001600ad054028813208704201f80f206803081600aa04801c00d4052005), (363,0xbc03fc1fa0f807883b01a80d006002c015a0a803f01e40d006102c015c0a004001c00d4040005), (406,0x3fc1fa0f807883b41cc0e006b035419c0cc064830015008704201f00f206803081600a004802080d4060004), (468,0x7f83f41f00f1070030413208403f01f00f206102c014006a018), (486,0xff07e83ec1e20ec07003601aa0c0051022010c08404001840b00570240104070035), (488,0xff07e83ec1ae0d5064831c18a0a2), (493,0x1fe0fd07d83c41ae0d50648288110048), (518,0xff07e83c41da0d706a833019209904381f8090018), (520,0x1fe0fd07c03c41d80e806802c015007903a01a00c205801c00d4052005), (536,0x2000ff07883b01a00c80580120082031), (546,0xf8070035019808403c81a00c2058028010406a004), (647,0x7e83c41da0c8060020009004101c00d4040005), (648,0xff07e83ec1e20d7064826410e048), (657,0x3fc1fa0f106482bc152070), (690,0x1780b003fc1f00d7064826410e08003c81a00c205f02c0140070020), (700,0xff07e83e01e20e006a03301920c1054026410e07e03c81a00c2058028010406a005), (702,0xf106a03241820a904c822010e08401a80a0030005), (703,0x4001fa0f807883801a80cc06002a010e07c03c81a00c2058028010406a005), (706,0x7f83f41f00f107003501980c004c82100fc07c03c81a00c20580280120082035), (707,0xff07e83e01e20d5064030415009904382100f807903401840b0050024010406a018), (709,0x3fc1e20de067831811c04e), (710,0xff07e83e01e20e006a833418209904382100f807903401840b0050024010406a018), (712,0xff07e83c41ae0d5064830413208703e0120082018), (713,0x3fc1fa0f107603541980c9060826410e08403e0120082018), (714,0xff07e83e01e20e006a833018209904382100f807903401840b0050024010406a018), (715,0x2000fd07c03b01aa0c806002a00f807903401840b0050024010406a005), (716,0x12806402a00f2068024010406a005), (725,0x16009704a01fe0fd078838019a0c906082a0132088043021010007e03401840be05802080e006a018), (728,0x2c00ff07703801a00cf063023810006102c015c0a0020), (730,0x7e83e01e20dc06b835019a0c9060826411008704201f00e8055026010406a018), (731,0x4a0150092045021810806801b80d4060029), (736,0x12907f83f41f00ec066830413208703e01e40d006102c0140082035), (744,0x1fe0fd07d83c41ae0d5064830011008003401840a004d02400e006a0300100048014004), (749,0x12806a02a00f206802a010406a005), (752,0x3e01ee0f5073035816c079), (761,0x2500d70648304150099045022010c08403400d4060018), (765,0x7f83f41f60ec07403981aa0c405682a4144064), (770,0x2c20c0056021810808002080e006a020), (777,0x1fe0fd07d83c41b00d5064822010e048), (778,0x1fe0fd07d03e01e20ec06a832418007e03e01e40d006102c0140082035), (779,0x2000fd07d03e01e20ed07003601aa0cc064830011008703e01e40d006102c015c0a004802080d4060005), (780,0x1fe0f107783a81d00e4070035819c0c005602a413208704201e40d806102c014009a048023010406a004), (781,0x4001fe0f107603601ac0c9054828c110048)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87016481f7c015e001b0329819e40c52000d03438399c11be11d704a88003c018208c7024180c0c130a084b042680f3c07a6068b03478325c039601f30153825f419920287050b809e40d02036906428038c156e039f003f801c40cfa0363024a82b1c06a204df030a40da606d203a981c880d92060702c903ef802bc0ca2062903138194c163e0b05033c81a1c1cce08df029281a3416fe0eab01538317c03c20493026583824094204a50345819fc039607a301d481a3c1e8e0c730082c0efc12b100c1816481f7c015e0679033b81a140ca2062903138194c163e0b05073481d7c0d0e0e6708eb825440a4a067b00698004c0f0a029100f48015425160cc905bf80a1c1bc6068d0133809ac141e0ee502818142c0182038101bf8137c09c2061307dc819f406060b1701e581e4c209a0eb505894021e00360951000681a1c0cf2000f034182324079a008700828120c08fa0fb9033d813ac0fea0f088082c114c092608c90329819e40c52068707338237c0a4a096f04c283a1409960e0900828212c108e068f07ab81a2c03f20c97026881f0c138e050306678138c23ee0a1c8275c124c0d0608c908eb82544001a0687033c8149408d200d30148805ac020a047d07dc83c3a020b0653033c818a40d0e0e67046f826141d0a04cb070481a3c094a04a70345813640cfd0087800d81a0c119209510275812540cfa010503f681f94010d0105800d813ac092a067d02488475c0d12079501e681a0c11920653033c818a4001a068707338237c12a20525008283d4c0906098501eb82134108e03cf01e980f641d360959093881a2c0d1e04cf03c28072c189e07a302af83674096b07c3043d40416003611d70275812540cfa0019024b81a240f2a03cd03418232412a2000d0343819e4001e05250234819ec01a6078500b5807a41c7e0385008280b1c0a220479025a83ee41f4a0a0f07d180edc1e86051d03e181a3c039e01e28288c1a0c11920653033c818a40d0e0e67046f81494130a093b060182a0407a604a70345819fc0d1e04d983d1825d2020b01e901488475c092a067d000c8125c0f2a0951000681a1c0cf2052507b180a24020a0511023c812d41f720e9b07d2813641f4605208288c194c0cf2062903438399c11be052504c2831cc07ae03cf034783e940d1601cb0278c283c140d04eb800d81a0c1192000d03438237c12a20525027580f6c0cf60f53024181fac127904eb800d819e40ca6000d0343818a412a2068301e6813ac0d1208c907338237c001e0525023b83d4c09060985049e8132c1c1203d3025381a2c0d1e07a304ba807e404c20c97012a81f0c044a0f5c823bc19e40ca6000d0343818a412a206830275811a408ed04eb84648399c11be05250163825bc098e0fb907bc831b4143e038107b6822a40917085f043d411de23ae00d30148819ec0f0a0013034481e540d0608c90329819e40c520e67046f825440a4a02870137811dc0f86048b07dc831b40a16038107b68111c10f6085f050f4122e0cf606830464818a40ca6052507cd824f40996067d07ad8031c2025047788eb8034c052202870137807a40cf60785034481e540d0608c90329819e40c520e67046f8149413ea0f2d078c81e9409c604e507dc8140c146e0f9b0208c3db410f503cd800d81a0c1192000d03438237c12a2000f029280e34092603cd01ed819ec1ea6048303f58355a07b707f503f384624098d03cd80078006c071a068308eb82544001a0189086c81a0c11920f530249814940d0e0483070481a2c0f4608df02658128412de068d013680a1c052e03a903e1838340ac6038501c080f1e247a0cb481d4c0a9c052e02a303468001404da0653033c818a40d0e0e6700ef8325c141e068f063980efc12b203a902828295c1662038503b9832d20313038d02498475c0d1a0005013681a0c1192000d03438237c12a206790292811a40cf600d3000981e140822018901488023c1f72028701638131c159204a50345819fc0f4603a904fa81f0c0ac6038501bf832d20753068d03c981ddc0cfa018101c0831ba071b11d703468001404da0683000681a1c0d1201d700d980404092e018100c48029408d2067b03c285052014b026d00c080a8c119208df0241825bc139a0a51014380294016610d28069c370c0cf5001b800781494001a0b630069802bc0fbe02c901d48006c0926008101ad82534087e03bd025b846ec0c2a0cb707dc83d1412a5035b824982d8c06b6043f03098185206b7083b041c820f4092608db016481f7c015e052500648165c118e043107a38137c09c604e5080a83b6419c604cb07fc839e4018204eb040d80f1c08ee0eb701ad816cc1e66038c8040c124c059207df005781494010211bb01e6826f416fe029b0153835b4156e00e306428378c03c2099b005a80304017a07d500d58230c178e121081e6c02bc0926052507a38139409c604df00408236c16c6083d041c820ec0a220fb9067180f34118e04cb073c80efc07d6084b0423847ec10f503cd824980b240fbe00af0292803ac079a078506e183b741e4a0ee481e6c0b240fbe00af080d81afc0d8208c305bf83824054e035f864b81af201d7076d041e8124c11b602c903ef802bc246a11d9075582dfc05360291015382adc01c60c8505d28378c1e4a01e1005a80304017a07d500d58140c012e08c3042e80d0c07ee035f063f4025e0d9e062d032b8293201030493046d80b240fbe00af0292803240e56052705bf80a6c052202a7055b816641e4a06d1046382174086203f7007180424018204f0800dc0ea401a602c903ef802bc001a0b630007814940b0a009704a6826ec087e03cd02488122c092e0495079f8266c127e0953005d81fbc156e08c702418376401d601f3014d849c4157a10af066480a1c05120b6704848006c01020f410665829b2079b094d046f8431c1bda02c903ef802bc0a4a11bb030a80f3407b605d106c4835b4127e0d6907a282b34118e07a50500835fa079b094d03ef8149413e203cd049f8186c1e89) (ReplayFast.packedGroup 2 0xe77026683a940dfe06cb00e5835141aa900c18249822c4041601928043c2d94119202c3048d838240d7e06c1086b81af4036a13f0800dc0b0c04d20525031e81c34129a00c9014282acc1192001303c281bec055a0a2905b2808341aae13eb060184ffc05a2025e8007c003400360687046f8021c001e07f703f981fbc0cf6067d02418170a001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x213004381244092e04950249813e409da04ff02b780edc071e00c101018083404120cbb012f8300c1db205170934848d407aa081f00dc8211c01e603fd071980b34110e) (ReplayFast.packedGroup 0 0x10f10eb055983594058602690292820ec0eda))))
def a15 : List (Nat × Nat) := [(7,0x1fe0fd07c03c41c008403f01f00f206102c014006a018), (13,0x7f83f41f00f1070032015009904201f40f206102c014009004001c00d4060018), (64,0x7f83f41f00f1070035019a0c004c82100fc07c03c81a00c20580280120082035), (67,0x3fc1fa0f807883a01c00d406803241820b0054028013208a044021c10807e03e81e40d206102c014009004001c00d4060018), (75,0xac02d00e805802200f007000c004), (82,0xff07e83e01e20ec06a03241820a904201e40d006102e01600aa04402000d4030014), (105,0x12805402600f206801a80c0030005), (117,0x10007e83e01e20e006a03341800a804382100f807903401840b005002080d4060004), (130,0x7f83f41f60e6066832418a087), (196,0x3fc1fa0f8078835015009804201f80f807903401840b005002000d4060018), (429,0x7f83f41f00f106a833418009904382100fc07c03c81a00c20580280120082035), (431,0x2c00e006702a010006102c015c050020), (436,0x7f83d81820b7054829812c036), (454,0xff07e83e01e20d4066026010807e03c81a00c2058028010006a018), (468,0x7f83d81820b805b829812c036), (483,0x4d01680ac04c01e40aa03c01c00d4030005), (493,0x2000ff07883b01a00b004c00c4052018), (520,0x1a00cc05e82c01580a00470228110084), (571,0xff07e83e01e20ec06a833015009804201f80f807903401840b005002000d4060018), (581,0x3401600a004f8230110087), (602,0x1a00b00470230110021), (620,0xa7032418e09804381b80c2057028013c05e018), (629,0x7f83f41f00f106a833415009804201f80f807903401840b005002000d4060018), (632,0xb003f41c00dd04001840bc058), (648,0x5381fe0fd07883a01aa0bc04c021c0e00610280120080018)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x62903438399c05860a5f04bb80f0407d5029b83418475c001a0469033d81e14048e0287014885052048f06790106805120037000f016180034003600af005f81f7c048e00e901fc8237c0906029b055b8038c0fee07e9065c8170c2345029b81fc8120c11be08c703ef802bc0586026900f980a6c14120c05014380a34094204a5025b826ec042610a708cc41296090608df05b1826f40426052b08b84127e246a04b7093440fe6118e07df005f802bc0586094d006480fe401c60a3f03f481b9c10c204a5084f40fe60c7a07df005780b0c04d2052500f980a6c1bc60a09060280a1c051a01bf015881c9c1e3a072b05b28179c11b605e502658382410ba0625024f81ca407f20c97030881cb41cb204c7816e8129e086e09368074c1f7c017e00af0161803a401c607c503fb80eba01d300e9046f81f7c015e02c301348149403e6029b06f182824180a0287015882d941c52020d05088128c096e005709344128e0dae0eed091a41286041a0b65005781494146a0d57078e826ea01d307df005f802bc058600c9035c81fcc01c600e900f98166414120b650106817940e4d0247800d8003416c6000f02ee823240bfe024703f981fa416de03af01ba8128409d2094c81d7c1fbc0fe60d07035c82aa40d610247800d8003c0bfe08c902ee8003416c6024702dd80dd416de03af0250c237c09060c33049e8168412fd03af81ba816ec116200bf005782d8c0586094d027480ebc20e20a2f078381bec1092072d00688256c13b6029b064c40ebe019208b102ee81f7c0e56018502938064c000a08db024983ccc0bea0a5e8123c006c001e05ff046481f7c017e00af0161809a4001a0247046f80ebc050e0291014980a54054e0de30602807840562047d08578282409420dc304a98495c0d760c9701de815d40d8104a1846f82324015e0b6302928493424d2049301de816ac217204c70564815d4206e0799042e81294126a1233036a8125e135606d8823ec176c246903af800d8003c0bfe08c902928003416ca03af06ab8167a048f05dd005f802bc0586026904a6803240d72001303c28091c206e06fb0156800dc01d20291004783264049b09f901464091e0d7200c90057808040e5608db02498160420d5001b800682d8c001e02c3000d81ef40f8a07ad01268125c0e1a133104ce8237c09060479010981c440e2a047d064b8072c130a01f901ec80584094e0247065c4125e0a4a08b101ba8021c18d20c67089d8121a049b001b03e280034049a070d068481adc11be07f50164c1fb4148206cc8126c11a4003607c503de81ee4001a0b63000780b0c04d2052504588021c11be098b012680a1c052202a7086183714141201e100df832040592049301de810fc21720575030982174210a0d1100e781294092b0393028e40b260f7a02c30602809340f7210c303e281494059206bf03fa81f9c1e2d024d83e282d94049a13ff02e183442010f08b1006480a140fce07ed037383ecc0da1001b800682d8c001e02c3000d8231c010e070d09988267411be0483010981c5408f2071100e5811f4087e04b7065b81c3c078a01b903ca8281c03ee014d024b812460442093c823ec072c266208c70161809a40e2601b502398281c0e1e02a70249815dc146a0499005684fc208f3070d046f814941c1203cf024880f36092603e48043c231c1aca0b63045882acc06ea0fe506348319c010e03cd02208237c0906098b025b803d41ca50441806480a140df606e7036881e141232029106a740f36116208c701ba8264407060a15087582d8c032608df02418121c0b8a0441019280f2e1f0e123480c9c2d8c01920fcf08674021e116203750633831a421d60ab304638359416c60b6501e4817140326012707de4006e001e02c301348003408d2001b004380954266206b7004484cc40f0a099d021f8237c16c602c3029282d94061a0a11025b8261407ce0875036681c3c109603c500dc80bb406a302d509f7409560036043f046f8359416c602c301348149411620ab30464843ac13160fb1072980d44050e0291014b80a9c04aa0479023e8054c077a0b8902ba8212c108e03cf01768267c059e02d501e58370c1aba06d503168195c0db20e7d08948325a0797124d07e180c0e018a0bd480a9c0b0c04d20525045882acc11920d6505b18237c1316043f07d88394c06a20287015380a7c052210eb0060806e4141201e503d881edc02a603cb09c582ad4154a01cf00e585034060503cb846f81b0401e613ed00e7826c202a708b1021f80b7407a60f8d02ba840bc078a041700a98183c13c902558292809a4003608b10559823241aca0b63046f8262c087e0fb1072980d4404260255025b8125401e90351846f82d8c05860b650109812dc130a00f501e7828441c4a01b900794021e001a000f02348006c11be0b630161809a40a4a00870998826740d6e0713000981e14036a0fa705b28083414220213036681c54059b079301604021e001a000f02348006c05860269004380a1c052202a70166826f4218607b7060240b3605860269014380a9c052e029105b18237c119208b104c5843ac15660d65029280b24059a047d01a880e7c1b860ab5091a830140f6e0a290a068267c2466112f0a0940e7e0d7e124d07e18031406c70019065a40d4611be0b630464822c4131602c3013480a1c052202a7016480b3408fa10eb0559835940a4a00c100dc8282403ca07b701688370c154a0ab5091a850340802057509c58073c039603038a018128c17d502d182a784932059b0ab304588237c042602548164c20ec11920ab3045880b0c0a4a04950249815bc01820a0903db848cc0417020b09264095605860269014380aa4054e0291046481494127a04cb07048129c04aa022301588077c03ca07b700798500c0396138a8079c4fb40d7900c187e481aea010f000d05b18003c08d2001b046f823241162098b06b28149416ca008704a98083414220d57060184ffc24b9008785b28003416c6000f02348006c11be08c904588262c010d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd03438120c0ca6067903148399c11be0525012280a1c054200a504c280f3c07a6068b03478313c09b100a580068006c0d0e000f013480b0c0536048303418194c0cf2062907338237c23ae068d01c6806d4000a0493005280f04196e03f986398110a048b09510341823241ea6068702418194c0cf2062907338237c0586026900a28091c048a03f904c282754079e03d305db81a2c0d1e068103d1809dc12ea04cb815080a3207f30683033c80514048a024b04a8823241ea6068702418194c0c520e67046f8475c05860269029281a3403ae01b500028124c1c12068b03d180fe40f8607b103db831040d0213f10347831cc078209df0590800641ee604a5842e819f207f3068d00da8194c0cf2) (ReplayFast.packedGroup 1 0x122c022416ca0247010680562014b001b000780b0c04d20683014d8436400360951034182324001e0269016180a6c1ea6))))
def a16 : List (Nat × Nat) := [(13,0x1fe0fd07c03c41c009904201f80f206102c014006a018), (67,0x8003fc1fa0c8060826410804802000d4062018), (82,0x1fe0fd07c03c41c008403f01e40c2058028010006a018), (96,0x9403301500870340130070035), (116,0x1fe0fd07c03c41c00c0054026410807e03e81e40c20580280120082035), (121,0x1f00e006b033816c0a804001e40e806102e0160070028), (169,0x3fc1fa0f807883901c00d506603241820a804c82100fa07903081600a004802000e006a018), (201,0x1f00e006a03201700b4050027013208402c012006a018), (261,0x3fc1fa0f107683501980c1054028012408a04201e40c2058028010006a028), (290,0x3fc1fa0f8078834015009804202000f207403081600a004802080e006a0300148080030005), (291,0x1fe0fd078830413008403c81a40c205002400d4052018), (294,0x2f013407c02d010007903a016007e03c01c00dc06a024), (298,0xff07e83e01e20e006a830415009904201f40f206102c014009004001c00d4060018), (356,0x3fc1fa0f107703401800b00380100062029), (358,0x7f83f41f00f1074035018008804202000f207003081600ae05002401000700350168090010005), (360,0xf806a033015008404001e40d006102c00e006a028), (385,0x13405a01f40e803801a80b4028005), (424,0x1aa0cc04c825410807d02e014009a04401a80b4010005), (433,0x13405a01e40aa03c01c00d405a005), (463,0x26810007e83a41a80cd06082d01600a804c82100fa07902000e006a028), (471,0x1fe0fd07882c015007e0380120082031), (485,0xd405f82e01680a7050027013208804200d4030004), (486,0x7e83c41da0e8072034018c0c00440120080005), (508,0x7c03a01c00d906a03401920c404c02200b0048), (544,0x3fc1fa0f806402d815c0ac04c821010007d03c81a00b004802000d4060018), (572,0x7f83f41e20e806783001600880438120080005), (574,0x12806a02a01080790340150082035), (584,0xff07883b01d00d005801f40da04d), (586,0x8003fc1f40ee06f030415e07e), (587,0x2c00e006b02b0100079030813c058009), (591,0x74032413208402a0130090004), (592,0x3fc1fa0f1068030016008404001e40d204c02080d4052020), (593,0x3501800ac04202000d805402080e006a020), (594,0xcd04c0234058018), (595,0x7f83d81b60d706a826412c056), (611,0x7f83d81b60d706a826410e056), (613,0xa783e010007903b01d00b0038)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d5081a80a6c092d059f8458813e40eda12230468821c4206e05290133809ac04de05dd0154809640512059f03db807841e32056507c18415c070a05ff8758842020bbb0a4f012882ef420fa0233036a416ae003608b1027c81e14127200890148809b404de028902d5827b4137a04b70860840c4137505ab8458813e40112026d049c80a4400360b6302d58177404260747050b81c040beb02db01b5831d409fd05dd8458813e4127202570044809b40e96024f05b081e140a520879046b840940a260733081881b5a0b5708b1027c824e4052202890044809bc0f0a001b05b1810fc096e1037081d8167c042603e708cc83e0c078a103882cfc40dc096e08b104688167c0b420a17013d817440e7e05ab039a41746087e02dd01e9840bc085e05c5820b829c20b571037041d820e42062029b07c1416860dfa103103654167e11a21037025b820ec10720707039c81d0c142e029b03a8402e6001a000f02348006c116204f9005c81486042a09c4827cc14a401be06c503f881fac0d620fb303594037e0fda102c805cc003c017e000d02348006c1162052906b282d8c0172026d0133809ac04de027f00e980834040609ed03a5810fc096e103b027c81d2c096e09ed081d80c6c0dba1037038381ce4087e0765032581d8c0ce20b1f065981d7c0026076903b38359416c6086b043c823440e86029b03a88072c0a4207ab03ee81f6401be057701e2836c419be059f0503806b4028e013f0744805b4016d059f83b481d9c03f201eb00b38385402820e89005bc02dc12690577843c821ac0dba0765032581d8c0ce20b1f065981d7c0f0a076903b382ca4164e003705038009c004601ad037983a240726034b067081f3c0a4a01a7848680cd201bf0751043c81b7413da074b081b81c1c0eca064b03b1819c4163e0cb303af8004c0ed207670458814a41aca0007003b801f405da0b6d016c8212401be0a070507806b408460e89029280144015201a7004e8067c072e040f05e24149610f2086b001d800fc19c206f2806fc1da40ece01f100f58027401360051082680e5c0ffe002305ab8037a0a43075100e5812dc063606dd04f6840dc0e0e073905b1822c4087e0943032581e140026076903b3814a41aca0cf1074c832c403d201eb00f781bcc0f42003701c983154062a034b067080e1406f6090d019a84134007e0b57006f8147419be084b0545834dc05d9051d80f881c1c13da076106d8829a4078a0b6d07c482c9a03a7026f0136822c40a520d6505b18254c0d7e043f025b840ec03a604f984c280f9c01ea03d7042580f0c1cde0a2f017680eb40836050680e9c1b1404da0e2901378254c0d7e103b035880894096e043f03ca819540c5608b105b1823440d7a029b03608072c09f201d304d58281c0f560433009f8145c000e0a0301768055c034e025905b68054404a6015d00ce404fe078a013f053880f6402cd043380b680984086505178358800640f2a0b2f0595810ca09f301eb0132810ca0173000f005f8003408d2001b0458814a41aca0b63005c813e4002607850106827b404260751028281d2c087e0985022c80f9c109606dd0176810742075050584f681e14002608b102948001409fe0707013b80a3405220297001b8008c0de60393062a822ec18b204de827fc22c40a521046827cc02e4001e00bf0006811a4003608b105b181b1412a60213026c80a34052602a900c0810fc130a0e2501f38212c079e02ed035e810742076043280c0c0a9c052e0953010981b0411620d6505b181afc000a01810221821a4118208bb035881acc0f260019027681edc0f560b2301e082984079e06bd011b8077209db0529064b8078403be06bd00e78283c079e0dbb020180fac07e604ab01df839bc0a0a0a57026fc0e14196904d983608254c232a027701b584372088708b1035f80014030206c104a9814a4204a1195014680a94054e044303d881edc099a0b2301e082984079e06bd00798072c092504cd800c8007c202e06b08249c0f0402fa0a610241c0f640345044384588325c03c206bd01e78218c1b760a670813406fe03660bd080c0c1afc0d7601b3008080604032202a305ec80a340d6211950460837a20173000f005f81da40ece076503b18003408d2001b0458814a41aca0b63043c8235c11a2102500df8004c0f0a020d0325832cc0ce209ed039c81d0c0e0e075f058f810dc087e029b04a181d4427e2027700dd806b4051a0297015380ad4192e002303ec81bcc1d120c55005c8022e00d2008a821bc08440e9501bf8294821e4204a000d0007811a4003608d1046b821c4017e08b105b181b1421ae0953035d81af403fe02050071810fc037e028d014980aa40866038108198315416c20ad30359410ce0d8a052903588006417ee022501c28094c18aa03a7811b81aca0537043f04688235c10f2086b0458814a407a6102f08b683e3414e202cf020d810741ee20c830122c242c0a1501d3821f823440d7a08d7035d818ac10f20529064b807840d8201d3016e80f4c1f1a0f970219406fe0d7a06bb0315814a4204a1195013b809ec05ba0f8d049b839b201c706bb03ca81af412a6076903b381d940ec608b1035f800140366010100798269c03020ba1081781edc0fba07d900c882c8406e20fcf044f83a341302001f089981ac2017f11dd0052c08342499001b8458814a40c7a06630397825340192028500438004c0f0a020d001980224052202570136809bc0512024f0395840ec16c21037036881bec20620277013d81c9c0e5a0453016e810dc1e0e0503049b80e9c20c20a1e8007c0034001e026901618006c0d0e095108eb80294015e00bf03ef809140906029b01258038c037e0a768125c14940f660ea308dd406fe0fbe00bf00578237c058600e300ac807cc04960de306028282406de01bf034681a241e3a10bc814dc1a1c04d202c301228120c118e00af046f8475c0cf2052502ff805140b860d570143819f40d120293000c84fea048b07df005781a1c11be11d7033d81fcc0489) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x76d030f8188c079e10928311c209c0e3a06ff0332818fc004612248310c0f3c10c605b08120c209c0eda002700118090412f609690372818c40cb20b44830fc41b41356070302608009c0c3b0861030dc0e4c18b50611829483ff20c1f01b305de807940db201cb00e78166c0da9059f88ee822c409f20a5101548093c16c2026d0294821c410f208d70812849a4020601b305de81edc1f4e102b000b82e52092f001b0458814a41aca0b63021f812dc092e098501f380f5c109603c3051780bb41cde041b020e8141c207603ad007a4125e0b5611dd0458813e410f20497081d8417c20650497800d8234410f205ab025b849a4206e076d041d820e423ba08b1027c8488c0b3e0287015482ef40d96) (ReplayFast.packedGroup 1 0x62781288293c26920ba50313800ca0c530251052784d24174a0aa500088189e0c4600348312c22c40a5202db099080dac1c3a038308f44188e0f6e))))
def a17 : List (Nat × Nat) := [(7,0xff07e83e01e20e004201f80f206102c014006a018), (13,0x3fc1fa0f807803201820a804c821010007c03c81600a004802000e006a018), (69,0x13405a01d007803b01c00dc06a024), (82,0x15008403c81c40d2004), (91,0x12c05601b007603501800b405200c), (92,0x3fc1fa0f8070030415009904202000fc07c03c81a40c2058028010006a018), (95,0x1e00a804201e40d2004), (111,0x7f83f41e00c10500100062029), (113,0xfd07c03801a80ce06603241820b605802a013208c044021010007903a01980c806102c014007003701a80a0030005), (159,0x5381d00d806a833819208702f01740a004f026812008a00e), (192,0xbc83fc1fa0f807403801a80d0064830415009904202000f807903a01c40d206102c014009004001c00d4050005), (211,0x3bc1740ac055828811402a), (223,0x15406a01d00c205802a8134028005), (233,0xff07e83c01d00e0064830415009904202000f807903b01d40c2058028012008003501800a0030005), (288,0x1fe0ee06082c010e07e03781a809c037014809c044004), (290,0x8003f41f40f4075837019607c), (293,0x3fc1fa0f1064830013008003f01040700350188080030005), (333,0x1fe0fd074035c1aa0d10648304132092045021c0f804f0268120080018), (467,0x15c0a803881bc09e028), (537,0x14f07f83f41e00c105602a0140080028013c09a04001a80c0050005), (539,0x78035010807403801840b004d01a8090010005), (545,0x3fc1fa0f807003581a80d006483041600a804c822010808003c81d00e206903081600a004001c00d4050005), (577,0x2ac0d6064831c10e07602f01600ae052), (585,0x15606b034019a0c9044021c0f207603881a40bc05d02c015c0aa045), (587,0xff07e83e01e00e807003541820a804c821c10808003e01e40d006102c014009004001c00d4052018), (614,0xfd06683041600a801a80a004a005), (620,0xfd06b030415009904201f80f207702000d4050018), (623,0x4d01fa0c105e82d00f205501c00d4048005), (630,0x2c013407f83f41d00e006803341920c1054028811c08804382000f807903081600ae05502801200700350140090040005), (636,0x7f83f41e00c10540280080031), (639,0x3fc1fa0c105b82641100870420100030014), (642,0x3fc1fa0f80780304150099044021010007903a01c00b005702a810007003501800a4030005), (651,0x7f83f41e00c105602a0140084040014009e04d022010006a0300140050010005), (654,0x5841e00e806c03541920c605b02bc14c08403b01d40e004801f00e006a02400c0030010005), (656,0xe906482a00f2069), (658,0x7f83c01a20a603800ec05a02b), (699,0x1fe0f007003441820ac054028810808003801840bc058026811007003701800a404801e00e0050018005), (719,0x7f83f41f00f007003441920c1054026410e08404001e40d006102c01540a004001c00d4052004), (720,0x1e00cc05b02b015008003881a00a003801b00d4052008), (725,0x7f83f41f00f007403801820a804c821010007c03c81a00c2058028012008003801a80a4030005), (738,0x7403601aa0d3064831812a048), (744,0x3d81d00d706a83241400990438158090018), (750,0x2e00f006702b010007203881a00c805002680c000c004), (762,0xff07e830416e0a004c822010e08402000d4030005), (767,0x5802000ff07e83d01b80d506082f0140099046021c10007c03081600a0020), (775,0x2e016007803b81c00d6068032415808704001c40d006102c01540a004d), (776,0x5801fe0fd07a03b01b80c104c821c10007c03081600a0020), (781,0x3fc1dc0c1057829811c02e), (782,0x3fc1dc0c1057829810e02e), (783,0xb805801fe0f007703801ac0c105b021c10007903881a00c205002780a404e009), (784,0x2c00ff07703801a00cf064821c10006102c015c0a0020), (785,0x5c02c00ff07803b81c00d606803241820b604382000fc07903881bc0d406803081600a00290138088012004), (786,0x7f83f41820b704c822010e08402a810006a018), (787,0x2e016009403fc1e00e006b03401920c105b02a010e08003f01e40e206803081600a003801800a4048004), (788,0x5c02c012807f83c01c00d606803241820b6054021c10007e03c81c40d006102c014007003501800b4052004)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb98397810fc0ce2064b029482d8c1b62098701e180b6412b20d26800ac003c116204f90234814a41aca000d05b18006c0172001504a9849340bea02e3035880e04118203b706e480e5407ee054f046b813341f8609cf04cf80c04108e04d181df80faa07ef03810362822c40a52004d081180ee605520b748171c003416c6001504a9849340bea000f0362802e408d2001b0458813e40a520793000c8028c0d7e054f01368001411ae0287015180a5c054a02a70154806fc26920da301b0831540d66106d035e8218c05c603cf020182c8c068f07b7051840b8e12a606bd0431822c40a520c55046b809b4001a0b630926817d40eda06550315811a41aca03c10799815d409b2034701f680fac1f8a09c3061480b8c1895036181c280dfc01050347836080f3c07b206bd00798072c05ef017d00d14028e0d8a0b63021f80134052202a909a48093c04a20bbd05b08030408a603bd046b82e2407ee0847042680f3c10de06bd011b825a40d65004d821f81ad40caa062b0458814a4050e0289050b809bc009a1194800ac02e4001a000f02348006c116204f902948359416c6001506f684854242e0025017b801d413360381046080edc1316038f01ca8394c1102089307d8847b4087e0b1b03c0848b200eb09ed0458813e41aca0041091a848b414a207af03c080a440526029701548293c049e062f01284010600221217090a827b4218e08b1021f83ec41ca6089504418225c10a2088b04c5847b411760b1d04f782b740f020d4708188095c24d20da30493400961aca1217090a827b400260785049c80224218a122d012b809b404ce026b013780a24149e025108608208c0f260bbd05ac8042c137500158012802e4001a000f02348006c116204f9029482d8c0c8211dd000a848d404da0a5102cf8189405220299015380aa4174a13490527809440082034704788122411da04d501bf80dc406c20dc905d080ee405de08c109c68189c1f06062301cb82db400ea00a3036540d1e08d2000f0458813e4001a001b005c800940c820015091a8167c16c6062500208477414a202a9012782d84054e0291041d820e40a52022b03db800cc271a102b000b80e04068e0503028480edc205e08a107c7408ae03be0a0f030840106001e11dd091a829440552024f05b080a9c0522026d04588003416c60aa505de818a40f6e00c105d0840bc0aea03bf01b8800241a3e0489087181842002b000f0006811a401720025032084774003608b1027c840dc00820291015380aa4049e0b610231800540d9608c1081940056001a000f0234822c409f2001b005c800940c8211dd081b80104052202a701548118c049e0b61021f82d8c006a07b708448077c002a0a0f016e80f4c205e107f020e81064172209e504d581b52002b02a708ee800d40f6e01e10458813e40552024f05b0842242692001502688122407ae06d900e58073c216e06d4801ac22c409f202a9012782d840522138d08198187a002b11dd0458813e40552024f05b08293c054e029103b6840ec20860035000a808ac0c3e07b7078c818420c3f029109c6840d2006b13490019800d40c4e061f046881b5208c70bbd006080ef411ae0575031440106206e001b021f820ec107208b1029480a1c0512026f081d801040d960f83050b8013604f604628020c0a1c04de103b01358099c05120a5108ee81db4116204f900088010402d601e9002a8095c149e024f01288482416c208230820401060022028701358099c051211dd03b6822c409f2052905d282a94006a07af03db820a400820633032d81be412460a4f010c80964176a004d01c2800f418aa06e08020c0a1c04d602670144810fc23ba076d045882d8c142e027b00138008c008202dd01e9832f417120f3b0911849a20083082903b6820e40a520d6509008130423f20861062a822ec19c2081d01bd8010406690641800d822c409f2052905b181d9c0ed20939004480a4404ae026d0133809ac04de028902d58293c049e025105b08208c16b2064102fa81c04142e074705d0840bc06e20fcf044f822840a0505f58458817d20c87102f02ba8001c17cd06418458813e4127202570148816ac049e0b61021f840dc20760643032081b2c1f060a17013d8191605ba03d30817810be085e041702ba419060f0a0013081881e4c0216119902d0840bc07a602dd021f80a44142e027b05c5819020217043f03b48114c077a04210085818fa0c871037021f80a440b5607850009820ec107208b104358235c07c2031b02d08285c0c82103107c1840bc22da0b9901678320c2651064183b481cd40216102f031fc0b54165105ab841d820e41162052903a5810fc206e0707050b809ec0ea20463816e80f4c205e0cbd0217824dc059e0463020a84112092f0a1f0283400960172000d0007811a4003608b1027c814a41aca0b6302d584774092e0ded086384854242e02f70012848d4245a0a5103d781edc0f020291014980a5c0552010305a18293c049e0251093482d840c5e099b011580e041182081b000a83724060209ce8317c3594242e12150863837b41162052900088087c006a08270491818bc129e132101b582fc4070a0381069f827ba0c5f05290011827bc07260c55045d83164070a0fba8012c4774003608b1027c814a41aca0b63021f812dc1f6212690729800941316094f046084c840c5e0385031ec00440c770797031ac089420c902f78458813e40a520879046b8409424d2094f017b800961aca1217090a8431c23ba043f07d88394c112a0883044b8222c23da0b1d056e81e04004a10310862828a40512026f08604125e001e000d0234802e40b5611dd000d822c409f20b6303b68125c246a0a51014880a9c05520a4f012782d840b3e02130312818a40c4e0017000a80d1c0f6e01030060818c604561087082140d1e23ba04f9052880aa4049e0b6101288293c2692029105d2809b410760839029483594184a138b09c6840ac0702034701db8273c068608cd01ca849a410b201b3007b84fc40481) (ReplayFast.packedGroup 3 0x1730cb303af81c8c0d5208b1027c814a41aca04590438821e411a20743014d81d44039600b9001b80554014e005500328023c034a0d9100b7831541d6203b703798265c072e07a3068e81f4401320d4b0171c002c1d11016f83ca822c41286038501c080d84209a0fbb000381de4137202ed05b680b64033e0a1f07cf825120173072f02948477400260d6504f681e1411620459046881d0c10f2086b025b81ce4087e0b6302fa81c1c0ec20023001381bcc18aa0ce104b480e040966090d0256805bc1b6203c3072a82774099e00b880b7c0e04070a0795021f81e14002608b1042580f6405da02d501b0805bc01220b2d00b4805041269))
def a18 : List (Nat × Nat) := [(10,0x1fe0fd07c03801820a804c821010007e03e01e40c2058028010006a018), (18,0x3fc1fa0f80780324150099043021010007c03c81a00b0050024010007003501800a4030005), (26,0xbc83fc1fa0f006a830416c0a804c821c10808003e01e40e2068028010007003701a80b0052008), (32,0x1fa0f006a83401920c10540288132088043021010006802800e006a03001680a4030004), (38,0x17807f83f41f00d5064830416c0a804c821c10007c03c81a00c205801c00d4050018), (58,0x7f83f41f00f006803241820a804c822010c08404001e40d0058028010007003501680a4030004), (81,0xff07e83e01e00d5064830416c0a804c821c10007c03c81a00c2058028012007003501800b4050018), (92,0xafa0ff07e83c01d00d806a83301920c105b02a0132092045022010e08403e01e40ec07403801980c806102c014009a04802000e006e03501680a40480180090030010005), (133,0x14409483f41e80d5066832413208403201500980480120030010005), (277,0x5801fe0fd07a03b01c00c104c821c10007c03081600a0020), (369,0x1bb8afa0a202d015c08403a01b8088038017), (379,0x2ac0d603b01780ba05802b815408c045), (419,0x16007f837c19e08003081600a0009), (432,0x13407e830417a07401c00d4048014), (476,0x17907e83c01da08003881a00a0030), (507,0xff07e83e01e00d5064830416c0ad054027813208704001f00f206803081600a003801a80c0050018), (535,0xf606c035c1aa0d0064831813209604a821c0ac048), (561,0xb805802500ff07803801aa0c906082d815009904382000fc07903881a00c2058028012007003501800b4052004), (587,0x4001fa0fa07a03701b40c104f024811407c), (616,0x7403941a00cd0648318110048), (725,0xbc03fc1fa0f807a03c01920c104c821c10007c03c81dc0e00680308150070018), (762,0x7f83f41820b704c822010e08402000d4030005), (783,0xbc83fc1e00c105b02b015008704202000f2071034014007003701a80b0052008), (792,0xfd07603341820a403e01b40d406402600b000c004), (794,0x3c015808003881a00a004d01e00b404800c), (797,0x1e00ac04001c40d005002680f005a024), (798,0x3c015808003881a00a004d01e00d405a029), (799,0x2520d504c82541080440120030010005), (800,0x7f83f41f00f00748304150099043821010007c03c81a00c2058028012008003801a80a4030005), (801,0x94835c1a00cd0648280132087042012006a02400c0030010005), (802,0x7b03601ae0d506803241400990438158090018)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c501ba8264407060b8f01ca820e419060a1f01bf80e040a520d6508ee833a40dba0fdf082e800641242003104b18423c0a1602810224804060e960739001dc09b4086d001584588003c08d204f9000a80b0c007609ed04a980834123202a7015484314049e07b70062c0ac403bd003b800a80b0c04d2000f0458813e408d2000d05b1800ec018a0287002880a44054e02a9012782eec0562022100ef803040f6e0033035c81d3c01e708c10358400ce050e02910458813e401120033091a8005c0c4a138d080b840aa018b003b000a80b0c04d20469000682d8c001e00bf00798083c041a0285006281ac411820101035d8235c042604428080c1afc000a01b503ca80884020201bf00ab80644099a09808062c00ec001a000f02348005404d202c30079808340d7e00bf01428083c116204f905b1803140f26001901118055c0d7608d70109813640886028d046082f2202af0005010880404029307b704f0403ce017e08b1027c82d8c0e5e06c503a580854002607850282808440ea207390048c235c0425003b800a80b0c04d2000f0458813e408d2000d081b800ec050e0291015380aa400a2024f01588088403be00c103db802440192008901424024608a602a9027c8093c04420b6105dd842e410de085d03a7840d40d95005188ee802240d89003b881b820ec107200150161809a4001e08b1027c811a40a52000d05b1802fc00a2020f00ff80814041a0285071281ad4087e04b700dc8250c007606b101c0823041f4203b704cb800f40d7a00f309f88019605ba03d30029c102c13c9003d81e7823441309003b811081e5403720769072e820ec1072076303b282c7c0ece076d0161809a41162052906b28031400320149062a81acc01220bf70029823041f42003d001d80edc071e039504cb82c0c190607d103ae82b84161e0cd3050480aec054e00648048c1da40ece076503b18055c01220981065a8365c01050149800c803140f2a076903b381d940ec6026901c082afc02ae009104c0832d41b2e03608028c40dc058602690458813e40a52000d05b181cbc0d8a0707021f8080c04120215000981e14128604b7039c806e400a206dd01c0831540de60023001b80a44051a0277013d817440ea10051839c81e540d8a0785000981cbc0ed2076703b6820ec107202690458813e40a5200c5011480144157e005301c0823041f420c5501db81bcc072a09970011800f400760c8303e8800dc057202910032c0adc1c7a0a9a8028c08a4018a0795000981da40ece076503b18055c0122014d052a832d41b2d00158007822c409f2046906b28003416c60015016381cbc23ba09ed036281d840026078502fa81c1c0172093901488023c00a2074b0136800140422028b01b081ce404ee08d703a8815d405ba03d305d08084c0c8608f301b881224120a0793018080b2c0dba086904e740146001e08b1027c80054058e11dd0362811a4001a00b9049c80a4416c609ed02fa81c1c0e5e06710325814a4087e0051036e80e041182103b07d080edc04de09970145809dc04f60751016e824da00a3000d000780054058e072f021f822c409f211dd0362811a401720939014882d8c13da05f50383819c40c960d6501418014400aa028b013b81d4405ba03d30817827940832041701e0815d200ab02c7036282d8c13da11dd02fa81c1c11620529062a81bcc004607930397810fc09f200b9049c8069400ca005500b58029c0f0a001303388192c04ce026b0137809f4207603c1002c82ca4078a03ed01eb80f3c07b2048903a1823bc0f46050306a5834740aea045300a483edc0e71014983a181e8c0e4606a90337819240ea20caf00e584ad200b30007003b80bb416da009a8028c003c23ba0793000682d8c1162072f021f8250c0d8a09390047801540522070703c28004c13da038501c0838fc1f760cb500288413400b2028b01b0809dc000e102f03a84016616c203810397810fc03d2016b0362847740f0a001304f6819c40c9608b105b1809ac04de028103e68217c05b203950178811ac145e02ed023380eb405aa0b29002c821ec1eda014901168078e045e010a802cc1d0c23ba07610362827b40e4606a9046b80f7c0e7202cb00a380504120a01e3011f81eac02c60167025980164104a0f2e8141c47740f2608b1027c81b141272029105b1827b40bea070703c28004c0e5e06710325812dc0e720283022c8234407820743013780a6c275a028a822cc1cbc087e09ed08ee82d8c130a0cf5042583f32078308b10294821c410f20eb101db80e542169028388ee81e4c0e5e043f0458813e40d8a093900f4805ac05220b6304f6817d40e0e07850009819c40c96038501c0838fc16c2028305948001c205e02ed03a880b6404ee09f7014040a0e0e5e04b7039c810fc16c603c500a3805041b6203d9067a81cbc096e073903388192c11a20743014d81d44039601e303d58059a0503038302948287c1906113c805cc0b1c16c609ed08ee817d40e0e06c503c28004c0e5e08b102948359405020283010180824042a00b903a5810dc0e7208d701098009c0dba038104608273c1b92099f00b7c31fc108e03ea8013c1d440e5e0739046b84774000a06c503c28004c0cde064b0324819c4163e0cb303af827b40e4606a9027c814a41aca07930013800dc02d600650047806941652036101e08315407d606f301e780f640e860caf03d18072c1a960d1d00b38068c10320e888013c47740f260751039781ce411ae000503c28004c13da07230354814a40046002703798218407260c55045d825a418b2038501c080d84095e0d03004881d0c0782093508268072c07d60b61011680f64193e0b5e805cc2d8c13da11dd02fa81c1c0d8a0785000981cbc116204f9029483594087e00b9036e80e041182103b08198123c09360c5501db8133c0de60397072a8008c07ae003706d88029c083a009900aac2db405d900b988ee81cbc096e073903ca810fc16c609ed02fa81c1c0d8a07850009819bc0c9606490338802e4163d) (ReplayFast.packedGroup 2 0x24f015480a241f0600a783c984192007308b1046280dd41322037f01c080e14171e052906f88310416c6072f08ee81c1c0de606dd05d084174015a0023000c81f940ea20785001c809dc052200a7004780a24220a0cb504c9400c6116208c501ba8264406fe038305c783f940a520031010780834064a105d07a780f2a02af0ad5091a400c61162))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x29301548234420ae019189a08094202d700b101c0844ec070a08b105b18004c0f0a016b05b08142c04de0287014880a5c06c200070174810fc0df606d106a781b9a02d7) (ReplayFast.packedGroup 0 0x5ae0162016b0064810fc1712126907b6841641e26))))
def a19 : List (Nat × Nat) := [(10,0x7f83f41f00e006082a013208403f01e40c2058028010006a018), (19,0x7f83f41e00e806b03041500a004402100f807903b01d00e006603201840b0055028013009004001c00dc06a02d), (24,0xff07e83c01820a904c822010e08403e01e40d206102c010006a018), (25,0xff07e83e01e00d40668304150099044021c10808003c81d00d0058028010007003501600a4030008), (28,0x1fe0fd07c03c01c00c1054826410e08403c81c00d0058024010006a018), (29,0xf006a02100f207003081600aa04d01a8090010005), (30,0x3a01aa0cf064822010e048), (40,0xf807802a010808003c81d00e006802c00e006a030), (41,0x7f836c1b00d706a831812c056), (42,0x7f83f41f00f007483541820bc054026410808103e01e40ea06102c014009004001c00d405a018), (44,0x9b036016c0a004c822010807603a80e006e035013006002a005), (50,0xff06d83601ae0d5064826410e056), (72,0x3a01ae0cd064826410e048), (83,0x3c015808003881b00d005001e00b4048005), (92,0x3fc1fa0f006082a013208404081f00f206903081600a004802000e006a018), (98,0x2c00fd07002000fa06d03081600a0020), (121,0xc105882a0058028), (128,0x78035019808403c81c00c205801a8090010005), (164,0x70035010007d03081600aa05002200d4028009), (170,0x6c02801320940440210030017), (171,0x35016809c04a821006a004), (181,0x8003f41f40f807803701ac0d5063030417a0b805b02c015c0ac0500264114088043821010007c03c81c40d006102c014009003c01a80c0052018), (183,0xe806803241680a8052828811e088043812006a029), (200,0x5c01e00ce05702b0100071034014006002c), (241,0x16d09483f41e80d5066832413208403201500980480120030010005), (320,0x3fc1fa0f407603541820bd04f024811407c), (480,0xff07e83d01aa0d106082f0132092045021c0f8040)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b011b81e8c1442025303ee81f6404ba026101328058402c601e501ec8205402720a4b00348036c013e009d05b482db4130d007b845f8429c0dee065f031c835940dc6086101848338412e60329019d80ce4136e0eb10039c111c02e1004381378099c002a000d0007800bc005206cd04ce81c34090a016d021f835ec266204b7038781e540e32020d085381bdc16c6003d0102807fc1a2a0b6101218085c0086008d00c98426c07a6102f020d829c20087070b034e82a640d9a08bf04ce81c34007a0711032f818e40c6e065d058f84cc41aca001f03b9801ec00e60329018482d9c0622084d03718261414e20e99043880f0c0fba07d901a28297412b20c2303af82bb415d60ae90730837740f9600db002180aac16720a7e80c9c099c0e320205038581a7403fe070d0242812dc0e1e021704dc8090c16c2026f0136800a40d9a0b6304ce800f40e22016d00e580834214e06f7013b810fc1af61331032e818dc1a2a008d07d08426c141e04470503807e403fa0193037181e8c00ee016304b8804dc14e20413020d805ec05da01b585b68067a0327070b034e826e416c6099d0386800f40e22016d00e5812dc0e1e10a7037b810fc2662065f031c819740c6e0d650184825cc02e207a3003b8058c12e201370757829c416da041305cd405c606120861045f810fc1af60ce1019780cc41d4a089b03e680b64074202f1017683abc0696041501eb847dc0283051508fe4023604ce071100e581bdc04ee133103ca81a740cba0637038580e2c032606e303d1801dc0f6e077104d5807e403de016300468050c026e006904c48292c01bb00dd00058388a00ef07a300e581e541d3207dd03ec805c40f46079500f8807e402c60141009b82c9c14960007003b8036c034b128501764064e04ce08bf03888072c0dee0277099881e54133a069d032e818dc0e160861018480ca406720ce103d18064c0f6e077104d5807e403de016304b880234028601370757801a413120b6d016c8292c01ba0df680c9c1e8c03960795074c81f740fb2019300b8c0794035a014700a18292c02c60069006d805c4164a009d000380552032707a303ca807c403f2016100b180f6402820137075782c9c14960b6d003b8036c0139002985b1826740e1a0485001e81c4402da01cb038c80834214e06f7013b84cc4096e070f03ca810fc1a2a00190112800a427e2028d014f80a84054a02a70154826ac192e025303d5808dc027e06e300a882c8c173e015d00038055403390029868a81c34090a099d00b684cc400320719025b81c3c044a019305b1800f40e2201cb021f8083404de0029045f80ca4067a033f01a08426c141e0a0700fb8099417b2025301e2808dc07ce06e3043583382032713310386812dc0e1e079505b182674007a0711021f81c640612084d042481b8c14e202ed011b82884078a02d5012981edc165d016d8386810fc0e2a00c7816e80f4c205e0a710022c105c13c9002981378099c0e32070d0242812dc0e1e0225099880064087e0d7b03ca82d8c133a003d038880834040a01ff068a800a4140a0bf7050181fec018e00a90129808dc12ce06e3007a8218410e20eb10022402a60396079501308099413560c9700f282cbc0f56013e8022c26740cbe0639034e818dc0e16071906b2808e40462023705aa81b8c008a0309019980d2c065203a104b18226c088e109a8014c2d8c133a070d0242800f40e2201cb013f8099c0e3204b70387808942662001903ca80834214e06f7021f8081403fe0761034e81c2c0152016d00f58096413560c9700f28094c0f560231011b804fc16a606e3059580c24005200588017c0054133a1331000681c340d3a070b000781c641a2a0b63023481adc1a16020d06e180224052201e9012b809b404d202670135809bc0512134905278093c04a2082305b082d64005a10bb001781f0c011f01e102b2801fc0e29002f899881e5404da0713021f81c640d6e020d068a80a440512008f00f481e140026099d0017824bc05aa0b2900a38281c00fe0715009ec11941dcd007f80e58073c0e22003181e7842da005f026d038981c640d6e020d068a81bdc1b3e104f038a801fc06f20ba08016c1c4c266206b703c28004c0e1a071903c9840c40216070e800ac3594001a0b630007814a41162001501ba8231418820fe506f882e3c132209ff01ca80e5c070a038101c180dfc005a08390011809a40586002f089d8004420ba00c9007b802b400620485014380a9c0552024f05dd80ac40c5a065700ef844a416310031846280dd41162032507a7821240279001184588231406ea099101c0814a41be2113b0134820e406fe038301c282e3c072e039504ff831041aca0b63005880834050e0441014c80aa417420bbb000881b2c0d920f830884400be116208c501ba8264406fe038505c7814a418820b630397847740e0e003905d084174002600ad03a8800bc04ee028d014b80a64196a110503a5400b6129a09ed04a78394c13de099b0163844ec131608d70468826ec13d60225011b8094c04b60259053f8349416d2133e8011c22c4118a037504c880dfc0706038101c282e3c072e03950294827fc1be20b6307f2831041aca083903b6800c4007202c7089d8008403260ba100088417401ee12350056809b423d20ad501438212405d202a7015480c940656134905278093c090203e305b080bfc1472060f084a400461fca00b10011803dc246a026d0528847a405260297014c82db4034a0011001683e0c013101a5807b802c4194a1099065182c64163a11eb08938416c1c7500238058841ac0f0a0fcf038081b5c0dda074701778008c1a9e027705b6828aa004308b1046280dd4132203810294837c4227602c705b1800c407060b8f01ca83f9410720c8303b680dfc072e09ff062083594145e0f0707d183d2c16da016b082e83d3c065600c9007b81204147200ad017f81b3c0c5a0f83036c80084051202990154841542209016b85b1822c4145e084b078380e04227602c7041c80e1402d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4309f880a34053e02a1015280a9c055209ab064b81eac027e008d012980544046e107900ae81b8c033a030905b680ca405da0d9b016a82c8a011b024304924010e002a000d0007800bc005206cd05b1826740e1a0485001e81c4402da01cb038c80834214e06f7013b812dc0e1e020500ff84cc40ec2069d032e818dc0e160d150133809bc0086) (ReplayFast.packedGroup 1 0x21c1c34005e0485001e81c4402da01cb000781c64041a10a7037b809dc266204b7038781e54087e0d15001481b34117e))))
def a20 : List (Nat × Nat) := [(8,0x7f83f41f00f006082a413208704202000fa07903881600a004802000d4052018), (10,0x3fc1fa0f8070030413208403f01e40c2058028010006a018), (16,0x7f83f41f00f006a830415209904382100f807903881840b0050024010006a018), (17,0x3fc1fa0f807803801820a904c821c10807c03c81840b0050024010006a018), (20,0x7f83f41f00f007003541800a9050026410807c03c81a40c2058028012008003801a80c005a018), (22,0x5102520fd07a03c01800a804c821010006803201500a004802000e006a02d), (23,0x3fc1fa0f807002a013208403f01e40c2058028010006a018), (24,0x1dc0de067832410e04e), (33,0x7f83f41f00e006a8300140099044021c10807e03e01e40d206102c014009004001c00d4060018), (34,0xff06c035c1aa0c6062825812a056), (57,0x7f83f41e80e406e83541920b605782b41520a20500270132092045022010e07201b80d405c018), (59,0x70036019c0b6050026411008404001d80ea07203701b40d406603201840b0057028013c09a04201c00dc06a03001780900440180090028010005), (61,0x7f83f41f00f407803a01c00d5064830015a0a9050026411008704001f00e404001a80b8050018), (63,0x770324180087030817c0ae040), (70,0x53819c07103681a40bc05d028013c09a00e), (71,0x5e02c00ff07c03b81c00c9060026410e08003c81a00c20580280100070020), (84,0x17107403801b00d5067032410e08404001e40c205802b814009e04d0240090028005), (99,0x7f83a01b00d706a83241400990438158090018), (110,0x5840bc05701b80bc04001f), (158,0x7f835c1920b704c821c0be056), (160,0x7f83e81e80ef07503981c80df06902c8144072), (181,0x4001fa0fa07c03c01b80d506082f41700b605802b813208704201f00f207103401840b005002400d4052018), (182,0x3fc1d00d5060028013208702b0120080018), (184,0x7f83d01c80dd06d03541920b605782b41520a20500270132092045022010e07201b80d405c018), (201,0x3fc1fa0f807803801ac0d506002a414009904201f00f207503681a40c2058028012008003801a80c0048018), (210,0x26c0d805b028013209404402100ec03e01c00dc064018), (218,0x2ac0d604b82100ec05e02c015c0a4018)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6cd085d826a40466023504bd4070e0212017d024180faa00d7133103b0826740e1a0719068a82d8c00d600ad037b8279c05b6107104e18219c10ea01b9838882e7405960cdb09cc81c54029701cb06d4401ae0e1a043f099881d84133a0b63003581f0c10ce0875043b8052c036e0715016e80f4c0aea09e501658105c063a02ea80dbc4cc40ec2099d038c8345402fe06f704f380b6c138602cb038880f64033b01cb09cc836a202ff0719068a8367c04ee02a70154825f40286016789a4801fa02970877043a8219c0f86070d032f818e40e320d1506b2800f41d020985038881c5407b201cb06d4825f4273213388035c1c34087e133103b08267416c601b7003581c5405ba03d305d0840bc13ca0147818e8105c17fd006b8386810fc133a0bdf037b81c641a2a0d9f013b80a9c0552014309a48093c00d6007f01588281a028707bd03f5825f4192e06e3003f812bc0e21006b85b081c34087e099d05ef81bdc1b3e02a9015380a940542027700db811ec0902069d038581c641a2a0d6505b184d24149e0251003f825f4140e07b103db81eac0fba0a0f00dc8007c11ae03bd05c48052c17ae057501e780f641526085d03888068c02ce06cd0119805fc102603f1010f8070c1caa081f05ae4007e141e099d003f82d84087e0bdf037b8367c0552047b024084cc40cbe0639038c834540e1e0bbd010e806b40366014300a381b3420f2006b000f8067403be0237038880f3c264901df845f835940dc601e5043080c2419c20331083a8426a033b06cd045f811ec0902071906b2821c411a201df01a281c44099e106d072a80cc40dc5006b8366822fc0f6e07b1015280a64052e043f04ce82f7c0dee0277023d812041af6065f031c818dc0cba0b1f099881c2c1cbe069d06b282c8c000e02e9017680c7c16da02d9042180674033e08250101821ec10b20cd3058681d6c15c60ae5073082ba415d60aed057f81d7c11320c23058083eec00d6009d83fc802720407087101f080d0c084a040f06c640796117e06e3043080c2419de0ce080efc10fc0e3208d101ef80f840e220421083681b8c06120eaf017080caa0373070d021f8267426620b63000980c84145e02e9042580b5417120b2300a381c3a036f070d021f8267417be06f7034e819740c6e070b038c8345416c604b7001e805b40e1e071106cf8072c04ee0299015080a9c0552097d0503841b40f5607bd03ee81f64035a0967037184d24149e024f0128821840612034b010e8050c046603a300b380f641d5e0b6d004e8053600d600cb80348292a0017002f000a826742662000d03868197c001e0719068a8359416c6048501068002c016600ad037b8279c043202db08538255c064e087503e2822fc05de071306cd80d4c1d420ba100048325419a208f9047e81c5419260a5300f2808842135000b8007800540e32020d000681c34005e048504ce84cc41a2a0b630005809a40196071300a68235c04260715002181f0c10ea0c050304808620087099d099881c340e320b630021405360e1e022102264032e0e1a065f031c8359416c610a7021f812dc007a06f7038781c44037213f1038a83a0402d9000b8007800540e32020d000681c34005e048504ce8345416c6000b0389809b4040607c3043a821dc04260715010c809dc051a02a701548325c03c20711003f812bc0dc600cb025882a220197071503e181c4c04da04850106821d404320277014680a9c03c201cd00ef806dc03560c97038884cc4000a02a300df81c3c052e08a704368197c0c72065d031b82d840492014d089c81b3419c60d8d05bc81f3c14ba0b4d06cd8032c19690219837b8279c0413036d01924080e0e26070d0242826742662065f038c8345416c60151038a8010e008607c503f881fac049206cd03718113410c2099e80a8c001416c603d3021d82e84205e0213053880dcc15aa0c95046b839fc113e08f7047d8426a008713310389800140e32020d038681214133a065f068a8359416c6004302268235c042601e500a881bdc13ce02db01b68255c05de0325019380d54192a086f045f8366c19a20ea1047c8252202a308d709988001404da0719010681214133a0d15013b80a34054e02a901298054404da0277014680a9c11ae13310002826740f260019009c81c44079e04b1053081884021207b70591407960e260005013681c6408e601bf003f8072c04c6071100bdc12c404a50043899881c4c000a020d038681214133a065f06b282d8c16c2004303878235c0426017b037b8279c05b6036d04ab80bbc064a032701aa83254117e0a5306cd8334202f708d7099881c4c000a026d010681214133a0277014680a9c029a01518366822fc10ba09a906088218c0652071106cd830240271014d8389809b404ee028d015380a54054608d7012184cc4000a020500ff826740d3a065d031b81c2c0f260019010c804e40e2203cf053080424136a01830591806ac036e017903d481edc0c4201e10257807340dc60a4b006dc036c14f90139813b80a34054e02a5046b84fc4039609ab024982c8a0087133103898001404da020d038681214133a047300df80894039602a3036681c44051a03cf0431804b411a2027701f28279c12e5000b8007800540e32020d0102807fc001a070d001781214133a1331032f818e40d3a065d031b81c2c1a2a0d6505b18429c087e04b7001e81bdc0e1e071103ca8010c0f860875043b822b4114e0e8104cc80fa407ce071501728336c109a03c301e2809dc03960c97054580ca4054e01f700fe8002c1b360f5501468068c04da026f07cf80574029a0f5f00a8806ec0846013905258103c02c307cf06714057603f2099d01eb84cc40f2a065f031c818dc0cba0b1f034e81c2c1aca0243010b825c413720c230593805ec0ebe000102078378200870015000682d8c133a070d001781214007a0711000781c64041a10a7037b8345402da027700e58010c0f7a07f103f5807840d9a02a707aa80a34013f026f003d4010e002a000d05b18010c1339) (ReplayFast.packedGroup 2 0x2a300df81c3c11ae099d05b18084c00390179899881d84133a0719037b8279c05b6036d04ab80bbc1386035503888258420da089d04b382ebc0dc5001d838684cc40e26026d000283454050e02a300df81c3c11ae02a9038c8454c054e02a504ce809dc02fe014303d881edc149e024f012884d2400fe0a0701588070c16460183000c8007402f2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6e3043080c2419c2034b043d8267c073603a1042d81b3411360cd3000c82c341646075b008482b8c185a0b01001fc00fc0669001d838684cc40e26026d000283454050e) (ReplayFast.packedGroup 0 0x77e0c6e065d058f826740e160e5f034e8359412ce))))
def a21 : List (Nat × Nat) := [(5,0x3fc1fa0f8070026410807e03c81a40c2058028010006a018), (14,0x3fc1fa0f807803a01c00d406002a414009904201e40d006102c015c0a004802000e006e035), (15,0x7f83f41f00f007703a41aa0cc06483001520a004c822010807c03c81bc0da06a03401840ba05802b814008003801a80a0042018), (31,0x7502e81580ab051022807602d), (33,0x1fe0fd07c03c01c00d406002a414009904201e40d206102c015c0a004802000e006a018), (53,0x3fc1fa0f807803801aa0c0054826410807903401840b0050024010006a018), (78,0x13605b01d807a03b01c00dc064016), (79,0xff07e83e01e00e807003541920c005682a4140099044021c10007c03c81d40e404001a80b8050018), (101,0xe406a03301900b404201b80d406602200f007002400a), (109,0x12e05701b807603701800bc05a00e), (156,0x7c03801ac0cd064822010e08404001e40e807103481840b005702a813c0700370120050018005), (161,0x5801fe0f8070032418008704001e40ec07103401840b00570280100070031), (163,0x1d20d806a834c1920c605c82a412c095044021c090006), (165,0xf0070033810007103701a00c205802b814009e046), (166,0x6a03301900b404201b80d406602200f007002400a), (168,0x1fe0fd07c03c01d00d706a03241800a9050026412408704202000f805502400d4030005), (174,0x2c20e406a832418e0c004f027010807203881b40d206603201840b405702a014c09a04402000d404801e), (176,0x1b40a104c824811403b), (179,0x5c01fe0f0064830010e08003881a00c205f02b8140080030), (188,0x5c01fe0f006803241800a9050026411008404001a00a004001b00d4030014), (189,0x2e00ff07803bc19e08003881b00a0030), (191,0xff07c03c01c00c9060021c0f206803081600ae05002000e006e020), (206,0x3fc1e00e0067030016e0b0054823810007103401840b0057028013c08c040), (219,0xff07c03c01c00c906002c0152099047022010807903401840b00570280100070020), (220,0x1fe0f007003381920c005b82c01520a604b023811008704001c40d006102c0140080006), (225,0xab03a01ac0d0064822010e07602f01740b005702a812008a005), (239,0x2f20ff07e83b81d80d006683241800a9050024811408804201840aa04c02000d405c02100a0030010005), (260,0x7402dc1600a90530264110028), (268,0x1d00c005802a4132088042010006c028)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaf000682d8c000a094d04f683544041e020d04a980dd4118a0fe5061a8394c1476088304c58235c1376001704de809b403660de30153807ac051a000704a7809dc13e2110f01ae82b52002f094d05b18083412a608c504588354406ea0fe507298262c11a209eb046b826ec1c5a088b044b8220c112a020f019282d9c186a0a3b090b848540fbe00af021f8250c145e02e905b680b54002e09f105c38253c00d6007106f180784037601ad00e882c1c15fe0b0b057582c3415d2075b073282b8c16020ec10066801a4015600a08038c14a403da01ef004180d8401c203bb01c982e0a00d7094f01068254c118a0d51090b848540fee07df0057809fc00d60de300f0806ec035a01d1058382bfc16160aeb058682ba40eb60e65057182c041d8200cd0034830ea00d7094f0294807c403d6009b004c801c4072e03bb01c082fdc1335001787298222c129a052903ef802bc192e01f100f58001c129e02df0214810ac084e0a7101e18002404ee0397004c4002619fa051f0483839ba000f07f708c0836e425de099a8002c22c40a5207df04aa802bc16c6083d041c820ec000a072f0064830640fee020d035c80dd4118a0c35071c80c940dce0b670188821141092030b051780bbc0df6072b00c280d740166000707e7803441a3e0a670394808dc14fe00ed00f68096c01ce0c050129802ec16c2109103684001610760839041e822c40a52095505b18005c00d60375046281214174200050106830d41c72032504e582d9c108a0849018580bbc06ba00b3000481d1c0e0606ef056a80344113a0e33046b823440e6a073f0083c06cc14fe01ed06f14002606ba030b042282d9c118a0375041d820e4107a08b10057802f4246a0009056a8324c113a03bb071980e5c11ae08d10934806cc1bc602a700f680a3404ee0e370078c29fc0dfd00bd841d820e4107a07df00578001c1f9e089d07198235c11a200b5014680a9c192e04f70398402d604ee1199007881c020167035d041d820f404da02690137848d4000e0c9506498140c0a0e0013847c839ba000b08b101ba82e84118a083b041c820f412aa00af08ee81d2c0ea2026d00028004c1b5e0c35042282124061602ef038380d741f9e0277044e80a341c6602a3046b806fc0e7100138136832cc0ebe083b041c819240cde0b1f039181aa4107a07df04aa802bc0b5e0013005980a34052e02a7065a8378c03c200b5005e806ac01c701cd0744402ce0b7202770383802c605b60093818580da200d70017045882554015e0b63005f801ac041e01ff0102808340d7e026d004981b04170e043b05d08084c0d6a0a3d01d9821c411ae00e28049c08340d7e000501368083c107a07df005782d8c0126028d015180a5c054e01bf064b830140d7606bd046b8218c015b04ed000cc006401e604cc8049c08340d7e00050136822c40fbe00af013b809e40d6a02db01b582e1c072202ef08c080d9406ce035507e781ac4109a0383005d8006424aa0083043c8062c03de0a6100f08042400fb019500c1401ae017e0017029481f7c12aa00af05b181b140e960215000981e1404da0005010881ce411ae021303a88017c051a0297015380d841e4a0cf100f0830140e8601cf01e78218c0c4203eb0204812ac077e03f304b24017e0d8a08b10057809dc04f20707016d80dac072202ef08c080d9406ce0355036e80c5c0176002f850d8356a002f083b041c820f41162052905b1810fc1286002f01ba82314090a0a2f017480b641096084901678320c14e20921019280f0c0836041d000b816ec05fe03810283400be087e08b10017800dc041e020d006381b02006f043f036281d44042a02dd01e9840bc008a0db08017c40dc0fbe0955005782d8c000207f70107807fc040a020d001e81ad41c4a06bd013b8325c054e0265061c80a3404d2026f002f81acc10c208bb0017800da00bf07df035e8325c03f201f300e581fdc144207a3011b8034416c20225010b8058c01ce0c010358804dc016a108b03e683882006f043f0458814a416c606b304b482134109203130538828bc05da03c3020d80ec413a1002f8458814a40472025305b0808940d62038108458481c0a110001805f82d8c1162043f04a1840dc0eda07df04aa802bc0d8a070703f98085400260785013b812dc007a073903a181e54192e0e990153807a4166606f30146800dc0f4a0393045d80c54069604b3000080b7413a5000185b1800f40e8607df025b81ce40f2a0c97059981e8403de01f900e5832cc0ebe083b041c81d8c0eca0b1f03b481d9c087e083d000083b04164e03c506d880f64151601690049804dc12f20e888000c1f7c192e01fd00fb8072c0f2a076903b38001c00020779003e80bb4193a0b6d00668067c002b0f9f07444002e001a0b630007800541a2a0719038684cc4133a076100178002c00d60713013680014003a07c30433821d410ee005f005681bdc13ce02db04e1806e200bf071304ce84cc40e1a0719068a82d8c050e01b7015180a9c0552071500df80b7407a6043b05cf8084c1e76070f0371812041b4e07eb08368135c269210730388400762662006b03898001404da076104ce81c340d3a070b038c8345416c6001d0058802cc015a0ba1037b8279c0e2a02db04e181c440396047303878235c02f2026301548098404ca025b01478325c04e202790850809cc0f5607bd01b280e740dc60a7f011b836a402c6005f00cb820b40306010705f6400762662006b03898001404da076104ce81c340e320d1505b180a1c054602a900df81c3c11ae0179000e81c5405ba0b9f05d08084c0dc6031d08368270c0e21001d838684cc40e26026d000283454050e02a300df81c3c11ae02a9038c8454c054e02a503b0826740d3a070b06b282d8c04ee017f00a181ec40f6e0a4f0127809442692007f0503800740902047b00ef841b4046a071101e78218c0806040704d480fbc0d9a0e55000c8087c103e0b2305ad805f4023a046100d14077e0f6e07b103878235c26620005032f818e403bd) (ReplayFast.packedGroup 2 0x3b101678461409c204e3027283fc41ca202a701328276c05120a4f031981be404e6092307c58429200d70b63001e81fdc0eda083b041c820f411620529016c8212c130a0871003480dec0702038302ee803dc055209da8034c20ec10720fff08c24005e015e11dd036284c6c0fe600890148809b404d2026f02d580a22000f08b100078002c12aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb61011280884192e1089036a401ae16c6003d025b8005c0fee043f081b81db4107208b1029481f7c015e02690133809ac04de10b1049c82e940182006b051780bb40756) (ReplayFast.packedGroup 0 0xe3))))
def a22 : List (Nat × Nat) := [(0,0x1fe0f807803801aa0c906082a013208704201e40e006903081600ae050024010406a018), (2,0x1fe0fd07c03c01c00c104c821c10807903481840b0050024010406a018), (3,0x3fc1fa0f8070030413208403f01e40d206102c014006a018), (4,0x2000ff07e83d81c80de05f029c14407e), (5,0x1fe0fd07c038013208403f01e40c2058028010006a018), (9,0x3fc1fa0fb076839814a0a2), (10,0x37715f42980cc05101840a6050026811008403a011007803800c), (11,0x3fc1fa0f807803241820a804c821c10808003c81c00d006102c010406a018), (12,0x7e83341820a801a80a004a005), (14,0x3fc1fa0f807803801800a9050026410807903401840b0050024010006a018), (23,0x5a02a00e803c01c00d405a0290130090028008), (27,0x1fe0f006a83241500a004c821c0f20700348158090018), (47,0x3fc1fa0f006082a013208804381e40ee074038015c0820350120060028008), (52,0x10007f83f41f00f006a82f014009e04c823010e07c03c81c40d006102c0140082035), (53,0xff07e83e01e00e806a83241820a804c821c10808003c81d40d006102c015c0a004802080d4052018), (56,0x2c00ff07e83801aa0ce060826410e08003881b40c205802b814009a020), (62,0x2a80d403b81d00be05802b8154088014), (73,0x7f83d81820b7054825810e036), (86,0x16009a03fc1fa0e8070034019a0c906082a014408e044021c10007c03c81840b005702a814009003801a80a0040005), (88,0x7f83d81820b7054826410e036), (89,0x8003fc1fa0e606a029412a08704201e40ea035), (90,0x7003581a80cc05b02000f207703a01840b00570280080028005), (94,0x7c03801ac0d4064830416c0b4058026412a08e043821010007903a01840b0057028010406a005), (113,0x1bb8afa0a2030817c0b405702100e804401c), (120,0x12e06702d815c07101f00d805e026), (131,0x1c00ae03c81c40c205802a814009e04d02080f805e026)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x107037b0038c0e0c23d5006b85b1800f4096e0955000b81fdc0fbe00af003580224050e0be1093480a9c00e1
def a23 : List (Nat × Nat) := [(53,0x7f83f41f00f007403801aa0c906082a013208704201e40d006102c015c0a004802080d4052018), (56,0x64c2c983f41820bd05d028813c022), (65,0x326164c1fa0c105e828813c022)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2578 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2578 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2578 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2578 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2578 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2578 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<2578 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 ∧ outRef (448+i.val)/2<2578 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 32, outRef (512+i.val)%2≠0 ∧ outRef (512+i.val)/2<2578 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<544) : outRef i%2≠0 ∧ outRef i/2<2578 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<544 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<544 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<544 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<544 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<544 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<544 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<544 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<544 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<544 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<544 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<544 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<544 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<544 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<544 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<544 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<544 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<544 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<544 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<544 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<544 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<544 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<544 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<544 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<544 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<544 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<544 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<544 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<544 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<544 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<544 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<544 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<544 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<544 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<544 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<544 → wantedMask (newAt (2176+i.val))=get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<544 → wantedMask (newAt (2240+i.val))=get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<544 → wantedMask (newAt (2304+i.val))=get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<544 → wantedMask (newAt (2368+i.val))=get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<544 → wantedMask (newAt (2432+i.val))=get4 s24 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val)<544 → wantedMask (newAt (2496+i.val))=get4 s24 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 18, newAt (2560+i.val)<544 → wantedMask (newAt (2560+i.val))=get4 s24 (2560+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2578) : newAt i<544 → wantedMask (newAt i)=get4 s24 i := by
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
      · by_cases he35_38 : i<2432
        · by_cases he35_36 : i<2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases he36_37 : i<2368
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
        · by_cases he38_39 : i<2496
          · have h := newPg38 ⟨i-2432,by omega⟩
            rw [show 2432+(i-2432)=i by omega] at h
            exact h
          · by_cases he39_40 : i<2560
            · have h := newPg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
