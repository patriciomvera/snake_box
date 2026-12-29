import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xe5c952254094f253924248d03340cd433e23306bc1efc6b848cc2ce19342cf0b9c67619d47b91ed830a19c02971f007be1ec87b107d81f719281fd098074f1ad416e1aec16905a01671ad01651ac41641ac0672014067419b866c19ac1d41180160057415c113c159055840b0fe43f7 else 0x158b4b2d29264496d252491523748a85c117285c62964580230059222f48cb164c9ec16508be23209e7155856925f497c15ac83820dc979496925148d84261a7843210a042c27b445d1b0845a1b0045325604591afd25048d46550f6c3cd0f4c97f102840919f067b0ffc3fd1014677) else (if page < 3 then 0x33d4b8333c8b8249c5268495923b2cbc3e40f803e21044415103c39e33b4cec33accea49c1255492123a0d503550d583680d78b802df8c263090c232de4b7849bd266497524748e4b2c0bac2fa0bccc7f2d383190c4cb47309c2a03068c193060c172c4418b2e1c18a2df41892d24055 else 0x2398ccd1fe48523218854217cc852174c82214c85e1e607922fdc790387479138992934a4128a4a1527349a9261495d24b48f522d1790cde17945ec179c60336bccbd330c59b358459c32eccbe357855831e056e31f856f15c4d2931d8c7531e8d274a2527248f043810e8d6211b4b85)) else (if page < 6 then (if page < 5 then 0x2bf0b0137fce033aa0d814a7529a4a552924a3128749d526c498d259493523f2878a0c285ca11392ce4927109fa35b09f427dcd6627e0d6726a099c26889a726952994a2d28649d1262496124c48f8912248891a245c93b39a0e3f24f0e3d49e8c91220087523808e933408dd2390cca else 0x43d50f43ee07121c4c7141c787181e887a1439c79e1e750cf1e7d0dc4328f6e1a906a51a9c6d91b610db1b5d0da43646623d84f601a38f5f3d78f5d162855d3ec44be13044c213304c841d053e4125048150505d4169059411444311c8471417047041610571060f543d4cf520db005b) else (if page < 7 then 0x450ca5229c0a72426111229d111429d509a445513c451d113292d08b4414a4c423510744d51064518a2141ed07941f507a41f913d276c9d827509d327f49fb4191063419906226c49b626bd036252494b44b492422b08a8227902a23bd0de40990dd203880f204cff71eac7df1f787dc else 0x35b8d7341a8d7041a5068461d06b46190433408d0147351bb327ccad3298cd340c5030335902f460d18246b4c583164c5f30dd19d30d119a4664bc02f04bc72f1118e45bd16c460117e45a5168459cb952e5117f2e4d17c45ecf683d98b583d94f643d8d0aa2b20ac62c30b0d4488b0f))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x44291ae397d10c46c11fc442d1af4820e5138d4e343934e4f43bd0ed46510ee43c519538650ae37a4de73798e0b383ce10369cdb936ed09d36f509f46dcdbf46e51de37010a146e909e477d1e64774d90423cda346a909246b11d746ad1d64794d8235f508141fd0803564d523538d71 else 0x3c94f213c80f1f3c78f1c456d15e47bcefe3be8ef83bdd14f3c211534548f0a45551eb47b520f3c0cf06454515447a91ec3b6514a479d2173b1cecf3b4113f4500ed245051e23b051d93ad51203a78e9b3ac8eb347152063984e6c39b911844691bd4470e7244751c048092093979109) else (if page < 11 then 0x398d20538f11f547b8dab47a0d9236011db35751d447211b132e51a631c91983050bd645e8b6e4598b384588ad34568a544534a412891139277913344a494c44348b2440082b43cc7b0439073143606ac431c667138905611150440fb52a24a952aa4ab12af4ac52b24ad116345951f7 else 0xeb83ac0ea83a80e9c3a60ae42b80adc2b60ad42b40acc2b10ab82ad0ab02ab0aa4e002e10b022c00afd2becaf92b68ad92b5c9a02678991263498223408611e3878d1e2c77b1dd87741dc87711dac4651190462115c4564878f2b3c9ceff486ced848692193b252183b152133a99210)) else (if page < 14 then (if page < 13 then 0x271c9c627149c327089c126fc9be26f4887221487f21f487b21e087421c486d21b0868200c7ff1fe07f71fd87f41fc47ee1fac7ea1f907e21bf46fa1bc46f01bbc6ee1bb46ec1b946e41b846dd1b6c646191064018fc63e18f463c18ec63a18e463618cc3b70ed83b50ecc3b20ec03af else 0xa902a3050814005bc15e056c14b050c14104fc0ec060416205481454b992db4b592d04b2ce783714dc234e8d383420d063414d033254c933240c8f3230c493110c4130f4c3b30e0bac2e8cb9d2e70b9b2e60b262c90b212c80b1f2c74b1c2c68a972a4ca8d2a20a862a10a8329e49c9) else (if page < 15 then 0x3894ebe3960e2e3878e2933dcd8a3620b1e2c6cb192c607c42564a3324a87501d3883520d073d22e474318d463117f04e91598564164458f16643701134d8f28e05a015d459d15c83a90e843a0251060917e0263096c3120c242560dcc2570c1438f0df414f05303220c3c3070ac82aa else 0x451512443a1103439510e439910141d907541bd071409102241850604080fd245250a0426509142310873e8512542d50b04061015403d03540b502540b10234084f4d3d2cf493efcf623d5cf563d30f4a3d20f5c3d40f463cc895d2578cfc1f587d930c4e5630c06d12e2ce2c2e28e28)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x2c184d00d6d0f20f5ce9a3a70f190b8c4c605d04df13642fc007d078083ccae204079625cc52e09f91324749131474521543f10fd481d0df438918a480d0e0462120047fd0d445dd1fa47e520b481120147f91fb47e119f46851cf46811e4470d190463d1a846311b446350f943ed12f else 0x1e505ef132ca1a10b42063db092016cc5883fb869309709e32b2879336687681768d760b98abe0c0cfdf46586560d1055206701d70b78c4643fc9ef09888272b146f4187cfa00f7026f09ac3c63ebc61a0d4cfd63f8cac0226c2c10b085d4286cd95130c360381426428588a021acac9) else (if page < 19 then 0x429c1a026ece98184472f3b9c64f16b42f12aa85d30ff003d229473a1c850ad0854a1d1a646252a7caf51ff841f3a4469b2accfd93a34cb4465cfc92f400153f60df23e94e422e5c8123ccc75b25b4f39370c05d24404ad09eccc91bece923a808c61938e8b28050a32f249c03930799 else 0xa5839f03e4e733ae0eb93850e523854e24386c9b827709dd183473015f062f18b462c163456128c8a3128bc82920a0d363618d873488d21348ccb831c0c7137e0df93c992e94b912e34b892e14b812df4b752dc4b692d94b612d44b4d2d24b452cf4b392ca4b212c64b112c24adcde8)) else (if page < 22 then (if page < 21 then 0x370442113504d3128c98a17002f920644353fb0c5a1758e502f28e6018906231888621188061c186c619185c03c0a4c2920a2c28a0a2428800f802a251c65930387a60c94323048419f06941a704c013204a412704a012604c412a04b413304bc12b2d88b3629009261aac5f53b101d1 else 0x3ea0175052057e3100c3f31440341ce0c79198cb9919451c720c0ab72404ac70ce0f35313c846342cbb00020f3b05502203cd02163d388842e90ef93d3cdee21c0b810a008511fb44902824dd91c0c0f83db43e52ed8ba7316c4ac05e0634054cba62e94e3138c8d1f229057a2f08ac2) else (if page < 23 then 0x263c2a80cec63011608fb177879523e89003f4cbc320583983bd0aeb345c5e22ad0e8c3cf84e43f807f0088412205c0abb2ae812305f0dda37c4aaf2decc3e25bc90915d0629385c6eb1c6471a31782043724ff12ea45572e8425438ecea30c7d2d53e98bd4178502e3a88baa15a817d else 0x8701c11088fcf406cd55058cd161e28bce36109633718dd43ea8c1624743373fe0a8f2aac8c93a289421d4494324c4930251441e3c745873c549a33d1c81131345df156cfcb25885793c34da61818604152c0411c5c98b00bc7973a0c2081aa0bd13a90f5111101c3387cca33250e23))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x5cc41c1538db83c390a80d64ace057cb2d2bc111f406817b22b8dd611004e1171004f4298ab93770af209f455315312cc4874bbf29a8aa924e52e805e50a9344cbab290cd512d9491c12ac2a200dc67d0cc48a929b4fe913744ca13241ed04f4dd70eec4272870202080c1c23a58209 else 0x31a0af42620af31764ed542e42c8365c5bb15e08b31fc81f007c8e8142acd0e261901c42f4e97152829b1c90bcb42f0d2542e0b1328a50bb09d0a7d0124b162c54b1429dca7629e0b173fc0c12339d0ba3fe4b6a2cdc1760454bb23cfc2762e890d73568bb52ed0a3a3f085763ce8577) else (if page < 27 then 0x5a1937f52ad3a554f946b553d39651cd46c50b14ee50615694d5d35a553154d54614ec4f354cb4d813c954713f0502543c53613e0511d5244f692f251f13b351753035255541514546d4c113a2532956254f544e55914854f1150e52cd4e108985462004ee406acc742590f1b17c41c5 else 0x59c976256fd58c5db95b55e9d5865b9d6385c19771563d7705e1d75a586d6f45e797b15ac97105a757115ca57a45a0d5a259417035655789579d6815d2968258b56535dd15715b99737561d5f95ddd61159096d4586159755f56d95b3558b5b556d358f56a85a857b25dd577656f16b1)) else (if page < 30 then (if page < 29 then 0x5f4d8ab633590563218e763518d8640d90460418d9626184d61458bd641990762918b15a6571b5ce56715d2578b5e5d71758b95ea5b0172858e96af5d5572a59b16d75b597195bb957e5ead6ea5d915855b957ad56f975956cd5b65a5d5c8588d5c758556ed5e716ff5b715b857295b7 else 0x685d9c46779b056841a21677dad46a99a6c6a55b0a6a19a69671da966c099bc698d9c266fda5e66b9a8f6d399e96c059b966a1b326d3da146d517e3603585760218cf640180b650d95062e98e3608594262717c05f3596565797fc60017f95ff57f86009853632983563dd9086489844) else (if page < 31 then 0x72b5cd17495d0b713dc406dcdce772c1d4572f1d6e6dd1b767489c937571d847459c347069c1867a9a8d69f5af36ba9b486cedb0e6849a6b6a9db5e6cd1a436975b2c6ce5ae56989aa8699da846995af86bdd9b067b19e86bfdace6bf5b0b6c019e76bf19e167fdadd6835a226d4daba else (if page < 32 then 0x7a5debf7b09ec17ae9eb97b01de77d61dea7b39fa87bf9f1978f5e797e65efc7c85e037e19f7f7df9df97d9dde279adef6778ddc87a35e737785e947b41df27cd9d917be1ee779c5dfd7775f6d7cf9f4a6db1d7a72a9c377499cd3714db777415ce67331b7275c9d876dbdb706db9cb1 else 0x7ec1dcc7871deb7c15f1d7dd5f797cf1e44783de1e7831e2d782de3b7d01f8c7a41e98))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x450127051c20a04401d700800aa06f412a03ec13906181b604f01f3045c14800ec18802dc15902c005401d8004037c0ea08a807b0174061027002407a8202065c0cd0670028028009d04541f8084419102781a802a0166028409f02c405b002c0ab02b80fa07f00ac00000ad01d0190 else 0x8f424d019008009340e3042822e093401e07f824d02cc129069000a05381c606ac20909340bd0478240087c071093406f093424d01f824d073c16900080c401e415606e400e02bc06b045824a029813d083816405c00b204ec24c07d010e03581d9054c05a00a805e00e009b063c0b6) else (if page < 3 then 0x3141ef06dc062093404300181d005c424d093424d061424d04981dc08180fd0430023061c0170594055089404f035415d084013f091c207084c106024c02704dc0b401c81ec051407d06380e700ac168042c0560374081048421203780d301e80be0710199032c08b03cc1cc07481b5 else 0x9141b107381cd0934196023c022083417b02fc06a00f424d093414c0934057093418c093412305b024d022824d060816a070c24d02ec1e107140b90934154013000d07ac24d076c20800b424d070417406c80bc047424d02e816d0934194093424d06b016e02381a600441d8092c118)) else (if page < 6 then (if page < 5 then 0x93424d093411107b424d093424d066024d093424d093424d09341a2047c24d09340a9093424d072424d093424d01b424d04d40920318167093424d03041df075824d089023f093422703d81fd005804e093424100a41cb04e822f03dc24d00b011b053c1c003e416306340ef064c1f1 else 0x93424d03a024d093410d05dc24d02881b003300f1038824d03b815f093403a083023b093423909340e4048024d09341e8026005809340f804c424d072817d09341de093424d093424d086424d033821c0934246064824d093408809341e60934103093424d093424d08d024d05101ee) else (if page < 7 then 0x51824d093424d0290048093421800c805301f0030010424d093424d093423600c4086091011c00f0155093424d012c24d016424d09340f5011c00300600d8093409a09241aa049012d067824d09340b503f0128074c19a090824d093424d093424d093424d03840cf03b021a093424d else 0x934091093402e093424d093424d0934200093424d0934026079c24d07c007305d416105d824d093424d03681e0093424d093424d093424d06ec24d093424d09341ae03b4065093424d09341b80934222093424d029c0f401a006306fc24d093424d09341d4078c13e090c15800d0035))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x93424d0884025005404a093424d005024d0380201093410f08a024d04ac24d00dc23502e024d030c24d0140040013424d0230189046812c093424d042412e093424d07c818a093424d0934125093419b028c24d093424d093424d0240010093424d05fc24d093424d093424d0934122 else 0x93424d093424d002424d0030160001c16f06e8216052802f093417e093424d06cc24d022424d04cc134012406e025c16b0934237087417205cc24d093424d023401f067c24d0258181093406606801a303f810501dc09509341bc093424d044824d037017a041005c0420138093424d) else (if page < 11 then 0x93424d032024d093415c093424d093424d093424d093424d093424d093424d093424d076824d093424d093417809340c9093424d093424d020c24d093424d067424d034824d034424d057824d029424d09340e5093424d093424d093424d034024d09340eb01b024d093424d086c24d else 0x93424d0934078093424d093424d093424d093424d093424d093424d000424d093424d093424d093424d093424d01c017908b0075093424d056c13607081e909340db039822b00141e209341b405f00120934226004c24d093424d093424d09340d9093424d093424d093424d032824d)) else (if page < 14 then (if page < 13 then 0x93424d093424d093424d093424d093424d093424d093424d093424d0934084093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d else 0x69c24d093424d093424d093424d093424d093424d093424d093424d093424d093424d07d824d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d) else (if page < 15 then 0x60c24d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d075424d093424d093424d093424d093424d093424d093424d093424d0350102093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d else 0x93424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d0934094093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d054024d093424d093424d0508151093424d093424d)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x93424d093424d04c00ff0934223050424d093424d093424d014824d093424d093424d006c24d093424d093424d093424d0934100093424d093424d030824d093424d093424d093424d093424d093424d0300217093424d093424d093424d093424d093424d093424d093424d093424d else 0x93424d093424d093424d08c024d093423c093424d093424d093424d093424d093424d0934099093424d093424d056824d093424d093424d054824d093424d011424d093424d0934248093424d0720140011024d093424d093424d093424d011824d0934051093424d0850184093424d) else (if page < 19 then 0x93424d093424d093424d093424d093424d093424d093424d0934039093424d093424d093424d055c24d093424d093424d06bc24d093424d00d824d0934042093424d093424d093424d093424d093424d093401c093424d093424d01a424d093424d093424d093424d093424d093424d else 0x93424d09341f9093424d093424d093424d093414d00fc13200f824d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d)) else (if page < 22 then (if page < 21 then 0x93424d093424d093424d093424d093424d093424d093424d093424d093424d09341ff093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d008424d093424d09340d7093424d093424d093424d093424d093424d093424d else 0x93424d079024d093424d046424d04bc24d093424d093424d020824d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d09341f7093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d) else (if page < 23 then 0x93424d093424d093424d09341e5093424d093424d093424d018024d006818b093424d093424d093424d093422909341490934113058824d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d074424d093424d093424d093424d093424d08cc24d else 0x93424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d09341be093424d0934232093424d093424d00201a1093424d093424d093424d093424d0934143093424d093424d093424d0934204093424d))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x93424d09341ad03c024d093424d093424d0934087093424d093424d08e824d093424d093424d093424d093424d093424d093424d093405f093424d093424d093424d0934101093424d093424d093424d093424d093424d093424d08b424d093424d093424d093424d093424d093424d else 0x93424d06a424d093424d041c24d069424d093424d07d424d093424d0878085093424d093424d0934231093424d093424d093420f093424d093424d031c24d093424d093424d093424d093424d088024d093424d093424d093424d003c24d093424d093418009341c7093424d082c24d) else (if page < 27 then 0x93424d093424d0934033093424d093424d093424d093424d093424d093424d09341dd093424d01fc24d093424d093424d093424d093424d093424d09341fb093424d093423e093424d0934067093424d065424d093424d093401d093424d08e024d09340e9093424d093424d093424d else 0x93424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d080c205052c24d093424d093424d093424d093424d093424d085424d)) else (if page < 30 then (if page < 29 then 0x93424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d else 0x93424d093424d093424d093424d093424d093424d093424d093424d093424d006424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d) else (if page < 31 then 0x93424d093424d093424d093424d09341fa093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d else (if page < 32 then 0x93424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d093424d03c824d093424d093424d093424d093424d093424d093424d093424d093424d093424d else 0x93424d093424d093424d093424d093424d093424d093424d093424d093424d093424d))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x9902c80e403a01b00cc044012b301d80d40676603701a80cf980dc06a033ec06e035019cbc25b2f094cb815c03e01800bc0540260074b815c06e01800bc0540260074b815c06e01f00c005e0260075781bc07e02fde03f017809f780fc05e02bde02f015809e5a1299602b007803001680a804800c9602b00d803c01800b40540249602b00d803001680a804800c9602b00d803c01800b405400cad03680b404b5a03d0168096b40da02d015ed01e80b4057680ac04a00df405a02b012ca80d403a01700b00560220055581ac05e02bab01d80bc057ac05e02d015f602f01680ae5006801c00c00520260120022500a801c00c00520260120022500a803400e00600290130092500a803400e00600290120022a40d2029004d481a4062029a903480a404f4e037013801e9c06e02f013ee02f013801e9c052027003e7014809c00f4e037014809f7014809c00f9c05e029013de029013801f701780a404fe80d405a0259202900c802c0140094044004a501a80b404b4a0350148097280d4052025d405a029012c600b0038010006402c0140044b815c06e0179702b805c00f2e03700b801eb80dc02e0079702b807c02fb807c02e007dc032017003ca815406a015aa03500e8056a80d4032015,0xe6c0e080dd90daa0d7c0d4f0d390d230cbf0c5b0bf70bc80b9a0b6c0b3e0b280ac40a6009fc09980969093a090b08dd08b00883081f07f007c1079307660702069e063a05d605a705780549051a04eb04be048f04610432040503d703aa037d035002ec02bd028e0260023301cf01a001710142011400e500b8008b005c002e0000) else (0x14406201900a804802281080098a05502681172815409a045a084de82135a084be8212da084a682119a0020008203e01e00e0060020a0030010004101f00e0060020a0030010004101e00e0060020c1040810407f3e05f01f807e03a01b00b803d7e03f01b80bff01b80bc03ff80ec06e02fbf02080fc05f0407e02f00fdf810407e0378203f01b807e080fc06e02f8203f01d80be080fc0760379e02f00f804001e80e805801cf406a02d00ede810407a035fa04101e80d6080f406a01d8203d01a80b7d01d80d405b0407a03b01acdc26b37097cdc2533605b00f8070037019009802d3605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d8070037019009802d3605b01d807c03801b809802d6e07701f80dfb80fc06e017ee03f01b809fb80dc066017ee037019809f7019809c02fdc07e037019fe037019805ff01b80cc04f35097cd42533405a01d007803801a80c80493405a01d007803801a80c80293405a01d007003501900900293405a01d007803801a80900296a07501e80d6d407a03500af501e80d402b6a03d01a8097a80f406a025f406a02500aea0330128057d01a80cc02be80d4066025,0xda10d3d0d0e0ce00cca0cb40c9e0c880c720c5c0bf80b940b300b010a9d0a6e0a410a1409e509b70988095a092c08fe08d0086c083f081007e207b407860759072b071506ff06e90685062105bd055904f504c60498046a043c040e03e103b3038603590343032d02c902650201019d016e013f011100e200b40087005a002d0000)) else (if page < 3 then (0x1ae07702b814fb815c0a6047ee05f02b814ef815c0a6047aa8506aa137aa84beaa129aa03500e805c02c01540a4044aa03500e805c02c01540a4014aa03500e805802a8148088014aa03500e805c02c0154088014d502a811402baa05d02a8056a814c08a015a903480e405a02b014c084012e605b02a814f4c0ae055029f302b81540a76c0ae055029d3c2834f097d3c25b4f094d380dc05e028013c09404600753819c05e028013c09404600753819c06e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076781bc09e047de05f027811f3c0de04f025e7817c09e04bde05f027812f7813c096047be04f025811e9a141a684de9a135a684b69a129a603300d805c0280134094044a603300b8050026812808800ca603300d805c028013409400ca603300d805c028013408800ccd036817409b9a06d02681176813409600d9a04b022803768134096045cf065813c0974a06501a80b404e0258108015ac0b604d025e5813c09a04bd604f026812ed813c09a04ba303180cc056027012008e042c702b811c00f8e06702b811f1c09e047003e3815c09e047ae04f023801ee815409a045a203100c804c0240114084004,0xded0dbe0d900d620d340d1e0d080cf20cdc0c780c140bb00b4c0b1d0aee0ac00a5c0a2e09ff09d109a3098d09770961094b08e70883081f07bb0757072806fa06cb069c066e0640061205fc05e605d005ba05a4054004dc0478041403e503b60388035a032c02fd0299026b023c020e01e0017c014d011e00ef00c0009200640000) else (0xe206f03580bf881bc0d604fb603b00f807003681a80c802cda06502680b7b40e206d026f1036813405bf40e206d016fd03881b409bc40da065016f1036819409bb40d604d016f103681ac05bd207903480a7c81c40d2029f20710348127c81a40ca029f20710348197c81a40ce029f2071034819ec2157b08556c214fb08536c2141b084dec2135b084bec212db084a6c2119b002000c205e02e01600a0020b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01600a0020b0038010006102e01600a0020e10408184043c2081030817f7c0be057027ef81840be04fc205f027807f7c0c205f02be102f815c03f840be057027e102f816c09f840be05b02bd701b807c02e81680a804c00e6e81740aa04dba0550268077740c205d026e102e813403b840ba05500efd03081740ab840ba055026dd02d815409b840ba05b026e102e816c0ab570a7d5c28357094d581ac05e02c015c0a404600b5581ac07602f01600ae04600b6b81dc0be057ee05f02b805fb817c0ae047,0xc200bf20bc40b600b320b030ad50aa70a790a4b0a1d09ef09c1099209640936090808da08ac087e08680852083c0826081007fa07e407ce07b807a2078c072806c4066005fc05980569053a050b04dc04ae047f0451042303f503c703630334030602d702a9027b024d021f01f101c30195017f0169015300ef008b005c002e0000))) else (if page < 6 then (if page < 5 then (0x8103c8184083020790388106040f2071030c081f40f20618103e81e40e37a07d01f80f807b03901a80b5790b8de42c3790abde42ab790a7de429b790a0de426f7909ade425f79096de42537807c02000f207603a01600717807c01e40ec07403401600717807c02000f207603401600717807c02000f207403401600710207903b81a7c81dc0ea069bb03d80fc07703901980ac036f703c81dc06fee07903b815fc81dc0ae037f207703380dfc81dc0ce057f207703980dfc81dc0e6057f503c81d406be40ea05501af903a819406bf40f207501af903a81cc06b710b0dc429f710a6dc42837109adc425f71096dc42537007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061c40da069018f882040e206ff103881bc0d3c40de069018f103781b40d36f0a3db81dc07e03801bc0d40660275b81dc07e03801bc0d40660175b81dc07e03781a80cc04e0177781bc09e02fef03881bc05fde071037813f881bc09e02fe206f03380bf881bc0ce04f,0xc540c250bf60bc70b980b690b050aef0ad90ac30aad0a970a810a6b0a550a3f0a290a1309fd0999093508d1086d083e081007ac077d074e072006f206c4069606680639060b05dd05af0581056b0555053f0529051304fd04e704d1046d040903a50341031302e402b502870259024301df017b011700e800b9008a005c002e0000) else (0x3ac15e0ad055dd82bc15a0abe805c02c01520a60520222e01600a90530290110028e805802a414c0a404400a3a01700a90530290110028e805c02c01520a604400a3a01700b00548290110028e905c82a4053d20b105480a7a41720b1054f482a414a029b90548294053d20b90548296e41520a7014f482e41520a7e9054829c14bcc0b605702a014e0a20435b02b81500a7051021804dcc0ae054029c1440860137302d815c0a7051021804d6e0af053809edc1520a7013f382dc1520a7af054829c04fce0af054829edc15e0a9053f202d01580a80528288049ca0ad0528216d415a0a5042d4829410a025e5054829410b6a0a90528216b41520a5042ef02f814009f04b023803db80bc050027412808c00e6c02e014009904b0250111700a004c825812808800c6c028013209604a0220031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c82e4142099b904c8254033b20a104c8256e414209904adc826412e019d905c826412fb20a104c825ee414209904bdc826412e095d605b027812e092043005b5c13209700bdb826412e017d705b826412f3e09904b805f5c13e09904bdb827c1320979904a821402baa09904a8216d4132095042ce826412a085ce057027811e08a043003b10148094046022010a004,0xf1a0eeb0ebc0e660e100dba0d640d0e0cb80c890c5a0c2b0bfc0bcd0b9e0b6f0b400b110abb0a650a0f09b9098a095b092c08fd08ce089f0849081a07eb07bc078d075e072f06d90683062d05d70581052b04d5047f0450042103f203c3039403650336030702d802820253022401f501c6019701680139010a00db00ac00560000)) else (if page < 7 then (0x30417e0bd05ce002fc1740b6057027807dfe0bf05780fffc17e0b701fff82fc16e09fff05f82dc15ffe0bf05d80fffc17e0bb057ff830417e03fff06082fc13ffe0c105f82bffc1820bf05bff830417e0bbc105f82ec15ffa0bd05680f7f417a0ad04efe82f416a0adfd06082f407bfa0c105e8277f41820bd056fe830417a0b5fd05e82ec15bfa0c105e82efe01800b905b02d0150038c105c82a4133720b50548267041720b504cdc82dc152099c105c82dc133fe0f705f82dfd817c0b805b82c814c036f605f02e016e0b204b00dbd817c0b805b829812c036f605f02dc1640a604b00dbdc16e09701bdb829c12e037f705b829c12f7e0b7053825fdc16e0b304bdb82cc14e097f505a829406bea0b905a80d6e416a0a501af902e816c0b40598288125740b605a02cc1440920197902e81680b30510248065e60bb05b82cfc01800b105702b0150030ee05f02c015e0aa05300bbb817c0b005782a811c02eee05f02c015e0a604700bbbc15e0ab047d782ac14e02fef05782ac14f5e0ab053823efc15e0ab053de02c015a0aa0520230059d80b005682a814808c0167602f01600ad0520230059d40ba05702b01560a20457502e815c0ab0510228055760af05580afac15a0ab015d782b415602b,0xe7e0e4f0df90dca0d9b0d6c0d3d0d0e0cdf0cb00c810c520c230bf40bc50b960b670b380b090ada0aab0a7c0a4d0a1e09c80999096a093b090c08dd08ae0858080207ac0756072706f806c9069a066b063c060d05de05af0559050304ad047e042803d2037c032602f702c80299026a023b01e5018f013900e3008d005e002f0000) else (0x1ae0c704b815fdc1ae0c702bfb835c18e097df06b825c0afbe0d7063825f5c1a60c704bfb835c1a60c7df06b834c12fbe0d7069831fd01b80d806a8348188094f306b834c0a7b60d7069814fcc1b60d7069ff83bc1be0cfde068033c1940c6047013bb81bc0d0067832811c04eee06f034019e0c6047013b3c18e08f027f7833c18e08fdf067831c11f9e0cb063813f3c1960c7047f7833c1960c7df067832c18ffa0ed06e8337701a00cd065031011804cec06803341940c40460133b01b80d0066831011804cdb067832c097d60db067832f3c19a0cb025f5833c19a0cbdb0678334197b00d006483181880880247403401920c60620220091d00d8068032418c0880247403601a00c90620220091d20d90688327a41b20c9062f483441920c5e906c832418fd20d1064831fa41920c7062ec832418e0c5d1064831c18bce0c9063811f5c1920c7023f3835c1920c7cf064831c08fce0cf064831f5c19e0c9063f2835418a085d5066831410b920c50428117941920c5042ea832418a085cd064831410b0006082f81780b80580282000c105f02f01700a00204001820be05e02c0140040c105e82e4083820bf05c81070417e0b9058e082fc17a041,0xde50db60d870d580d290cfa0ccb0c9c0c6d0c3e0be80bb90b8a0b5b0b2c0ad60a800a2a09fb09cc099d096e093f091008e108b2085c080607b007810752072306f406c5066f061905c3056d053e050f04e004b104820453042403f503c6039703680339030a02db02ac027d024e021f01f001c1016a011300bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1fa0ed07282b7f41da0e5066fe83c41da06dfd07883b415bfa0f10768337f41e20ed072fe83b41d60adfd07683ac19bfa0f107683afe81dc0ec075832815406af807803a41cc0e405401a3e01d20e60720320150068e906482a40d3e20e906481a7c41d20c9054f483941920a9f10748394193d20e706482a7c41d20e7054f883a41ce0c9f407603a01ca0c40520192000e106f03701b00d00504001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183841b20d1030f0837c1b2061e106f83740c3c00df06d035819c09e02f7f837c13e05fff06f833c0bffe0df067827ffc1be0d702fff837c1ae09fff06f835c19ffe0df06d817ffc1be0db067ff837c1b60d7ff070837c0bffe0e106f827ffc1c20df067f0837c1ae09fff070837c1affe0e106f836f841be0db06bf003741b40d406602700b9fa0dd0668277f41ba0d502efe83741aa0cdfd070837413bfa0e106e8337f41c20dd06afe83741b60cdfd06e836c1abfa0e106e836fe81bc0dc06d834819405af807003641ac0d40640163841b20c904cec8354192099d906b8324133ec0de06c035c1a40c602b7b03781b00d706902580adec0de06c035c18c09602b7b835c12e057,0xe0d0dde0daf0d800d510d220cf30cc40c950c660c100bba0b640b350b060ad70aa80a790a4a0a1b09ec0996093f08e80891083a080b07dc07ad0757072806f906ca069b066c063d060e05df05b005810552052304f404c504960467041103e203b303840355032602f702c80299026a021401be018f0160013100db0085002f0000) else (0x10007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07eff077837c17ffe0f707782fffc1ee0ef06fc001fa0fa07a03b01b807c8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e7e83b41ba0bdfd07a83b40fbfa0f507682f6020fd06e82f6020fd07681f6020fd07682f6020fd0768376020fd07a8376020fd07a83b7f41f60bd03efe83ec1ba07dfd07d837417bfa0fb07682f7f41f60ed06efe83ec1ea0ddff07e83ec0f7fe0fd07d82effc1fa0fb06dff83f41f60f3f807b83c81cc0d605b01dbfc1ee0b703bff83dc1ae077ff07b835c16ffe0f707382dffc1ee0f303bff83dc1e60b7ff07b83cc1aff00f507903901a80b403a7e83d41ca0d5fa07b03d01e60d205901ca000f107703b01d00d00584001e20ee07603401600708003c41d80e806802c00e1e20ed07481c7c41de0e9038f883bc1d20d1f107783b41d3e00ef075039819c0ae0377f83bc15e06fff077833c0dffe0ef06782bffc1de0e7057ff83bc1ce0cfff07783ac15ffe0f107781bffc1e20ef057ff83c41de0cfff07883bc1cffe0f107783aff41da0ad036fe83b419a0ad,0xe690e120dbb0d640d0d0cb60c600c310c020bd30b7c0b250ace0a770a480a1909ea09ba098a095a092a08fa08ca089b086c083d080e07df07b007810752072306f4069e066f0640061105e205b30584055504ff04d0047a042303cc03750346031702e802b902630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0x3de06ef483a3d2068f08383be0deef817bba0dcee8173b2058eb835bae056ea8353a60d2e7833b9e04ee683339a04ce5832b9604ae481238e0c6e3811b8a0c4e28113820c0e081037e0bedf80fb7a0bcde80f372038db82db6e036da82d3660b2d980cb5e0aed780bb5a0acd680b3560aad580ab520a8d480a34e0a6d3809b4a0a4d2809332018cb825b2e016ca82532a0148003fc1fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e6072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e207003781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d3066032c1948083f41c20c18083fc1fa0c18083fc1fa0e1,0x14de14c814b2149c14861470145a1444142e1418140213ec13d613c013aa1394137e13681352133c1326131012fa12e412ce12b812a2128c12761260124a1234121e120811f211dc11c611b0119a1184116e11581142112c1116110010ea10d410be10a81092107c106610500e580c600a6808700678048002880090006000300000) else (0x64012002780040009db00d80275c02e009d600b002750028009ff01f8017e0070005f00180017ac056005ea01500179c04e005e6013001790048005e001000176c036005d700b80175802c005d400a0017fa0f107081f40e2061e106a831c0c2055023fe83c418207d0388107dc1e20c103b81c4083fa0e106081f40c2041f107083040e2061020f8837c18207102f8107f418e0c103e811c083e20c706081c408e041e106383040c2047020fe838416a07d03080d7bc1c20b5037818406bc20c705a818408e035f106082d40e204101af082fc16a06101f80d7c41820af038810405ffa0f105681f40e202dfd07082a40fa061014fb838415207703080a7841be0a9030817c053c20c7054818408e029fd06082a40fa041014f8830415207102080a7841820a90308104053be0c1054817c082029e105f82a40c203f014fe830412e07d020805fc4182097038810402faa0c104b8154082017c1054825c08202900bf0829c12e061013805e01080402080ff81fbfa07cfd83ebf607afc83e3ee0f6fb81dbea0f4fa81d3e20f0f881c3de0ee,0xc930c710c4f0c2d0c0b0be90bc70ba50b830b610b3f0b1d0afb0ad90ab70a950a730a510a2f0a0d09c4097b093208e908a00857080e07c5077c073306ea06a10658060f05c6057d053404eb04a20459041003c7037e033502ec02a3025a021101c8017f0136011f010800f200dc00c600b0009a0084006e00580042002c00160000))) else (if page < 14 then (if page < 13 then (0x1e00b603800db8016c06001b6b02d80ac036d405b015006d9c0b602700db3016c04c01b6402d8090036b602180db0016c04001b7f02b80fc02ef005701c005dc00ae03000bb5815c0560176a02b80a802ece057013805d980ae02600bb2015c04801757010c05d800ae02000bad815c0360177f02b00fc02cf005601c0059c00ac03000b3581580560166a02b00a802cce0560138059980ac02600b32015804801656010c059800ac02000b2d81580360165702b005c02cfe05401f8051e00a803800a3801500600146b02a00ac028d405401500519c0a802700a33015004c0146402a0090028a802180a3001500400145b02a006c028ae05400b8051580a801600a3f80fc023f0038008f800c0023d602b008f500a8023ce027008f30098023c8024008f00080023b601b008eb0058023a8014008ff80fc013f0038004f800c0013d602b004f500a8013ce027004f30098013,0xa950a660a370a0809d909aa097b094c092a08fb08cc089d086e083f081007e107b2078307610732070306d406a506760647061805e905ba058b0569053a050b04dc04ad047e044f042003f103c2039303640342031302e402b5028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x3c017a00ba4012007c802400f1c04e0078e017003ce017003ce00f003c7004801e7004801ee009003c280161801e3003cc00f6007e046efc9c63bc48611bf45e7b4c593fe07801f80e1fc0e003f0183c01c00700307803580e0056e006b01800adfc0d403f0153c01a807002a7003500c0054d606a01580a9fc0ce03f013bc019c0700277003380c004ed6067015809da80ce02a013bf819807e0267803300e004ce00660180099ac0cc02b01335019805402667033009c04cf006401c0091c00c80300123581900560246a03200a8048ce0640138091980c80260123f80fc043f0038010f800c0043d602b010f500a8043ce027010f30098043c8024010ff818007e0207803000e0040e00600180081ac0c002b01035018005402067030009c040cc0600130081800430207f02d80fc036,0x98a0979096809480929090808e708c708a70886086608470832081e080b07f907e807d007b807a0078807700741071206e306b406850656062705f805c9059a056b053c050d04de04af04800451042203f303c4039503660337030802d902aa0288026602440222020001de01bc019a016b013c010d00de00af00800051002f0000)) else (if page < 15 then (0x3781a40cfe6073eb035f3819f940cbac0cf7c0b6053f605d02ddf02e816e9810e5810e3810e2810fb01980aff01d80cff01e80ef88104063c406202982031014f101880b6080c405b880b4053c406202fc405e029ac0472808f0810404384042019c202100ec101080770808403f0404201fbe03f00ffe01f007fe01f00bed816eec0773e01f9d00edb00fdb00ee6013b804ea013b1018d080871010e200984013880361006e80261007f8027c01b1e00f9e02f007cf007801ef007801e3401b3405a00d9a01d006cb005d600b,0x66606450630061b060605f105dd05bc059b057a05660552053e052a050a04ea04ca04a90488046704460425040503e403c403b1039e037d035c033b031a02f902d802b7029702770262024d02380223020f01fb01e801d601c401af019a018701740161014e013b012a0117010600f500e000bf009e007e00690048002700130000) else (0x2fc17a0bbf106082c7041620a9c105882b6c415a0a9c105882bec415e0a9b105782b784142099c105082668413a099a104f82677c13e08fbf04f823f7c13e097bf04f825e7c12e08fda05d02781380920456d82ef6c13f7609fdb04edd82767c13ba00b00500238118088d1058e88286c4143a208db1046d082374411f6208fa1047e782bc11f9e09f047d7827c11f9a08d042d6823410b3a08d042e482641138a0a5042e2825410b4a095042e2823410b4a08d042ca823410b4608593042c582161c10bcc0a6033ee073019f7039814f5812c057bc0d602bde06b025fb03781af681ac097bc0ce027de067023f7037819f4819c08fdc0d2067,0x7ca07a8078607640742072006fe06dc06ba0698067606540632061005ee05cc05aa0588053f052a0515050004eb04d604c104780463044e04390424040f03fa03e503d003bb0399037703550333031102ef02cd02ab0289026702450223020101ec01d701c201ad018c016b014a0129010800e700c600a500840063004200210000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x3c01c008103c8107841920b804c8258110018a703380dc06102b814009e0460077d02f81780bb05902aa680b403a010407003501680a4029fe0f107603a01a00b00387e83c41dc0e806802c00e10007f83e81ec0db06b82f80fd2c05601b007803501800b405200cd805b82801320940440062500a803400e006002f014801f601ae0b70548280132018d805b82a414009904b0062980cc03781b00be05c028013c09a00ce406a0330190084022009002800c004e806082c01520a605202665006801c00dc06a03001780b4052008ff07703741b60d0067823809dfa0b005682a814808c0164001e20ec06802c00f2069014de01f008003e81e40d005801c00d6c00e004001e40c205e0280067280d405a026012c08403a00f007002400af707982cfdc1e60d3f507982cfd41e60d3f707a83cfac1960abed07582afbc1da0ebe7063829fdc1ce0a7f7073831fdc1de0e7e9073829fa41ce0c7f7074839fbc1d20e7e90728297a41ca0c5f50748397b41d20e5f3075f9839fac1cfe60e5eb072f383976c1a60cbdf06d832f7c1b60d3dd06d832f7c1ba0dbf10708347c41a20c9e10688327841a20cdd10668327c41a20cfd10678326ec1660abbf05d82aefc1760b3,0xe120dd60d800d0f0cc60c550bff0ba90b450ad40a7e0a1a09c4096e08f00874081e07a0073d06e70683061205ae0524050204e004be049c047a04580436041403f203d003ae038c036a03480326030402e202c0029e027c02670252023d0228021301fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x1fe0f107603a01a00b003c81a40536007f837c19e08003081600a0020d505c02801320960440062f00ff07b835c10007903401600717905b01d807c03801b809802df00a804001e40e806802c00e006002901300233815c09e047822810d2f07802000e206e0360140061e00e004001c40d806102c015c09e0300178083fc19e0be050027c12c08e00f7e83681820bd04f02481152805401a006e03501800b40520269602b00d803c01800b4048009bc03e010007903401840ae03801bff83c41820be05c02800810007e83c41a00ad03c81a4053fa0dd030817680079030810407c03c014d801c008003e81840b004d0105801c008003081780b80589602b00d803501800b405400c8003041760b805802800814e06701780a004f026811808a00e006ff837c1b40d705d027012408afa06f03701b60d20654d016807703a00fc07803801b80d40492907f83c41de0ae01f00c005e0260075be2c9827813801e00e4a40a00300100038018008b405401d00d003c01c00d406002d01480500116107802b0100071035814006002d0120033f41f00f106e03501a00cd06082f016808c03e01d0099e00ed07503901980acbc03e010007903401600ae04101bf80300100071034013c08203801b80bc013fa0cd05e02c015a0a40164001fe0fd06082ec1600a002074832415007903480a2a607203501980c80420116802bc1520a004702301115406a03000f205c02c011008003500a5801c008003c81840ae04f004dc029c0f006702000e206e02e813c09a046004f0035010007403081700b00550280110040014cd06482c015a0a004702226607203501980c80420115381fe0f107783200bc050024011801d0007f83681820bc05c02c014009c049022bfc1b40c105f827012408aff06082f01700b00500103fc1dc0b705802bc14c08e0177002000c205c02c014007802000e80500194104e017007802000e8050019f00e004001e40ec06803081780b005001c00826a0f804001e40ec07402c00e3f41c20d806803040c005de1064826412c0940440062c20ce03701780a004f023003bf41e20ec074034016008103c8187e01c008003c81d80d006102e0160070009b883e010007903b01a00b0038ff07703041600af053023805d620a902000bbf41e20c105e02e0140040,0x1a4119d11960190a18991835179e175516f1165a15f715a1153014cc145b140513a11372131b12b7126011fc11a5112710c4107b0ffd0f7f0f330edc0e450dba0d090cc00c4f0bc50b6f0b0b0ac20a6b0a1509970933089b080407ae075706d9064e05f805a2053f04b5045103ba0356030002aa024601d6014c00e8008500560000)) else (if page < 19 then (0x3fc1e20c105e02e015e0a0a081400600200070030011fe0f605c02dc14c09601f80da000ff07883b019e0b00387b01f80ee07203501980c805602100d8045e20c905c02a414c0288003fc1fa0f407602ec15a07c9602b00d804d02080d406002d01250018008002080e006a02d0104a419806c02e014009a0440067f83c41820b704c8103e01c008003c81d00d006102f01600a00380105001800b50400104070035018008002b1807203501980c804c02100b004401c0068028009fe0ee05b82c015e0a904700ba580ac036013407803501800b4053d00b805b82c015e0a904400a2000ff07083701b60d80680282500a803400e006a02d0148022c20f804001e40ec07402c00e2520ae037013c07c030017809af607203501980c80420117f83f41b40c105c02c014009c04902280817007802000e206c03401400830007e83c41d00c105802b414807001670035810007603081780b00570280118040016ff07883a01c20b005781c25c0ae038813c07c02f0134001fa0c105f02c015a0a00207f836817e0af04e0248115fe0fd07883b81d00b005681c3b81bc0cf065031809dfe0fd06d835c1aa0cada06b82e813809904b8248115d00d80648318188048d4066032010806e035019808802400a0030013681820bf057827012408af107083781b00c103068030415e09f0460223401920c606202200f2071034f783b01d00d006783341920c40460220098048ec05d82c015a0a404600b3541920a404a0230110085bc03e010007903401600aa035014de01f008003c81a00b005501c00d7341920a404a022010bc009904a82140f207503066831014809404402140097007802000e206b0340140061b00d505c02801320880428063901a80cc06402d010807402200f007002400ae006f835819c09d030813f041620700147883b81d00e106082c00e1fe0f107703a01c20b00386002fc16c0ae04e80dc05f2c05601b007802d0150093fc1fa0f107703401600ad03850018008002080f8078038fd070830417c0b80568283a01b00d70678324110048b60468218098036f80748320150069f807483200d2029,0x185217fc17a5174216eb1661161815b4154314df147b1432139b131d1279121611a5114210de107a10160fb20f5b0ed10e6d0def0d580d020cab0c470bf10b8e0b450afc0a990a5009ba0964091b08d2086f07d80782072c06bb064a060105ab055504f1048e03f803a20373031d02c70271021a01b70160010a00b40078003c0000) else (0xaf80920450048015648ad20920095680450218014006e820f207801c80e1da8e820f203974307901cb8183a81cc0e403501980c9d00e2e0ea03574238183981c806603274038b83980cdc58dda0e403264e31182e816c03a01b64c31182d806d8e8c4a0b601b5e82de82a01440280115e62e882a0051740b4a0a204f008803d7a0b7e0a20115e62de8288045740b4e0a20115bc2d3827803d698afa09c00e64e31282e8075930c460ba01d64830f82e8075840bce0ac0165fa2e882b0059bb8d860da06b01680adbb8d8a0da02d6c706d016b631a741a8054d8869b06a01534f83500a9a7c19c04ed3c67506601333b8330099c08dda0e00306ef0700183b583f80fdda8e87bb8d8fbb0d8bb18d3fb10d3bb08d37a78cefa70ceba68ce7930c4b928c47920c43888bf7880bf3878bef840bd37e0ba37d8b9f690afb3089372688bf17886f0d881f880b57fc1fa0e106d8340140060,0xaa80a690a3709f809b909870962090908d7088b0859082707db07a90777072b06f906ad067b0649061705e505b30581054f051d04eb04b9046d043b041603e403b2038d03680336031102df02ba0295027d0265024d0235021d020501ed01d501bd01a5018d0175015d0145012d011500fd00e500cd00b5009d0085006d00560000))) else (if page < 22 then (if page < 21 then (0x70023410a07103681826c0b603b01d407003701a809804a016d806b830416e09904400635c1920c105b8264110018e006a83241820b504401800317807c02000f206802c0154082035a0030010004101e00dc060020a603f41c20dd036014009a0440067e83b016a0b005682a411802cab03580e605802b815408c03700b7e83841ba0ba04f0248115fa0d0066832818808c0266602000de06c03081700b0050027813408e0440107883a40d3320890247e83b40db7703901a80cc064021008ade07203501980c80420115b40e406a0330190084022af81c80d406603201080455d03901a80cc064021008a8a07203501980c80420114fc0e406a03301900840229581c80d406603201080452503901a80cc064021008a300b404c01d00b003c01c0090034014004bb816807401e00e00480156f02d00e803c01c009002a8a05a01d00780380120054fc0b403a00f007002400a9e816807401e00e00480153302d00e803c01c009002a8a08c02600b003800d00500129604201100480140060025e41e407a03b01d00e60520194a41c807403601a00ca0440125841b407a02f01700b605202550417407a01f00f007603201558413c05e01f008003e01600750413c05e01f008003e01600743014008c030013008002c00e006002000f3502800c004000e0060022c2050018008001c00c0045e40a00300100038018008ab821808c02600b0038010007b8821808c02600b00380100079a821808c02600b003801000796821808c02600b003801000797821808c02600b003801000794821808c02600b0038010007b0821808c02600b00380100079b821808c02600b0038010007a6821808c02600b0038010007bc821808c02600b0038010007aa821808c02600b0038010007a0821808c02600b003801000781c3e30650318094046f887720c402277038f05e00f38e1b282c0061b20cec14c026ce86220a00104c307a01d2d4047022001c008,0x163f15f61578152214cc146913f81394132312c0124f11f911a310ff10dd10bb109910420feb0f940f3d0ee60e8f0e380de10d8a0d000ca90c520bfb0ba40b4d0af60a920a3b09d70973090f08ab084707e30759070206ab065405f0058c052804c4046003fc0398033402d0026c020801a40158012700f600c500940063003e0000) else (0xcf06482c015e0a004602225c0ae03700f806002f014801e9c0ce03701780ae050027803800f888b4e0a204f008803dc00d10648180099fa0ec070036c1a00c90428180099fa0ec06d8334192085026568045002800c004bc05a02c015a0aa054028812a08c01a80b0053c502a8137a41680ac054029414402496032017a0a905282140e204d0244b015807102680f006002d0124001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81ce0e607283901c60e2070037c1bc0dc06d83681ae0d606a83501a60d2066032c1940695d02b81580ab051022805e02d8003041700b70578280081f00f004001e40e807103601a00ae05001c00c2000fd06082f816e0b505001025c0ae03701ac06002f016809801daa0c90520264118088042f603701a00cd06482140994c06601c40b8050026811005be80dc06c03541920b50428153601a00c906302541100850245581be0d603b01c40de06603201600ae0550278108044016009002800c004d506482b41520940440216ac0d603b01780b0057027805800f28056829410a06801c00c0052008c405682a412808c0440216f20a803400e006a02d0148023401920b0056828011c085f007702f81600a604701c005d0007e83e81f00f006c03401920c405e02a011007c0340122000fd07d03d01d20e505e01f34019a0c9058028011c085fd07083601a00cd06081832011e04e02400bbc01920c7038013c08fa407202d01580a604201d00780380120055c01e008003881a00a004d016eb033818e0ac02380b3581820b902b00d80317807c02000f2074034015c071fa0e106a83401920c10500183641920c505c02c015208804280a2c90248114086009002800d9c0bf053823c114086aa03500e805c02d81600ae05500a7283601a00c9054822010a048f807803601ae0d006483101500a504401a0091b80db068033c19a0c40460133601820b5050026411008500c4a015006801c00dc060029003ca015006801c00c0052023b8821808c02f014805800ff00f006a83401920c4054026411808804281a0091f00f006c03541a00c906202a013208c04402140d0048f807803a418e0a805281a3e01e00e907302a014a068fd07a036c1b00d706a83100a9dc0c105b82c015e0a904700bb26169c1740a204f00e804401ed806b833c1920c40440123f41820be05c02c0140040,0x1af81aa21a3e19cd1981194518d5187f184017a91786173016bf165b1463140013a9131212ae123d11e71191112d10ca10670f740f1e0ead0e3c0de60d820d2c0cc90c0a0ba60b500afa0abe0a7509eb0987093e08f50891082e07be0765071c06ab064805b1054e04eb0487043003d903350284022e01d80175011200ac00560000)) else (if page < 23 then (0x5501a805c02c01540a404401acb015803c01800900172e05701ac07c030017809801d3405a01d0078038012008f5816c0ae04b80b802fc008003081600ae04f02080f80780380185801c008003081600ae04f0104001e20eb06802c00f2069014fc03000f2068030815c08203e01b80c2800c003c818408203e01c00c3fc1fa0fb04f027012408ae806b83401920c40440123f41e20c105802b414808c0166901c80d406603201680ac05302100880250007e83e81d80d505e01f2f00f806b033016c08003c81a00b004c020f983701b00d506202500a960070037c10006102c015c0a0020fd07883041700ad0500103f41e20e807082c015a070d506482b41520990440216c209e02f013c07c037010007c033fe0df06b82e81380920456a83301920a904a022010a04c0164a016e0af05381a00700300148022d810c07602300f8070037013005801c008003e602a414e04c013801e000c105f02d41600a00204001fe0c105e02bc140040f804302000f207603a016008c038013005801c008003fc02d810007903b01d00b005701f00e006e02f003ff83841b00cf06082800c1fa0e106d83601ae0c10304001fe0c105b82a4140040cc064831c0ae04c023e7506d03300b404cbc03e010007903981600ae03801adc01e008003881b00be050027811c061a80cc030817403b64c1c0085030008bf41e80e8072831015a0a40327403201820b80520220090028e806082e01520a404400a3c41920b80548290110028ec06d834019a0c40460132500a803400d40600290130023fc1fa0e106f83401820bd04902280c1fe0fd070837c1ba0ba049022ba4190071034812377032017404801d00737c19006102f8122b4022805200a004fc03c01d60e906401a2000f107703b01d0070b00380100079030815c09e00dc945fbe106782c013e08c0446c633a83200916007002000fa07903081540a002080030417c0bc05c023ffc1e20e806783040e1d20c805481a409140040010407c03801a80c003b3605b01d80ae03e01c00dc05e007,0x175716f316a9164515ee15a5151b14b7145313d61372131c12c6126311d9118210f710a110300fda0f840f2e0ebd0e670df70d860cef0ca60c4f0bf80b470aa30a4d09f709a00957091808a7082907ed07ae074b06e80692063c05e60582050504a20466041a03de039f0356030c02a802900247021501a4015a011100d500710000) else (0xf805401f40f2076034016006e02f01480225206102800c005a01d00700226c0b601d80e006e035017809802df40de06e03481940ba04f027012408ade06b82f814009f04c823bd81bc0d806b831813e09902b4a00d003801780a4048007f406d83601aa0c404a0152f00f804001e40ec07402c00a7a01ae0cf0648264091bb0ce60da02d5e01f007903401600ae05501c00dc06bfc0fd07c03841bc0d806803001400800304001c20de06b8340132060cf064830415e0a00460223f41d80db068033411804c025dc01fe0ef06782000e206802800c25c0ae01d80dc06002f016809801dde0ba05702b01560a20457c03c018008103081030017e0ba05b02b813c040ea05702ac14408a01d80bffc1fa0f106782c015a070ae05602a00635c0ac01880a7f41e00c005400c7c0180041018f80324180041018cd016809904a82140e803c01c00d4065c00d604001d80c205802b814009e046010005bfc1fa0f6077037817c07eff06f02bc14009f04b023803d0007f83e81ec0de05781fbc01a807903a81c006bfa0dc056828013a0990460217f41760b005782b414808c0167e83701a00cd06482b410a04cb003c01c008003801600ae04f0106e02f014009d04c823010a01cda05d028413209204550018008002080ec07003701ae4a2d2828813a03a011007a000ff07b03b817c0ab04f027012408a03f4001fe0f607703801ac0ce05f02780fc05eb7857d06d81840436f0afa09e04e0184043930afa0ba051027813803a01100780392e05701c80dc066032010807c03001780b404c0220090028009d00b705802a41480880145e01f00f504001e40d005802080d7200900120050018009fa0f1077034016007903480a7f41e20ee06482a40e12807883a419203801800a404c008ef05f82d814e0a2043009ac98320091c0c1e0070d10620290128085d605b025c12408f00b5840a004d01680a404000e00471707801c80e006a0336f036c19e0cd063023809d0007f83d81dc0de06d833c18c07e02774238b83cc0d4066,0x173416aa164615d515581502149f144813f2138e134513131295120b11b4115e10fb108a10190fc30f7a0f240ece0e780e490e1a0dde0daf0d730cf50c5e0c080ba50b4e0b050aa20a3f09dc096b090808bf085b0802077706ec06ad066105e1051504bf044e040503a2035902e80292026d0248020c01c3015f011300bd003f0000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0xe8068031015008802b811c050007b0817807c02f010007c02d5007203501980c805a01d00a003c01c8003fc1f40f606d82f80fc05f8003fc1fa0f606f02f813c09c04902280fdfe0fd06082dc16a0b005053819c06102d814009e04d023003bf41c20c105c02b40814e06701b80bc050027805c00f4c06601b00b805b028013c09a044b002000c205e02e01600a00418003fc1e20ec074033c161bc0be05b828013e0990474a015006802080dc052007ff07702dc1600af05502a405dfe0f1070835c132060ab03580ec05e02d81600ae05500b70835c16e0a904c80638018008003081700b005002080f00700300105201c80d4066032010805802801280880090006082f01700b70578282000ff06082e015e0a00204001fe0e106b8324140060b003800f206102e01600a0041ddc57d06d028813c09c04902280b402200f007002400ab7857d06d8078039928afa0ba05100e804401e00e5ce2d2fb41fbe20d806483181520880247f030417e0b603f00fe000c105e02d41600990205801c008003081700b0031ed4703bc82a00d003801b80c0052007ff07e83041780b805b82c0141fa0d806a834818809402a7803a01b00c606201c0091e00a905282140e004101eff83cc1bc0d806b834812c056f0070033810007103701a00c205e02c014009e046b803f41da0cd04001c40d00500185c029414009904b022010a018ad00c9063822809e04700560010000c004c00548294080035012d381ec0ce03f01dc0e406603201780ac0500278118084036011003bfc1d60be05802bc15a08e0177f83781ae0a004f826411c03ffd06d02f415a09e049022b601aa0b50548280132018e106f835c1920c704c8250110018df06c035c18e0a004c82501100189a046016807703a01840aa03c01c00dc06a02000c8022500a801c00dc06a02d014802000ffa0f1070836013a0609a02d00ee07401e00e006e03500b8052820b601f00e006e032013005a9a0f804001e40ec07402c00e25006801c00d405a0290130022500a801c00d405a0290130022a00a004d01c00d406002d014809804000e0044001fa0f107403341600709401c40ca03801a80a404c008,0x18c818581801178417201695163f15ce1585152114b0144c13f5139f134812e5129c122b11e2114b10c1106a10130fbc0f580ea40e650dff0de70dd10d7b0d320cdb0c840c6c0c080ba50b4f0af90aa30a40099c092b08c8086f084007f7071e06bb0658060205ac053c04cc041a03a9036002e2027e021a01b6015200bb00640000) else (0xfd076034019a0c404e8132c00fd06e83340f206102c01400830007e83e81f00ec06682f00f807903401840b005002080d6f20e003c81840b80580280106c00fd06e835410006102c014009a020f807b83c81cc0d605b01e7fc1fa0f507883bc1c80d50516002b010006c02080e006a02d01480800190007e83e81e80ec03e01840bb4006002d815c0ac040010407003501800837715f414405a021010407a03a01a808803df00c003c81a00c205702080dc06002ffd07883b409802cc005402000d004101c00d405a0290100022c20f806002a0100079034016008203801a80a4040008ff07e83c81e20e806802c01440708003f41c20de06c034019a0a0ad20d40490153e01c008003c81a00c205802a814009a04101aff835c17c0a004f826411dfa0f207883b41cc0a2ff07e83c41d00cf05801c37715f414405a02100e804401e00e56809403a01700b0054829014409204502200d00380180090015d00b805802bc15a0a90510248114028e806c035c1aa0c9051028412408a0247f83c81e20ef072028b681ac0d406982480ae055ff07b83a81c80b70516ee3118274085bb8c4605a02100ebfc1fa0fb0730390145bb814409e04e02481140860278108044012007802bf81f00f006081a00c00500240103981ac0ce06382180e406a032015c084012002676326810b3a192c0859c8c92042cec64b06001080819d0c920c00210103268300084040c9e042e805c02c01520a6052028812408aea06d033819608a0257903681ac0d3049014bc81d40e6072028ba81b40ce066032c115cc0d6067031c10c046e406a03301900c50224a015006801c00bc052007cc049022810c04c0037403601a00c904a822010a048d706a83041700b704c822010bc80cc06402d010805e02d015808803c01c009002ba01c00d706803341440850300123d81dc0e8073831814d9341ac056f107403541920990440214091d00d506803241320880428123638368077a00c10580288132092047023011569c1500a202d00e805002200f6a83341480940440216d3836c1500a201d00a004401e,0x17e0178a1719165a15f61578152214bf143513d1134612b9123c1200117610c410540ff00fbe0f270ed10e880e320dbf0cf10c740bf70bae0b580b0f0add0a9e0a5509ae093e08a70882085d083807f907ba07880770070006b7066e063205e905a00557050004b7045403f1034e02de02950270020d01aa0185011500af00660000)) else (if page < 27 then (0xd705c02801320940440062a00a004d01c00d405a029013008001c008bb03fc1ae07e03b81c80cc05601b4a01fa0f106082b415008503400e006a0300148022000ff07e83d81dc0de060827010a07e9604001fe0fd078833c1600ac02680f006a03001680a7fc1fa0df067830417a085b4054026412a08503a01a007803801a80c00520240045e01f00d405701e40e206f03401840b004f01a80a6580ac036013407803501680a6000ff07e83e01dc0c105f02f413c08503f01e40e806803081700b005002780e006e020fd07603541a00cd04281335c1aa0a004f826412808800c7f83f41ee0f1076835c145fe0fd07c03c41a80d006082fc1780b404281f00e804c0036a02140a8006f1066830413208e042e702fc15c08f042ff83f41e40f107283401920b005101c3fc1fa0f1066830417a0af04402140fc04c9703b01780b005702b411803e01d80dc06002f013003bf41e20c105a82640816c08603c815c08c03e01c00dc04c00e004001e9c0ce05401c80d406603201840a004f026811807402800f007001d0007e83e81f00ec07202f01680b303e01d2000c105802a00fc04001b00a0031f00e006a03201700a004c825011005800c5802000ff077039c1ae0be04001f80c20580280082c00fd06e83540f206102c01400833405a01dc0e803f01c00dc06a02400a5b02b808203f011ff83f41f00f407803b01b80c005e02000f93405a01d0070035012004ec00e003c81840b0055028010808203f01d008803801200500180097807c035816c0ac04001e40d005802080b2500d605602a00d005601c00d40117807c035816c0a804001e40d005802080a2b00e406a03301900580060025c01e008003881a00a004f017c001fe0fd07b035c1820be05e827813809204501fad80ec03e01b40d404c01a80b00520259602b00e204d01e00d405a029b682b00580060027802a0100071034014009a03801a80b40520088003fc1820b70580264081fe0fd07d83c41d20a90514001fa0fa07b83cc1d80dc03e4d016807903980f007003701a8093fc1fa0fb07883a41920a29602b00d604d01a80c005e02da603300c205b029814009a0440067c03dc1d20d606402d81500760346c631182e808403ad3c64d0217c02d815c0ac05402000f206802c01540700350148022be82a014409c02d00e805002200f00735816c0ac03c81dc0590007f83f41f40f107783b01b60d505101f2520cc04081b00c2050026811006000e0060023a819c0cc065822809e04dbc03e0100079039816007003701ac001fe0fa077035c17c07eb003fc1be0d704001840b00500106002000a004d02080e006a030016808001c008,0x1e401dea1d601cef1c4a1bcc1b1a1ac41a13196e190a17f0179a173716e1162315f415ab156f14f2146813b6136d12d611fd1172110110770fd20f610ee30ea70e1d0dc60ced0c620bf10b660b030a9f09fa097c091808db084407ed0797073306c2066c06080597052704e804c304120392034902be022601d0015f010800970000) else (0xff07e83b81ae0d5060827813208503f0104031fe0fd07d83e01ee0e606b02d80edac0b805b028013c09904a0214030007d605d02d814e09e04e025c10a006ff07e835c1820bd05b826411c08503f6082d81600ae0548278132085014006000ffe0d7060827c13208ea804280a000db80d8062030013208503c81d4080035b803c010007103401740a004d0180036fd836818005a0210102000ff07d03d81dc0cf05b827010a07ea8028013407003501780b4052020007002000f0007f83f41dc0ea072035c15e09e04e02140fd0007f83e81e20ef07483781ae0c905f02880fdfe0fd07903c41de0d005802a4144070fd07c03c01dc0c005f02dc15e0a804702000f206802c01540800350170023fc1ec0f306d02e016e0a604f027010a036ff06d02fc16e09c042f503981c80bb05b82cc145700ad05482981100850145c01e00cc06002b01000710340140081dc07e03901bc0d4066032013808402e0115c01fa0ed066830010007103401400810007f83f41dc0ec06b834019a0c4057827810a07e0267f83f41f60af04e024811e08ad506482dc1400990428063e01800a804001e40e806802c010006a030017802000f3605b01d80ea03d01c00dc06a02600b7c03001720b6054026412a08501c5e410c04601b80bc02c008003c001fe0fd07703981c80d705f02880fdf00d706002a014008504001e40e206802c011808003701a806001c008d706a82801320960428063f41e60d706a831013209402a6b835414009f04c82140314e06701c80d406603201840a004f026811808403a0110078038012007002be016c08003c81cc0b003701a809802d0007f83f41ec0ee06d835c18209c04281fa680b403c81d00de06a032010807803801b80d404e02400500180095c0ac03880c7f41d80db067833411804cba05b027813808501b001bc01700b605a02c015c0ac054828013c09904281e40e006801e00d4030008ff07e83d819e0c105e82bc10a07e9402d81580a803400e006a02f0148022b482b014409c04901840580210097f83f41f00cf06082f416e099047021410007e03c81c40d005802800e00612907f83f41f00f407803b81d80c105f02f016c0a805002000fc07c03c81c40d006102c014009c04001a80a40115e09483fc1fa0f807a03c01dc0ec06082fc1780b6054026410a08003f01f00f207103401840b005002700d4052018004001ffc1fa0f8078030417e0b605702a013208504001f00f206802c014006a02900c002000d7007e83541a00cd04282000e2068028013006164c1740ae051027813802ef004281c000d0007f83e81f00de06782f816e08003f01e40e206802c01400700308003fc1f40f806f033c17c08003f01e40e206802c01400700370187f83bc19e0ae04001c40d005001f00bc04c00efd07c03c01780a8050027413208504001e40d005802800e006a03001680a3c015c08003881a00a004f01f00bc04dfe0fd07b83c41da0e405b828a000ff07e83b81ae0c105f02f413c08503f7f83f41e20cf06082f817a0a904281fb541700b6050027813208804280dc030007f10648304152099047022010a028,0x239422fd228d221021a021232099205020211fa41f261eda1e5c1dc51d2d1c951c181b261a9c1a5319fd19a71929189f1821176f170c16b616051587151714b31435135012fa12971241114e10d110460f6d0f3e0ee80e920da00d300cb20c3f0b4d09e50856073d06a5064c061d0544046b03d402e202650202017700fa00700000))) else (if page < 30 then (if page < 29 then (0x1ac07203501980c80560210018009930b260ba0510278138022ce05601840be0570165801fc0fd07a032413208503f01e40c205802a01400836007e83b01920ac04281e40c2058028013008202cb005001fe0fd07c03d01e00ec06002a410a07c03c81840b0054028010406bd80bc05682a410a02cec05e02bc15a0a404600b2c00fd076033419208503c81840b00500260106c00fd07a03c019209904281e40e006102c01500a00419704b01e00e805702b015209904401c00d804101d80d406002d014001e680cd06202d011008503a015407803801a80c805bbb8afa0a2030817c09e04201d00880392e057010407603001780b404c00e9702b80dc04101d80c005e02d0077402d41600a904c82140516007f83f41e00ec06e032413208503c81c00c205802a81400836007f83f41b80c904c81e40c205c02c01400834007803b01800a904282000e004101c00d4041de0b6055829c10a026ee03f01c80de066032013808402e015808ac00fd07a035419209904281e40c205802a0140083fe0fd07883a01a80b0038015009d6007e83d01d80d006482140f206102c01500a004c0208063d01b80d5064826410a054ff07e83e81e20ee076835c19e0a203f6d03401740b004c8238118085b003f41ba07903081600a80500260107901a80cc06402d010805e02d015808803c01c009002b001000500268104070035016808001c008d606702b00c205f0166b033016c07903b81330015c079037018408203e01c00c005e0260076b02d815007903b80a3d01d80e807283101520850327f03b01b80c904281f80997807f03f41f00c906082d810a07e03c81a00c2058028010406a018bc83f419a0c904282000f207103401840b00500260104061700b003f419a0c904282000f207103401840b005002601040616007e83b01a00cd06482140f206102c0140098041bc04001fe0fa07c03701b60d506202f816e09404001f80f206802c010406bfa0f8078030416c0b1054021410007903401600a0035004001a000ff07083701b00d0050027e000fd07d03e01e00d505e01f00f207103401840b005002080d7fc1fa0f106f03541820b704c825c10a07e03e7f83541820bf05c02d8138099042806000de00ac02080c7fc1fa0c105c02dc15a0a0d605c02d814009904a023c10a018003c001fe0fd07883bc1ae0d005802a411e08503f01c3fc1fa0f106b830416c0a904c823c10a07e014006000ffe0c105f82d81600a904c8214050018003d802000ff07e83d81dc0d7060827010a08003f01840b00500104a01a80b605401a00a803801800a400ffe0fd07c03c41de0d406082d815008504001f80f206802c013c0820350044a415c06e01f00c005e029003fe83e01e20c105b02b815008504001e40d005802a810406a0300148022f00f806a02d810007903401600ae04101afe835418209d04c8216f00f806b035016c08003c81a00b005401c5c01fe0f007782000e20680280138061fe0fd07c03c01de0e006a03041780b805802a413c09c04c82140f807903401840b005002080d4030007bc83c015c08003701a00a003e01800a400ffe0fd07c03b81c00d7060827813208c04281f80f807903401840b005002080d4030007,0x2491242123c8237f22cd2228213520ec20961ffe1f4c1e661dc11d411cd01c5f1c091b3d1aa51a0d19c4193a18951825176617101693163015b215021478142f13e6134f130612a3124d117410b50fe90f440e510d860d220c560bbf0b350b060ab00a33098e08dd085307870709061705b304ce044303fa036f02f101a401190000) else (0x2f209c02e00f005a02000e80525010007002a01400990340180080038018001e000ff07e83801ae0a9050026410a079034018008003500c0022000ff07e835c1820b7050026410a07e02074034019c0b805b82c01520a004f023011408804300a001dfe0e106f835816c097049021802dfe0fd07803a01ac0c904e026410a07e03c81c00c004601c00600117007f83c01de08003881a00a0030ce05702b00e206f0165b81dc07e03781a80cc04e02080fc03ff00f003c81c40d806802c01540a004101a80a6000ff06082f016e0a004c8103e01e00d606a02a00f206c03401400820350146ee2be82880b404202080e804402100e5581ac07902f01600ae04601b801e580fd07883b41c006002080d4053fe0fd07002c015e0ad04c8180081f00a804001e40d005802b810406e029003c001fe0fd07703b01ae0d5060826410a07e03e00626c0e005b01e40c005702080e005e0079b02d80f205701f00e006e02f003fe837c1ae0d5062028013208502a00628010007f83e81ec0ee05802b815209904282000fc04101e00e006002f014006000f2c05601b009a04101a80b40530007f83e81e20ef07483841be0ce050023011008503f4a02000fd06803381820b605802b81500a004c82140d004001c00d4052008ff07e83c41c20d8060828012408a03001025c0ff070030417e0ae0370180060029003ca01fe0fd07883801520a004c81a00c004001c00d4052008003c001fe0fd07d03b81c20d006082f817a09204501f80c10007f83e81ec0e106702b811e08503f7f83f41e20e106682a414008804281f80f80700074001fe0fa07b038417c09f03f62029013a09904402140090007f83a01c20d6068032418c09904281800ae018003d381fe0df06b83380dc050027811801d2e05701b8082037017803800ffa0ec070030415208503000b3fc1fa0f1070830415209904902200c00408003fc1fa0c105c02d81600a9050026410a040014006000f0007e83841aa0d004c8183e01ee0f50720350168074ff07e83c41600a803801380980289483e00f206802c015c0aa03801b80d6500b605702b015006801c00d4052008fd07883841aa0c104c8183c018008003881a00a004d02080e006a02d0107701f80de06a033013808402e01100480140060025841f00f005602000f207103401600a004d01c00d40600060026e03341780a004e826410b0007f83f41f40f107683a41cc0d305f02880fdfe0fd078830414408804281000500180037302e816c0ae053828813c09c049022810c0370035d02b814409e04e02481140860170048014006ba05c02d81440a004f0270128092045022010c03700c001b2602e814409e04e02481140860110048014006fe051024811408603f001b3810007103581a00a004f026811806000eb603b00f8070036819009602cb6057010407e00bbc03fc1f00de06c035c18c09604001e40d005f02c00e35816c07903b810f3816c07903b815c09d4c06601bc0d806b028013408800c,0x21fe219a210220361fab1eed1e7d1da51d341ceb1c6d1bd61b721adb1a5b19ea19791909187f17da175c16eb166e156114fd144b135812ce1243117710c510470fa30f3f0ee90e370db90d550cf20c680ba90b520afc0a8c0a0e0990093a08a307ff073306dd064505bb0517048003c2032802d2024801e401a800f600ba00710000)) else (if page < 31 then (0x1f00e006702b80f207403401840b805802b8140070037014809c041ac0b60570158052027c460d605d02d80f207701d7c030017a0b905b02a0070035ad20ba057028813c09c04900b8025c80cc03a01b00d006502e01540a004d0120033e01ac0b605702a00f207403901a80d006402c015807003501800b40520060027c038016c0ae05602a010007903401840b00550280134070035014fc038010007903401840b0055028013406a02901074035419a0c904c8122c00e0067033010006102c015c098020ff07e83c41d00d005681c3e01c00d6067030015c0ac03c81b80cc06403081600a004101a80c00580060026b03381980ae05601c80d806603201700ac05002680d40600060024a41f008003c81d80e805801c7e83e00fc07902c012406a018ff06f03601ae0c604b01dc0ad0007e83841bc0d806802e814009e049022bf41f00f007081f40f20680308160082035a0030010004101e00e0013d00e605802b81520a40440214050007f805402000f2074034016007003701800a40100079403f41e20cc06082a010a06802600e006a0290047402dc1600ad054822010a028ff07883bc16c0a7051021804d0007f83041780b0050010007ff00e004001e40e806102e01600ae04f01c00de000ff07e83c41d60e80387e83841aa0c906081834d1924085fe0f0077833810007103401780a004f02300c001dfa0e105e027413208500e7e83b01b40ad054827812408a04280b3fc1fa0fb06f02dc14009c04c823810b0007f83f41c20c905d02701320850307f83f41f00f0070835418209904281f00f207103401800b005002080d4031fe0fd078026410a07003001500317007e83c01d80d6066030415208504001c40d00560287f83f41c20cd06082f41400920450182f00f8078035816c07903401600aa04101aff83f41c20d706082a413209204502200c0018fd07603041600ad0520214059c20d706082dc13208800c6002dc15209904281c40800310147083541700990428063fc1800b705802a411c071037813c081fa0c005e02a410a07103681340813406b030416c0b405702a414009e04c82140e803c01c00d405a018003ca01820b605882a00d003801a80a40112808003fc1fa0d606082d81500a0034015808003801a80a4011fe0fd070835c18209904902280c00409404001fe0f006082a013208503801a00800380187f83f41c20d5060826410a0600204001fa0c105f02b4140040ff07e83841b00d006082c014009204501800812808003fc1fa0d606082a014006802b010007003701a80a4011fe0fd070830416e09904902280fc0770300102e20c005402000ea06802080e006a0300148080011bb8afa0fd07603681a00ce06683101560a204f024811808a027813004401e00e0048015d80e005482140c004101e80d77715f42a814e0a004d01f40da06b835019c0cd06583101800be05e02ec1520a004c821410007402e01600aa050027811808404101c00dc06a02d011006001d5406a02e016e0a004c82200e805c02c01540a403500c005e000ff07e83b81bc0be04f027012408a03f7f83b81c00cf05b82a40c002e,0x239922c12278221f21bc214920b21fb31edb1e371dee1d701d1a1c1b1b431adf1a7c1a19198e190418ad1830178c16e71684162115bd152614cf1486146113bd136712ea126d11ef10fd108d0fdb0f5e0ed30e3c0dd90d830d130cca0c4d0bdd0af70a7909ad0930088b081b07c4072d066105ca0525040903a601ad00ee00630000) else (if page < 32 then (0x1e00e005602000dc06002801340780300125e01f007d03c81a00b004101a80a65c10007f83c41d80e006802c00e006002080dc0537807c01f40f2071034016006a029ff07e838016009903001000620299703fc1fa0f107003401820ad04c81c00c004001800a6520cc06402f415807102400d40532c07f83f41c00c105802bc132071030013408003501800a4019ca0d806a83401920a90440123c019808003881ac0a004f026811006000ce0617007802000e407103301900a003001780b6000ff07e83841b60d806802e814009e049022a000ff07e83c41a00c805801200820318003fc1fa0f807a83c01d20de06a03241680a905102000fc07903881a00b005002080d7e01ea0f207483601a80a004c82200f203500c4001fa0fa07c03c01b80c004001f00f207103401600a004101c00d40600208003fc1f40e706f02f80fd7007e83c01da08003881b80a00308003f41f40ec06e01e40ea035a082d00e804101c00d405a02400a7803a419207903801a78181c80d406603270307201c80d40660325c029c0f006702000e206b02f014009e0300077f83b81ae0cf064823809d6107c03c01800a804001e40e206802c014008404101a80a40400120054f81fe0b603f00fc074036017007ae014007f83f41ec0f006f030016e08003f01e40e206803081400820380184a41f00f006002a010007903a81c40d006102f81680b0050021010407003701a80a40440120054a016c0a803c81c80d4068033019006c035018001b7715f42520e0060028810007903081600a004202080d4060022ddc57d0b005001c00c005102000f206102c014008404101c00d40600220105c01e008003901c40cc06403081740b40500268108074030017808803c0120054b82580ae056010407803b01800bc05a0260125c01e008003881ac0a004f01800b6980cc03781b00be050027813408800cbd05841fe0fd06d01f80f807203501780b805b0290128075ac0b603c81dc0e406a03301900ae0060025c01e008003881ac0a004f02680c2e00f004001c40d605002680c005f6c0ae02080fc03f4e06701c40d605e028013c09a00ee406a03301900b404202080fc074037011007002400abe05802bc14c08e03881bc09f7007f83f41ec0f407803781b80c104001f80f807103401400837007803301900ac04001c40d005002464c2c983f41820bd05d028813c0228003fc1fa0f6072037817c0a705101fb7715f414406102f81680ae04201d0088039a80cc06402d010806e035019808803c01c009002b681420990490228077820b105400b00513407e830417a07401c00d4048014b803c019c0ac04001c80e2068032014009a0300030013fc1fa0f006082a0140040018ff83f41e00c10500100062029bc04d01f00b404001e40e805801f80f007003701a8092b00b403a016008803c01c0030013e01ee0f5073035816c079f207883a81d20e6064828be01ac0ce05b02d015c0ac05502a00f207403701a00b003c01c00dc06a029012003000c0049403e01ac0b605a02b81580aa05401e40e806802c00f007003701a80a404800c0030013e01c80e006b033816c0b405702b015007903901b80d006102c01540a004d01e00e006a02901000380180060027c03801ac0ce05b02b00f207403401840b805802800e0058020,0x258124f7248623e123702300224e21dd211120ae20241f8a1ef21e741d5a1cc31bd01b791b081aa41a3319ea19ab195f18c71871178b171a162714f3144e1380128b118b10f3108210040f450ebb0e4a0dd90d9d0d2c0c7c0c190b4d0acf0a5c09de095108ae0865082907b8070606a30640058e051e04c80472034c023200cb0000) else (0x7f83f41f00f007003201820bd05b82c415c09904282000fc07903881a00c205802b8140090038018001fe015008003c81a00c205701c00dc060029003ff83f41f00f006a83241820a804c81f80f206102c014008003801a8062000fd07a03c01d80d606a83301820ac05402000e206803081600ac05001c00d40190007e83c01ac0d506082d01580a8052828810007103401840b00560280134070035ff07e83c01d80d606a830416c0a804f027012e08d04282000e206802b814006bfe0fd07c03c01d20d106483101820b6054027012e09404281f80d006102beb02e816c09e04e025c124086042815ffc1fa0f806e83581aa0d306082d81600a004e025c10a07e03c815c081fe0fd07803541920c1054026410a07e03c81c40d204800c7f83f41ac0ce063830416c09704281f808c016ff07e83e01e00d5060826410a07e03c81c00b004001c00d40317809b03fc1fa0f807483541920c105b02d015009904b82140fc07903401600ae04802000e006e035013005af00ff07e83e01e00d5060826410a08003f01e40e0068030816007003500c7803a01aa0a804c82140e004801c00d406002600b7f83f41f008403f01e40b005001a806325836819005a024010bfc1e20e807082bc0e1bb0b4e0a202100e80452c07002b00e206002680f0060024,0xf170dca0d330c4e0b410a340935084307c606e10623058c04c10366027301cf0152010600bd00710000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2068 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (8113+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8113 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8113 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8113 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8113 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8113 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8113 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8113 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8113 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8113 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8113 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8113 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8113 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8113 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8113 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8113 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8113 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8113 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8113 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8113 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8113 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8113 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8113 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8113 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8113 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8113 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8113 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8113 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8113 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8113 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8113 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8113 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8113 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 20, refAt (2048+i.val)<8113 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2068) : refAt i<8113 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_16 : i<1024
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
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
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
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8113, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2068) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8113, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2068
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x673045b809fc0e9605ff0374817941736079f05c8827f40fda079b03ce818c40eb60b190014824fc1b720dbd014b837fc0916048d032f8035415fa00f5005e801cc01da00b905b1c02040081093f8318800a404fe06a9055683b740d4a09030465c0794160d08b787b0817fc0dd205e505cd80a240fda0a6304b5822dc069e08e306bf80db41bf508b787b0825ac0ce607ed03fe80e5c0bfe06e902f282e6c0f3e0b9104fe8382c0a06079d03d0818c416320029045b81aa41b720dbd014b82dac0fba0435049f82d8c17fe036b01b782b2c0cbe04bb03a881c2c10d608cb06bb42ffe086a06310682813ec091604bb06b28197c17fe0d0c85b1c18c4120601e507a48300c19aa06a3058bc34240d4908b787b0817fc0dd205e505cd825ac0ce60631001481e740f3e0b9104fe82c640ffa0e0b03f68140c0f3602490006822dc1b7a0aad03528202409120b99056580e241ae60d77027c83464099a0c688565c19cc0c62002901b580dbc0cbe00b103a8802ec10d50aad8006806ac0e1a01050513c289c1dc508b782ff81ba40bca0b9b04b5819cc001a02490318800a40f3a079f05c8827f4163207fd03f68140c116e036d03ef837cc07120d5f01ae80d640d46064903aa8301c00c6018b06ba81a9403560aca845bc17fc0dd205e505cd819cc001a002903ce81e7c172209fd058c8140c0f360b6b014c80fe408020d7705df813ec0912065f01b781a940e1e041580828354a074b0179080480a240fda050307b08298c0f36079f03d0832340722081106e58102c08b20d1f01de82474056603ed013f80e14070e03a503eb81054053205a581fd8168607ee04fa820ac140c0b4a05a105b183a6c186d03ed814483d8414c607ed020580acc123a0a9901c882044077a07a106468347c08be046302328372c0ffa0e0b028181e7c0f3a06e901cb822dc07da036d03ef837cc0fc6029101c48321c15860aad031c813e409f6035d0384819440916048902468332c17b60017035e8404c109e0109020a830da116f07ed03fe80e5c0816081101c88382c0512050303cf81e740dd207a101ff80e6406da07df03f180a4407120c870561813e409f6035d03848122c0912048d066582f6c2026084f008380434155e0c37033b818d4002e0415811e83e1a074b1009014483d8414c607ed020580acc123a039100bc82044077a07a106468347c08be046302328372c0ffa0e0b028180e9407da036d03ef837cc0fc60ac3031c813e409f6065102458332c096a0755000b83df404ae025d001f40fb60a06079f03ce81e840fba041502eb80fd407f603f701f6833cc1aed05d783cd81e7c0f3a07a105568323c0c3e05ed030380a641cfa000f055240e960816081101c881ff41c16028903f68140c0f4203ff01cc80db40fbe07e301488357c158604f9027d8122c09120ccb08098213c020e0b3b061b818d40bae0f7081ccc1e6c0f3e101881cbc140c116d017988048382c051207ed028183d8414c6079f03ce8360c0e96027f00bc81ab40ebe03a501a781fec1e4e08fb06bf81aa41c4a0ef901b4838841872028d047582dac082a0fa7012a838bc1fb607ad01cb80e64117e0b1703fd8320c16590fa78138809cc037a0ef107b6c06bc09f10c8383248005c0bfe079f05c8827f40bca079d03d08320c1fe60cd0877cc298c0fda028906bf81aa411f606ad03af817fc0dd205e505cd809fc0e960e0b0281819cc1c3e0dfb047280db40fc60267013980e341de200cb06bb813e401da04c1006a833d40cbe083f04424389614c607ed014480d3c1afe06a9047d83c9c0ff605ff03748179417360e0b028181e7c0f3a0b1f00f282cb405e602c1071280da41872028d016580cdc16d6065f027d813f40e16020906b982c6c0d4a0edb80de82236020a088c8712c17fc0dd205e505cd8298c0fda0d7f0354800440a06079b03d0819cc1bf60249001a80db40fc60fa1041f8330405ae04f9024a82d7e0d4a092180d58215e020a094c81d2c360c1ec20179035681d7c0bfe10090374817941736079f05c8827f404fe0e0b03f68140c14c6079d031880794163203a5033980d1c11f60e2101468192416d60d2904ad81a8c04ba01c70113833f4185a0b9d07fc813b2074b06ad0318807940ebe027f03a58409400520c650354823d404ba01c70113808e4047e08f906a38340c1f4d017986c1809fc20120e0b014481fb40a060f61053181e7c0f3a0dcb0205824740566034f01c280e1c1c4a075f080a805e4074a092106dc837fc16d60ef10714809cc10ad092181c8809fc1c160289028181e6c0f3e079d037482d7c0fc60ca70235820ac095a0831049082b640e1207b308104329e0a060833041a835da074b0f6108048360c0fda0dcb01448298c081602b3048e80d3c070a0e25080a805e4070e0a9901c88382c0a06079f03ce83db41916093b040382e34074a0db901fd80fdc18ed03a5813f8382c0a06079b03cf81e740f4206b3080f80b1c16be029108098172c074a0ba98660838a216bf050305b580a640b4a0e2880bcc1d7c08160391013f8382c051205030531805e4203603bd041b80ffc08d608230415812b410620cf5056c840740fc60d770778809cc046a0f31072a405e60ebe040b01c8809fc0e960289053183db41916093b04078201c16be067700bc818d216bf03ff0281806ac020e0c2f044a8404c040e024b014882ea202f303ff013f81d2c0f36079f03ce84094049208e500098326c112a0271080980a6419b60cf700bc81f64186e0b5f0653438960fda0f6105318102c123a034f014480acc1b96027f06ca819fc0c7a0029000781d6c20160fd706328097420190d8388048382c0fda050307b08298c1db6034f03fd82cf4123a0a81020580db41c4a0d83033943b6e20121011013d81fb40a0606e907b083e4c204605ff02f2818c4173601e5081381aa41df20673054b80974044e0ff9010f83bc414c20eda8813c18c403ca05ff037481794173607ed07c9809ec0a061025033980d1c1a4e0ee9057083c9c204d) (ReplayFast.packedGroup 2 0x5ff0374817941736079f05c8827f40ffa050303ce818c416320bff04ad80974038e0ffd00de806bc1c4d0bff83188240c03ca0cd5060181a940d46070d05c482dca127f100900bc80e94116e027f03a583d840bfe06e902f282e6c0ffa028903f68140c14c60673049f80d3c1e4e08fb06bf837ec001e06a901b680924071a0d8505af424fe1ec2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x34701b48325c18720f27047d81aa40022028d05b5831a41b0a06a500d581c34020a0b7304a680754049608a3027e431a6068e07ed07108192414c60c970354809fc0e96) (ReplayFast.packedGroup 0 0x2f306e90705805e40ffa03a502ff81794173608b703a5809fc127e))))
def a0 : List (Nat × Nat) := [(188,0x10007f83f41f00d50608280132092045022010a07e03c81840b005002400e006a018), (459,0x3fc1fa0c105d82c0140040), (460,0x6b02e816c09e04e025c10a057), (502,0x7f83f41f00f106a832418209904281f80f205802000e006a018), (522,0x5b02180f205702780f80700370130038010007), (720,0x10007f83e81ec0d706382f812e07e), (722,0x8003fc1f40d706382f812e07e), (747,0x3581820ba05c82d813c09c04b82140ac018), (1067,0xe006b02000ec06102f01600ae050027808002c007), (1094,0x16106701b80bc057028013c01c007), (1125,0x7f83c41d00cf06081e40d2029), (1168,0x70035810007603081600ae050027808002c007), (1299,0xd604301e40bc05802b811806e02600b0038010007), (1366,0x35810c07903081600ae04f01b8098010007), (1381,0x7f83201820bf05b02a00ec06802400e002c007), (1419,0x7503381980cb064022809a048), (1455,0x1c00d6067032010007603081600ae050024008002c007), (1457,0x2500a801e80e006a03301800a404c008), (1492,0x4001fe0fd07c03c01cc0e406a82f014407c03c81c40d006102c0140082035), (1535,0x10007f83f41f00f107003201600a804001e40d206102c015c0a00480168080010007), (1619,0xff07e83a41ce0de060827010a07e), (1901,0xe006702000dc06102f01600ae050027808001c007), (1974,0x10007f83e81dc0be03f01840be057), (2003,0x17908003fc1f40f007002f810007e03881a00c205802b8140060020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93f06ca8358404f609290138809cc1de203f901d280acc0fa20df3021e81eac1aee07c101fe80ef207f3100906ca809ec0fda050301fc8100409fe0d7705e181ccc0f62028501ad80ae41e82036b046f813440376071f06cd42d760fda050305ae837c40c7a062b031b822d404f60249011e82fb404b606350135806ac0e1a010500a38081c040a062905dec0dac168e0b8386c381edc1be50b5d83f68140c0f3601e500f3836540cfe0bed037d800a4001a06c10386804141aa60a1d01b78301c16870f15032a4037e0fda0f9300bc8140c20120f61006f81f4406da00e1049c824fc0c7a062b013d8239404de0273045b83bc40c6a080703dc811041b2203df06bb8254e0982083d067a424fe0fda0f93028182d0c127d093983cf81b8c0f3a06e104ff81b9406da073503e881fb41f2607a1049c818f40c560637071e822d404f6000d011e8096c04c2026f045b807cc0c6a080703dc823b4054207f903fa8189c0c520a19001881c2c17ba0d10849cc1e7c0dc6079d0370827fc06da07ed07c981e6c0f4206fb00f28079c0cfe0029055681b04100e07b9047680a840ff207f5049c40a860fb207d103eb81fb414c6079f03ce8254c1c9602a103d380eda01c3036d03e881fb41f260d9506f88358404f601e50494809c404e60ef1007081f340ff207f5071681c7c1556043105ae42aae1be20503053181e6c0f3e079d027c835dc09820cf5041e820d4077603b901c781034115b0f71064d403861b2a0df100f2809ec0fda0f930494809cc1de2022101388098c04ba023d056f80db40fb207d1028181e6c0f3e079d03748254c1692038901ae80d6401c208ed05558190c0cee01f504ad822b41936040d0407810c419bd0aab81b6823b403ca027b048f83bc404420adf04f482aac00460d3304748193211db073503dc823b2155701e502ef819740c82001700f7836c411d109e981b681cd40f6e02bb0218806bc037a071f06d2823d4005608848070c37c403ca027b04948097c06da07d102818298c0f36079f03ce81f7c0fc602a1027c835dc09820cf5041e820d4107e093b01dc80e3c101e0807064d83dc41a5a0fa903264037e0fda0f9300bc840240f3e079d03d083d84001603a5037181b840dce06e504ff805d40f9a07c503fc81fd415560b43031e818ac0c6e0e3d0314827940c4e027b0006808f4006200df00708239415be0db50137809cc14c201f500f4807bc03e6022103198080c071e03c9048d833fc11be074704f442d0e0fea07f9037d83c7c04ba0b43033c819fc04f60d1285a1c0924204a0259013d82ef21557098d037281b9c1272063d0315818dc1c7a062904f28189c04f601db00ef80034047a0031006f8038404b60db504ef809bc04e609e1036c8266403e60cc307f581b7a1433074700cd827a6000600cd077f424e60dca06e7037d80794171e06c9033f819ac0caa06df0124800a4001a070b060382ff40176018b058082fec01c20cd300f9c069c18bd017583f683e4c0a060a6300f981ccc0f62028501ad80ae4168e0389046f80dbc13ca0175049c809ec0cfe0f1903358092413cf00bb0580427960c7a062b031b838f40c52027b011e82d0a128f0265012d405d60dca06e703cd81bec03ca01dd00f08079c0d92067f0335809240052000d038582c04169a0aad00ba802f4021a06c105bd82bf4100e049701dd80844072a0a5d037fc056c16fd01f383f680e5c1f26050303cf81e7416d607dd00f981bfc127f0939013d81b240cfe0ea9078c424e60df61025033c819fc047a0929056f8097411f70a61001e8256c00360f2d0321407ce0c7a062b031b838f404f6023d012d8099404de0273045b818d403e6041781b580dbc1602062880f9c10dc0c7a0f93028180e2406b20627027c83f7c09f60497025f8088c10920a6100fa807cc09da04170319422de035608a3808283b8a0dff073903cf81b8c0f3a06e104ff81fb41f260503053181e6c0f4206fb00f28079c0d92067f011e809240052000d055681b04100e0437037f8096c04f208a301b580dbc0cd60b010385802ec017a0a190603801b4073e0655024b8250407760b8301ac8205c07260c410756813a21147067f001482e3c0dbe06fb037281b9c1f26050301c4813e406b20495032a819ac180e070b005d801cc17fa0bdd005881cbe01c20cd2837fc19fc0a06025d01328301c0162065501b78251a074b07ed07c9805e41ec20a630804836541be20d61013d80794047a0aab013880e940f8a0e2d038f81bfc0e66028501ad80ae4111e072d846f806ea0dff100906f88365403ca027b071681c7c0fea07f903e281f3402f20d61011e82b7c14c20aab03f683d8414c6079b03cf81e7416d606dd01c18227c056a087d03d583dc4164e0c9a836ec09cc1de202710281813e41f4e01af021481124038608eb036bc066409cd03a580bc840241ac2023d06ca809ec1be201e50555809c40fda0f93056f8140c1ec20a6303cd81e7c0f3a0013039981ec4050a035b015c8223c168e0389046f8108c03760c9b038f807c41b35001381cb837c41b2a01e5013d83e4c04e6091f01108298404ca0261012e81e7c0f3a06e905b5836ac0fba0249000980dac06de039981cc81bfc0e0205df0011801c207330df1005a81cac1b560a9503cd81e7c0f3a06e903d0827ec13fa0d9700118080c007e08e9005b8006c00320f2d0323824e2016b0dab03cd81e7c0f3a07a10058802d40046072d02ef83a5200270f9301398247c1de20a610138809740a060389027c80d64085201af07d3807040e3e019700cc8256c007a0d2b06974002e0f36079f03ce81e840532072b00058004c002205e10309819c413f60cad04fe81b740dae09e504eb81b6c13b60993036c82774133209e7065c826941356039903e981f6c1192072f04e240e660f3e079b014c8004c0ce2061303d08002c0e56079d02f08004413f609fd036b8275c13b606d904cc8279c197209a504d5832b4073209e903ea8322202f307ed028183d8414c6100903cf81e7402f1) (ReplayFast.packedGroup 3 0x42c00a40df606cf036481e6c0f3e079d05b581f74086a04ff010582bf402e600bd00398287c01720041055a80214080e0c3501f4831a6072a016a862fc36540df6050301c480d64074a0655025d831061ec60c0683e8c365417da06c10386810240df607ed053181e6c0f9a07f901dc80edc0caa03a3060382874082f07ab01fec0a5c056503a5828181e7c0f3a035b06984037e0fda0f9300bc8140c1ec20a6308048037c08120b5d01d2837c40c7a062b013d8092411ca0265013983bc407f2040103e8837cc051e043d06bb81f04056603fd0568410060a060d0503f683e4c0f3e079d06c382dac07120d8d07cc40fe6082e062a81d2c3d8420120179006f82d74081207ed07c98140c14c6))
def a1 : List (Nat × Nat) := [(5,0x1ac0b604f025c10a057), (9,0xbc83fc1fa0f006082d81600a8050027813808503f01e40da06102c015c0aa05002000e006a006), (66,0x10007f83f41ec0f007403601a80c905d02d815c0a804f027010a07e03a01c00b0056027812007c03801b80d406002f014805801c007), (90,0x13605d02d815c09e04e02140ec03e01c00a402c006), (111,0x3fc1fa0f807803241820b605402640fc07903081600ae05002000e006a018), (112,0x7f83f41f00f006b03501920c105b02a013e09904281f80f206102c015c0a004802000e006a006), (186,0xff07e83e01e00d606a03241820b605802a013c09904281f80f206102c015c0a004802000e006a007), (188,0x1fe0fd07c035418209903f01e40c205802800e006a018), (249,0x15606b01d80c205b02c015c0aa016), (336,0x1fe0fd07403401920c1058027c1320970470214090040), (460,0x26c12e09403f41d80c105d02d81600ae054027813808503b01c40de06a03400f807003701a80c0052006), (466,0x1fe0fd07b035c1820be05e827810a07e), (508,0x4d81fe0c105f82d815007602b80e0050007), (510,0x6c035c14009904a0220030017), (512,0x1fe0fd07c03c01dc0d706082f815009e04c821410007e03c81a00b005002000e006a028), (523,0xd806b83141400990440214030017), (875,0x10007e83e81d80dc05e01840ba055), (878,0x2f20ff07e83e81e00ec06082f813c09204502000fc07103401840b005702a8140060020), (895,0x15406a01cc0b805802b8154088035), (918,0x16007e83801ba08003081600a0020), (919,0x1bb8afa0a202d010807e03a01b80bc04401c), (1000,0x7803a01ae0c906082c415009904281c009003801a80a404c018), (1105,0x15606b01e40bc05802b813c06e007), (1110,0xf8070033016c0ae05602a012408a04302000f206803081600aa05001c00d4052006), (1115,0x15606b01e40c205802b813c06e007), (1142,0x1fe0cf05f028013e096), (1149,0x4a01fa0c105b02c015008503681a007003601a80c0052008), (1180,0x7f83f41f00f006b03501920c105b02a013e09904281e40d206102c015c0a004802000e006a007), (1183,0xff07e83e01e00d406082d815009904281e40d006102c015c0a004001c00d4052007), (1187,0x9b83e010007903b01d00b0038), (1193,0xff07e83ec1f00f706b031c16c079), (1266,0x7c03c01ac0d405b02b815007903081600ae03e01c00d4050007), (1267,0x12905b01d80ae03e01c00dc05e007), (1268,0x5802500ff07c03b81820b605802bc1580a8050027c12c08003c81d00d006102c015c0a003801b80d4060029), (1292,0x5e413806102a80d405a01d), (1365,0xff07e83e01dc0de06b03401920c105f02d815c0ac054027013208504001f80f206803081600aa05002400e006a006), (1441,0x10007e83c01820be05001c008002c), (1454,0x3fc1fa0f8078035c1a80c906082d815009904281f80f206903081600ae0500240100070035), (1473,0x8003fc1fa0ee06b830417c0bd057826410a07e), (1502,0x8003fc1fa0ee06b830415e0a004c82140fc040), (1568,0xf805402000f207603a016007003501680a404c008), (1583,0x3fc1fa0f8078035c1820be05802a014009e04282000fc07903a01c00b004001c00d4052026), (1588,0x2a80d4064831410a07402c01540a4014)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf9302a6814ac0a82058500bc815a40a06059b02a183d8414c6100903cd81e7c0f3a07a102ac8165c0b1e051f0623815bc16920409054c814f400aa07d701b6837cc051e043d02a581f040f7e07b703dc814740566057701c4814dc0aca07ab03d480a2c06ba035902a980ef416d20523028b815140a6603a101d1811ac05ba0555041182084105a0527019480c240b12053b02978084404f601450778816041a0a0bc302638134c099e04bb047c80fcc0b22059502b9811540b16025d02b3815e41d4e0383028881c7c1ac20f6f02af408460d920d95032a808f40df608c4802ac402402f200df00aa82d24081207ed07c98015404f60145010f808841de2091f05308084406d60213037381b940df60383012e823e41ff20929012b809541ade0cdf033c8091c0486023b011f80d6c14b20d9c81c1c2a5c10d606588109c0dac04f6017903f683d8414c6100906b0824a404ba02610132809c40426073303d880a1406b602b907a0830c41afe0423038f80e0c03f603b184ad80e6615920f2c8109c0dbc06d6036703f68337c1b5604bb005a80a5c055e038301cc4084604f607ed07c980514043e0a610778808840a06079f03ce834141b0e0b6b05a380e240e6607b1014280ae41e8207f9021181344099201fb037d8344c0cca086b028182d1c04f6025d06b78367a03f7079b03cf81e74115a0d6080a2c09cc044e0929070a8358200ab100907b08298c0fda0179006f8055416920409054c83e4c0a06079b03cf81e740be2060b034f8188c171e06c906ca819fc1e3209ff036f808f40df60029012e804bc017601c70039823d404b20279025d8091c048609ed01b380dac06de066b057e81c2c16f6007106468337c0e6607d503d880a1406b602b907a0835fc056608df021180a5c0d6e0bfb050e80e8c1a1a010f01c180152021f021101098043a00ab07a1073380514027601bf06ae81c6c1c960129009580ec414c200fb05c68296c1062001b00fd8015405910d0d81d181adc171e06df03cf8182c0f3a05f104ff8188c0d3e040903d082fb4186a06c101ca8399c027601bf0679c1c6c02550cdf828181e7c0f3a0db3044f43236092e020b0360427b60a0607ed07c983c64025e017106ca800a40df60b8f036f81e7c0c16079d02f8827fc0d920623034f8298c08120a99037481e84074a0b4701c4819ac0f8a07f903e881c2c0caa001705fe82bac19060b6b014280ae405020925046f80e540d6e0b7f0383830141a36074304f64320e0cd60d05027d820cc0876046b0360820840416049a85a4c1fb41f26050303cf81e740dd207a103678323c0c3e069b02f68181c0cf606c5013d824a404ba02630138809cc1e220a97010f80884123e071f058c827f40f1603970618839f406da0b4901c480d7406b20651000b807bc11d20d2103c4839fa186307ed039981ec4050a035b015c83d040e59078b833d81fe40fea065107be823a202e7050301cb83e8c07110155806f81fb41ec20a630804805cc0c7208b50204820ec2012017306f883d8401be0639045a82fb40c6a070d053181fb408120a9900bc818dc047a063d00ef8076c04f6062b03178183c1f2606e9061880d9c06d6036f0314800c4040a09490130802f402aa01cb004e808ac1a0e022305308278c00ee0bfb014b81bd40566014b03d480a2c0f160097004a8293c0186001e84f1c10240c5e0cad031e8183c0fda050303d08274c0db6099304f18320c0e6607b1014280d6c05720f41046f8108c037608d9031981d0c03520fb3063d4320e0f3e05f503ce8176c13fe07dd05d2810d415de019700dd8317e101e0f5c8618c2fb40c6a040903f683e4c0a060a6303d082d34071207cd01dc80edc074207ab01c9833040b4b05a5015942d360c7a050303cf81e7406b20d87047580e940c4e0207025d8096c04e602230579c298403ea0aef8579818ca02e700df03f683d8414c6100900f28079c0d9e040900b9820ee1be6028f03e0832640565017383f683d84201201e500f38037c0d9e0d95033f800a40fa2039705f681b040e1a0a63020482a640df60b8f036f81e7c0c16079d02f8827fc02f206c9031181a7c03c201dd07c981e8402e60253041d80dac06de066b009a80a5c001202b3015781e8c0f5607a9014280dfc186a07dd01d081ce4086a09ed032a82bbc1e5a0845023f82ad6194a09f981f3830c213db0c07003982ff417ba0cd2809ac19ac1b2a070d033f800a40df6079b05a6802c4156a0135005d802f4186a0c07057e81eb4071e0395032a804ec0d6e0f2d00cb8229e14c2012c841dc3654005207d105f681b040e1a0a6303f681024153206fb011e81e7c0c16079d02f8827fc0c46069f07c98140c0f42038901ae80d6406b60d8701d281954107604b1000b8301c01360bfd004c834841f2e09d5003b827e4000a100304f680acc13d603fb01c9830d202e70f6108048037c0d9e0d95033f800a40fa20bed036081c340df601790364808f4171e06df03cf8182c0f3a05f104ff8188c0d3e07ed07c98298c0f420c5f01b580dbc1aba066b00b98097404c2027100208301c00e2001b032a81ecc158608a7042d8203c0d6e004900cb806ec11b2040783a38399a02e7100903f68037c0d9e01790364808f41b2a067f001483d840fa20c5f01b5819ac17da0d5d01b780e5c0d82040907c98140c14c6079f03ce81e8404b60d07025d8101c052e02b303d180a1405160c8705b581f7410160435035b8101409fe019701f48082c02da0173057e4101e0cd60d95036782fb40d82070d0204819fc005206fb05c781b7c0f3e060b03ce817c413fe0623034f81fb40a060a6303cd81e84010a073303d880a1406b602b907a08237c084606b702038195419060afd0038832340f5a001b061a80104192f03a3050e432360e1a079b037481e840502030f079680e5400920a6107338070403a60a1b0644c04ec02590c83805e8072c17f60e67046c4101e0e1a06fb03cd81ba4180e01c700398287411b2014305d0402160cd60d950386802140cfd) (ReplayFast.packedGroup 2 0x6c1012d8097404ca0c0700588195401aa07b305f1819aa00ab017903f683d8414c6100907c98037c02aa0055031e818dc0c72027b011e8102404aa0273010f808841de20a6102698100406d606290102818d41f9e0a8303df81eb4071e063300fa816461e5a06268269c37cc0f6e07b90268c18a404230205031a4015602aa057b006f815ac0fda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1d301ca813ec025a0b7f01f88044c02220b648410c1e7c0f3a0b6b043881f7202ab070d012480034020a0b44806fc36540cfe0029037d809fc0f3606cf055680924001a) (ReplayFast.packedGroup 0 0x10470733014280ae4186202b301408132c03ae))))
def a2 : List (Nat × Nat) := [(42,0x1fe0fd07c03c01920c105b02a013207e03c81840b005002000e006a018), (66,0x10007f83f41ec0f007403601a80c905d02d815c0a804f027010a07e03a01c00b0056027812007c03801a80c0052016), (111,0x3e01e00d6064830416c0a8050022010a07903a01c00c205802080e006a029), (135,0x7703180fc07003781a80cc056027012008e042), (154,0x7e83c01d00d8064830416c0b005702a010a07603801840aa050027812007c03801a80c0052016), (162,0x2e20f806a02d815008504001e40d005801c00d4060029), (170,0xf804302000f207402c015c09e03801b8098010007), (185,0x326164c1fe0fd06082f81600a20500278080022), (253,0x3e01c00d406602d815c0ac054021410007903401840b005001c00d4052006), (264,0x19c0a803881bc05e028), (265,0x7f83f41f00ee07603601ae0c105f82d815009e04c81f80f207103781a80d006102c014007003501800a4030006), (449,0x12805b02b815006801c00c0052007), (460,0x12807e83b01820b005682140d003801800b0052008), (472,0x2500fd07603041600ad05402140d003801a80c0052008), (515,0xddc57d05101840be04f02100e8044021), (616,0x19c0ae05401c40de028), (617,0xff06b830415009f04c81c40de028), (712,0xfd07603041600a80520214058028), (722,0x10007f83e81b00d706382f814009904a02200fc018), (965,0x4a01ac0c105b02c415006802b00d4060029), (1040,0x4001fe0fd07b035c17c0ba04f027010a07e), (1041,0x10007f83f41ec0ed06c035c1a80cc064830417c0bc052028013a099046022010a08003f01c80d806603201840b805802b01540a004f026810806a0220100060024004), (1053,0xff07403601ae0c9060828013e0990440214090018), (1107,0x14c07e83b419805c0280134094044), (1265,0x2e016007f83f41e00ec06b83241820ba054027813208504001c80cc06403081600aa05002780e8060028), (1276,0x7f83cc1bc0db06c035c12c056), (1370,0x3fc1d40e607203781b60d806b828812c056), (1399,0x7e83b01b60c90540214098028), (1401,0xfd06d832415008503881b405a028), (1444,0xff07e83e01e00d606a030416c0a804c82140f206803081600ac05002000e006a029), (1446,0x1fe0fd07c03c01ae0c906082f817a0a804f021410007e03c81d00b005002780e0060028), (1560,0x5801fa0c104e826410a08003081600a0020), (1583,0x4001fa0e106f03601920ba050027812408a), (1601,0x2000ff07d03e01ec0f0074835c17c0ae05401f80e0068), (1604,0x2980cc03781b00b8050027813408e044), (1606,0x1fe0f007781c00de02f), (1611,0x2520d7064831c10c02600b0038010007), (1647,0x1fe0fd07b03b81ae0c105f827010a07e), (1657,0xa603300b80500268128088021)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcdb0138829841cde0c9a85a6c40240f3a0f61053181fb400aa034f00bc8021414460d7f014281e7c081202af014782dac0f5207ab03d1816bc0b56027f03fd8140c0d920d95033f81bec00520b4d0233829d41c02025d07028302406b2065485a6c10240ff6079b03d0830d410c203a101fb82d1607f60bbf016b4288e0b5e075b02d5809fc0e96050304f4807940f1202710139830c418a201bd04a883bc411be05a90530835dc1446083d067a813041a45083d83fd8298c08ba083d041f80eec160707ad04304288e04fe0951053081d2c10160807079a82dcc13db06bb066d81aba13d3027f03cf81e740f4205f1030581a7c0c460b8f0364836540cfe06cf04ff81b7c047a002901248003404b602650137809c4016600b100f9831440ec600d702c8c066c19a5008583fd80d3c0fda050305318315411aa0a81044e83e4406da036f01ae80d6406ae00850204835fc0f5607a9014582a0c13da027b00f2816441446023d04948098c04e60e0307cb8087c002e0a6104f44288e0cf20665035d800a41b1509ed853181024055e029706bf80a2c0f56079b0364836540cfe066b032a808f40df6002903858005c1b52009302338288c017f03a3049d4021606ae035901ae81fb4010a027b0364836540cfe066b032a81b3c047a02490790802fc1601008581ab80d6406ba034f03f68021403ca059103c48098c04ca0893011e83c840c86065104f1c343c160206408449c1b140cf20ed7033241e2612520e0882c8c079406ae035b01ac80d740fda079b03cf81e740dd207a106b0836ac1d26023d049480a2c04c60273004b83e5c0442091f003c80064002e0d35005ec080c0c81008583f681b241b2a067f032a81b3c047a0f2101248224a00ab017903f68140c1ec20a63080481e7c0f3a005503a5809fc010a0df1031e818ac0c6e075f010981024017a0a750132809c404e60c310681808841de204d306bb82dac09760d0501b580dbc070a06290157800c4092702970058402f602f200550042840241be202130204818dc047a063d03af818ac04fe07ed07b08298c116a01db00ef82fb41076063503868124c06ce036b01c2818a4055e0031010283adc052e00bd00e5808ac17f60db501118298413c5049386f882fb40c6a070d041d818f404fe074b028181e7c0f3a04930314808141d6e026100e58096c18620d03025d831da0927063d03af809fc17da0635041d82d340812074b03f68140c14c6079f03ce81fd409260d0505b581ccc0f620285015c830c4056608df02118132c04e201d303198096c097604f701fb824ec0f5a0395056a816420927063d03af809fc17da063505a6810240e960a6303d08081c0926048f03c4812ec0962025b0652809c4072603b704078202c18a209e580cb818ca0f13063d028181e7c0f3a07890111808d413d9078985f6810241be207ed02818298c0f3e079d037481e840f1204fb05b5833040e6607b1014280ae4072604230140818cc058e087780fa8189a0f1306350386810fc1a0601d500a380524074606ef01dc828ac101605f98090818ca04270637011e818ac04fe074b0281818e41c7a025b0132809bc04e203f9045b818d4100e08fd009a812540f760788809ac18e40c560629006a82792010b0055013f805e40fda0f610531840240eb6008500a2804d412a2022107788247c14c205f90204821dc06da036b01c28084c1afe038301428097411f20cde843bc40241ec20a6303f6810241532027f03a5805e40a06079f03ce81e841a0a08c504a9808f414ea02630138830c41a060d4905b582fdc1982028f041d81efc0f6e07b9041880acc0516087704f4c3cb41ddd095386b0831940cf108c5813f81d2c04ba01c7047c821161a0604f682fcc1d6c04fe0145009a8254414c2074b028181e6c0f3e079d0141829d404ce025d0138830c40bf2089f01c080dac06de04c301c1803b401920cfb02738326c08260cda82fcc09fc0e960a750138830c40eb6025d054a8254414c20ef1028181e6c0f3e079d03d0821140bf2067b052d819dc100e08fd03dc81e26178604f904a980f7a0bf307a103ce81e7c0f36027f03ad83bc412a20a61053a80974152a074b0138830c4108a023d048f808840dd20c6504f481e240bbe05f9047481f340ff20aab0220819320f130d33052d8199a0bf30a9503f68140c0dd205df0474800fc0036001907968231411da064c82efc1e24004605f902ef819741d410a5b83a581fb40a0601ab05b9831ac081a080f02188296611be045484f4c1fb40a0606e903fa81edc005608e9001f8006c00320f2d0462827a40ca108c583f180a44178604f906da813041a6a0779067a400ae0fea002b001182212108b0271012e81d6c0e96050305b581b7409f20c8f02f68181c0cf608fd063281af413f601b304fe831ac1cfa08df00cc80d4c09cd028386b081b14204a0678809ac1b241b2a067f011e81bec1ea90085802a81d6c04fe017903f68140c1ec20a63080481e6c03ca01dd00f08079c0d920d95033f808f40df60029006f8102417da07d10360805541076028301b380dac06de0385015780ab4052e0285009a812ec0109083b820481fb414c6083a8411c0acc0f560b688141c40241b2a06c10386800a402f206c9011e81d6c04fe074b028181e6c0f3e079d04228096c104604bb014182314038e09ed86188340c18ed08c5833580354074a0d95001481bec0eb6027f03f68140c0f3e079d0603801040caa001b03d9822e410b60ac3079681adc101e019706288074403960b03075b832341a0a0bab026582eca108b0d95037d8140c0f3e079d03d08097404e20a2906038010418620d0303848195400360b6b042d83cb409f60fdf0422811fc115b04b106524208e2012079b06ca805e40d92023d037d800a402aa050307b08298c0f3e079d012d8341c0976082300e3830c41a06087185b582efa104703a50204836540df606c9031181a7c0c1607ed028181ba4180e0041032a8006c0f6608b9079682ee40d6e0a6100cb8208c1041) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7a1036483654047a0be30204835fc055e07a9014280a3c16560b6b06fa8118408ba036b068280e34074a048f045642f8e0cfe0d95046a809fc0e9607fb01a78140c0f3607a103678092404b6026f0138822dc0d820807047e8288c165602f9023081174006a0cc1016b80dac169b0495027c4288e0fda079f03ce81e840f4a07a9070f8321a11ab07fb01a781fb40a06079b03cf81e740f420c55046a82a04113a036d01ad837d41b560e9303d482cac05f2045d074b416be00aa07fb01a7805e40fda050307b08298c20120085013f816ac0eb605af0511810241afe02af03d180a14051e0b4d00f282eac1c020e05077880d4c07020273047c82082175701e5013f81e6c0f3e079d06b0829d41dd6) (ReplayFast.packedGroup 0 0x247c1e7c0f3a))))
def a3 : List (Nat × Nat) := [(21,0x7f83b81820af04700dc052027), (42,0xff07e83e01e00c906082d815009903f01e40c205802800e006a018), (66,0xff07e83e01e00d4064830416c0a904c82140f206102c014009004001c00d4052018), (94,0x15c0ac03881bc0ce02c), (95,0x3a01b00d70648310090047), (154,0x3e01e00d606a02d815c0a803c81840b004101c00d4050007), (265,0x7f83f41f00f006b03501920c105b02a00fc07903081600a004101c00d4050007), (321,0x1f00d606a02d815008504001e40d006102a00e0060029), (583,0x2000ff07e83e01e00d406483041700b605802a414009904402140fc07903801840b005001c00d4050018), (585,0x26c0d705b026412e07601f00e006e026), (712,0x1bb8afa0a203081740b405502100e804401e), (727,0xff07e83e01e00c906082d813207e03c81840b005001c00d4052018), (751,0x7702b80fc06f035013806e029013808800c004), (764,0x1980a8036812c05000d), (964,0xbc03e01ac0d405b02000f206802c00e006a029), (1041,0x7403601ae0d006482801320960440214090018), (1053,0x1fe0e806b832418209f04c8214090018), (1054,0xf707383401920c1054826410a048), (1058,0x16008003fc1ec0ee06b82f810007e03081600a0020), (1080,0x4001fe0fd07b037815e09e04e024811407e), (1083,0x1580a803881b409a028), (1097,0x26c0d606a02d815c07902a00f8070007), (1110,0x3fc1ee0ea07303901ae0a2), (1122,0x25210007f83b81ae0be03f01e40d006102c0140082038), (1130,0x7f83f41920c105b02a41320880428100050018), (1193,0x12806a02d81500850340150082029), (1265,0x9b035816c0ae05601e40ae03e01c00dc058007), (1266,0x1980a803081740aa028), (1268,0x7c03c01c00d606a02d810a07903801840b005002080e006a029), (1270,0x1f00e006a033819808003c81a00c20580280138082035), (1297,0x3581a00c105c02d81600a504c8214030007), (1324,0x10007e83841bc0d806802800c205d), (1325,0x2c00ff07e832418209f04c82000c205802b814009e041), (1409,0x7403141820b00548298132085), (1442,0x2000ff07d03981bc0d706382d814e0a204b82180fc026), (1446,0x8003fc1f40de06782f815e07e), (1493,0x7e83e01e00e006a032410a07903881840b005002080d4052006)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70b06468223200b7033b002a80da41ec20a63053c80d1c02f207ed0281840240f360d27062a80e2c167a07cd039381efc122e0629031c837c40c6e027b03858016c051a0c67047680ad410fa0445031a81eac020a02050617824c4028e0ca100c7812dc108208b7019f4016e047a079f02ed81e740bea09ff013d8183c068e07ed07108189c06b6035301ae80da40a0607a105b5823ac091e04bd012d8097c04e20273050c8275419a208bf038d81d0c1902004505798016a19a307ed028181e7c0f3a040d07f4422fe037a0b7300dd810e40c6a0197027c8125c1fba0aee8247c37c40e1604fd027d8082407ca042900d7818d4020a014700ea808cc0382022300cb8298415dd033b802a80d1c0fda0e2101b483d8414c60a7900bc8140c2012079f03ce80cec0ff60b3d061c809fc0b56048f00f2822fc11ba028d0433823b4056a07a9014583344047a0cdb0775824a414c202630138839dc19bb001707cb433460df606e100f281d6c04fe074b03fd8140c0f3e079d03d081b1419ba064f035d8005c0e1a0a5b01388071c17120d53066881ac4099e04cd01da82b5a11bb01e501ad81d6c0b56027f03a580da40a060b6b0475822141aa602710139806f41de205a9027c42216086e0d928247c0cec00aa07ed028182cf40b56027f01a381fec18720c75071080da41ec20a63053c805e4201206c9036781954047a0017024780a3411da02b5036080a2c14b6053f80e683e5a091f0017011e82e3c0dbe079f02f881e740c1609ff031181a7c06b600cb03ad809fc0e96036903d0823ac091e0739025e8096c04ce026301388286411ba009900de81d8c1f3d033b802a80d1c0fda0e2101b483d8414c60a7900bc840240f3e079d019d81d2c04fe075b029f80794117e06fb0694808f41dd60929047a8298404ba02710139800bc004a0d75069c830c41de207f5036e81edc110906dd85b581b721a5301e503ad809fc0c9e095b06948071c044e0e330358422fe03ca075b013f81d2c06d20347028183d8414c6100903cf81e741ac20bab0775824a4101e05d1043e8298404e202730146830c41de20b6b045f813e4170b04490273414fe0676027f03a580154068e07ed071080da41ec20a63053c805e40a06100903cf81e740f4205f1030581b241b2a065504ff808f4018a0017029081fd418ae0c75029f81edc051a0c67021880ad4088a028b00de82b8e039a0092829fc0d6c002e00c506ca81bec047a0b8f036f81e7c0be2079d0305827fc0d9e0623034f81d6c04fe074b01b481e8411d6048f039c812f404b60267012e8098c04de0a19046e8301c013206f7037981d8c1f3e01868290c03140df60b8f036f8188c0d3e075b03a5819ac004a070b06038301401e201c7003982ff40d6e08dd0732833f401b60e5d0289c064419a5048f86ca81bec0a06079f03ce80d6c11d60b6b027e813ec07ca0439040d82054085206c100de81c3417120a2b035b81c24071e03e3840580f320677052b002a80d1c0fda0e21029980da40a960f610531829e40ada058500bc815a40a06059b02a1840240f36079f03ce81e840ab2059702c78147c188e056f02a68349c18aa038b056e81f340f7e053701ae80d4c06b6053d02a28123c04f2027b02ca81b241b2a06cf032a819ac047a06fb000b800940e160ae302c3814840a4a0c0702978026c1f2e0005028c80ab4056a040d014a80a340af2051b050e823ac16d6010d00828164c0aae05630360810dc07be0b8501f1815dc09f6049702b081adc102e081d01e3812f40676033302bf82bb40ae6056702ad8162c0a7e053b02894123e0a060055069381efc0f9a07ed01a380da407160c5507c9838841ec20a63053c805e42012048f00f2836840b5e0d75012e8089c1252022106b781aea1aeb06fb04358256c0c810d5380f2824a404ae06c50698c1aec0496070d00d5834be020a0f43027e416be03ca036903f681e6c0f3e079d06b0824a404e20273010f83bc414c208bf0633810c4088a01c1046f816ba117f035b028181e6c0f3e079d047582dac09f20439040a810a4038205af80cb82b5c1935048f83f680d1c06d2050301c580d6c18aa0f93071083d8414c6079b03cf81e740d920d950367819540cd6023d037d8005c004a070b0020809740136025b07cb8092c000a02b5014a80a34143a0b6b0082813f409f603e503604015602f207ed028183d8414c6100903cf81e740f42005501a781fec0b5e08d5013f8123c117e040906bf82a64055e07a9014280a3c16560b6b02338348c11f20a7506b0837d406d603a501c64348e08ce075f013f81d2c0a0602670138809cc1a06021f077883f9414c20d0501c080dbc09d60d0d8064803b2117f100907b08298c00aa05af046a8123c0ebe027f03a581fec069e017903f681e7c0f3a07a10686822fc08ce0461022e8330419de02710139830c41de20e19067d433be1c1a0f310362422fe1a1a100907b08298c00aa05af046a809fc0e9607fb01a7805e40fda050303d082cac05e607a9015e80b0414460dfb015a8203c1016080701b680a440fc60fa1041f833d4198208290424812d4117e0d19011e8096c04e20c510585833ba1a3306c50490c24840d750d0d880483d8414c6005502d782354091e075f013f81d2c0ff6034f00bc81fb40a06079b03cf81e740f420d6105f18119c08c2045d053a8330404ce02710139830c4043e0ef10530833ec06ce036d01c080dbc113e0dab007683a4c0192028702758139c102a0fe4867dc09fc0e96050301c6813e409fa0353067a812d419f207dd02188111411290cf9813f81d2c08720429044a42f8e02f2100906b0808f41ec20a63046a809fc0e9607fb01a781fb4165602f303d281ea4057a02c1015680ad4081a0be301b380db406de000b06fc81944186200c5063bc074401d90be3813f81fb40a06079b03cf81e740f42038d01a980d6c1bf207df03f18321c1f42080b041f833d4193604b500cb833e404b5048f82d7801540ff6034f00bc81fb40a060f6105318123c2011) (ReplayFast.packedGroup 2 0x33f0146823b4056a06c103d48296c165602710233829d2067f034703f68245c1872035b01a98365406d2050303cf81e7416d608eb019f809c415360bb58407833421537027f03a583144176a08df00cb81b040d6e080701c780e2e0f6a0a9a819fc08f40c7a027f03a5829d404b60467012580bcc09f604fd016580f94085201af033581b04037a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f303d281ea4058602cb015a82b9c0cca0337035881c2c1da604fb040580f941ded033f802d809fc0676005501b483d8414c60a7901a3805e40fda10090364818f40d9e) (ReplayFast.packedGroup 0 0x91783cd81e741656))))
def a4 : List (Nat × Nat) := [(42,0x7f83f41f00f0064830416c09903f01e40c205802800e006a018), (45,0x7f83f41f00f0064830413207e03c81840b005002000e006a018), (413,0x7f83f41f00f0064830413207e03c81840b005001c00d4052018), (415,0x7f83f41f00f0064830413207e03c81c00c205802800e006a018), (453,0x6e036c1a00cf066831010a04c), (497,0x37019a0ca064831011804c), (583,0x2000ff07e83e81ec0f006d832417c0a804282000fc07103081600ae05502800c005e028), (649,0x1bb8afa0a203081740aa04201d008803c01c), (656,0x57d07f83f41e00c905702a014409903c81c00c205802a814008203801a80b4052007), (671,0x16107e830417a07401c00d4048014), (727,0x7f83f41f00f006a03401920c105e82dc13208e04282000fc07903881840b005001a80c0052006), (878,0x2f20ff07e83c01d80c105f027813809204502000fc07103401840b005702a8140060020), (1090,0x10007f83e81f00db06782f816e08003f01e40e206802c0140070030), (1119,0xb805802000ff07e83e81e00e006d832417c0a804282000fc07103081600ae05502800c0050020), (1134,0x7f83f41f00f006b03501820bd05b82a413c09204501f80f207103081600a004101c00d4052007), (1163,0xa004b02000ff07d03a01a80c906082f81700b705802b01520a004f026411008504001f80e205402080f007003001680a0030007), (1168,0x1c00d606a033810007603081600ae054028008002c007), (1357,0x5801fa0f0070036c19208503c81c00c205802b81540a0041), (1393,0xb082d00e803c01c00d4048014), (1474,0x10007e83e81d80e106f82f00f8061), (1498,0x1fe0fd070836c1920c105d0278132085), (1521,0xff07e83e01d00d6064830416c0a904c81f80f206102c014007003501800a0030006), (1595,0xb0820008203e01e00e0060020), (1640,0x3fc1fa0e106d83401920c105d0278132085), (1646,0x2680fd06082f40e803801a80b4052014), (1655,0xbc03e01e00d606a02d81000790340160082035), (1660,0x7f83e01be0db03c81d80d006102c0140082038), (1661,0x7f83f41f40f807703981ac0c105f02e016c0b0050027012408a03f01e40d006102c0140082038), (1670,0x14004001f408203e01c00d4060020), (1676,0xe006b035019c08003b01840b0054028008002c007), (1681,0x5e41fe0fd07d03e01e00e906b83501920c105a02a414407e03c81c40c20580280104070035), (1684,0x1fa0f006a03241580a804281e40e206102c01500a004101c00d4052008), (1687,0x2000ff07d03d81e00ce05f02000fc07103401780ae05002780c001c007), (1688,0x4001fe0fa078035019c0be04001f80f207703881a00c205702a0140060007), (1722,0x2500ae05602a00d003801a80c0052007)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79d03748354c076a040d02188115409f208df024581224091a0bdb068981c640e3e01c30390c1c84002e0e428390c2f3c0706003f07c383df40356067681dac0d6406ba07210520401fe00aa081103fe805e40fda050307b08298c2012079b03ce81e84076a074b060b809c410ea007f05e9824341586048b0479421d61b06081106828340c090a0487027d8359409620f89043a401fe182e0271012f8097420120179002a83d8414c603b5003f808f40f4207fd06c181fb40a0608cf06c880e34069e034b06cd810340ba20d9f02e381164093a0cd7027c813f4089204e98424813a20b8f081103fe81e6c0f420ce1066a80ee4104e05c686cfc204410ea04eb02738117c095e084906cec112409f50d9b83a581e6c0f3e079d062882c2c19b608df0273811dc193606fb07a9436461ec21009002a8298c02f203b5003f8305c04ba025f01388233c04c6023d03d081ff41b06081103f681e6c0f3e079d006580d4c06ae08eb06688315c19b60b9705b88122c19360f2103254233e102207fd03f68140c14c6079b03cf81e740dd207a105328077403c208ff05cc8338419aa0c0302438122c0efa08cf01c680d3c110e040d01dc8171e0b8e0ca08443c3144110e019700628192a119f07a103fe8360c1022050303cf81e7401960353047583344119d0c178804805e400aa0f61053180ed400fe023d03d081ff41b06081103f68140c14ea025b05328238411fe0ce1060182984096a04fb06c68102416d203b903d58305a1b1b0d0f07208065c1da201c90628811241cb9007f83ad81e840ffa0d8304088140c1ac20679037d800a400fe025d012f82e54094a0f690601829840c9e0ed10358401fe1ac206fb033c81ff40fda0503019d801fc1a0a038d024581224091a034f033281aec0e160e13075b8238400e6079686c1c204409820d1f067041c8606b207208520c20440a060a410222813ec09f20fdf0245833d41aea0d1307b8812d403f60889023b8356611be0ad686a9c0d6406ba081103fe81fb40a060a6500ee8078411fe0b99067083354180604e5024581df4110e0d318206838aa110f0bcf0530822fc110e08a5037d806ac19f3065107be8301a067f100900bc801540ffa07ed054080d3c0a06038901ac83d8414c603b50673808f406ba081103d0824a404b60a65047f820ec19c20c030530813341a1e04b50720813ec032e0d6d0222810c4067d0ce783fe8140c0f420f6103cb809740676043d041d811941a3e0c79847c813ea076b07fd03f68140c0712035b01ac80d741502034f01cb820440f3e079d03d081f7416d60cd101da8097404be027103cb8315c14ca08ff04678359407490c5781ac81e5c06ba0c570390c1c840e460bd107b7835641ea50c5783cb8140c14820439027c8122c1ee20b7105bac35d403f50b718408811dc15f7038f03da82c9a1483081100de80704114a071f046f8245e032e0ad707a94233e14ca0b71047f82e6419c20cd506018298409ca048b05e782294087204fb0427822fc119e01ab068481aca117f064d06b681aba114b0a6100de807040e36019704378339a110f0bcf064d8065c1ada08d9073d83d920f2f0d61033c8193c0df60c1281dac1e7406b6079f05b580d6406ba07fd028181e8400fe07890532823fc19c20c03053080cec047a025b025a8343c1c8204fb00cb835b40872033f80e4807020677079b002d8358200ff07fd028181e84074a0d65042c823e200b70679001481bec0f1206c50556829941ca5005580bc81fb40a060f610531840240f3e079d03d080154068e0a7901b4838840676005b013f8388c067e007f0146823b4056a02af043e81e8c0f5202870145819740ff60b2b02338118408ba03b506608321c0fce04fb027c812f40eff08870778419760e6a0e23013f818e40c4e0df10307818bc0c6e06350062808f40e1a0a5b00d58041416ea027100ea8073403b2023507718051c14ea0b3707e88025c0efe020500ef81d8c06730a530072401fe067e005501a381fb41c42005b0711809fc0e96033b01b483d8414c60a790281840240f3e079d048b810a40ff60c3901ad823ac16d6007f0138809cc18f20467077880cc609f204fd025e833e200ff100903ce81e7c00aa034703f683d8414c60a79019d8016c067e0917021481fec187208eb039c80d6c16d600cb063a808f41c420e23013f81d2c06d20503053a8096c08ce01db00ef812f4165602f3063c813ec09fa07a9016180b2c03a201d500e480734046a03e5021c80ad416fa0b79069f83e5c013200ed019c80cc40006076303cb801fc1482073d006d819740cc60fd10452410a6047a034703f6838841c46027f03a580da40a06079f03ce81e840c72062702fa8183c0bb600c504ff8123c18ae0c39031481f14085202670138803b4186200d3006d8286413aa0c8500d38064418d5042986f8818e4047a0e23013f81d2c0a06079f03ce829d4166e025b00ed8077c04960afb061882dac085204fb027e822fc07ca01af0104808cc088e022302e881124198b0a61027342bee0f3e05db03ce817d413fe098d0313803140c5e060f06f881d2c0fda050303d08074403aa01c900768036c13be09e1036c82664117e0b6b039980a1405720cc5021181b7c0c660d1d07ea422fe0e1604fb027e80f94035e0209057d818d2091f0369028181e7c0f3a035301ad823ac16d60429025e8096c04e2027305da822fa08530df1027d8123c09fa03e50214806bc0c520499031a806f4111b070d04464245e067e005501a381fb41c42005b0711809fc0e96033b01b483d8414c60a7900bc8140c2012079f03ce818dc0d8a064f03fd803141872035301ad823ac16d609170138831e408ce0bb507d34245e14f206c5031b835841c46027f03a580da4122e0c790233822141a620256863cc1fec06d2034703f682cac05e607a9015680ad4081a0337063c806f2122f0a790362818dc1c460369011a8245c08ce0ef1012b834e6049604fc848bc072403a2063703fd8193c1ac2036901a381fb4122d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x35783d08140c0ffa0c1701388097c04ba081101ab80ed408c60d8502528300c1aa50887840881ff40fda0503053181e6c0f3e079d037481e8414ca01dd00f0823fc17320ce1066a8300c0916077d06a980e34069e088706c6c10340b8d0d5385308032c09ca08bf072e8296c19cf019703594305e047a0d830408829d404b60a65047f8338418060a61025a8363409f508cf819f81d2c00fe005503fe805e420120d61033c8339c0d8a046302d580924001a0cd5068c40cfe00fe005503fe805e40fda050307b08298c201207a106aa82a040712033f01a780d6404ba025f01388339c076a0df3041d821d40f6e0465038f8344a076b023d01ac80d740fae07a103fe8360c102207ed028181e6c0f3e) (ReplayFast.packedGroup 0 0x6af035701c680d3c06960d9b020681744086205c706cf8127409f1))))
def a5 : List (Nat × Nat) := [(42,0x3fc1fa0f8078032418209903f01e40c205802800e006a018), (45,0xbc03fc1fa0f807883581a80b6058021810007903801840b005401c00d4052007), (63,0x7f83f41f00c906082f816c09e04c82000fc07903801840b005001c00d4052018), (408,0x8003fc1f40f8077036c17c0b703f01e40d006102c0140082038), (412,0xbe03f01c80d4066032010807e03a01b00b804401e), (413,0x5e01fe0fd07c03c41ac0d405b02c010a08003c81c00c205802a00e006a029), (415,0x7f83f41f00c906082f816c09904001f80f207003081600a004001c00d4052018), (427,0xb004a02000ff07e83e81f00f106b03501920c105f02d81600ac050027c13208804282000fc07903a01c00d006102c01540a004802080e006a029), (532,0x3fc1fa0f807803581920c105b82a013c09904281f80f207103081600aa05002080e006a028), (583,0x1fe0fd07c03c01920c105e82dc15009e04c821410007e03c81d00e206102c015c0aa05001c00c0050020), (628,0x8003f41f40f7079837017807c), (814,0x7f83f41f00f007003581a80ce064830417c0b405602a013e09904281f80f207103081600a004101c00d4050014), (912,0x4a01f00d606702d81680ae05602a815007903a01b80d006102f816007803801a80a4018004), (959,0xff07c03c01de08003c81d80e206802c0140070030), (971,0x2500d405b02b015008502a00e006a029), (1082,0x16008003fc1fa0f106b832417c0b005102000fc07003081600a0020), (1091,0xb004b02500ff07e83c41ac0c906082f816c0ac04f826410a08003c81c00d206102c01540a004802080e006a029), (1094,0xb083380dc05e02b814009e007), (1106,0x16009603f41e20ed07002b010006102f01600aa05001e00d4060029), (1119,0x12c067033015806c02700f006a029), (1127,0x1fe0fd07c03581920c105f02d815809904001f80f207003081600a805001c00d4052018), (1163,0x2500fd07883b01b80d0064830415008503401840ba05501c00d4052008), (1312,0xb004b02500ff07e83e81f00f107003581a80c906082f816c0ac054027c10a08003f01e40d006102c01540a003c01c00d4060029), (1405,0x3b01b60d0066832410a04c), (1464,0x3f41e20db066832410a04c), (1466,0x9403e01c00d406602d815c0ac054021410007903401840b005001c00d4060029), (1547,0x2f010007f83f41f00f106b032417c0b605802b014409904001f80f207003081600aa05002080e006a029), (1579,0x16009604a01fe0fd07d03e01e20e006d83501920c105f02f416c0a8044021410007e03c81a00c205802800e006a029), (1596,0x17808003fc1f40de06b82f810007e03c81a00b0038), (1634,0x4001fa0fa06e02f00f806d), (1651,0x1ac0cc03081740ac055), (1660,0x4a01ac0b605702b015005601c00d4052008), (1688,0x10007f83841b80d0064828013e099), (1692,0x10007f83e81dc0be03f01e40ee057), (1708,0xfd076034019a0c904281840ba04c), (1729,0x7f83f41f60f106482c0144070), (1734,0x3fc1fa0f107403841ac0c906082641100850380184090041), (1741,0x58025010007e83e81f00f107003041780a804282000f206803081600aa05002080e006a029), (1742,0x10007f83e81ec0e106e82f80fc061), (1743,0x4001fe0fd07d03e01e20ec07083501920be05e02d016007e03e01d00e0061)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27f003d81fb41502034f00dc81224070a006103ec808f40b0e079b02438122c05ba052703ce8140c0712035901cb82f6c0a5e048d02bf8159417a205370242815ec0ada053301ae815140a56035b06aa814f40a9a027902c1815041022054302ac8163c0ade0ca302ae8009c0706025d00318096410f60e41023d8065c15da088b022f8332c084a04b5075f4009e0f3a07ed03fe809fc1502034f003d806e4090a048903d08360c070a006103ec8328c0aba023d02c381e6c090e048b016e8149c0a06038901ac80e5c17b6052f0246815fc0aca0bd1029b815ec0ada053301ae815140a56035b06aa814f40a9a027902c18150410220543053181e7c0dd2055902c7815bc1936019705768138408be049d066581df4084a040d00db810c41a6204fb025a8096404ba0269013583b340e3207150013829c4072a03bd012f822fc0262086e8013c009c0c86064d069583e1c0292001907454009e17a2001700fc807ac1f0a003f032c8009c1f89042582b8815840fb2054b02ca8164c0ad2050302cd81e7c0f3a07a102cb8311c0af20425027682124109a084b02c6813ec0a76056703f1811140fce051d02ba8321c0f4a07a30291814640a1d04e183ce81e6c0f3e0c9b03fe81fb40a06038901ad80d6406ba0a8101a783554102206e903d08129419c20a61023a813940efa0d3102708018c1d9a0719038a81c7c1f0504e1864d808f402e60d6d01388343c04b10061811e81ff40fda0503013f80e2406b20a8101a78122c17a2079d03d080e5c17b6048d024480d6c06ba0d55040881e7c11d608f306688357c190e0709027081b8c0dc206e501c1827fc04ba01c700318026c04b2087b06878390408f6001700cb8222c00c20099022f81d9419960f7b025a8266409f606d9021c8276c174a01be8270c08f40f36079f03ce81ba40f420c9b06d583e1c032e001707c0817740bee0da080dcc1ff40a06027f01c480d6c06b2035d03d08360c1022079b03cf81e7410e604a7027c813f408b20a61023b8335c1ae604b501c2808f404b2025d012f809bc04e208bf02708326c02e6019706b6806e408620d6b0321413860a0606fb04ad83c74116e064280b9c326c032e0d6d06d18194200f707fd03f68140c0712035901ae82a04069e0d5503d08360c10220a6500ee8078411fe0b9906708335418060a61027281384090e048b024681df417a2038500b9834c400f606fb043d8054c00c609610431833e212c306fb033b8304c0c99087b845f821bc10c6018f045b8190c12c206748437c194412c206b28431c1c34020a087a82e3c1e6c0e1207a7043780eec0ca2013180838328200f707d903f68140c07120359054080d3c17a2077d01ad80d7414c6079b03cf81e740dd207a1064d83644032e0f6506648368c02620153003a801ec0e2205c7033b8186c0bd20603033181a5c0c9a0863001182b6a0b8f01ab00df8051c0e360107009380aee072a03ba803dc1cd40efa07ed01cb8298c0f36079f03ce81e84190e02a103d380aec077604ef0650812ac020e0327003d819da02e707ed028180e2406b20a8101a782f4406ba0a6303cd81e7c0f3a07a104798321c0e1207a701dd83284155e086f00988018c0b8e050301c480d640f36079f03ce81ba41936019700b983d9211e7079b03ce823ca02e7079d03cd81e7c193607a1038481e9c024e012901dd81d9c0e060ca104fd8041c0c36060304de827f4134a0cb900b94368e193608bf06b6806ac0bba05f700df836861b4609fa86c8c0724117e01d5064d8065c1ada0f650320834d40356070f06a9c044c0291038583cd835840cf206c5035d81bec067700290556401fe00aa081103fe805e40fda0f610531840240f3e079d03d0801fc06d60887002e80e140676040906bf81e8c0f560c870541835720677038503a580dac0fda07fd044382f3c06de036d01b3820440a06079f03ce81e8406760cbb0643835740912097905cb82e6408ee0e0f03c481bec04e201fb047e8344e081a0f5c865dc1e6c0f3e079d03d081e8c0f620dfb0749836aa110f081105e9835741585005d81b580db406ce081103cf81e74179e005d03a78119408c60b9504948344c04e2071f037d8221a172b046501b780dac0f4207fd06c1820440a06079f03ce835840cf20665037d800a4172a025d0039823e415fa048d02538337c1c9a07b1060bc3574190d074f81b5820440ffa0a6303cf81e740f420cd505b4835740e0307a706434017606d60bcf06aa80dbc06da0367040881ff40f3e079d019d808f400ba025d012f8098c04e2070103a78118c119f0d1301c181c7c110f0c31044f833441ee20b7100fd41d3e0ffa036b01b780cec047a0d55002e8097404be0263038082f3c102207ed02818298c0f36079f03ce81e84094a0ce1066a8300c14c2082706ae8321c0e1207a701db80eec081a0ca10557821bc06ba088101a782dd20e03036b05e78355406da0367040881ff40fda0503053181e6c0f3e079d03d08299403ba01e1047f82e6419c20cd5060182984090e077d06ae8321c0e1207a703d880eec1942076905578005c10de08d7069f80d740e02074f044080d3c06ae05c7837d81bdc180d035783cd81e7c0f3a06e903d08218c193609fb068e83dda00bb023d01b582f3c102207fd02818298c0f36079f03ce81ba40f420929012d8299403ba01e1047f82e641d0a0d0f06708335418060a6102438005c0efa0d5d07208321c032e07a701db80eec081a0ca1002e82364030206bd008483d9200bb0ca103838074c039201cd0094801741a7e070303a781e4c1976086301a5c04240d79033b86b080cec067f02650449401fe201207a1002a81ff41b06081100bc81fb40a060f61003f80cfc0e96075b02e380d5c06b2047907b482384071a0463014181e240696023d012e809c41b3605d106cf4171e0f4207fd06c18140c087a083b043a813ec08ca03b58138823e206af033f003f840240f42005503fe8360c02f207ed028183d8414c608cf011e8305c04ba025f01388221c06ad) (ReplayFast.packedGroup 3 0x6e60f4e07b101dd8328400eb007500dbc043406950075855781da4179e079b03cf81e740dd20c9b06d58065c1eca0107030d817a40c06066301ab8008c00ea0ba08013c01fc04fe100903d0801540ffa0d830408805e40fda050307b08147c07120027068281214090e006101d28359409620f890445401861a0a07a1021e8378c1075002783fe81fb40a06027f01c480d6406ba0a8101a780e5c1aaa027903d08360c1022079d0374801ec0372048b02448123417b60385011e80184004e047706af8300c0fce045f027d8332c109204b502768096411be041b012e809c41d9a0719038f81c84037d002783d081ff41b06))
def a6 : List (Nat × Nat) := [(19,0x1fe0fd07c03241820be05b02640fc07903801840b005001c00d4052018), (46,0x7f83f41f00f106a03241820bf05b02b013208504001f80f207003081600a004802000e006a029), (48,0x2000ff07d03c41ae0c906082f813e09904281f8090018), (58,0x35819c0cc06382e816c0ae056027813808503901b80d806603201840aa05002380f806a029), (61,0x1fe0fd07883581a80c906082f816c09904281e40e006903081600a004802000e006a029), (63,0x1fe0fd07c03241820b604c82000fc07903801840b005001c00d4052018), (152,0x3981ac0ce06382180ae04f), (185,0x16009603801ac0ce06602b014409c049022810c06c03081600aa05001e00d4052006), (219,0xd6067031c08e007), (220,0x7403981ac0d006703301920ba05b02b815809e046822010c08503901b80d806603201840aa05002400f806a029), (349,0x7403401920c60440214090045), (413,0x35810c07903081600ae04f01b80a4010007), (415,0x2f20d606a02d815c07902a00f8070007), (421,0x1ac0ce063815808e007), (450,0x1ac0d406702d810a07903081600a8029), (474,0x16107f83dc1ae08003c81a00b0038), (739,0x2580e807303581a00ce06482b011a08804281b009e04801e00d4060029), (896,0x1a00c506082c01440990490238114085), (935,0x7f83f41e20e806b83241820bf04c82140e0048), (1073,0xa703380dc06102b814009e007), (1079,0x2580d606602b00d805601e00d4060029), (1091,0x3fc1fa0f106482fc1600ae056828010a070), (1127,0xb004a01fe0fd07c03c41a80d0064830417e0ba05b02b81580a804f026412408a04282000f206803081600aa05001c00d4060029), (1145,0xce057027811e085), (1200,0x2500ce05b02b015004e01c00d4052007), (1482,0xff07e83c41d20d706a03241820bf05b026410a08003f01e40e005802a00e0060029), (1547,0x6803381820bf05802b81440990490230114085), (1629,0x3581740b805b028013c099046822010a018), (1673,0x8003f41c20de06803241740a004f026412408a), (1705,0x14e06701b80d605e028013c09a00e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b503d18321a03f70353053181e7c0f3a07a10475823cc19a204390643806f4039205c7045f4009e1b06081104398129c09fa045f06c44008e00aa081103fe805e40fda050307b08298c2012079f03ce81e840046027b03ae80794004e036b01ab8102403d6038106438357407360bed0541810ec188a0d1f025181eac071e04ff06bf812c411f2037f07f18097409d6038302ec807ec0f5a05b905b340e06081207ed053181e9c0f4607b101de80acc07f60cde81abc009c06da002300f2809ec00aa01790281840240f3e079d03c48097404e2035703a5816b4070205cf04a9830c416d60d9a81abc05e4004601e5013d81e2404e2025d001380dac06da036703ae80154102207ed080481e7c0f3a0d5501ab80d6416b6034f06bc80a0c0706071f011e830c4113e0cd1058583dbc1ac5035787b08402402f2005500118009c06ae01e5013d81e2404be036b01b681d74102207fd03f68140c14c6079f03ce81e84084a0d5d022280d3c08c60881025480d7406b608eb06b98298408ee04cd027281ce41aee086f041e8002c19ae02b5042781eac082203d501dd411160f120271012e80dac06da0367040881e7c0f3a08cf0141410960f12025d01b580db406ce081103fe81fb40f3e079d03d08357c190e07b1065d8227c069e0cd105ba40d5e03ca027b03c48097406d6036d01b381d74102207fd03f68298c0f3e079d03d08122409420d5d06af82b0c190e07a7065d80edc069e040d05ba4009e00460055040881ff402f2050307b08298c201207a1001380c26081201eb0682813041a3e04a901dc80a8607420cd680f5c20440ffa0a6303cf81e740f42048b02448128410760b69047981c0200ff050303d0834141b0e0d1f041d4009e03ca075d013d820440ffa07ed028181e6c0f3e079d03c48097404e2002703d980d64071205ad02ea8173c0b7e095306bc8314419b6023d037d8237c11820c9a8013c079404f607890138809740eba081100f581224004e074b02d68254c186208fd003f80e0c155500278244820440ffa07ed02818298c0f4203890013835cc11da07b9027c8347c054101eb80f2809ec0f120271012e81d74070a007f00f5816b40b9e0383066d807ec08ee0e6e80f5c0e14047a0789013880974102207fd03f68140c14c6079d037481e841aaa0397054080e24004e034f01ae80d6c1d4e0383038c81c7c03d6044505558123417b6072080f5c1fb40a0601bd00e18237c1a61007f80f2809ec0f12027103ae81ff40a06079f03ce8122c00fe074b02e7816ec037a0c3102e6813e409ee04c105b58174c097e07b7041f80c6a00ff048b03c4809c404be025d040881ff40fda0503053181e841502038901a780d74004e093303d3801fc1a3e04f902188290200ff035d03c4809c404be025d040881ff40a060a6301db812a4081a04cd05204009e0ffa07ed028180e2406b60a8101a780e5c04e2025f012e820440f3e079d05b5823ac19a20c568011c150400aa07fd00bc815a40fda050302a1840240f3607a107b08163c0ade058306c1801fc04f2027f02a683554072e053d001380dac110e002303a78118c08b200b5016e8148c0a4e0075009fc122402330e4d04bc401d608c6052b0232815ec08be0409029980dac0a6e036d02ca8164c102207fd02818166c0fda0a6303cf81e740f42055902cb8147c188e056506ae8357c190e056103d381e8c0f62055301de814641afe02b3044f80e8c07ea037f014b80ffc07ee03fb0668815540ace0547028d815ac0aee058d066f815e4091a0bdb024e8332c0afe052f02758139c047e084d046f8205c0b0e053b02b8815740a190023880481fb400aa07fd001380dac110e0bcf01b7801fc04fe039706aa81e841b060179028183d8414c6079f03ce81ba403720075024482c1c12f20b97022c8298408ee0cd700f5808f4016a002301c180974025e0259068783904096a070700cb813fc024e043701ca83af4113d0023880481e8400aa007f013f835540fda07fd001380dac110e0075058381224172e00b500bc80dbc03d6023d0281825e408ee0a6107b080e5c03720bcf01b68204414c6079b03cf81e740dd20c9b00cb8008c0f620285014080e54076602b30005819ec0ca20f7d0383825b411d100b5800d82baa0047079d03cd81e7c1936036b05e780dbc06da0503037481e84113e0dab039c83344086e0d7701268096404ba02610132809a404e20ea7054a802d40e320715038f81cac025201bf038181dac078e013f04fd828f413fa011906cb8008c16f501eb86b081e5c01760892803ac3d8420120179002a81fb40ffa007f013f80e5c004e01b902bd815b406d60887029980dbc0a920bcf029b80db41aaa053d02a6809e40b2a07a106c18164c0b0605410408815a40a06059b02a18298c0f36079f03ce815640b2e058f028f8311c0ade056506ae80e141abe0c87011e815840e1207a503d381e8c0f620cbb02c38148c0aa60519044f80d3c06fe0cd102958151c0af2010b028e80acc00ea058104398129c08b203af02378335c05ba055701848149c0a5e01eb01c18097404b20e41025a8065c0b1a0d7702b8810e41036081902ba8157415c901eb811e81e6c0f3e079d03d08326c1b56019700f58323c0c3e05ed030383a4203d70bcf03f68092404b2025d076681c7c1f020f7f0474401d60a8e052b02a9808f40b0e056102b2815ec0ada053302a4814dc0a7a059503d08360c0b26058302a08166c0a86079b03ce815640b1e0c4702b78121c091a04f3027882f6c00ea02dd02bf815dc0b1a052f022f81274075e05270665813ac09ce0d4f02ab8212c11be0817029d8159c0ae2055d02834042e001605d6803ac1234090e081103cd81e84094a0ce101dd8298408ea077d0650806dc155e0017011e82f3c0f36079f03ce81ba41936019707ba801d40eea010b07b9406e60fda07fd01b58221c06de036d04088140c14c6079b03cf81e740f420a6500ee8078411fe0b9906708335418060a610243812340efa0d5d01c2806e4190d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43907ed825a203f707a1028181ff406d2002702458122411e60d5f02438360c12d6034703f6830e40196075b03a583884102204a5067082984096601fb027d40d5e0f42050303fe80da4004e048902458121c1b06096b01a381fb4187200cb03ad809fc0e960e210531829e41022079f03ce8299411fe0ce1060182984096604fb00fd80a340fce) (ReplayFast.packedGroup 1 0x1fb86c180d1c0fda0c3901a9825ac04fe074b040881e7c0f3a08eb0668807ec08be049d0663813ec102a))))
def a7 : List (Nat × Nat) := [(17,0x7f83f41f00c906082d813207e03c81840b005001c00d4052018), (19,0x8003fc1fa0f1077032417c0b705802880fc070), (58,0x7e03e01d80ea07003701b60da06983480ff07e83e81e20e906b83381920c105f82e815809904281f80f8079030812006a018), (63,0x1fe0fd07883b81ae0c906082f817a09904281f8090018), (90,0x7482d01580a8052828806a029), (133,0x1ac0c105d02e416c09e04e025c10a018), (140,0x8003fc1fa0fa07883b81ae0cf05802880fc070), (159,0x4001fe0fd07d03c41ae0cf05802880fc070), (220,0xff07e83c41ac0d4064830417e0ba05b026410a07903801a40c2058028012006a029), (245,0x3fc1e20ef06b832418209904281c4090018), (253,0x8003fc1fa0f807883bc1d40d6064830417c0b7058028813c09904281f80f207003401840b005002400e006a029), (336,0x7e83c81e20ed06b832418e0a2), (388,0x2000ff07e83c41ae0d0064830417c0b0051026411008503f01c4090018), (427,0x3fc1fa0f1064830416e09904281f80f207003481840b005002400d4052018), (448,0x1fe0fd077035c1a00c906082fc13208d04281f8090018)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc07032f8097400e6009b038582f7400da006f06908026417fa0b1d002380284014606df050e809640f0601e107ea40c260bfe06e902f282e6c0052079d03cf82e4413fa0b1903fe808f40fda05030184811940712074b03ad823d412060cd506018250c0d4a06a30324811be0e1a0d7c8232c140c1a0a07fd06c3813341be607c1025340c26005207fd011e81fb40a06048b02468197c0ea2070b047a8240c180606a300cb80c241aaa038901ae80d640c9200170603801cc0136025d07c7801b2088b00a3012d40c260cbe070b03a8800a40e960eb706028072c0c920b59062840b7600ea005507b0819cc02f206a7011e817fc201206e902f282e6c0fda0503053181e6c0f4206ad013d801840c62034f03fd835fc0f520b2d017c82c14006a0839012a80b5c04e6036b062a80e340ebe0ef105c1401860d5a01e5012a8097404e60060803ac01541ec2067300bc81a9c047a05ff080481ba40bca0b9b03cf82e4413fa07ed03ce81aa40492007503fe80c2416320029016e809ec0eba01e5012d8409406db025d01a7816b418120b5b032440c260ffa067302ff81ba40bca0b9b03f6818c4069e0e1903fe81aa4049205ff03748179417360503047180e3404fe0d85012d811bc0d4902dd8354809240bfe06e902f282e6c0f3e0b9104fe81e6c0f3a0b19001482ab40d4a0809024482f4c17320649012c8097418110075802a83d840ce606a90124805e40d4e023d02ff840240dd205e505cd81fb40d5a027b012d8099c04ba026f0139822dc00c2063101a781fec1c3207fb0352819cc0a06038d05408032c06b20d7303a58388c01da00d5032f82adc092a0da7018d813e4059a0dfc8030c1ab40bfe06e902f282e6c0f3e0b9104fe81e741632002903ae8079400860b25010f83024003607fb053083cb40c91005580bc81fb40a060f610531840240f3e079d03d0801540ffa081100118018406d2036b01b780c2408120075013d807ac07020c8706ae80e6c17da0a83021d8311408ca0d1f03d5813fc1be2062b031480acc097608f9001880a5c11ed007581b580da4102207fd02b481fb40a06079f03ce81e841ec2058306c18221c0e9e046306f8818ac0c6e06290018808f40e160075025380e041c9a0c16803ac0da40f42036b03cd8118c08b202dd029382f4408ca0f61053181fb408120a99029e8150406de0367040881ff40a86079f03ce8163c0ade048902468357400da0c87013081e9404aa0523013c809fc0a9a00748184c018406d6036901b68008c00aa081103fe805e40a06100907b080c240872027b0222812a408f20daf0220837d417c5044181b4818e41c7a0df1031b80fe4084b023d04a340c2606d204650231818e41c7a0df1031b80fe4047a018f81328096200c30023002a820440ffa017903f68140c1ec20a63080481e7c0f3a07a10030825ac068e0a79013f8063c061204250146823b4056a07a303d48321c165207e7031c818dc0c6a04f70125808f412b20a5a8212c25ac0ebe034703fe81fb41872035b04088140c0f3e079d03d082dac084a04fd053280e1e096604b701abc335c09510309840881ff40fda0a6303cd81e7c0f3a07a102458122406ae07a703d58321c056a021983ef823ca031f034703fe81fb41872035b01a9825ac04fe0f610531829e40a06100903d08009c0912048d00c780a34056a07a90594818e41be2063504318075414b5018f813f820440f3e079d021c81f7408ca0463024e833440c6e0cdb05774018600aa081103fe8140c1ec20a63080481e8400c20309001180154102207fd028183d8414c6100903cf81e740f42021900c7812240f72044106c08321c09f204f7071e81e9c09820d1f01dd80e74097d018f810c8018404f60023002a805e41ec20a6308048063c0b9e04b501c38119408c60d37031c818d404e20a5a81c3c20440ffa07ed0281812a408ee045f01c380d3c071904b582e7809ec14c6079b025080d5c0f5a038f022f81216069e0b2a810cc018404f60023002a81ff402f207ed0281840240f3e079d02228086408f6038901c681d2c069e0e3d031b808f404b602710618823f41e05047b828181e7c0f3a035b06b983c0a04330445013d8008c00aa0f61053184024031e075f02e78086408ca0463069b818e41be2062b0237818d204330023002a820440ffa017903f68140c1ec20a630804812a408ee045f01a782cac17c607a906fd4063e04f607fd028181e8411aa0d4d074c8063c0c720635010c8239408df026f045b4111604f60023002a805e41ec20a6308048122c0912048d04798063c1b020d5f02e78117a00c30055040881ff40fda050307b08298c2012079f03ce81e841b06044502048341400c2048b0244823cc190e07a703d18169407790445801180154102207fd00bc81fb40a060f61053184024088a04a50439833541806043902468063c04fe038701c680d3c1b1a045e81c3c09fc102207ed028180e1c09ca0d31022f83604165607df06154117e0c72062b031b818d40c66023d00cb83d2a031f07fd028181e8411aa0d4d074c818e40c6a086300c7822da088b07a103fe8360c0a0604650231818e41c7a0df10315818dc047a02590137809c4116e0635075581224032e04f906b9810bc18a20388821cc20440ffa0a6303cd81e7c0f3a07a10670821cc19aa08270245823cc1b020c87031c837c40f4e0c7f00fdc328407750023802a820440ffa07ed028183d8414c6100903cd81e7c0f3a07a10011825ac068e0a7901b4830e40eb601fb00f281094051a08ed015a81e8c0f560c8703f380d5c09f20d1f0266812a206af081102438128406ad042581a381ff40fda0c3901ad825ac04fe036904088140c14c6079b03cf81e740f4208eb05b5822140662048702458128411e60c8703d380d5e077605c90650407ee0046036907b08298c14f20347002a820440ffa07ed0281840240f3e079d03d08360c004e048501ab807ec051a02b503d18321c0fce04fb02598356c198d01fb83d08140c0ffa036900138121403f5) (ReplayFast.packedGroup 2 0x7fd003a801541ec2067300bc81a9c047a05ff080481ba40bca0b9b03f68140c14c6004701a7835fc11c6038d014580d641b0a0465032481a940916048d000b81c340cbe0f97004e83ada008f05ff0374817941736002903ce81e7c172209fd058c81ff4047a07ed028181e6c0612027f06aa80e5c0712035d01ac811940c92048b024681d54002e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x903066a8300c0d4a06a300cb8027404ba012f00e3801cc04b6006d025d8123419be0913058a830c411b20a61038d82192013b07fd00208301c0036094f03244011e05ba) (ReplayFast.packedGroup 0 0x143070b03a880dbc0f3a079f05c8827f4163207fd011e8140c11ea))))
def a8 : List (Nat × Nat) := [(17,0x3fc1fa0f8064830413207e03c81840b005001c00d4052018), (35,0xff07e83e01820be05b02640fc07903801840b005001c00d4052018), (42,0x1fe0fd07c032418209903f01e40c205802800e006a018), (48,0x7e83e01e00c8060821410007903a01600a004801c00dc06a029), (58,0x3fc1fa0f806b030416c09903f01e40c205802800e006a018), (78,0x9404001fa0f107403201820a8038012007003501800a404c008), (80,0xff07e83e01e20d7064030417e0ae054026410a08003f01e40e006102c01540a004801c00d405e0290130048014007), (199,0x9b83e00f207603a01a00b0038), (253,0x3a01cc0d606803381920c40440218090046), (268,0xce057025c11e085), (366,0x3fc1fa0f8078030416c09903f01e40c205802800e006a018), (427,0x2000fd07903c41dc0e807303401600a2), (438,0xbc83f41e20c806082a414009903881a009003801a80a404c008), (451,0x4001fe0fd07b83c41dc0e806802dc1600a2), (530,0x13707c02000f207602c0154070035), (540,0xff07e83c41d00d6064830413c09904281c0090028), (544,0x1fe0f806b03501820bf054021410007902c00e006a028), (546,0x2f00f804001e40e805801f80e006e033), (559,0x3e01c00d606a03381980b605402000f206102c00e006a028), (562,0x7f83f41e20ee06b830417c0bd04c82140fc070), (567,0x54014009e04d01c00d405a0290130080010007), (573,0x1fe0fd077033c1820be05e827810a07e), (578,0x3a01820a90520264110028)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x50303cd81e7c081a080f00bc821f408a2059f077a4014e201205030004801540eba01e503f683d8414c6009d00fc8314c0812067d0363806d415320029054b808f40df6025d00398026c044e08f5012c809f4025e07bf03fc81fd40ca60669000b81c2c081e02250037801b400a608cc8207c08140573020907e781afa025f04bb028181fb418a601b503ae82a5c00e6002902048298c025e065303d980d641dbe0389033480dbc0e16006d04a4808240d7e0cdf0541810ec0e660285015c81eb409fe04cb0185404be0976050303f68314c036a075d054b8089c01360063009781bec00520409053181e6c0dd20017022581134081e038f03da82aec077a071101d080e8c08d60a1d0418802a405020465814580252081f0409028181fb418a6075d053181ad403ea040f011281afc1506043b024b81e9c0f56039506bb82b540e66035b00d180ae2089b080b040381ad4081e06be8225c140c0fda0c5303d082fb40d7e040f035a8202c1925040f83ae81c1c03ea0ff10112809de040a066880fcc40240012009d0281801540eba01e503f683d8414c6079b03cf81e7403f202dd013e809dc06ce040d04078113c08a20b230590810c4098a0abf03d58223c06db000b014c8003c0cf50367833e81b1c0d9a0ea9077e40b760df6075d00f281e24028a025d010f82a5c1e3e08fa813cc006c1e5901f988048140c0012005500f281fb41ec20a6303cd81e7c0f3a01f9013e809dc036a040d040782ae4089e0179044881144193607f9059182c84086204c5055f81eac04f2088f00058194205b7046b041682af204f3075d03d580e54111e0ad50005804bc0f1501b58310806d203f310090004802741ac2023d0281801540eba01e503f683d8414c6079b03cf81e7404aa0145012e83bc4043e0a950530806d4081a080f055c8113c1532045104c08326c083a0b2305908227c03e204c5027e813ac10920cf5040f812ba036b079b03cf81e740bde0609059882a9202f307ed03cf81e74081a080f0789402760a06005503ae807940fda0f61053181e6c0f3e079d037480a241c16039107a38102c056605ef0304818840cfa0a770598827f415e20b190007800a4152e025d005d802741b720a8305b581afc0e1a0a1d01d1824ec077a0b8d0418811ac106608350067c337c1a09009d87a3819f40f3a05ef0374818240f3e06210598827f415e2000f020580e441c16028903f68298c0d9a0249012c8095c047a023f043f8393c186e100f080b801d60f9a0c8a802ac1fb40f3606d106ca819fc081a080f062981bec00520b41022881b3c0d8201b50082800340e1a0a268004c140c201207a107b0805e400aa06a7011e8002406d2007504b581d2c04fe00cf03188027414ca0d25012a809c403f205cf0250806f4163604f880fcc0da4068e07ed03fe830e41b0a06a504b58140c14c601f90354837dc08ca07c1070e407e60bfe06e902f282e6c0e1a074b05b9806ac0ba20ec106358065c0d4500cf802a83d840012034703f6838840c92007504b581d5c04fe074b03fe830e406d201790353808f40bfe10090374817941736079f05c8827f40a060a6303ce82c64002e00cf02d6836140b5606a506a581c3405160f970131828b4125207070532805c6180606a28067c25ac04fe034703f6838840c92023d007d80794047a034703f6838840c92096b013f803ec1206074b03fe8140c14c600cf066a8300c0d5206a5035183cac0e1a019700a8c2e2418a100fb856280952019f090305ff833541806094b035281a8c0cbe070d06f3401d600aa0f61000480d1c0fda0e210324805e40d4e023d0281840240d5a027b03ac801d40c6207fb059e830e40e96035b004e82c1404aa0271013983bc4019e04b9070b4033e0d5a027b012a809c4068e07ed03fd830e406b60503059e81d2c1c42064903ac80da40d4e0a6303cf81e740d520adf0530807d40dba06a30146833f40f6a0867015a8103c0f56044d01e4402760c6207fb01b480d1c0fda0503053181e84165a02f303d480b0405a2086d015a8352c198203370225813ea00eb0e21032481ab40eb2027b01b481a9c047a05ff0374817941736079f05c8827f40a06079d058c8005c03ca0255012e809cc12b60bf3077881fec167a065f0543830e40f6e0d87046e400261ec20179002a81a9c047a05ff080481ba40bca0b9b03cf82e4413fa07ed03ce819cc00ea02dd004e82c6400520009013d81d7403ca025501b6823d2013b07fd02ff81ba40bca0b9b03f68140c14c6079f03ce818c4069e0e1b06bf837cc050a0df505b58122c008f036b06824002605ba0075002a83d840ce601790353808f40bfe10090374817941736079f05c8827f40fda0503053181e740f420b1900148011c06d6065f03a880024069e0d7f03d181ea4050a009d066f812ec1aca0b1504808028404b2025d042f402860ffa0b6703244027606d607fd03cd81e7c0f3a07a1024482e4c1aba0861024f8321a001305ff0374817941736036b032f81c2c0ea2036f01b3819cc0052079d03cf82e4413fa0b1903fe81a9c047a09ff03498185c0fda0503053181e6c0f4202db0050809e404fe0d55004e805c404ba012f0039801b416f6048d0004809640976024301238337c0e6607d503d880a1406b602b907a08237c084606a300a880b2405020831000d802d408d2047905e98355c104e0825041b81a941aba0ca3058e812bc140206df05018260c1faa098b007d8262416fe0a3904c3807e4130a00cf038d81d0c1a36030988038312a037f0b0d065b4033e038e0a050463806fc140e012100d8806a402860a0905078290c141a00cf050540b2601fa025384178327a02a306a303ce817940bfe079f05c8827f4163207a1043982c5412860a61023a81924002e070701648342c01fa0b8c8004c054401760673001481a4c0c2e05e502ff8240c03ba01e1012983354180609430058802dc0d4a06a3032481bd400120079003b82ff41b6d009d85928240c013900a182ff81ba40bca0b9b01b5802840cbd) (ReplayFast.packedGroup 3 0x469853181e6c0f3e079d00da83584081a080f055c8113c10fa086d02288326c083a028d03d582c8c16d60ee9055f807c41dd5044d8531829e40fda079b0368836540d9e040d040782d0410da06c10225c1eac044b010500fcc0edc017703bd041b8328200a7000903f68140c1ec20a6308048015403ca005301a7802ec18a60409033e806d4123a0029037d81b1c1df6027d053a83bac04ba0a6100bcc30241d6900bb83fd80d3c0a06005503ae807940fda009d033e81b34036a00290124800340df60179013e8227415020c5501ac80dbc0cd206530058802ec10bd017980da81bec0eba01e5012b8097404e60c09010f829841d69009d83fd80d3c0fda))
def a9 : List (Nat × Nat) := [(4,0xff07e83e018209903f01e40c205802800e006a018), (35,0x8003fc1f40ee06b830415e07e), (41,0x7f83f41f00f0064830416c09903f01e40b005001c00d4052018), (42,0x10007f83c01920c105b026410a07903801800b0029), (58,0x7403541920b104c822010a048), (78,0x1fe0fd07083581920c105b02a41320880428180052018), (80,0x7e83c41900c1052023009002c), (93,0x3a41b00d606803381920c40440218090046), (103,0x4001fe0fd07d03d81dc0d7060827010a07e), (125,0x7c02a010007903a01a00b003801a80b4052008), (151,0x1fe0fd07c03c01ae0c906082d01600a804c82140fc07703a01c40d006002a814009004001c00dc06a029), (168,0xe003c81840b8058028013408202d014808001c008), (184,0x10007e83c41d00c805801c0098048), (188,0x2500fd07603801820a904281a00c003801a80a404c008), (218,0x7002140c0006), (223,0x6c63258320090042), (252,0x1b00d606803381920c40440218090046), (274,0x6c03581a00ce064831011008602b813c090007), (297,0x1d20d4066032018a044), (315,0x1c00ae03881bc0c004f), (316,0x1fa0ec06082c015a08501a80b0052025), (348,0x1fe0e006b832411c071037818009c02f), (356,0x3a41a80cc06403140aa04d), (365,0x4001fa0fa07c03c01d20e605e02a00f8068), (366,0x1fa0f807803581a80c105b02a010a08003c81c40b005001c00d4052007), (388,0x2be83681900ba051016809004201d008803c01c), (435,0x2000f807003581a80b6054028013207903401800b004001c00d4060007), (438,0x6b02d813c097049021810a007), (519,0xff070035c19208e03881bc0c002f), (549,0xd806b034019c0c904a822010c08502b813c090007), (550,0x3fc1e00c906082dc1320850380180090018), (562,0x2680b404c825410a07401c00d4064024), (564,0x10007f83f41f00f006a03241820b805b82a014009904281e40e206803001600a004801a80a4030006)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6fb04818238419aa064903528301c0e1a00b180828287200c30f61001f817fc201206e902f282e6c001206ab03f68140c14c6079f03ce81e840d5a006101a3838841e560f27032481aa40d4e0759011e802c40ff60b3d061c809f4018a0f330351807d415be0b1f00f282cb405e607a9016082ba4059602d1015a803cc0452065f066080cdc044602090769402c6068e07ed0710819240bfe06e902f282e6c0d56079f03ce818c40df601e504ad803ec04ba027d07878096200c306ad02ff81ba40bca0b9b035581fb40a060a6303cf81e740ce600e701a781fec1e5e0f27035481a9c0492000d011e8018401da027d012d8097c04ca027300a982cb405f20b05001a802c406de038d048483ccc1f49015383af81fec069e05ff037481794173602bd01618288c0c92080d006282b9c0d4500ed83fd80d3c0fda05030758401860d5a05ff037481794173606fb00f2800a400c20259013e8097418e20c0903244039e0d5a05ff037481794173606ab03cf81e740c6201e503ae82a5c04ba00e7078d83c5c0d520be903534039e0d5a01e507fc81aac04fa0f39049481a9a007f000903f68140c1ec20a63080481e6c0f42005303fe82044007e0347053c80da41c42096b061c80d4c06b60f3b00da81b34013a046306c281afc020a00e704ba82ca405a207ad00fd4039e0d7e070d02318194c0eae0369040881ff40a0606fb000b816b4172e0d8306018129419c2048b024681ad414c204b30334825c409f6002500a9828840b520c6e804ec00fc12d6034703f6838840a0607fd061c80d4c06b60f3b032981d5c1b9606c7011e806d406d2081103d083d84099a06fb02448009c0916048d03348009407ca08f506038039c1c21003f840881ff41ec20a63001f80d3c013a049f003982ca2013b00ed06308027201db046301a7820440ffa07ed0281819f4036a06fb0014801cc10c2007f05cb82e64095205ad023c811dc1d8e0881032981ad400c700630052c0d741a59007f83cd81e841e9d007383f681ea41afe0a22801fc20440fda050307b08298c0f3e079d0257801cc1e8e040d0227831841d96093504c082d0418220b230590810c40866089f0262801fc014a03ed0076800fc1ac206c504a981aec0492000d00828062e0316018681f6c140c0baa03ed022c81284094604fd07c5813aa07db040d04088298c076e03b903d581724111e05a308094029610220a6303cd819ec0cee000b015981eac076e03bd022c804c2007f00c5000b808f40eb607ed020682a640f36079f010d8039c007e0259012e8098c11d20093004c80014014a02990447400fe0492024d035e813f40916048d07be8199c12ae003e810dc08f412520267012e8098c013500ed821881034102207fd03f68140c14c6079b007681164043607b307678243204370a6303cd81944001602b303d58027c077900ed840881ff4122a0b5901dc8121c013f0aaf06504026e0eb6001704748256c018a071f004c8027c01d9007f8206820440ffa0503053181e7c0f3a07a1053280794173203b70802813bc0f4e0ec30643401ce1ec204af03f6819f4036a009b00f281d74152e025d0039809f41dba0929036681b1c03d60db906ff401ce1ec204af004d80794036a067d03ae82a5c00e6025d03fe81fb40a0603ed01b381b1c03d6023d0494809640436024d01c080d6c19be007e81c0c0e24168e0ec8804dc06d41ec204af033e800a4102207fd03f68140c07ca009b06328018c00e6037f877083fea013707ed040883d84095e01b5033e800a407ca07a103fe8360c0a060a6303cf81e7407da0ff7036382a5c06ce023d012e801cc01360409012c83fd4049a0653000b80dfc07120b4701b7819a415fa048d027f80e0408760c1681bfc1fb41f2e0005015680acc06fe028f01d240f960df607fd02818299411c208ff05cc833541806065305308122c091a06bf035a81d54002e0c07033481c3400c6007306b6825c400da035d07a64014e001207ed028183d8414c6100903d08014c093e049d01a38372c06d20e210226813340ff60b3d061c8388c04fa00cb01a980d6c1e7606c7032980f9408ce0461022e829d4198202730778812fc09f2066906b9813861a6606be81f2c140c068e07ed03fd830e406a6035b079d83884167a0e2301b48127c0f36079d03d082cac05e607a503d480b04058602cb016880ad40cd20cc1014680cdc0e1604fd07d08082407ca0fff057b83bda099b0a63053c81fb40f36063b031c81034101e0b4104368112c0c69049d83f68140c14c6079f03ce812bc069e07fb024e8132e11aa07fb01a78127c0fda050303cd81e840da2067d043f81d7c096a0b2b017c8119c08ba0035016b80dac071a035301ac80d6c0ca604bf0139822f404aa06cd0491835fa097f06d103cf81e74043e0ab10530829fc0d6a038f040582c9c126607dc825ac1d7c0cfa07fb01a781fb40f5202bd016180ab41afe0653020581b34144600c50363809241016023d012d81ad404be10008257c127c0fda05030531818ac0c760f4702068203c18a6063705a0811440c720e3d011e818d40862043300828002c1dc602b3013781eac04b208b501db4127e0fda050303cf81e741be201b501a781fec093b040d04078113c08a20981020e811a6164608a08029c00240fda050307b08298c2012079f03ce8014c068e0dcb07108113403ca046903fd82cf41872027d01a980d6c1e7601b503638194c14ea0eeb000b8097414c20a7f00fa82fcc0d6a066901c78202c12660b270475411a6089a01e50531829e4068e07ed028181e6c0f3e079d023481224081a080f0227821f41682086d022881074051a07ab059182dac076e03bd077482afc106e05cb0650412260df6075d00f280d1c0fda0e2101b48298c14f20dcb028181e6c0f4206cd03638194c047a0017007d8256c04fa0063004d8349c1dd20add057081f3406ba0f97033484004000a0025038581ad4056a092501c780a54016a0a1d023ac0434077504698226807940fda0dcb01a38140c08d1) (ReplayFast.packedGroup 3 0xe781a783a940d4e023d0409831840ffa07ed028181e740f4205ad007380da418720b23022981394099e04a7027d812cc1bc100e782ff81ba40bca0b9b037d80d3c0d5207fd03398288c0492002900738096404ba0c090104c19240f6600a08073c1ff414ca0b99003f82182002f06ab075281a9c047a07ed04098260418c206a903fe817fc0dd205e505cd8140c14c6079b03cf81e740c6206fb007380d1c1c42096b063a830e40c920fe7006582c8c11d60017022980a3409ca02b5042c835c201cf063103fe8140c0ce6024900068039c04b2020901a9c097418c900e783188079401cd0209831881bec0a0602590565809740712095b00a9c0d640c9100e78318800a4001a))
def a10 : List (Nat × Nat) := [(11,0x7f83f41f00f1064030415009904281e40c005802400e006a018), (31,0xff07e83e01920c104c81f80f205802800e006a018), (41,0x1fe0fd07c03c01920c104c81f80f205802800e006a018), (48,0xff07e83e01e00c104c81f80f205802800e006a018), (49,0x2520fd06082f415807102680d405a029), (57,0x3401820b805b02c014a0990440214030007), (63,0x3fc1e20ef05b029c10a026), (77,0x28013409402d015008003a01a008203801b80d405a029), (78,0x7f83f41f00f1064830415009904281f80f206002c00e006a018), (79,0x3981ac0ce06382b010c02c), (82,0x2580fd06082f415807102680d405a029), (88,0x129043015c09e02600b0038010007), (115,0xff07e83e01e20e1064030415209904902140fc079030016009004101c00d4052018), (118,0x3fc1fa0c105b02a413208502000a0030007), (169,0x1fa0c806082f409002c), (197,0x9483580ec05e02c015c08c016), (260,0x7e83c41900c1052021409002c), (269,0x1f00b405402000f206802c015408203801b80d405a029), (425,0x5e415006802080dc052007), (447,0x4b825810007f83f41e20e006802c00e006002080dc06a029), (448,0x25c10007f83801820bc05802800dc06002000c0052007), (498,0xff07e83c41c00d006082a014007903801a40c003801a80a404c007), (564,0x4001fe0fd070837c1b40d006082e01600a004e0248114060), (570,0xe8068032418808802b812008e007), (590,0x1fe0fd07c03c01920c105b026410a07903001600a004801c00d4050018), (599,0xff07e83e01920c105b02a013208503c81800b004801c00d4050018), (602,0x7c03801920c105b02a414a099044021410007903881800b004101c00d4030007), (607,0x17007e83c01c00c906082e815e09c0440214100068030014006002d), (613,0x7f83f41f00f007003241820b6054826411008503c81800b005001c00d4050018), (624,0x2e00f0070033810007103401800a002f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39301d980ea413460cc704d483244135a03ed84f9826da065701b5037d81b4403ca07cb03e081f341b9606c7011e824a411ea02730017800941de2089b0334401861ec21009000b800fc179a0a6303cf81e740f420061037181b840dce06e5037d827fc0656074b013f80fb419ca0ce30628806f40ede048901b4812cc06ba04e504948095c04aa0237011d83c341de2091f011081e14073606c507ea8297416e606df010683f0c1939039b813f8095c097a092903a58338c030a040901498340c080604a901cd81aea09cb027f03a581b840dc60267012e82db401d2086b01bc81cfc018200c70266c291401c904b3880483d8414c6001705e6800fc00c206e7037281bec0f3e06e303ce81b8413fe032b01f6809fc0e960ce502448338c0f96080b04038372c094a04b906818129c095204ad8133809cc1f9104a9813f81d2c179a0255078683bc404420bc301ba835ba094f027f04f64129604fe074b02508336c09470f6b0359412860d8a048b85b981aea0913027f03d082e3c0caa06df03d983f0c090e0ac9049482b640d9103ed8195809fc0e96100903cf83d84002e003f003081b8c0f3a06e104ff81bec0dca06e705e68298c0f4201e500ee8078403ce0b8f036f80fb4191606c9011e8121c17de0489025e8021c0d9e040905f682da4077206c101c780e540746070d035b8065c037608a900e88075c03aa000305b6803a416fe00af006081e541cce0c228043c1fa40fd60a63064581b24047a027f03d082f340dce06e503cf81b8c0f3a06e104ff82e3c0dbe048705f7812f40e960fc3023c81bec0dd2020f02458021c03a2049f8628806f41536076f00cd806b4189d0087832a81f240f7a074b013f82f340f4206e5037381e7c0dc6079d0370827fc171e06df07e1811e414c60c8b0364808f40df606e905b6803a406f200cb024f8010400360087045c81adc032e08a901ca80edc054e0280824fc00bc004a048d8560812540cd5048b813f81d2c12de052100e880dd4092a08fd05e141226201207a1000b82f341ec2003f003081b9c0dca079f037181e740dc209ff019580794171e06df024381d2c04fe0fc3023c81bec03ba01e100f380fb408a60409022d81b3a090f027f03a58099c04e20fc0823cc1bec0f6607b5032a81adc180e047783788391208b70a63064581b24047a027f05f7812f4179a07a1037281b9c0f3e06e303ce81b8413fe0b8f036f83f0c0e9606fb03748083c08b60c51047e8237c032e0e5f035b80e3c090203bb01e68195407a605210231c0dd41785045b8364808f4171e06df013f81d2c0df606e503738074403ae0b6d04b7803a40caa00c10063811640cd60025006d8010419a6008700c882a8208b307f1057f4114e14c60c9904364083e04fe0b3703a581b940dce06e1036081c3416e601ab00828074403aa0a2b00a38053416da096f007481e3c018200c7010782592089b023d013f81d2c0dca06e701248003404b60267013782db401d20baf00f9810ee01ae0cea81f6c2e3c0dbe027f03a581e7c0dc6079d0370827fc0dca06e7053181e840f96080b04038372c0d6e06c103648065c0e1a023d00dd8074403ae027100ea828ac16da00e90382803041cce020f03678102410da07ab0145830d402d2010904694083e171e06df036081b9c0dca0e670386809fc020a0863059b831cc029a0cd300898036c14ba066b024c8083a06570f6108048005c007e0061037d82f340f3e079d05ec81a3c03ca032b01ae81a24047a092906e4823d401f6025d0135809c404e6065b0378800bc0dee064505648087c1de207f101ba81ecc14c2031b018581eec0f6e0c1d034380dac036601ab05e1812e40d15036b834380704029a019705f081a1206bb0a6301c88372c08160c8b01de81f0c106e0a8b056c40cae0d1e01e5037d82f340f9607c106e581a24047a092906e4809cc0cb60ef101ba8377a00c30a63037483654184e01e505d580e441b96040b03e181f2c151d003f85e68298c00c2068d0368806d40cfa087f00f281bec00520c65076e823d4044e06cd011e8087c081206c7053f80e4415b2003f054e40186179a0a6303cf81e740f420061037181b840df609ff019580dac0e96027f01b78339419c6035d0628806f40ede0369032181ecc07120391054840e36151a03bc81c4c09fc028a0679010f8336c14c20e6f033a40b160f660289020582b64055a02c501a840dbe14c601e500f38322c13d20bed05b481e9c071e035a81b5c2f3400c2032b037d8298c17b2068f03378079400520a970812823d4038e068b011e808fc08120689072780e4411be0a8301de806ec0d0e0109039281c5c1b7d032b83cf81b8c0f3a06e104ff81bec14c607a103e38202c100e032b03a5809fc06b60ce30628806f40ede035d01b4819d419b6067901c88102c007d0369813f81bec0dca06e7037081b8c00520c6507e3823d206bb027f037281b9c171e067f036f83f0c18c9035b813f81d2c0f3e06e303ce81b8413fe06fb037281b9c14c6079b03d08079403ce0b8f033f81adc0d8206df001481c341f860041000d82b640d9209e9011e8065c081201bb00e88075c04e20b6d053982fbc015a0087050d80d6602d203a301a3c0e541869032b837d82f640d1e066f00f2800a4204a08f50345808f4081206890073c0e44007d006185e68298c0f36079f03ce81ba41b2a0c27013d807941756074b014480e440816003f064580ef4106e046b0256820c415b2092503e181ecc1936091d07b783a7c19ee0ad301a8400fe051207cb05c68247406560350800bc3d8414c6100903cf81e740dd207a1028181fb40012003f0355817fc0bca0b9b003081ff410260981000b80d3c01ce034701b4830e4164608eb022980a3418ce04cf015a81edc1fbe04fb027c81ea41eae04b3025083782068f034f03558204c18c207fd02ff81ba40bca0b9b03f68140c14c6079b03cf81e740f420673051182cb405f2045b0692800d405ae007f01b583b1412fd00e787b081aac14c6079f000b8039c1d65) (ReplayFast.packedGroup 3 0x9cf040d03f781404179a079f03ce81ba417b20c27034781bec03ca04b306e48095401f6065b012e809cc0c8a07f105648087c0f660ac305dc829840f6e0a6b018582574183904b3811e80cae047e06890030c10641c9d0019800b82f341ec20a63080481e7c0f3a06e903d0800fc00c2068d02f7818240c42069d04da81b44036a087f04ff807940df6032b01ae81b1c047a09290775823d401f60267012e8098c04e60a61053f800b4005e00250329800f415920ef1048f819a4003207f101ba80c7c0616031b017f8032c06be07bd03db803a412160c1d03a081d140e720c4d06698276c0ec606d9004b82664000a099d043680a04196e))
def a11 : List (Nat × Nat) := [(11,0x7f83f41f00c104c81f80f205802800e006a018), (12,0x7f83f41f00f0070032415009903f01e40b005001c00d4052018), (31,0x1fa0f807803801920c005b02a013208503c81600a004801c00d4052018), (48,0x7e83d01c20d5064826410a054), (67,0xff07e83e01e00e807003401920c005b82a014209904281f80f207003301900c205802b814009004101c00d4052007), (115,0x1f00d806a83441920c005b02a013208804280e006a018), (263,0xafa17807f83e01e00e0067030014408c03f01e40e006603201840b00570280104070035018002000e004), (354,0xf806a83241800b605682a01400990440214070018), (405,0x3f41c20c9060026410a07903a8150080035), (419,0xf007403601920c604281c0090045), (428,0xaa03c01d00d806b835019208503a01c00b805802a812008e014), (429,0x7c03c01c00ce06603241800b6054026411808503c81a40c2058028012008203801a80c0052007), (430,0x7c03c01aa0d006482dc15009904281a0090018), (436,0x3e01e00c005401e40e2068030817c0b4058028010407003701a80c0052007), (437,0x58029c0fd07603801b60d0067030011808003081780b0055028011808000e), (439,0x1f00f007003401920c005b02a013208503c81a40c2058028012008203801a80c0052007), (452,0x2c00fd07c03c01c00d406482d815008503c81c40d006102c014008203801b00d4060029), (454,0x7c03c01d20d806803241880a805282200d0048), (461,0x17807f83f41f00f006b83501920c005b82a013207e03c81c40d006102f81600a004101c00d4052008), (502,0x6ed07503981c80e003501980c8060), (541,0x37715f414405a021010407e03d01d00dc06a022), (550,0x6ee2be83e01ac0c005101e40c205802b815408203801b80d4060007), (553,0x1d00d8068032416e0a004c8214090018), (556,0x33c1920af0568280118088), (557,0x5e01fe0fd07c03c01d00e006803241800b7054028013208c04281f80f207003301900c205802b814009004101c00d4052007), (561,0x7f83f41ec0ee06f02dc15e07e), (571,0x6002000a004d02080e006a02d0138080010007), (572,0x4a01e00c0054023410a080038014008203801a80a4040007), (579,0x37715f42f20e006002880f206102c014008404101c00d4060022), (580,0x2be83e01e00e0064830013208804281e40e006803081600a004202080e006a03001600a4044008), (581,0x2c00e006a033810006102c015c0a8020), (582,0xff078033c17c0b005302380e002e), (591,0xddc57d0b003f41e00e0064828813c09c049022810a08003c81c00c205802b81540a0041011008002400a), (592,0x2c00e006b035019c08003081600a8020), (593,0x2c00e006b03381980800308160098020), (594,0x2c00f807003581a80ce06601e40d006102c0140082035), (595,0xf8070035019c0cc03c81a00c20580280138082035), (596,0xbc03fc1fa0f807b03c01bc0d406002dc15007e03c81c40d006102c014009e04101c00d4052008), (598,0x2f20ff07e83d81e00de06002dc10007e03c81c40d00610280104070030), (601,0x1fa0e1064830013208503c81d4080035), (614,0x2f80fc05a01f80e806c02e00f007002400a), (626,0x2f20ff06002dc15007e03c81a00c205f02d010407003601a80c0052007), (627,0x3fc1fa0f807803841a00c906002a013208503c81840b005002000e006a029)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x320819ec18f403be01db031681d2c04fa079f02ed81e740bea09ff030782f3414c607a105b6803a412de00c100648031c0c4e07b3022c818a401b6011f0628806f411be076f00bec2eec1a21011f86f881c2c0c4e07b3031b818bc0bb605f503748075c1456011f031982934147e038f00c8805640203010105bf4047e046a01d7031b818f40c5e060f00cb83ec412aa0c7b039c8069c02b20b7f008f83eda028f063706f8831fc0302017d01c780e54037a063300eb8065c16fd00e5831c818b40c7a027d059b8077c03b6074b03cf8176c0f3a05f504ff818bc0c1e0df105e681e840c6a070d05b9806ac020a01d100ea808d4029a014705b6803a412de0fd101038081406f200c100638189c14a60bc300f881ecc01ca0633039a8120417c204468197c298c19160637011e818b40e96063d013e80c7c08120b6903d580e3c072a02ad031980d44032e01bb04548074412cd031f831b808f40c5a074b031e809f41be20e3d009a800f404b60635013381eec12de06270078c1fc4158500af8017818f403be01db000b818b40e96027d080481e7c0bb6079d02fa827fc0c5e060f06f882f341ec20a6303d08202c100e0633031a803c41b960637011e8065c037601d100eb809c403aa023505b6803a404b60fb3005780de4018200c7025e807c40812086d0145805b40f2a02fd80bf825da03e3063503868077c03b6062f0307818e4020a0b370431831cc1faa0207036f82f0c1986091904cc827540db209e104ec403c6100e06350405818cc0c5a074b031e809f41be20a63001e8102401ce063700cb806ec04e2062d031e809f40e96080b03198298c1be20807031a800f4081200e7031b8065c037601d100748031c0c560b6d006b808d41f660baf00ea81c3403be01db0683803c40dde0d508078c18ac0c5a063d013e8341c1be2074b0403818d4007a040903868202c0c6601df00ed822d414c6079b07228189c058a0637011e8065c04b601bb00e88074c03aa0235051582db4175e0fb30382802ac015a00d7063d8286c0352011101d180524127602150048c0e540259003d8315818e41c7a01ab0082800341299002f800b82f341ec20a63080481e6c0f3e079d000c814040fde040d0407800f418a60451022783abc1302042f0218810cc083a0b6b0048803c403e206fb0017809f400d2025d013982c941de206f7037980a6410da0ddb03d5813f4077a04b7065040a660f36079f014c80c9200d3027d04948095c19de06bb03628092c1bb6070d0697400be03e206fb0804800f40032050103f78314c101e040d0228810bc089e041d00788005c1302043303ce81e7c08620b6b004882c84179a0f61079b81b3c0d820105038683bcc00d2025d013582a5c10d6095b05928051c0cfe066b032a800bc1bb607f1017e81264063d0069811e8298c0f36025907988092c00d2086c80f8c4024007a0019028081fbc18a6080f020681144085e044f020e803c4002e0981021981e740f3e043105b5802441642041b075782f341ec20a6303cd836541ac20c9b013e808f41dd602550530807c403ea0273077880cf4064a0299000581af40ca20d3303d98307412e60b77027880cbc098307f105dc40cf614c6079b04368376c0f5604fd01de82afc096e0355004f40c9610fa0dc50447403c603ca01e706ca81b3c0d8206fb008283bca0123080f020681fbc0a020bcd037483d84184e068f025981a2c0d0e06fb00f28041401020259012e809bc164a008b83798061a010306e9061381a2c0d0e0105053181e6c0492024b0337821b408a6006986ed81eac09fa03bd041983282007b00190407810340fde0501000b82f341ec20a63080481e6c0f3e079d03d08139c0e96027f027683d6c00d206fb0048803c404ce025d013982db401d20a97001e82c941de200cb00638022c0102002f037b83d0409e2086d022980de40f5603bd055f820dc098204c505b580c94051a08ed019e812e4194100f187b084024002e00190273813b400d20091013f81d2c0df60ce30407810340fde050105e68298c0f360929012b80954173a0e55078683bc401e2086d0229812f40f56028501de820dc0a0606bb0254804241a060ca08281c1404085e0de90261c2f0c050f04c306ed403c604fe0929033c833bc12a608c500788036416d900918273809fc0e9606fb0671833941eb6080f020681fbc0a020bcd053181e7c0f3a065500478099c04ba00e9054b821ac019600c7033f819ac1e82086d03f881eac15860dcd055f4023e04fe092905ce839b200d31009000b8006409ce04ed07ad809fc0e96080f020681fbc0a020bcd07b08298c0f3e079d03748365400d204f70133809b404ba0271013982db41eb2096f054a8087c1de200c100658031c14c20f41004780de41b96086d06b081e8c0f5607a90145808f4157e0b6b039a810c41a620c67046f81efc18d6016d018581dcc1f19008f8407810340fde050107b08298c0f3e079d027880a1c012205bd00478223c055a032d06a0813ac11be041902248130416d60d6105e180a3c02d20cf501ca820d4076d04f7849482e7409e7006106b0401a620120d95000b8006409ce04ed07ad809fc0e96080f020681fbc0a020bcd07b08298c0f3e079d06728338c09de0267012e809cc16da00e9001e82c94043e0ef101108032c018e001b0045801a414c20f41027880de410da07a303d582afc16d60431063381efc0f6e030b0320413c6101e040d03f78140414c6079f03ce80d4410fa02ad03d580edc077a0abf041b8130416d607e10147810c419ea0bc28277c09fc12520b9d072a8358209db027f03a58203c081a07ef05e683d8414c601e500f38365408a603b7064581bec0cfe07ab0364800a4111e02ad011e80d4409da0bef01338097401d2004180458010209db080f02068298c077205c106ca8003c005203b701c981bec0fde050103cd81e7c0f3a07a10126809240d9e042b05f680e84051e045503608330414d6070d027f82efc09f60a1f02e1819ac06e60afc8273c203c09cd) (ReplayFast.packedGroup 2 0x5f504ff818bc0c1e0df105e681e8404b60b370124812f401ca014701908074403b2023505b6803a412de033d00608031c0c4e06eb03d9811640c5200db025b8246c190a0fb104ea818cc08460bba825bc069c088f015900c440c860c5a074b031e809f4179a0c51047e8237c032e0633073780e3c0f6a0481049880f3407a603d505e181f3c06ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x63901908099c04e200e904b783144037a00c100638189c11be076f00d681ecc02f90321831c822d414c60c8b031b808f40c7a01df00ed818b40e96027d03cf8176c0f3a) (ReplayFast.packedGroup 0 0x2fb))))
def a12 : List (Nat × Nat) := [(23,0x3fc1fa0f8078032415009903f01e40b005001c00d4052018), (30,0xe006b02d815008003c81840b005002780a0040007), (32,0x2500b505400f407003501800a404c008), (52,0x17808003fc1f40f807803681ac0d4067027010a07e03c81c40d005e02c014008203801a80c0052007), (64,0x8003fc1f40da06c03581a00ce064830014009c04c82140fc07903b8120080018), (69,0x15606b01d80bc05802b811804e007), (71,0x1780b003f41f00f0064826410a07903801a00c2058028010406a029), (72,0x2980cc064831410a06c02e014009a04a), (87,0x3fc1fa0f807803801a20c9054028013207e03c81a40c205802800e006a018), (114,0xbc03fc1fa0f807b03c01c00d606803381800b705402140fc07903481840b005001c00d806a028), (120,0x3401920af056828011c085), (128,0x2a814406a03100c805c02c01540a404c024010806a004), (143,0x16107f83f41e00d406482a010a08003f01f00e406603201840b0057028012007403501800bc0580280100078038008), (163,0x1d00e006a03401920a8044021410007703081600ae05002380d4050020), (190,0x15f41fe0fd07c03c01c00d606803241800b7054028814009904282000fc07903481840b0050024010407003501800a0044020), (248,0x57d0bc05381fe0fd07c03d81c00d606702f81500a204001f80f207103501a40c2058028013407403801a80a0038007), (323,0x3fc1fa0fb05f82dc138085), (332,0x1f00e106b03241800b6054027813208804280e0030016), (382,0x7b035c0fc07703901a80cc064029810806c022), (399,0x3e01e00e006b03501a00c906002d81500a004281e40c205802800e006a028), (400,0x17807f83f41f00f007003581a00c906002dc1500a004c82140fc07903481840b005002400e006a028), (402,0x7c03841920c005b02a01320960440214070018), (407,0x1f00f007403801a00c906002d81500a004c82140f206102c014009003801a80c0050018), (547,0x15606b01780b605802b815408c016), (603,0x15606b01840b605802b815408c016), (608,0x3f41760af056829011802c), (609,0x1fe0fd07d83d81dc0de05b827010a07e), (627,0x1fe0fd07c03c01c20c906002a013208503c81840b005002000e006a029), (631,0xbc05801fa0f8064826410a07903401840b005002080d4052006), (633,0x7e83d01c20c904c82140a8006), (635,0x5e01fa0f8070832413208504001e40d005802080d4052006), (641,0x1fe0fd07b03b81c20cf05b827010a07e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x711001282a4c1bda0a2e8176c108c1ac206fb03ad8298c0f360453043680bb40f4607ab03e782bfc077a0711033280f6c004a0bc3050880de416d9050d836480744046a096f00748087c0c9e04f180658132614c20e7280a6c1b240e96075b025081aec03a2023500a6825bc01d20c2d03278115e01960e728185c3d84201200af05318005c041e035d021181e6c0dd20bd9061381a3c0d16075d0344808f412520adf0138809cc14c2091f011083bc408d6071703a381d0c093201c100d7806ac034e06870275813b4061603a983d981ed41ba9030b834382984125202630130808f40eba07a1018581a14071e0ad706d680f2c19fe0ddb01e082f0c198e07770186c0b0408c20457026b813241b25030b834381c5c14c2075d03cf8178c0f3a05fd04ff81ba4184e06830657818540f420f2300fa819140fee02bd022c82b0c14de030d01b180d5406c2065b03dc81f74174a002504ed81b64133209d105ea80124078a007104a081d8c0752030b004b413b60dd20c27037d8298c0f3608670229821b4052a02ed03d181eac15fe03bd032d80434004a0a148275c099404ba06fb030a817f40bc606830337800a4001a02490059830041b6a0a15003b81e1c12350499846f8065c15ae06848235c24a404e20f6f00dd835640d09042385318102c191602ef048e40d760f3606e903e081f1c0f9a080b040380cf40eb6074b013f80b9c094a04a700a680d4604e2092880a6c08d403aa06c906b081b140d62070d0082806ac0df6014d010f8048602420a2a8173c102c123a02e7056c40cf617b20c27034781a2c0d0e06fb0082806ac185e0f25019d819ba041f0a6303cd81e7c0f3a06e903d08079403ba01e100f3800e4006e003b02f88182c0d3e062305c781a3c1b2a06cf04ff81b7c0e96027f0243802ec191606c9011e82fbc041e033d0628806f411be076f00cd8065c035a018300c08397c0d6e0cd3053081204018206550074833c40e260a10819ec1b24047a068f013f81d2c171e06df03cf817c40f3a060b04ff8188c0d3e07a100e88075c16da096f072d803a40caa048100608031c0f660459035b819ac032e00db06698056416fe016d0197c0e540617000505634083e0d3e0623034782e3c0dbe0487013f81d2c0d82020f038682dcc058b07090515402ee0d3e0623034782e3c0dbe048703e38201c041d00af800b83d8414c6100903cd800bc1be200af031d814040fde040d04078314c08a206390217810c40c6a0105009a8114c10da07ab005d404d6001603248057c005c005e062d031e809f42012079f02ed81e740bea09ff030782f341ec20a6303d081d2c015e02c5028081fbc081a080f009a810ac08aa08df020c810740c6e0a750133809b404e20b6d0074831ac018200c7039f82754190a01a903b9818d416fe03950541404d60c5a02c507ad8203c081a07ef028081d2c0c7a027d05e68298c0f3e079d01638099c04e60b6d0074825bc043e00cb00638189c14c20f4103d980c7c026a086d01bc81eac0f520abf018582dac0f7e02d982188319a026b080f03f7837c40f3e0135019240b1e1a6e0a75016340b160c5a063d013e82f34058a07c303e580b640812031f031b8336c14ea0e35031940c7e14c60391054740b66058a07eb03e5818b40c7a027d03cf8176c0f3a05f504ff82f340f4202d901ae80c7a05b30639031681d2c0c1e062b069b838f416de0267044a8034401ae00e900d383214018e09d48162c18b40c7a027d053180b64081202c5031980e3c101603b701de820dc08d6082b0737835a404e2032d853a818da058b062d03a5818f404fa0cdb0751818dc0c4e0dcb016240b660c5a063d013e80b641b96031f831b83b9c19b60a750530818cc04e20e6e816cc18b40c7a027d016c81d2c063e0d3701628099c023d02d983a5837c4101608070319818d419b6003d0163c372c0c6d00af8017818f420120df1000b83d8414c6079f03d0822d4015e050103f781034101e045301db80ee41916032503d381eac072602ad07bc80d44065a05c5009a810ac17da03a101fd818d4198204ff027580a06177e017d81038051e1086049a809ac18dc047a062b0007818b40e96063d013e838f4026a0b8b012d81f3c04ce07f1008fc25bc0c4d00af8017818f403be01db045a8005c0c5a074b013e840240f3e05db03ce817d413fe062f0307837c4179a0f61053181e84015e07cb03f58322c0c6e023d00728102417da0b6901dc818d4071e0395008481c340c66019700dd822a403a201d7013880754046a000305b6803a416fe025b063983ecc13aa00c103ca805fc09760a5f06428035c049d00e583f5818b40e96063d013e81e7c0bb6079d02fa827fc0c1e0bcd03d0818e401ca02670138803a418a201bd00608031c0ede01ad0688403960c7208b5053181f2c19160637011e81fac0f9207c3031681d2c0c7a027d03cf8176c0f3a05f504ff8183c0dd207a1012d82cdc1c7a0249025e8051c01ca017d049880edc073a029f015580a9c0502011f0628806f411be076f00cb8066c035a063304ea80f34190a03bf07cd4047e0c7208b5053181f2c1916063703f581f240f7a063d00ef8076c0c5a074b013e81e7c0bb6079d02fa827fc0c1e0df105e681e6c0f4201d100ec82db401d2096f01bc825ec018200c900638189c068209d501638047c0dda06eb016c812dc092a0c8505e18036c086e031d016ac20141761011f83f581e7c0bb6079d02fa827fc13aa062701bc81f240f7a074b0307837c40f3607a1016a83204023e0bb10314830841bb102d5839e8036c0e760629016a8286a02fb0637011e818f403be01db031681d2c04fa079f02ed81e740bea09ff03178183c179a07a103d680e3c072a063300cb806ec115201d100eb8074c046a000305b6803a412de0b7f04ea803040196062700ac80c2c190a0a61006d8088c025a0629024c81e3c02820dd28057c00bc116a0017031681d2c0c7a027d080481e7c0bb6079d02fa827fc0c1e0bcd03d083d84015e032f02298102402f9) (ReplayFast.packedGroup 3 0x4b832a80304018e0c33023f8120410b609d5017d81adc200602cb00cb827ac0cd60b8703858036c00960533003781ce4034e0159008b81e34146d014d80578005c1ec20a6308048083c06ba0423018581d6c0e96027f00a68099c04e2027305b6825bc01d20c5100de80304019600c703b781cfc0a560cdb02998087c14c20e73073b414ce0f3e079d03d0817c40c16069f031182e3c13fe052f836f8334a0a5706c903278143e0992021e80a6c09fc0e96075b04948095c173a06c90362805340a1a0c5100de8060c0302052707518143c0f66064e8293c09fc0e9606b1072881204185a064f0290c08bc12dd050f86b081bec0d92075b03cd83a8c0c9e07f7022c82b0c0cca))
def a13 : List (Nat × Nat) := [(37,0x57d0b084b81fa0f007683a01700b705802a414409c046022010a07203801980c806102b815408404101f80f406a0300160098044007), (87,0x1fe0fd07c03c01920a804c81f80f205802800e006a018), (93,0x2be83fc1f00f007003441920c005101f80f207003301900c205802b8140070035018002000e004), (114,0x1fe0fd07c03c01c00d606483001500a104c82140fc07903481840b005002400e006a028), (143,0x2800c005602a010004101c00d4050020), (144,0x161036814009a04b018008001c008), (154,0x1f00e106b03241800b60540278132088042815c070018), (163,0x3c01de0ed073033815c06e), (166,0x1fe0fd07c03c01c00d6064828013207e03c81840b005001c00d4052018), (190,0x7803bc1da0e606702b80e204f), (263,0x1fe0fd07c03c01c00d606483001520a004c82140fc07903481840b005002400e006a029), (320,0x10007f83e81ec0f007783b41cc0de06701f80e204f), (354,0x58411a050018008001c008), (355,0xbc03e01ac0c9054028013208504001e40d005802080d4050018), (362,0x3681660ab050826412408a), (364,0x7f838417c0b7050027c13208e), (371,0x1aa0c9054828013208c0440214052018), (374,0xff07e83d81bc0d8068033c1920c005b82a414009904281f80f206102a012008c04101c00a4030016), (390,0x7f83f41f00ec07283781ba0cf064831017c0b7054821410007e03c81c40d006402c0140070030), (399,0x7c03c01b00d5068032415009904602140d0048), (406,0x5e01f00d405402000f206802c010406a028), (407,0x1920ad054823011008502a811406a015), (414,0x3fc1f00f0070035819c0c005802a411c08603c81a00c20580280100052004), (424,0x16107c02000f206802c015406a029), (468,0x2e00f0060023410a08003881a00a0040), (529,0x1aa0d006482a41400990428120052018), (555,0x7602b415208502080f406a02c), (565,0x3f41f00ec07003401920c004282000f206803081600aa05002000d4052020), (588,0x1fa0ec068032418008503081740aa040), (612,0x3f41780ad05482140da02c), (629,0x17907c030016c08604001e40e206f03501680b005702000e006a02900f007001c007), (630,0x17906c034019e0c906002dc1520a004c82140ae04802000a403000e), (632,0xfd05682a410a06d02080f406a02c), (646,0xb083f41e00d406002a410a08003401500a004101c00d4060020), (647,0x17007e83c01780ad0548214100071034014006002c), (656,0xb8830010004101c00d405a020), (659,0x16007e83d01a80d0064830010a07903881a00c205802a014009804101c00d4060018), (661,0x17007e83c01a80bc054821410006802a014006002c), (663,0x7022be82880b404201d008803c01c), (665,0x3c010a07002d00e803c01c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96822bc298c0f3604530436811740f560ca101de4079e0df6067d076c800a40cd2015503f9800ee15fe06be801cc06d40df606d103cd81f040f8e07cd040380b9c0d7e06c7011e824a404e60ef10699819a412c6067d001480552006f01e500f3800ec0da20d950367814040fde040d040783aec089e010d020e83bca003700af000b83d8414c6100903d08006c0a0207ef02068203c08460a9f001b831740856054d022a8237c0826041b001c8115c0eb6074b013f81314099e02670138809cc16da0ef102d3813e41a920cc08267c10340fde05010407810ac08aa08df020d8104c08ae04c5013f81d2c0eb60929012a813dc11f2050d033c81aec1c9206fb001481c341c8a00890074808bc0a560ef10267813fa098b027f03a581d6c0f3e079d03d0817c40c16069f031182e3c1b2a06c9033f81b040d6e09ff036f81bec1252070d0133809c414520baf06358127e0e0a0e66822bc203c0fde079f03ce81ba417b20c270347812cc0cde0687034281bec0eba025500148097404e60c0906998087c0c8a0883032d83c8c1586035d83db830720073040d03f781404101e042b022a8106c0a9a0a63054f81e8403ca01e7001d81a3c1b2a06c1035b80edc0772074b013f81c341c8a07ab01d081954111e0cc103fb82b0c07f60bbf0761400de0036080f020681fbc0a0200af000b840240f3e079d03d083d84005a003703ad81d2c04fe003904948099c04e2027305b6825bc01d205a700608032c018e0f4100c283bac1de20a6107398191c0bba05f70308839dc0ca209ff00cb8275418d60e5d04ec816cc034e041304e5813e4138a099902628345a05db0d1504e84061604fe074b00748031c01960f4104b7810340fde079f03ce81e840be2060b031182e3c1b2a06cf072d8195413fe06df0240811340d6e067f00cb8219c18d60e5d01468069c035a04130627400e61ec21009000b802bc00360037013f81d2c0eb607ef02068203c005a042301ae83d84201200af000d8203c0fde042303648005c006e027f03a581d6c081a002d053182a7c0b6e050103cd81e8404ae078902da8114c10da0867022e81eac052a0cc101de83f840b620449017683282006f07ef02068203c005a0423053181e6c0dd20bd9061381a3c0966068b034481d7404aa0adf0138809cc14c2091f011081264006e01c3038b81d1c0e8600390229821b409da045d03d581a1c029b03bd0082832820073026f0345819bc09d602490006807ca006f080f028081e7c0f3a05b300d5811540d0e0413020d81a1403ea0f230322830740fee0ac303ef81f9411d9002d821181e7c0f3a07a100f28079c007205f1030582e3c0d1e0d95036781b2408a609ff036f811340cfd001b80578005c2012079f03ce81e841ec2014d024f8006c0e4a07bd008b800dc08d6075b013f8078408ae10090235809fc0eb6035d0804811ac04fe075b0286806f418a2076f03d081e740f3e01e105d581bec0dc206e3012b80954173a08f900c2808dc0a4e019d07518089c16da00e9039f8030401120a4b0016800a4049d0227813f808bc03ba021f077881c34024a0fcf0253402260eb600cb0044814ac008702270021411ae17b2068f0344824a41ede046b01398166e1ba20684801bc102414c601e7001b80edc069205838149815ee0f5602b0800dc3d8420120017005780534093e0409053181e7c0f3a07a104348108c006e054d000d81d6c0e96027f00f082eac0df60457013f81d2c2012050d035d819e418a2070d017d82e740286052703d983a8c0c9d02fb8133809cc14e6096f017d4050e04fe074b0804814341a060b9d047c8149c1d4601dd032782db40fee02bd05618216c01aa00d9033280c641785001b8204821a40f3a06e905ec8309c0d1e066f034481bec0eba00290494809b404ba027101398302400860221010f8191400360a6103d981fdc10b6049900e08050c0d0e038f0091804f4164e03cb02abc211c1951054d82048298c17da0a830177815260f560d7e8091c048c124a05378145822ba006f040905318079c17da03b701c7800da093f0409053181e7c0f3a07a103e581f040f8e07cd04058201c10d202e7001b8050c0eb6074b013f80784094e0bab038681b8c0dc206e7037281bec13fe045701a3c09fc0e9607a104df814340d62067904d2831441a0601bd00ce83a8c197208df00d88193c177602bd04ea8077416da0baf006a803640cca0bf705dc82a1203bb022f06f6825f20287086903cd81ba40d0605e302fe8185417b20c27034781a140d0e066f034481bec0eba01970386800a4047a092907b78097404c60271013981d1c0e860c09060080704123e0221010f81914035201430100829841e460a6f050a80d8c052e02b30145802b61f3a0096801bc1e6c0f3e079d03d08079403ce0039001b800ec0be2060b034f8188c171e068f06ca81b240d6e06c1033f827fc0dbe074b013f808f4032e070d024382fbc03760a2b00e88074c0e0a0b6d072d82ebc015a00d705308334c1436011101d180d1c0259014d80578005c2012079f03ce81e841ec2014d039281f0c0f9207cb03f581fa40096011700ee81d6c04fe01e105d581b8c0dc206e70372827fc048a0457866d824a41dd6026701388298412de00e9022b839da048b027f03628143418a201bd03b7806b4048a035d8133809cc12de030b807480bee0196052a8122c26fc134a0cb9013f81e8404ae025505ce82cdc048a023b02938067413aa09d704ed81b641332099d065b8268c138609af04e281b7c0fb60fd504e88247c018202e98117803a203c3027f03ad817c40c16069f031182e3c0d9209ff036f8121c125101dd85ec81a3c0d16075d0344808f408d601cb853082b7a022f07cb03e18298c191602e9056c4012e14c6079f03ce81e8403ca01dd00f08079c0072003702f88182c0d3e062305c781a3c0d9e0c8b04ff81b7c04fe06c904f48121c06920b37024f81a3c04fe079f02f881e740c1609ff06ca8188c0d3e07a100e88072c16da096f00748012c1cb5) (ReplayFast.packedGroup 2 0xc0906698194c0e7207f70561839cc098b07b9060e40ece069206d10778806d40df6079f02f781e740c1209ff036681884136a0a6303d081afc020a0d33033481fcc18c6096305a781edc08ae03b3055881ad415ea038f078540ece0f3e05ef03ce8182413fe069d0310826d40f420653015e839cc14de0cab060e80ecc0e720ac7066980a2c0ec6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6cd036881a740c4209b5053181e6c0f420039021181b1c047a092907758099c04ba02630132809cc14c20a7f077883c2401d2090b03a081d1403ce03b307808009401a6) (ReplayFast.packedGroup 0 0xe60df6079f02f781e740c1209ff0346821fc0eb6))))
def a14 : List (Nat × Nat) := [(13,0x3fc1fa0f8078032413207e03c81840b005001c00d4052018), (22,0x7c03c01b00d606803241800a9050026410a07903481840b004801c00d4052018), (27,0x3fc1fa0f006b032415209904281f80f206903000e0052018), (28,0x3fc1fa0f807803801ac0c906002a414009904281e40d006002c014009003801a80a4030007), (29,0xe006482c015e0a004602200c004e), (33,0xb881a00700300148098048008), (37,0xfd07c03c01c00d606803241800b0054827813809904602140f206903081600a004801c00d4052020), (68,0x1fa0f006a02a410a08003a81a00a805002080f407003501600a404c008), (86,0x2680b403a01a80cc06402d010807803801b80d404401e00e005002400a), (139,0x6a83241520a104c8214090029), (145,0xaa035019a0c9060029013208804281e40da05c02c0134080035), (161,0x2f00ff07e83e01e00d706a03401920c0054828011807e03c81c40d006102e81600a805002080e006e035018006001c008), (166,0xe606c03581a00ce064831011008602b813c090007), (194,0xb005001fe0fd07c03c01c20d6064830015209904281e40e006102c01540a004101c00d4060018), (229,0xfd07c03c01da08003c81d00e206802b8140070030), (238,0xa083c010007103401740a004d018008001c008), (240,0x1f00f007003501800a204902280f207003401840b005002080e006a029), (243,0x9b03e01c00c905b02a414008c044021810007903a01800b005702080e0052007), (275,0x5041fe0f807803801ae0d406482380f207103401840ba05802801340820350180080010007), (290,0x57d07e83e01e00e006b03501a00c906002a413c09c04281e40e206803081600a805002101040700350180088040018), (372,0xb8830010004101e00e0060020), (374,0x69e31182e808403a), (381,0x17907e83c01a80c0054821410006802a014008203801b80d4060020), (389,0x2e014007e83c01a80c0054821410006802a014008203801a80c0058020), (419,0x57d07f83f41e00e006b83501980c005b02c01520a004c823811808503c81c40d006102c01500a004f0210104070035018008801c008), (430,0x7e836817a0af056824811e08a), (555,0xd806b034019c0c905b82a4140099042812008c018), (565,0x1fa0f807803801a80d0064830010a07903401840b005002000d4052020), (591,0x1bb8afa0a2030817c09e04d02100e804400d), (610,0x7e836819e0bd056824811e08a), (667,0xaa035018009904a82140f205c02c0110080035), (676,0x6b83141700a004c822010a018), (678,0x1ae0cf06482a41400990428120052018), (683,0x1b40ce06582ac11404a), (701,0x6c031417009904b022010a018), (705,0xd806b83141700b704c822010a018), (717,0x2e00fd07683001000710340140098040)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71b0322818540bfa05e3034181ba4092e01ff01bb809b404be08d700228246c148e015b00804136e073a068501c781e8411be049901e6811f408e203d101e980efc198e04da81efc069c032201c081bbc0e740d0a038f011e81e7c0bc6079d02fe827fc0f42025b01bb8092c038208df024c80f3408fa05b48032c1d0c0e8e071b000b819140d12061502fe8178c0d06027b00cb82364034e00650139808a4166e08d7068e8391a00cb01a700d78005c0d12019703a181d1c0e3e071b0322840240dd20c270385808f40f3e05e303ce817f413fe06150341809ec1ec20a6303cd81e8404460fb1024b80f7c021a037701368097c11ae004500328246c142a015b078240dde034e01af03a1826340c2a0683059b8096c1faa024b036f82f0c135e037704d58277c134a099106598265c133a099b04cc832c40db209a304ed826a4174e09c68008c1c2c047a01df00ed809ec0f3601d7013880724046a0b37046b8088c0f22004500328246c0322015905bf805b4072a0005049880ad4021a0011050d416ce04f6068b02d381e840b6601bb047e8237c032e0499034280e3c08fa047101e6824c4198e03bf02dbc0f4c073a04da82d9c191404f6068b02d3808f40f3e05e303ce817f413fe06e90613818540d0601df00ed81e8404e20235059b8096c0446024b024b807fc1faa06df02d98168c0d0a038f01e7811f4126203cd01ce816d607a203bf026dc3304178604ff06ed8136c1d3905a380cb81c1c0b4505b3824b819140f3e05e303ce817f413fe068b03748309c0c2a0683013d81e84093205a3038381a14071e0dad01e5824c419fe0ddb02d8c0f44178505a380ec807240e160a2b046b81bbc0dd600670022812dc07ba0cd3026bc06b418f903dd800180336019a089881edc077c08ce0a6303d08298403ea068501c7836b415ae092f01e5824c419fe0ddb01e880f041e7a0bc3027c8331c09ae0e3a819ac0d2408ce07a105cf80bcc154e07a503d480b0405a2093103e780ad4198203d90119c0f6c029f0335019b813d2023706e906138119c0886070b013d8169c0bfa05e30341806ac020a020502d181c6c0e8e074301ee81f140fee064501eb8088c0466023501148053c11b208d7008d80644032e079300228214a07af0a6100fa81a14071e093101eb80f2a07bb046705cf82a9c0f4a093101ee81f3a0b47020503748309c020a01ab0385809ec16e608ef00ea82984029e011b02d181f140fee064500fa81a140b5b038f01e54168e08ce0b9f02d180af40b5301f503224169e0dd20c270343806ac040a086300ea808cc11b202230275c29840931044384418257c0cb50355811e81a2c0dd20c27030a817f40bc6068300ef8076c04f6066f0124800340862025b03438099404de02710139807cc09d6071f038b81d1c0e86035501118125c0922065b04418061e0f76026f00068092408ce0aff03d3816941262044300868061a0923003100ff82fec092105a5800681e6c0f9e03df03d28043405ee0035050a40d56047a027b03378092404b60271013281ba4184e000d030a817f40bc6068300ef8076c14c2049900e0806bc06aa07f704418191400620bfb00f4812461b6a091a81aac29840dd20c2702338168c1e4601f5032281ecc057a0ac3022c80d5405ee07b907ab82f5c0922083f05e14168e0d0a038f03da80f2c157603d504984167e001a0a6303cd81e7c076e03b903d381eac021a02b306e182e2c0a9b088303e7413ae0dd20c270345819bc001a024900f9818540bfa05e303418077c03b6027b00de806ec035a08df00cd8065c09320685053080e3c0f6a03cd0111824c4021a03d5053681f3c1106003100ff82fec12350451834581ba4184e027b03e081f3410160807034281a1c0356043103378372c1e4a06890227c218c032e043380ea807020863068b00d581ba4184e08b70124809bc03b2025b046c808f4047e08df072781a2205cf0a6303cf81e740f4205f1030582e3c0d1e0d950367827fc0dbe0bcb03a5809fc006e0c8b0364811340cfe0349008b803cc01ea01d10628806f416e608df00c88066c032e01ad03608397c0d6e0533053080e3c0f6a048101e680eec0caa03d50458839aa022f068f05e5803a412de0c33032a801a60fee02f0801bc1a3c04fe074b05e581b3c1b2a07cd040381b0416e601ab00828074403b20ee30074819fc18660b9e800dc02bc002e100907b08006c006e0039034681b440eb6087f00f28045c00d102e3813380eca00d3003900da81bec0da201e503cf817bc0f3a060904ff81a3410fe075b034e81884136a0409053181e8410d2054d033e81afc00520069021181b1c1dd6092905308099c04ba0273078482ebc18120d3300748194c0cd2074103a281fdc15860cd303db809060e7204ec8034c00e408120869033e81b4403ca079f02f781e740c1209ff0346821fc0eb6069d0310826d40f4207c103e381f34101602e7035a81b1c1dd609290530807d404ce027307848194c175e0ef10699803a4121602bd0739819a40e820745006c824b406c2031b066980b8c0e72093d0157400e60a0207ef0629400de003600af000b83d8414c6100903cf81e74006e0039028081fbc081a080f075781144089e09810217810c40866041b020e82dac04b2075b0275809f400d2025d0137809cc043e0a610177809040df6036d04368115c0f5606f701de8302409da0aae81b6c1e6c0f3e036c8120c087c14c2022103cd81e7c0f3a06e906b08326c156201ed02768191c0bba05f70308819440c9a0f95000580804048202950567413b60f3e079d079f40bbe101e040d0531821f4111e02ef064c401a604fa075b0280801a409ed04eb8407814040fde040d02278107408a2043102178298c1b2a06cf036081bec020a0ef3022b80bbc0016087c812cc203c081a07ef028081ba41ec20c27025981a2c0d0e008100828096408ae026f0267c3b8c0cdd0039834681b440eb6087f001c8045e0e4a01170363824a41dd60267053080ece1e1200e8801cc00e40369) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x96f0062803cc15cd037783a5809ec04be02918250835840cf206bb00ec822da04bf080b03e381d2c04f60a63014480e4408160acd056c80acc127602c3000580a4402b6064d068782abc1789015b83a5825bc018a00f300e882b9c1ed5001187b084024002e00af000d8119c05ce027b0531800441e52075903a9819bc0c8a065b0218804060f660065822c81a1a0023001700578119c20120f6105318006c05ce0451064581a240d1606e90613818540bfa05e303418077c03b6027b01aa80d2408a6044302d38046c066a07bf03e281fdc0c8a03db02d981c6c0e3e074703a18004400ca068501c7824c407be01010111809cc04520b37064a8235a02030689026d809ec07be068501c781d0c0e8e) (ReplayFast.packedGroup 0 0x1bbc298c06ee06b3036280a24159a0ad9032880b0c0b6b))))
def a15 : List (Nat × Nat) := [(8,0x3fc1fa0f807803801ac0c905002640fc07903481840b005002000e006a018), (13,0x1fe0fd07c03c019209903f01e40b005001c00d4052018), (27,0x7803a01c00d606883241800a904402140f20700308160070028), (28,0x3fc1fa0e106b8324132060), (50,0xc906002bc15a0a0046022009c040), (52,0x3a01700ad0548290110028), (102,0x7002000c205c02c014006a02d010007402800c), (128,0xc906002bc15a0a0044021409c040), (139,0x2800f007403001700a9044021410007001c00d4050020), (141,0x1fa0f007003641a00c906002e016e0a9050022010a07903881a40c205802b81540a004f02000d4060028), (167,0x7f83e81dc0de05b829c12e07e), (173,0x7003381980c005602000e206102c015c08203801a80c005a024), (195,0xbc83fc1dc0d6068033c1920b005782a414008804281e40e206902c015c09c0370140038010007), (281,0x1fe0fa06f033c18e0b7053825c11e07e), (288,0x7e83b015a0a904f02140b602c), (300,0x3fc1fa0fa07c03841b40d606703241800a904e026410a07e03c81a00bc05802000e006a018), (303,0xe807003581aa0d106703241800b6054828013208503c81c40c205802b814009004101c00d4060018), (328,0xe006b035019c0b604282000f206102c015c0a8020), (369,0x17907603801800a904282000c004101c00d4060020), (371,0x1fe0fd07c03c01d00e006b03241800a9050026410a07903801840b005002400e006a028), (375,0xe106482a41320960428120052018), (410,0x3fc1fa0d9068033c1920b705802a414009904402140fc07903881a4050018), (426,0x7f83f41f00f007003581a00c906002d81520a004c822010a07e03c81c40d206102c01540a004001c00d4060028), (438,0x1ac0b604f025c10a007), (443,0x7403801ac0d106703301920c005b02a4140099046021410007903881840b0054028012008203801a80c0040018), (473,0x14007603801800a904282000c004101c00d4060020), (491,0x3f41a00cf064830011808804281e40e206d034813c08002d), (493,0xff07e834019e0c906002dc1520a004c823811808503f01e40e206d034812008002d), (494,0x7002000c205c02c01540a0035016808003a00c), (495,0x16007002000c205b02c015c0aa050), (536,0xfd07c03801ac0c9060026410a08003c81840b004f02000e006e035), (537,0xa7838010006102f01700b0050), (545,0xe806002e016e0a9044010005c028), (551,0xe006702000dc06102f01600ae055028013c09a007), (552,0xff07e83e01c00d606883241800a9050026410a07903881840b005002000e006a018), (584,0x4d81f00b604001e40e206f03301900b405802100e006e035017808803c01c00b0048014007), (615,0x5581ac0c005b01e40bc05802b8118080007), (619,0xb081840ae03e017808003e016), (621,0x1fe0fd068033c1920c706002dc14009904602140fc06102e8154098040), (629,0x1fa0d0064830010a06d03081740aa040), (630,0x7e83b01b40ad054827810a02c), (678,0x6802a414008e046022008002e), (719,0x2f20e806c03581a00c905b02a4140099042815c09004001b8060010007), (721,0x37715f42c20e006b02b014408003781b00c205802b81540a004d02100d406002f0168088040007), (722,0x5e41dc0e806f034019e0b0054828011c088042815c09c0370140038010007), (723,0x1fa0f0070034019c0c9060021410007103081600ae055028010006002f), (724,0x1800ac03881b409a040), (726,0x76034019a0ca064823010a04c), (728,0xff07e83d81dc0cf065831c17c07e), (729,0x3fc1fa0f807803801ac0d0064830016e0ac050026411808804281f80f207103601a40c205802a814008003801a80c005e020), (730,0x6002b0100071026810407003501800b4048020), (731,0x3fc1fa0f607683901bc0dc06d033c19a0cb064831c16e0a2050026410a07e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96f00e88099c18a2025b046f8065c097a0239035940766015e100907b08298c00360017023380b9c0066080700088322c00fa0453019a81fcc0f8a05bd03d08069400be01d906288237c032e064b073b80ad60472047d00ffc11c4198d01d98057840241ec20a63000d8201c08ce0453019a81fcc0b7a06410308817dc0bba0647011e81f1406920c8b03a58005c1796027b00e88075c04e201d9011a82db401d20b37012d80de401a600db00638092c03fe064b01c7824c4047203cf0497816c407950239840380e3c12620239014ac0f44079901ff811e8201c03be01db013d8065c1f62091b00ac82dfc02da03950002824c4056a039f014a812da00bf023d0233816f40692074b05e58077c03b6027b03cd81e7c0f3a096f0062803cc01ea01d101178099c18a201bd047e80f7c166e025b046f8066c032e01ad0125808e40c32060102f3819840d2a0c9b0385807a4044601ff048d80116008a0e65002f80b4c058602f480f4c085403d20e63048d408e6100e07a101c782b5c079a03bf0498811f40b6d01a5840381d2c179601df00ed809ec201207a102f5818140c3a069903278199412de00f300e8808bc04ce0c5100de823f4166e08df00d3806b40b9606b101c780f34077e03c1049880f4c073a0239056b8096c14c2047d01258088c19820bc300ff813fc1bb60a57026e80692047308df013d81e840472023f07288298408fa0cc7011182f0c03fe0ddb052b806960e6601a482e5c07d40e0e0fbf02e2c011411ad007d83a582f2c04f6007d033d81b140b8a0b6d04b7803540ca205c983338171e0f66045882e2c08f40f3e05ed03ce8181c13fe067b034d8187c100e074b05e58077c03b6027b03d080744045e02670628823f41a0e025b046f8064403360197012683904071e07b5056b80f3412620a6101e980efc07aa022305e181f3c0fe606670488807fc13aa0fd504ec81b7c132209c9006ec265c134e0f4504cd401f6100e0bcb013d8119c059e023d003e815d40f6607f7015e82b0c08b205c1006e8314411be019702e18099c04b60bb707204170e0e960b6d007480354019603d9845c819d201bb02bd03fb808f4100e074b05e58077c03b6027b00e88075c04e2023505b6803a4166e025b006a83ebc01ba0e8906a18034c019600c7012583a140bf60e73045c829840cea022300cb83ec4092e091b05e18056407b20b7f01ca824c20b83023d03a5819640492025b0133809c401d20c5100658065c0b7f08b90330415d6047a080703a58343c04b602670138833b418a207f303dd8065c1576064a803ec08f4100e074b05e58077c03b6027b03cd81e7c0f42096f006280744045e02670628806f411fa0b0b01ef82cdc04b608df00cd8065c035a024b0742809241c820e6f0482817840bf6061301c780f3414c2047d0238824c407a603bf011180e7407aa0bc3066483304194a07cf027f81fcc09aa065902558037403fe080104aa8246c04ea0045003e828d2059f074b013d835840cf20249000680b3c0c9e07b3022c8199406ea00d5007c82db2059f0d610403825bc018a00f3007c8099c04b6037503f981eec158602ce81bac19e40cca00d5044940b3e0cf2080703dd82bfc157607a5035880bdc15ce02cf053e406ce1ac208b7033c400ce0022074b000b82f2c1ec2100900578006c08ce02e700ef8076c04f60a6300198372c0b7a0575035e81b140ca2023d04b780744045e02670628806f404b6019700d9812f40d660e6f05308088c040e020505e180dd40ccd057585318119c0b7a0dcb01a482f2c03be01db013d8097c065e045300c0815d40c9905bd83fb83d420aeb01df00ed81ba4057e07f303fb801360e96027b05b9807540c820205002640afe08ce079b017982a9c05a20131049840606047a074b05e58077c03b6027b023381e6c12de00c50079803dc03a2022f01338314416e601bd01ef816ec166e025b046f8066c032e061b02f48180c0d2e01ad00c080e3c15ae093105308120419420223016880bcc05ea07f3015f80b0c0cc60e690487807fc0a170765048d40cbe0e96079f03ce81e8409420d61035d8074403aa086304b7808140c9e066503fb8333a04bf027b037481f3410160b9f017980af4058602cb00ad8193c0c9a064102dd8081403aa004d843183d9a0067001705e583d84201200af000d80b9c14c6004d06458058c0cf606bd0362806240ca207b303fb80af41586085b017b81c4406260667006a8081400660e3e80c4c08f40c0e05ed034d8187c0e960bcb013d825bc018a00f700e8808bc04ce0c5100de8341c0322019b00cb806c40d660e6f01c782984044601fd01028246c0cce007703f9839841cd1016383a582f2c04f60291011e8057401d2096f00658058c04b60271062882dcc0b7608df00cb82edc0c990163813d809241a1e067703d981fdc057a0ac3042d839cc05ee0a610189823bc0cb1015d80e88099c16e60e83012d401360e96001705e583d84201200af000d80b9c04f60a63037481f1c0f9a080b073080ddc047a004d030f81a6c0bda0607033d81af40d66019706288074404e201d300e6808d416da00e904b782ebc1a0e025b07d98035c014600cb006381944149e091b073980af4003e0111053080254065e012c8082c0e54158d004d87b084024002e00af000d80b9c17960377011e8161c0f9a0e61029e8202c0ac2054102b281d2c04f6059902bc815f40ada052902c28153c0a860a6303cd81e740dd207a102ac8165c0b1e051f0623815bc04be056902dd8074404e201d300ec808d416da00e904b782cdc04b600c100648032c0a62024b072083a1404920d0f02ca8151c1ce6058d00cb82bb40bc20613033b80af414c2047f0239815c403560fb3029180bdc11de02230684815d41f6a0a510529814d40cb2020702ae81c34020a004d07e580dec059a02cf02c0815540a5a073b02a5833040a4a051b050d806240b26071900ae8049c0ace0163028b8142a0b77074b062882dcc0b730197035740dde101607c703a5809ec06ed) (ReplayFast.packedGroup 2 0xcb017380af405e202f7045c80aac0b7603b901388210404b60ca101248041c0ced02e783268343c12b20b7280ecc1a1c0862066e8019c1e7c0f3a07a102f88182c171e068f06ca81b240cfe09ff036f82f2c0899001180578119c0036001707b08298c201202e7013d800440e96003304038322c00fa05bd022980cd40f8a01d9036281944047a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x92501ca821040d660ca100cb830a418a208a904fe80744000608c901e7c035c16d902f5853181f2c191607c9039281e6c0066027b0148808f402ba01d905e5803a412de) (ReplayFast.packedGroup 0 0x1376133e023d032881b6c057a0993017880bdc13ba02ab015280edc0772))))
def a16 : List (Nat × Nat) := [(8,0x1fe0fd07c03c01c00d6064828013207e03c81a40c205802800e006a018), (25,0x1f00f006b03501800b604281e40e006102c015c070035), (34,0x4b82580e805c02dc15c0ac054822010a06c02080f007603001780b405000e), (38,0xf8070035819c0c005702b00f207103301900c205802b814009e04101a80c0058004), (47,0x1fe0fd07c03c01c00cf064830016e0ae054828013208c04402140fc07903881a40c205802b81540a004101c00d405a028), (62,0x1fe0fd07c03c01c00d606a033c1920c005b02a414008804281f80f207103481840b005002080e006a028), (110,0x1b08bf2042), (130,0x6482b4152094046022010a045), (174,0x14107c038019c0b604001e40e806102c015c070020), (177,0x1fa0f807803a01c00d606a034019c0c906002d81520a004402140f207103081600ae05002080e006a028), (192,0x3f41f00f007003581a00ce06483001700b7054822010a07903881a40c205802b81540a004101c00d405a028), (196,0x7e83e01e00e807003581920c0054826411008503c81c40cc06403081600ac055028013c08203801b80d405a028), (210,0x3fc1fa0f807803801a80cf064830016e0ae056023011007e03c81c40d206102c015c0a805002080e006a018), (217,0x5581ac0d405b02140f206102c015c0a804f), (236,0xfd07c03801ac0ce064830016c09904282000f206102c0100070035), (244,0x9702b80e407103681a40cc06402d010808203001780b404401e00e004801c00a), (255,0x7f83f41ee0ed072033416e0a2), (284,0x1fe0fd07b037019e0cd06482dc140099046022010a07e03c81c40d204c), (303,0x3e01d00e006b03501a20ce06483001700b7054822010a07903881980c806102c015c0a004101c00d4060028), (330,0xdf06e034019e0cd063831011804c), (346,0x3fc1fa0ed06e033c19a0c905b8288140099046022010a07e03c81c40d204c), (351,0xd906b034019c0c905c02dc1600a904402140f2071034815c09e028), (359,0x3e01d00d606a033c1920c005b02a414008804281e40e206102c015c0a804101c00d4060028), (371,0x3e01c00d606702d815808003c81d00c205802b80e0058020), (378,0x3f41f00f007403801ac0ce064830016c0a9050826410a07903081600ae05002400e006a028), (407,0x7403801ac0d406703001700a904282000e206102c015c0a805002080e006a028), (442,0x26c0d606a02d815c07902a0104070007), (443,0x7403801ac0d106703241800b6054828013208503c81c40c205802a014009004101c00d4060018), (487,0x14006001e40c204101c00dc06001f), (492,0xfd05e02d81600ad052013006c02c), (622,0x64c07403801ac0d406803381920c005802a41440a104f0270132092045022010c08504001e40c205802b01540a004f024010407003701a80c0058028011008002400a), (645,0x7203501980c805a02100cc05602200f007002400a), (698,0x1f00e006b033c1920c005b02b01520a004282000f206102c01540a004101c00d406002c), (732,0x19c0cc03081740aa04e), (733,0xb0038019c0cc04001e40c205802b81540a0041), (734,0x3a016e0ad054822010a028), (735,0xfd05e02c015c0ad052013005c02c), (736,0x1fa0f8070030016c0b005702b414808003c81840b005702a814008203801a80c005c02c), (737,0x14007e830016c0b00568290100079030813008203801a80c005e02c), (738,0x12c05601b007603501800bc05a00c), (739,0x33c1920af0568280110085), (740,0xd6067832415a0a004402140ac02e), (741,0x5c02580f005602000e407103301900c205d02d014009a04201a80c005e02d011007802400a)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc30392815320167068f014482b340c8a0ab10342837441ad10011800d802bc002e0f610531840240f36079f03d08119c002207ef02068203c076e03b902298322c0f4e07ad03d580e3c072a088f005981a2c0d9e06c5035981d2c04fe0197007a819440fee0ac3042d80bdc1716059d01898210405ad00f584b7804dc15a900b3840781fbc0a02000b001981f5c0fb207df0698809ec1c9608df039381fdc0fe600b303a5833b402ee01d10133831ac035600d3011e82dfc01b7017b012d4034e059e06ba8059c12cc0cde064503428092418160ad48008c02bc08ce001b000b83d8414c61009000881c940f8607c903e581fac1916006d0059816f4173e07ad016180eec01a6068b036781b140ca20bcb013f808f412de00c500798074404ce0ae706288096c0d6608df025e80f3201a70f6108048005c015e001b0008801b408ce07cb053181f2401660b9f03d680eec073e03b7014f80d2405e602d1016580b4c058602c102de8322c1cc207e903f581f0c0e4a079f03ce81e84063a0bcb013f80694047a03c300ed8077c01ea05dd02fb8190413fe00d306288237c032e064b01ce839da01a7064706568184404fe01d1013882db401d20b37012d80de401aa00d3006d8031c0496034104ea8275c13b609cd036d8267c13a60cb90191806b6134a09f504d5827bc030706df04d7403d603be01db011e809fc12de00c50079803dc03a20267004982b9c16f20d3f0628806f407be0b37012d8000c11be01ad01258060c01ea03cd818280f3201eb00f305be82b9c01ea079b03cf81e740d2a0c9b033081c2c142201e9047340f0e179602c3008b819541866066b0079803d401ee01d1004983ef4037a03df0001806b40a6501a580d281b22063b046702de80d240f420bd9034781a241e52044300ed8077c063a01bb01dfc237c032e0499034280e7608e203cd01b8c331c0609031d811e81e7c0bc6079d02fe827fc0c8a068f03748309c17b20615034181e8404e20b37012d8092c02b20685053480c1607a202ab81e980efc054b0ddb05e140566046a01c900fa83474044605a300a0c3f540dbd00b387b084024002e00af000d8004400da0467053181f2c191607c903e181e7c0f3a00b30345819ec0d8a0bcb013f808f402820651015e8216c05e202f70152824940d66019706288074404e20b6d012d8035401b200ab01268199c1cb20bb905e1810dc17610141811e809fc0f920e6103e581f0c0e4a0a6303cd81e7c0f3a07a104b78031401ee01d101338314411fa025b046f8065c049a0e4101c780f34077e0e6901db80eec07a60bb1005380aac073a0bc3017980dc405ad00b387b084024002e00af000d8004400da079d03f581e7c0fd20b6b02c98119c0f920e61029e8298c0f960c8b03e181c940af2052902c281e840b2e058f028f8311c0ade0033013d8076c03be010705e5802cc08fa0b6d0074825bc018200cb00638050418a20b7300de823f407be08df00cb8158c035a057700ac80af4117205c3030c818040bce069504dc8170413fe0cb90153c2ee41745015982af815cc0e4a00e900648165412de0531006380304047a058700c4816640fd2000b028e8150414c607cb0645815a40f9207c303de815f40ada054f02a181e7c0f3a06e902ac8192c19da0d0f0321818441f1a038f01e680efc0786049501bd8162c01aa055301db80eec17620cc902ad816040a96031b029a80c74054e039f040280c140ace0035028c815540a76052d02928141a0283023d013d8298c0f960c8b03e48075c04e201d3011a82cdc04b60e8501248343c0bc205fb030980af41ce602f1045c8298405560675011180edc032e049701ca82dfc025a015903c78050414ba0eed048d411f6047a079d03f581e7c0fd20b6b053181f2c191607c3039281e8403a202670628823f4166e025b046f8065c04960249033a80e3c1cde03cd01df80f040776047d01e982ec41992039d05e1813fc194a080100c6c1354095500b388048005c0e4a07c303e581fac0fd20f6105318322c0066027b0083806240b32000b028e815040f3a079f05b58164c0ad200af000d81f241cc2053d03de815e40afa056d0294816140a9e054303d0815640b2e058f028f8311c0ade0d61033c802cc001a024902988193c0b1602bd042d8148c05e202f7015580a94006a0a9f01db80ee40a320925029283964072a039f01ce815840b02055102aa825341eae01af00d582ee405fe0317018080c440aee056301f082ec4194a053502968152c1786085d01e3820741092085102b98156c0ace0589029d81452031305470065815120167100907b08298c0f960c8b033c809241ac2000d034c818740c0a05eb000b81c940f8607eb03f4800cc04f6010705e581f240f7a001b005781e7c0f3a07a104b7803cc01f2013700c680744045e026701ba806cc18a201bd047e82cdc04b6049500d3806b4047e03e100c480af4199e02f7015580a94006a03b70492802cc072a06b10599801dc03ea0707048d83a0404450189853181f2c1916069903cf817ac0f3a060504ff826340fd2061d03d08277c1322099704cd832d4134209c10062809ec0f920189035883944071e03bf0530811f4076e09c7011180aac0dbe02f107e980b0c05eb079104874062603ea070702e58088c1cae08d68083c1e7c0f3a06e903d081a0c0bc605fd030a8309c0d12066f04ff80034047a0249012d809bc04e201f300de806ec035a08df00cd8065c13aa068504eb80e3c079a09db01df837ac0db1006d82338298c0f960c8b03e4839840e4a079b037480624069205bd05cf80bcc0f5a02c3016980b2c05a203bb065081da4155e0107034581b3c0c3e05ed030381af40d8a066705e5809fc12de00c50084808f4040a070f0079803d401ee01d107de8024c00da0003069e4041e08ce05bd05578041c0d82068700c081aea03130467053181f2c191607e903f581f240e4a079b03cf81e740f4202f5034581b3c0c3e05ed0303819ec191e06bd036282f2c04fe01db00ef8062409b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xba5036f81f5c0f7209f307258080c1105017b85ec819bc11ca02730138809940dd20c27000681a3c0c2a05fd02f181a0c02f601970558830fc0376064501108087c0e4a074703a181ecc0fee02bd022c807b41eae065b03bc8124202f708e50139809c4100e024903748309c001a079b034280e3c0f6a0dd101dd812640796010d0444806ec07aa) (ReplayFast.packedGroup 1 0x696138a03c104ec826ac132209a504cb832cc1336099d065882664134606d904d48276c138e))))
def a17 : List (Nat × Nat) := [(8,0x7f83f41f00f006b032413207e03c81a40c205802800e006a018), (54,0xfd07c03c01c00d606703241800a9050826410a07903481840b005002400e006a028), (89,0x5c01fa0f006a83401920c0054826411008504001a00a0040), (105,0x3e01d00d606a03241800b6054828011008503c81c40c205802b815009c04101c00d4060028), (109,0x2f00f804001e40e805f02c015c0a6038), (122,0xcc06002000e205c028013408804101c00d405a020), (131,0x7e83e01c00d606a034019e0c906002d813c09c046021410007903081600ae05002000e006a020), (160,0x6ef03901a80cc064), (172,0xafa16107803801ac0ac05102000e407103301900c205802b81540a004d02100d406002f0168088040007), (189,0xfd07c03c01d00e006783241800b6054822010a07903401840b405802b81540a004802000e006a028), (193,0xe046c7), (196,0x6f4082035), (198,0x10107e83e81ec0f30768348164072), (210,0xb4e57d07303901b40d006783341960c0054828813809904602140e206f03501900c205a0210100044021), (214,0x19dc1e40e607201c80cc064), (338,0x1fe0fd07b03b81bc0da05b827010a07e), (339,0x32615f41fa0b005782b41480a204f027011803a016008803c01c), (341,0x7f83f41ec0de06783341960c705b827010a07e), (378,0x9602b00de06c03580f005a024), (386,0x3fc1fa0f606783341960c705b827010a07e), (440,0xff07e83a81c80cf066832c18e0b7051027010a07e), (479,0x3fc1fa0e4068033c1920c7062030016e0a204e023010a07e03081740aa040), (486,0x3fc1fa0f606e034019e0cd063831016e09c04602140fc04c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8b300e98075c0dd20c270386817f40bc6040903cf81e740c8a01f5038380f7415aa01290111828ac072a013b00888081c027a02050375824ec0cb601af016fc0a140516016d00b080fbc07d2094505e1406be0f9602b305c680a3c07ee02c305e180a3406f60a328053c298c08ce0185034281ba4184e0bed034381c340d1e01df00ed82f640c2a05fd02f181a0c0812079b03cf81e740f42028901c8833341ace0c1b064582b3405660b8d049d821a4101e064501fa80a5c058603a3033781d6403ea0707061b8065c035e071f03a381d0c014e02690138809cc025201c100b3c04f4044500a780cb808f40e1a0d07012d80a34038201a90061808c4045a0a25056a8029c02ce00948061c1c1c03ea075907d98088c1236013d0061801dc02520133004c40a360e0e075900ea8072411860c7305738092e0186091a80d7c065c047a070700fa81d64037603dd01388074c03aa01c900e6808d411860d07012d82b5402520c7305738088c02ce00c3009e80254123600a30519405ee14c60185034282fb40dd20c270204805ec0d12023d00cb806ac101e0b6901dc81eac07fe088e80d5c1a1c035608d907a5807540cde086301a4808140885018581c78202c16d1017b82048298c0f3e079d03d080a2407220ccd015980ffc1275000580578005c1ec20a63080480044000a068b036782f2c0e96027f008681b1406360a748086c1a2c04fe074b014480984159a000d84b781942000b00af000680d240022001b000b83d8414c6100903cd81e7c0f3a0005028081fbc081a080f0793821f408a6086d0146811740f56028505b580ef4021a0bcb03a5809fc1eb6017b07f08104c0836044906ed8364c09f602c1019b8375a02f7027f05e581b2414ea0267013880612021b050103cd81ba417b20c270347812cc1e52010d012a8328404e6042f06c983bc4068a0de88002c0034002200af000b83d8414c61009018e809ec000a0bcb03a5801c4035e017b03a582f2c04f6079f03ce829d40bd60605030e81a6413fe024b03f581fa40489024b813d829d40e960bcb028682e740a4e0ea3032781fdc0f660c51046f812840f3e05eb03ce8181413fe0699030e82eec158607b90122406be20120017005780044001a0f61053180c7404f60005003881d2c1796034903cf81e740f42028901c88372c08160c8b07f782b34056207bd03e181fac0fd203bd022e82b6416d602df013082db401d2096f01bc8032c04960271013982dcc037a0ef10326806bc07c20bc3066380ccc078a0847043c82ec20497027b03a582f2c04c200e9006481e740fd6079f03f482dac01960e2905b680de408160391014481e6c0f420257053a82e7411ca024b072a8393c17e2034306ee808d4083e04d905d883294123e0ef101608201408da03d1027a4098603a2026706a3829d401c70b9d0727401c60e960bcb03e58202c100e0dcb0071801260a1a04a48002c40241ec20a63000b802bc0022031d013d800340692001b03cf81e740f42068302f1817f40c2a0caf0794827fc073e0689011e8095415be02610131809c404e60a61077880edc093201bb046c81c940e2e01af00d581a1c061a064503d981fdc057a085b02de82b0c08b20dd70739829bc125a07b9032d80b4c06c60361027682e9413b606d904cc8274400920bd5003880f140ec60941004b80ebc000a086c8186c3bc414c207a10558807bc0d0a038f03da836b415ae03cb067f8376c07820bc301868331a076f07cb022840e7e063a027b01c88372c0816072503e580e7601660273011a80d0604aa032380dd8237c1bdd031d83cf81e740f4205f1030581a7c0c460b8f0347827fc0dbe0bcb03a5809fc090e0a7505ce81b241caa028900e8801ae159a096f032a40036002200af000b83d8414c61009000681a2c0d9e0bcb03a5809fc04de080f0035833bc06370267013980c1e01d2096f04a880b86019604c90328409be0d16027f03a581b3c006e006b067781b1404e20273066d82544041b06b300d3c29841cdd006b834582f2c0d9e028905668194412de0ea301688019e045e0d98801bc1a2c04fe074b036781f1c101602d103598194419b602bd056c81b12001b001100578005c1ec20a63080481e84001a050102068203c153e003705e581d2c04fe00670677800cc04ce0271013982db401d2096f04a88247c04420ef100608032c018e0a610295839cc1cee0ced0321817740bee019701bd801ac01ae0e5d063581124035601a7027c829241982077901064019e101e07ef028080a240832088f06988002a006f080f020681fbc0a02079f03ce81ba417b20c270347812cc0cde025501248099404de0273045b81a1c085e0455020d810740d0a0ab1032281ecc0fee045905878196c14d60b6b058080dcc1fbe00668006c0044003600af000b83d8414c6100903cf81e740f42000d001b8080c0512040b064580a7c05c207c303f482b64001602eb817280ac205c3028905668102c04fe074b05e582474056602eb017080b94001607df03f08249405a20d3b03218099c04e60ce9067680bce1de2031a8168c25bc1d46026705b040b0619420aaf075182cea053f027f05e5817c40c16069f031182e3c0cfe09ff036f8121c11790203813f81d2c17960cef0019805ee04ce02710139803a412de09510065829840a560e73066d839da006f027f03a582f2c14c607cb03e38202c100e00e301488102c123a0ad9017280ddc006d00e3813f829d404e205ba8006c298c0dd207a105ec8309c0cde01d90006823940492043104038099404de0273005981a2403e6017b023081174198201a5032281ecc00ce072503f581fa4020d0067832281fdc057a07b3042d8201c0cde0249034781ba4184e079d03d082b0c08b207b9032d81d4c16020e0701108087c01c600670530813b4125a04370183813d410520cf480d2c09cc04e2080703cf8178c0f3a05fd04ff81a3c0c2a068303d082ac40eb20685048f80884043e038f03da8374403de0cff024c836b407960a1904ea806940375) (ReplayFast.packedGroup 3 0xd7c3ae4178501618531806140d0a068900cb806ec046a01d500e98075c081207cb0434819bc0f9a07c703748309c17da0687038681a3c0c2a05fd034181e6c0f420fb30459806bc057a02f7001a80b7c10b60e59018682b1c1276028b01d080e8c02da02d7063980c4402c203ef05e140c36046a01d300eb8065c0e1a040903cd81eac072a02b305bf80a3c052e030d02768298404460127053381c641435030d839c80fa402c102df83448298c030a068505f681a1c0d1e05fd0341810240f3e079d00fa81c1c15aa0129011180e5402220207010282b1c127602df032d406be0c2a06830531806140d0a068900cb806ec046a0bed034381a3c1f66))
def a18 : List (Nat × Nat) := [(2,0x3fc1fa0f8078035819209903f01e40c205802800e006a018), (6,0x2800d606002b010005602080e006a020), (27,0x7c03c01c00d606883241800b6054826411008503c81a00c205802b0140070035), (36,0x3f41f00f007003581a80ce066030015208504001e40d006102c01500a004101c00d4060020), (51,0xa083f41aa0d006682141000710340140098030), (53,0x5001e00d50648300152094044021410007002080e006a020), (56,0x3f41f00f007003581a20c906002dc15209904282000f206803081600ae05002080e006a018), (83,0x7e83e01e00d706a83241800a904c82140f206903081600a004802000e006a018), (97,0x5c01e00cc05a02000e807203881980c805f02e01680a004f026810807003701a80b404802200f007002400a), (113,0x2f00f806e035419209904282000f206802c0150082035), (134,0x1fa0f806b03541920c0054826411008503c81a00c205802b0140070035), (176,0x3fc1fa0f607803a01c00d706a03441920c0054826410a08003f01d00e406603201840b0056028012008003501800a0040018), (179,0x2e00f004001c40d805f028013c096030), (189,0xf8074035c1920c0054826410a08003c81c40c205802b814009004001c00d4050018), (194,0x3a01ae0cd064822010a048), (210,0x2f20fd07803981c80e006783241800a904c821410006803081680b0055028010006a02d), (211,0xb003f419a0c904281e40da06102c0140098041), (213,0xf8074038019c0c0054826411008003c81d00e206102e01600ae05002000e0050007), (215,0x29c0ff07e83d81dc0d706702f80fc06e028013c08c00e), (257,0x7e83e01e00e006b03501920c005b02a410a07903401840b00570280104070035), (262,0x16007e835819208503c81b40c205802b0140098041), (293,0xe406a03301900b404201e80d405a02200f007002400a), (304,0x5041fa0f806a832413208504001e40d006102c0140082035), (311,0x7e83e01e00e006b03241800b6054826411008503c81a00c205802b0140070035), (326,0xb083c019c0ac04001c80e206603201840a004f0268118084035016809004401e00e004801c00a), (335,0x1f00f0070030016c0a204902280f207003401840b00570280104070035), (352,0x3c01cc0d606703301920c706002b010c08003881a00ae05002080e006a020), (360,0xf807803581980c005b02000f207103401600a004101c00d405a020), (367,0x2e01540a905301fe0fd07b03c01d00d706a03241800ad054826411808504001f80e807202e01600ac050024010006002d), (368,0x1fa0d605482140da05602080f406a02c), (373,0xe906c02a414a09904b0250110018), (377,0x2e00ff07802f81600af0530238100071034014006002e), (387,0x2e014007e83c01ac0c0054821410007103401580a004101c00d4060020), (398,0x1fa0f807803801920c0054826411008503c81c00d006102c0140070035), (401,0x16007e83801b00c4060026410a08003c81d40c2058028010006a020), (416,0xbc05801fa0f807003601880c004c821410007903401840b005002000e006a020), (462,0x7e83e01e00e006c03541a00c90620300152099044021410007903401840b005002000e006a020), (463,0xfd07c03c01c00d5064830016e0a904c822010a07903401840b005002000e006a018)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61d06b081a640e96027f0374808dc047e02290327825bc03da022f007f83ecc14a9022983cf817ac0f3a060504ff818741ac207a105dd80af4158e0b2f04ea80bc41eae0217014d826640db209db05e08275a043b06b100ce8064c081207cb0434819e4101e07cd035d835840e1a06c9030e818140bd6069903a5809fc179207a103d781eac0726039503d680acc05ee000f0147800d41b6a021704cc81b6413b6021d00de8074403aa0b6d05d783eb41f55021d835880674033e07c703e581e7c0bd6079d0302827fc0d9206bb06b081d2c036201ed04eb8193c177609d4810bc1a64137e09a5065c81b241796099d065b8268c138609af04e281b7c0fb60fd304e883ecc045e0bae80f6c1c341796096f0680807d40e0e013700ab808bc0dde0fb904554073e03a201cf06e3803a202c3040904348298c08ce018505f6809fc0e960bcb037480a2407220dbd056c82b34127603f5016180e8c186e023d00108076c03be016100dd8074404e201d500e6808d416da00e904b78096c1a7e00c100638192c0c86064702ee818440c9a0243006b83ecc02cb0d35048d81c3418e5016183a58065c02ca064b008ec3f6412dd002183a582f2c0d6e0c3300cb8316a003f000502048006c015e001707b08298c20120bd9034780084023a0a9f00b081a24047a02550134809cc02f6001f028081fbc0856045502098106c083a06850558819140f6607f7015e82b0c10b60057054181a1c1a66065b018c81edc05fe0de4802bc1a3c0d0a0ab10322810240f560057015981c74051e021f00e4c298409d9001f834781a2404e6017b013881e7c0bc6079d02fe827fc0c2a068302048298c0f4201bb00e0830fc0e4a071b038f810fc04420ef1010f8247c14c2001f034280e3c0f6a0b270541833fc0d0e0d3300d48220c0cb609c503e781edc027b09ab05d28048e134a09db0659802a6162206d8800fc09a404c6026d0344808f40c2a068302048298c0dd201f50791807b40c8a035f01b181ecc057a01230054804f415060ac7034380a2c0402001e809ec0e54075600570095804f40d0e01af81e382502015304090434819bc0dd20c27053182fb402720b69005481a1a02f7019702cd8126202c30bd902048298c05120391005980ef404e60235012a808f409660def061b8237c07ea01bb009dc1c941b79011d834782f640c2a0683053181ba40f8e07cd04078202c100e06850343804740d12023d00cb8095404da02630134809c404e60c3f00dd8070404420ab1010f83ecc0e36013d01008191414c20f2300f6804ac057a0a6f01b180e54158e028b000fc05b401260097000f81e64149d011d840581a140f8e07cb03478102414c6028901c8824741b7a0ad9056680b940c8a093b055880fd404e60927061b40086002e068f080481ba4184e0bd9000281024003600af07b08298c0f3e079d03d08119c17da068700c281a140042050103f78203c18ba042b022a82da4153e03b9033781eb40f5603a1009c8223c1982028f01fd829ac177e04ff027d80dcc0cb6020703ff81d4c12920f23047840086002e0f6108048298c000a00af0233806140d0a00a703448065c047a001b05ec81a3c02f606e9061382fb40d0e070d00ef8076c0c2a05fd0341810240f36002105b480ee40f4e07ad03d580e54074203a3008e806ec03820c3f039281c6c0e3e01a9043480acc1fda066f01fa80a5c02720a1306da82d9416fd01398018800d4110602f6808ec1a140dd20c2703cf81e7404e201d3012d82b540976064503fb80bdc1eae085b018982ee40622031503e782ec40227043505e140086002e0f6108048298c000a00af0233806140d0a00a703448065c047a06e9061382fb40d0e070d034782f640812001b03e581f1c0f9a08690337805840e36071f03918008404da02690135809c404e601c100278085403ea0645015e80bdc006a00a90563824ec051603a300b48030e023a014a8054c09a40e1a040903cd81eac072a02b3009580a5c02720a148027c059c0251002180b081d0c0e8e0723038f81c6c002e00af0002810240f960869033781f340f8e07c107b08402414c6046700c281a14014e068900cb808f400360bd90347805ec03be01db03748309c1a0e025b025d80084057a02f7001a8013c10b60e59005480704087e0bc301888200c1eae0bd701d082fd201530a63015e80bc40e860723038d806140d0a0bed034381e7c0bc6079d02fe827fc0d1e06e90613818540d06040903d08074c046a0fb307ea81b7c135e09ab04d2832cc133a0999036c8276c174e00570563824ec050a029b01d082e941eae043d05e04015e0d0a040903cf81e740f56039501598049c051e0c1d07914013e08120869033781ba4184e0a63015e80bdc006a04bb0730806140d0a068900cb82fb40d0e070d0347818540bfa05e3034181e6c03ea004f00e0806a402760ac7049d80a2c074600570118808b4144a012900548044c04960096802bc07d40186005700e44013e14c60185034282fb40d0e068f030a81a0c03ae01d3011a83ecc116602de8010c10240f960869033781f341cc20a6300c281a140dd20c2705f681a1c0e1a068f030a817f40bc6068303cd8191403ea004f00e0806a40276093b01d1806bc184a0021017b82e34006a028b00e4808b4181e0a2480e4c3ecc0446091b009e801dc0267012900998025a035f01f50061808c40452012905738044c0495013b80fa81c340812079b03d681eac072a02f7015982b54006a0297011882cd4142d004f834281a3c0c8a01f503748309c0d0e070d030a817f40bc6068300e980724039a0235056a804a411ae0fb3011180e540276011101468246c184a004f003b82f1c17190161800b802bc000a040903e5821a40cde07cd03e383d8420120a630233806140d0a00a703448065c047a001b05ec81a3c02f606e9061382fb40d0e070d00ef8076c0376027100e9807541a0e025b025d805840e3a075903a98085c043a0645032d8049c057a0395017b8216c12760315018880e8c035d) (ReplayFast.packedGroup 2 0xff07d980b7a061b019f03e681f1c0e96027f037480af405ee0f57011b83ecc051a096f00f68099c01fe02df868382952051b07c703e582eec0f9a07c103cf81e7410b60bb9018a80bfc06220d0905e182fdc07e60b6b05fc408de0e96027f0117809cc12de0b6d012d8216c01b204bb0116c0c5417850229835d806c40d62019d00c98067c0d92))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xff00e8809c4046a0b6d05d78341c1f660faa807fc1f340f8e07c103e581b240d7606b1030e835840d32074b013f81ba4037a0d03011480c340c9e096f00f6808bc04ce) (ReplayFast.packedGroup 0 0x3fe0326019d010e824ec0742))))
def a19 : List (Nat × Nat) := [(15,0x3fc1fa0f8078032413207e03c81840b005002000e006a018), (16,0x3c01c00cc06002a414a08504001c00c205802a8140082038), (39,0x2e014c0780330100071036017c0b8050027813406000c), (43,0x1700a603f41e00da06b83301920c506002a4140099044021410006802e0140080018), (84,0xc945e7), (97,0x29c0ce03701b40a004f026811808a00e), (127,0x3fc1fa0f807803a01c00d806b83501a20ce06603241800a904c822010a08003f01e40e206603201840ba05802a014009e04d024010808203801b80d4060028011006002400a), (137,0x7f83f41ec0ee06d835c17c07e), (142,0x30016808003a01040700350168090040014), (145,0x1a78b7a0c00510108080022), (153,0x1980b403a01b00b8050026812807803801a80c802800c), (156,0xe8054829011004001b80a004e007), (157,0x35c1aa09904b0214042018), (158,0x1b18afa0c005102781380610210100044021), (176,0x7e83e01e00e006b83541920c005a02a414009904602140f206903081600a004802080e006a018), (178,0x14e06702b00e406a03301900c2050027813408c04201d00b004401e00e0048014004), (189,0x2e00fd068032418008504001c40d006102e81540a0040), (215,0x3b81bc0db067831809c04b), (228,0x7e836815a0a904f02140da02c), (231,0x2c20c005b02000ec07502080e006e0350180098040016), (246,0x1e00ce066030010007102f81740a004f026811008203801a80b4040007), (267,0xc460f0072035018008003901980c805a02a014009e04d02080e006e035), (278,0xff07e83d81bc0be05782ac14e07e), (283,0x5c41fe0fd07c03781ae0c005802bc15a0a705202300fc07903a01840b004101c00dc06a030), (326,0x3fc1fa0de06e035c1a20ce066031c15e0ad053829013208503f013c09a02c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18905e48153c1ec20559028f816140a86058f02b7815e418a208a900e88075c04e2023505b6803a416fe025b00648020c0eda079502ca814e40292053102c6815dc0a46056502cb8311c01b200d500558152c178605350292804540cc6064d03f982b0c02df0319042d40456040e057f028481574022a055a805bc1ebc015e046707b081024001e03b901d082da40f5a039503d381eac05fe023d03a5809fc030a0907000b82f240036079b03cf81e740d5e06b7064d8077c03b600b700b781ef40f9207ef05cf83d5c18a208a9033a807440006096f00498192c0e72018d85dc8392a02df0695030c818040d6e03a103a5809fc1792040903d7821a40566016d033a80ffc07ea096f00bb80744045e026705bf8070c1f760d07007cc06a416c900b782048237c016e07ef0068c10ac063500b780c8806640336079f07b081ebc030a060103ce8179c13fe079b064d81a540c320409048381abc077203a105b481eb40f4e00af054f808f40e96027f000b82f24003607a100b781ef40f9207eb03f482e7c05e202f704ea819d4053a0b4b00498340c0b7601bd00d88275c13b606d904cc8267403fa0cb7039b8034400ee0baf04dd8392c01f2026704d5802dc1a0e09af025d81b7c080a09ef01f3827d202df040907b081ebc120e0185035781e740f36079f064d81c340d2a061903008179c0d6e00af054f81e84077203a1066082da40f5a07a703d581d2c04fe001705e48006c10d202b30156819d4052e034d0049806f40362016d0062825bc01ee022f013383eec1a0e0955048d809d40e6e00d1003b80424146a009903768014600a2097c80b6c1e740f36079f064d8192c024f07f705618216c05ee031307ab4003e05fe023d03a5809fc1ec207af00578119c030a040904838005c1792001b03e581f040f8e07cd0407821a4001e0c5100e8809c403aa096f05b6803a404b6076100658031c0f0204bb000e8049c127603a101d1805940d82067f06ca8035c0e1a0c7302994059604fe023d0628809c404b604bb03c0808d403ae07c703d08077c02ca0671033b8190c0c260fb3073982b1c08fe047301458329402da077d017e4059604fe023d0628809c404b604bb011a8073403aa01d703e6839840f8e07c103a581e7c0f420d07006b8036401aa00a30055805940cc6064d015e839cc061e0ac705dc8308405ee047f072c80a2c064e0ca50660813f402da03eb00c6405960dd20fb300b780af40c8e05f702ee8184402c9016f837482e34051608a9004a81d9c0e9a0c588093c09fc1792074b06288074401d200c7006582db40ec2096f011a8075403a601d702338398408120869011e81ebc0f56039301ca81eb4056608a900b780bdc0e520083009381b040cfe0655072d8035c09060c6d02994049e0f2a017f03b6812ec0f02027f00ef8049c0293067703098093c1f660a5e8093c1e5402fe04bb03c081d2c0f3e07a1006b8036401aa00ab00938198c0c9a02cd05dc830841ce6030f066080c9c194a0e5901f5812ac09aa04fc8093c1db40f3e079d037481e841f660fd5036f8049c0bba0611069a827fc12360e67038680444025b0149010a804b2024f076d073980c3c09060e5900938088c14ce0bc3037e81c4c18e603f105594007604fe074b00e8803a4018e00cb05b6825bc0f3e079d03d0819d40d5e06b703258036401aa01df015e839cc061e0661004980bdc08fe0315016682ee40e720bc30660810f409fa07dd026c82eca001f00af020481f2c10d2080f03e680bfc0ad2074b013f83d840f5e046700c28241c002e0bc9000d81e6c0f3e079d03d08065c033608df00cc806440cea06af035b8179c0c020619034a8326c0b2a01df00ed827fc131a009300de806c4003a07ab03d680acc05ee000f0147800d4021201fd04cc81b6413b60c4d04eb8271413aa09ab05d6826ec196d01fd834a826e41972099d04e8832dc0fb60b388084c034400ee0c0d05d740076002e00af05e483d840f5e0185020481f2c10d20675048381abc0126080f000d824ec0742001c8049c1a540c32060102f381adc0e96027f00e8809c4046a096f05b6803a4175e0d0703258035c06c6091b0739807f400b304830111400760f3a079b03cf8326c0d2a061903008179c0d6e06af033a815e40f9a0e6103e381f040f96023d03a5809fc0ac20565000b8340c0b7601bd02b5806c400b2064b0062825bc01ee022f01338341c1f76091b003b80264012e001d014582e3200b3010902aa8154c0ae60e6102c3809fc0b32074b02be806240a52001702a783d840ab2051f02c28150c0b1e056f015e82eec158e02f1017b83d5c0516029b001a808dc0a2e051d029280934018a096f007b8099c0126009706838016400ee022300fe8246a049b052302bb814f40a82059703cf81e740f420c4702988216c17720315018b80c040622058105e1814d40a5a054b05fb80fcc049a04b105b58159c0b16032902c980cce0a760510817fc1d2c04fe0f6103d7802bc08ce018502048241c002e0bc9000d81e841ac206b103648077c03b600ff054f82da4077207a701ca81eb40742019f007a8193c0fee02f707ab8216c17720313018a80bfc06220e4b0652810d409620bc280cfc1aec0d62074b013f8067c061a0d03016f81fbc06370501022a40c36033a01930364818740c0a05eb034c81d2c04fe01d10138808d412de0b6d007483ecc0c9e076102de819e41a0e0faa816fc1ac40326019f03d0833040d9206bb06b081d2c0f3a01bd0681807b40c9e07f7017b83d5c10b60bb9018980bfc1c960d090652808a607ce0410807fc10241ec207af048381aec1ac2070d0364806140d62061d0302817ac0d32074b013f8005c179200af03e58203c10d20679007f8314403a2027100ea808d412de0a7305b682ebc1a0e0fb3032780d8c018e00d7048d839cc022201a906398120c029203a3053380876072a093a807fc02bc081207cb0434819e4101e06c907b081ebc120e06bb00c281ac40c3a060502f581a6404fe001705e48006c01fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x305b682ebc18e600d702994020e032e0593011e81d2c04fe05610233815f41792079f03ce8077c03b600f500418140408aa0bbf027d829ac1d86073701b981f3c01d607f700bb80744045e026703268190c0c8e05f702ee8184402d201c307d98341c000601a90064c06c41235008382b581504032e057102a8808f40b0e0569013f816640e96) (ReplayFast.packedGroup 1 0x6660a020bbf027d813fc0cd600d90105800c41c7d01158360836540e1a0197011e81d2c04fe0c5104548074403aa))))
def a20 : List (Nat × Nat) := [(7,0x7f83f41f00f006b83501a20c904c82140fc07903481840b005002080e006a018), (14,0xb083fc1fa0f807b03c01d00d706703301800b605802a4140099046022010a07e03c81a40cc06102c014009804101c00d4060028), (40,0x14102800c005a02b012808001c008), (44,0x2e00fd07803b415a08003881b80a0030), (65,0x74838c1b40d406583280ff07e83e81f00f607803781b00d406803381980c906002d81520a4050027811808804281f80f207103481840b005602a814009a04402080e006a018), (73,0x5841fa0f807803301800a904281e40cc06403081680b0050027813008203801b80d406001c), (91,0x7f83f41f00f006b835019209904281f80f206903081600a004c02080e006a018), (100,0xe406a03301900c205f02d013c08403a011007002400a), (104,0x7f83f41c20dc06c035c1a00a0), (124,0xd203901a80cc064030817c0ac0530278108044012), (127,0x3fc1fa0f807803a01ae0d4068832413208503f01e40cc06403081600a805002080e006a018), (132,0x1800b6040010407603801b80d404c016), (138,0x7803801a80ce06002140f207003081600aa050026811808804101c00dc06a030), (147,0x3f41d00e6068032415a0a9052028011808804280b0050007), (150,0x29c14c06703300e206902f01700a004f026812808800e), (164,0x2e00f6078033816c08003f01dc0e407103301900ac050026810806c030), (178,0x1fe0fd07c03c01d00e6070035c1a80d106703101780b6054826411008503f01e40e206903081700b0055028013408c04101f80e807003501800b005001c), (182,0x3f41d00e606803301920a905202801180880428130058028), (183,0xfd07782c015e0ad052023c11802c), (198,0x7e83681a00b005782b4148099047023010a02c), (204,0x3fc1fa0fa07b03c01c20de06001f80f2070030813c08203801b80c001c007), (207,0x1fe0fd07c03c01d00e607203601ae0d406803381980c0054829013208c04402140f206603201840ba05802a014008804101c00d4060028), (254,0x623066016809803a), (270,0x3a01b00c90630214090045), (276,0x7d03cc1bc0dc06d835c19405a), (367,0x5801fe0fd07803a01cc0e4070035c1a80d006703301800a9052026411808804282000c205d02c01500a004402080e006a028), (383,0x7f83f41f00f006b835019209904281f80f206903081600a805002080e006a018), (390,0xb083e01e00e806a030015208804281e40cc06403081740b0054028013c09a04101c00d4060028), (397,0x7f83f41c20de06e03601a00a0), (409,0x8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e6072038c1c40e006f83781b80db06d035c1ac0d506a034c1a40cc06583280b2)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x501054f811540832041b046f8065411f20a750364805841d4600ff0327811740fee02bd03d98216c19820ac3027d81f9410060a6a80cac1d2c04fe0bc90133809c404e6096f05b6803a40386073f03b08032c018e014900ca819fc0caa0533006a81fdc0f6601a9033582bfc0d81019583a581e84043e0ef100fb839cc0c8600d906a483702029306b702878192a028700af0204821a40e96027f00078005c17920f6103d780c740292008300ca83a8c03a6050d033c8193c028601bb046d80bec0902012505ce82544045e0e7480e9c1024034307af00cdc36f405120391048e830dc05ca03f505c680ef20287074b03d78005c015e000f018e809fc1ec2019507518020c029204610204821a41792079f03ce81e841ac2050d02f5818140cf2064f00dd8340c037a09ff017d81fdc057a07b3042d8064c033a08df047c8341c04ae025505dd8091c047609d500cd82b0c0e220143037581bbc0dda010900d081aec0f7607b90332803541b1e0bc300d1c200c06f901a1830e818140bd6069905e4806c41176091b033282bfc1d19019b813f809540476025701238341c0c3a040901d68201c1d0e04a701478066603620217057c406560f5e031d00418102410d2012b01c78202c077a016100bfc36f40512009680b0c1d2c04fe0bc90286819e40a4e02fb05ce4020e04fe0bc9053a8336c1c6a008280a4c1ebc002e00af000780c740e96027f05e483d84081201850041804ac1d460111007fc10241ec207af0483802bc10d2074b013f8003c002e0bc9000d81e6c0f3a0d610286819e40c9e0d03017d81fdc057a07b3042d823e404ae0255017b8091c04760035007f8396415860aa305e1404ae0e96027f03d781ac404c2028904b782d420107074b013f829d419b602670139825bc01d2021f02788192a001f00af07b0810240f3e079d03d08119c001e0039004181b1c199a011186de80a2407220103849d8025e07ea0c368041c003c007206d100ed8077c0f3e060903ce817bc13fe0f6103d7802bc08ce0185035a81a740c42087f00da81024120e06bf000b82f24003606e903d0808f40106072503de81f0c0f9207cb073082da40772039503d680e84173e02f707ab819f4006a009700948040c01ea00e903298031c177201150075c1ce41c95009783868030400ee0baf0084803dc045e02670375802641f660d070680831620107023d0007800e40da201db00ef81e7c0c12079d02f7827fc136a0f6103d7802bc08ce0185035a81a740c42087f02048241c0d7e001705e48006c0f420869033e8020c16d207ab03d380e540f5a02b3014b8025c01d6071b03a081d1419a6014b008880654136e017f0095403ae0da206b5043f804a4020600f500758194c01aa07f7042d819a40f9e0137818980bda025301a100ca80452012f0869033e806d4012e010903f9800c600620668808ac26d40da2069d0310821fc02960cd304db8035c01d6022f0133805820107000f001c802bc08120869033e808f40da201db00ef81e7c0c12079d02f7827fc1ec207af02338241c0d7e01b50386826d4030a06b5034e8188410fe001705e48006c0f4207cd004b8020c0292071b03a081d1419a607390088804dc029609b700bf804a403ea0653015e8045202ff02690118805861a0e015787d983f520297098d0801803cc13a9011583e680bdc0f8e07c103298216c022a0f0902768242c087a0c1e808ac194c0cfa06d1035a806d40906012901188088c040a0669018880452026f013700ab804a402560215007e802fc02950149833e81e7c0c12079d02f7827fc136a069d0310821fc036a07a10081825bc01d200eb032983c24018e00d9006b8035419a60669039c80456057a0473023f81f340f8e079f03ce81e8405ee0035042d83964059a0bb90660832941a0a04b1026c82f0c177608d08081c26340da2069d0310821fc045e026707d98341c1faa09b70801803cc13aa070500638000e000608968079c26b4135209a3065b83124131e099503e981f54175a09cf039882fac1969008383d781024002e00af000d8119c001e003900da821fc047a0869033e81f34012e079f030481e740bde09ff04da83d84030a06b5034e818840f4201a100818068c032a0ee500414025e1cc208690060801dc175e00f7004c8025c0586028b017b80acc006a029700844020e001e0039036883d840f5e00af0233806140d6a087f000b82f24010602bd01618194c018a096f007984002010707cd0007800e4015e04090434819f40da201db00ef83d840f5e0467048381afc036a070d00c281ad40d3a06210304817bc10fe001705e48006c05ee0035004181c1c12de0d0100f683fb404ce06eb06838042412360113839a802de01ae0a308041c003c007200af0204821a40cfa01b5000d81ebc0f9a0467017b800d40f8e06d100ed8077c0f3e060903ce817bc13fe0f6100c281ad4120e06bf000b8194c177609d50041824ec07420f57014682ee416a50083833e81e7c0c12079d02f7827fc136a06d1034e8188410fe0bc9020481e840f5e07ab01c980acc052e010906da8334c200600d704db803ac1fa6022f07d94003e015e0467000b83d840812079f03ce81e840f5e000f06668322c183607c7040780582001f074b013f810241ec207af00578119c120e001705e48006c05fe023d000782da4077207a701ca81eb4074203a3005b8065c010607bd03e481fbc0fd607e905cf80bdc18a208a900e88075c04e201d5011a81ca40006096f05b6803a416fe025b03b081db402fe07950089804540cfd0113825d81e0404fe01df00a4812ec0f3607a1006c8035c015602d70089817740c22064d03cd81e7c0f3a07a107d983f540dbe0cbf06db4044e10b60bb9018a8044c1c950083805b81ebc015e046707b081024001e03b901d181554153e07a101d08330416d207ab028c81eb4072a07a7017f80614120e001705e48006c0a520869015980ab407ee0297014780ffc07f603f501a68146c0ace053d004181b040cfe0d950386806640229) (ReplayFast.packedGroup 3 0x1be0c0a064f00dd8340c037a09ff015e8216c0326019d04ea806640cf20293025c80d2405620dd703d580b4c05960a8303328129c040a070f06998362c04560379003782f0c0606049a80ccc1d2c04fe0bc903d080bec1a0e0257012a8091c04760199035d83f3c17be049501178199403db00d505b6406660c3a019880eac10240f5e0a9f03a582f24120e0c8b05b480ee40a1a039503d680e8405be01ba80e1c10240f5e0a9f03a5809fc1792012b01c78061408ba01610286839240a4e0e31026a8138c1fc1016183d080a241ad20dbb00a1c11c4194900ff83a5809fc001e00af000b83d840812079f03ce81e840f5e086900a1810ac101e))
def a21 : List (Nat × Nat) := [(1,0x14104e01700aa03c01a808003a00c), (7,0xff07e83e01e00d7064826410a07e03c81a40b005002080e006a018), (24,0x1c00ae03000dc04e007), (55,0x16007f83f41f00f007303901c00d806b83501980c906002c015209e04e026412408e046022811008504001f80f207103401840b0054028013409004101c00d406002c014008003000a), (65,0x1fa0f807803801920c005482140f207103401840b00550280104070035), (75,0xfd06c035c1aa0c7062025c128054), (91,0x14104f0178082037010007c02c00e), (117,0x6802e8160099047023010a05b), (121,0x1bb0b4a0a204e8108074022), (127,0x1fe0fd07c03c01ae0c9050026410a07e03c81840b005002080e006a018), (129,0x3f41d00d806b83541920c404b82500a8048), (136,0x7e83a01b00d706a83241400990428150090018), (137,0xa08178082037010007c02c00e), (138,0x15f41f00f0070030014407903301900c005a02c014009e04d02080e807003701a80c004001c), (148,0x15f41f00f0070030014407903301900c005d02c01540a004f026810407403801b80d4060020), (149,0x1fa0f806603241800a904c82140f206803081600a80500260104070035), (155,0xe805802bc1560a9052023c110028), (161,0x3f41e40ed073039019a0a2), (164,0x17007e83c01980bc0548214100068028013006002c), (165,0x1bb0afa0a202100e804401c), (171,0x38185c01e008003901c40cc064028013c09a030), (176,0x7e83981c80d706a834019a0c404c82140a804c), (191,0x3f41b00d706a831c1880a004c82140a8018), (202,0x17908003fc1fa0f0072035c1980c906002d81520a004402140fc07903401840b80580280104070035), (205,0x1fa0e906c035c1aa0c905482801320880428150090018), (208,0xfd07483601ae0d506482a41400990428150090018), (209,0x30017e0b605702ac13c03e), (225,0x7e83e81f00f006b83401920c0054826410a07903881a00c205802a014009804802080e006a018), (233,0x7e83a41ae0d506482a41400990428150090018), (234,0xff07e83c01d00e006b83401980c906002a413208c04282000d006102c01500a004802080e006a028), (246,0x14006001e40c204101c00dc06002f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46703d78078c030a040904838076c03be01e505e4809fc001e074903cd81e7c0f3a023d00008007419160b6901dc81e9c072a07ad01d0822a4032e0619034a8326c0d5e016d037c81c3412de097d0077805dc03a2022f013382c4c002a016b07dd8096c000e0795052f835ea003b023d023381ebc03c6018502048241c1792027f000781d240f36079f03ce81ba40f8e001d012d8099c04e20b6d04b7803a410aa01bb039f81d84018e019700c88179c0c020c9b0357829340df2070d0514400760f5e04090233807940f9a0247073081f1c001e0001011e8078c030a090700ed82f2404fe0749025d80314012a0d0300e88075c039a001d05b6803a40ec200cb00638028c05120ad9056680b0c1a8a06428051c065c001e0001011e8102408ce07af00f18241c03ca0169007e80594127500958007809fc08ce07af00f180614047a01e503e683984018a04bb03e3800041792021501248065c05120ad9062882b34058601d100e68190c012a00a305b6403160e92079b03cf81e74018a096f0077803dc03a201bb00cb8326c0cea06f9060a409260976000f0000808f408ce07af00f1806140812090700f282f2404fe0749010a8065c18a208a900e8803f416da00e9049d81d84019600c700b2c0e84074601648123c0a4c06920b9f03d480ada042b07cd020481ebc0c9602bd02de80bc40cea02a9015180924171a002981d38100a001f040907b08003c0daa0029036981fbc101e0215031f80794048e0b3f055481414197a06cb05f2810b4004902478007800a4042a06d3040781fbc0daa04090348809f417ce04270216800940d96024381c883b52004b06d5013e818fc0eba079b03d081e740f3e0e8f037d80794047a09290775823d401f6025d0530800940cae066d03d98307415920e70810ac1b4c101e07ef07b0810240f5e0215028280d3c17ca023b815780ab4046f03f70568408561ec206d303f780854101e06d5020481a4404fa0be70213810b401720467053a809cc038f0951053080664156206b900e0c106c1c71019982768195a0173080f020481ebc16d203b903d5830620053000f04d9830f40dbe079f030681e740be609ff031281b540f3607a1074781a841ec2040903d7809ec0332069103f6829ec0d0200b9031f807940df6075d001482a5c11ea01c7011f808f40d960e0b01c8836e41c9e0a83054481064084206c303ee806ec038207370203402e6001e040903d7806640d220a7b034081fb40daa027b0350826cc187a06df04d7826ac134a0cb903cf818340f3a05f304ff818940f3607a1074783d84042a07fb01a7808f4055e02ad054080a5c0f5207ab01428310c03de0a83012a81b0c04ca02710139834cc0cda093701b280804043e00b9003b82744133206d904ed82e9c0376080f0282808c6084e0220810fc00a4006a02f88100c065c11be06b9071c81204185a0759032b40666001e06d5013d81e6c0f42079d03cf83a3c1ec2040903d781d7c0e96019904078087c0c7e01e50100808ae0f3607a103ce81e7c1d1e063f037d81b5403ca075f06728195c0f66031f0365808f412520eeb047a8099c04ba0a610012803a41592066d0065839c2043f0199040781fbc0f3607a103ce81e7c001e0e8f07b0810240f5e0c5d010f81fec069e050502d580abc055a0073014781e8c0f5602f903e782a0c077a0aa3058480fdc11d60221820981152043f0f610007806640fde0215040781d2c0daa027b01038085e04160a74810ac03540d95020b836a81d7c04ce027304b7803a4043e04f1032b4081e0e96027b03cd81e840f3a079f0747810240f5e046700f28061419160b6901dc81ae40d9607a701ca81eb407420197007a8049c0cad0199800781b540ebe079b03d081e740f3e0e8f020481ebc0332063f00f2807d404030a7b071b830ec0d0101f5836a818fc03ca074b03af809ec13660c3d036f81e7c0c1a079d02f9827fc0c4a06a103d08121c1f9a092905ce839e20333000f036a81d7c04f6040903d7806640fda034f053d80ab4123a07a90365807bc1c6e0cdb0138809cc1c6606b880f7c119c03ca0b2a80ccc1d2c001e06d5013d81ebc033200830365809840512096f00e9c2b340cad019983d081e7c001e060d03ce817cc13fe09b3061e81b7c0d420625036a81d7c090e074b013d83d84081207af02338079403be01db0483806140d8606b900cc806ec032e06cb00e1c333401a9019983a581b540ebe027b04d9826c40f3e060d03ce817cc13fe0625035081e8403a2023505b6825bc01d20fb3032b81d84019600c702de8052c1ce60681023f811cc1a0e015f84f58036613e2007985c0827da001f001700078007c00df003903464003e015e001707b0810240f3e079d03d081ebc001e006f001c821fc0da20079036380a2407220acd0329803540e4a07cb066683a8c153e045d00b081ad201ab028901c881024186e0dbd00e980fd41275007983cf801bc0072060903ce817bc13fe09b5036881a740c42087f00078005c179200af07b0810240f4207af011e829d404ce026d0131809ac04e6021f01108247c1de20a61053f83c24121600e9039281c5c0e8207450434819f4175e00d9006a8052c19a6066904db81ce40fe60aff035f8080401fe012500f7807d41faa06b503be8090c02be007901c78202c147603bd06e7833fc079203cb06b48131c0ee203a303ee8137c1e0d012582768194a01ff07b7066c401be001e001705e4802bc1ec2040903cf81e740f5e027f007f81f0c0f9207cb03f781fac0fd2031d05b58020c0386006f01c780614077a01250144830dc0332092a8092c1d2c1d46050d0327806ec057a0125045c82544040b00cb0174401be002e00af0007803fc0fde07af018e8020c0f9607c3013f8006c1ec2040900ea801bc0512039100dec30dc125603bd00ccc0fd405d5006f805783d84002e001b0007809fc01fe07c303e581fbc0f5e031d00418075408ba074b03ce81fac0f3e07e905b58070c1d460409054f81f240f7a0bc90286817ac00dd) (ReplayFast.packedGroup 3 0x99800381c340df2027f068381e7c0f3a09ff03cd81e8404b60077004c8314403a20a1b0055c02ac16d90099813f81d240326019d048d8399c0e6a00d705aa8215200ef00c105d7801dc012b00f7004c400d608ce07af00f180614003a07cd02048241c03b601df00f282f2404fe074903cd81a641ac205eb0302818740d760679032781be40e1a0007015e80bc405ee02a90151800d4171a039301ca80e9c012a0435021e8340c09da023501868286c03ee0a6701114025604fe0007001a804241a0e06f900ed8077c0e92079b03d08025404a201cf042a806ec16e601b100d4806740806091b041f812c40147077b06524025604b6015507af400760f5e06b105ab8192a0003))
def a22 : List (Nat × Nat) := [(0,0x3fc1fa0f807803801ae0c906002a414009904281f80f207103481840b00550280104070035), (7,0x1fa0f8078035c19209904281f80f205802800e006a018), (14,0x660324152099042815009802c), (18,0x7f03f41f00f006d02a013c08503f01e40b00550280104070035), (20,0xf606f03601ae0d1064831412c056), (26,0x5e01fe0fd07c03c01c00d706a03441920c005b02a413208503c81c40d206102c01500a004101c00d4058019), (55,0x7f83f41ae0c906002640c0040), (59,0x1800b404001d008203b01c00dc06a024), (60,0x1da8e8474138b81c80d4066), (74,0xa082d00e803c01c00d4064024), (76,0xddc17807c03801800b404281e40e806a03301900c2058028013c09a046021010407003701a80c004802200c8048014007), (81,0xf2073039014406b), (85,0x2800c003c81dc0c204101c00dc060027), (92,0xe8070837c1ae0c904c8214090018), (106,0x3f41ae0d506482a41400990428150090018), (108,0x1da8e8471707501c80d4066), (127,0x3fc1ae0be057828013e099), (146,0xfd07603801b40a904f02140c002c), (175,0x76a3a11bb41d40e403901a80cc064), (204,0xfe07e83b01b40a904f02140fc02c), (222,0xfd07483601ae0d506803241880a904c82501180880428150090018), (224,0xfe07e83b01c20cd06482140fc04c), (225,0x3f41d00d806b83541920a9051026412408a0428150090018), (227,0xb803f81fa0f007083681920a904f021410007e03881a00a0041), (233,0xfe06a832415209404402140fc02c), (247,0xc906082e01520a404401e40e2069), (250,0x1fc0fd07c03c01c00c906002a013208503f01e40c20580280104070035), (256,0x17007f03f419208504001f80e206803081740aa050), (258,0x17106002f410004101c00d4060020), (259,0x7f03f41ae0d006483001520a004c82140fc07903881a40c20500240104070035), (261,0x5e41fc0fd078030015208504001f80d005002080e006a020), (267,0x1fc0fd07c03c01800a904282000fc07903401600aa05002080e006a020), (271,0x5c02c01520a404400dc04e007), (272,0x8003f41c20de06d83601a00a0), (277,0xfe07e83e01e00d806803241800a804c821410007e03c81600a004802080e006a020), (280,0x8003f41c20db06c035c1a00a0), (283,0x1be0d806b834019209704a822010a048), (285,0x6f83601ae0d006482e01400990440214090018), (289,0x1fa0df06b83541920a004c82140a8018), (291,0x3a01b00d705b82c01520a004c822010a028)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x1330d070003c329413ea077b04f7834d40dbe06f9000380264047e0e5500e880714011b00e9000ac02340029
def a23 : List (Nat × Nat) := [(3,0x17807e83e01e40e607203801aa0c906002d01580a204c821410007903901980c806102c01500a004f026811808404101c00dc06a030016009004402000c8048014004), (10,0x23007502c00f4070035010006402c008), (70,0x28011806002000ea05802080e006a030010006402c008), (76,0xbc03f41f00f207303901c00d506483001680ac051026410a08003c81980c806102c01500a004f026811808404101c00dc06a030016009004402000c8048014004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2068 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2068 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2068 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2068 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2068 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2068 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<2068 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 ∧ outRef (448+i.val)/2<2068 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 ∧ outRef (512+i.val)/2<2068 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 13, outRef (576+i.val)%2≠0 ∧ outRef (576+i.val)/2<2068 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<589) : outRef i%2≠0 ∧ outRef i/2<2068 ∧ newAt (outRef i/2)=i := by
  by_cases he0_5 : i<320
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<589 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<589 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<589 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<589 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<589 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<589 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<589 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<589 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<589 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<589 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<589 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<589 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<589 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<589 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<589 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<589 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<589 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<589 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<589 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<589 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<589 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<589 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<589 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<589 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<589 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<589 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<589 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<589 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<589 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<589 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<589 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<589 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 20, newAt (2048+i.val)<589 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2068) : newAt i<589 → wantedMask (newAt i)=get4 s24 i := by
  by_cases he0_16 : i<1024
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
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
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
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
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
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
