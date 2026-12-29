import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xf343d3100097f102467b0ffc4071018678254c957253c94e48d12280cd03350cf86bc48cc2ce0b5830c0c287b3489c1f607dc64a081c1fd1d3c6b519a52231ad810505b816c05a41681acc16505906b019b866c19ac1d409603f511203f0112815c112415705581550fe03f90fdc3f4 else 0x2d2cb4a2cf9264496d252491523748a85c123f45ca17185fd17eca6c296c58027b88c022fc9e82960597232c8ca27b09e916508be28d08c820e897d25f056b20e083725e4978140c75625d896548d84261a7843210a042c27b445d1b0845411686c0494123548a49770f2c3cc19543db) else (if page < 3 then 0x167859b3308d611670d5f32ecd8b156057131d8c7531e8d2710fc46f2e20b8533d4cf34a2128449f5271497d23b48b03e40f803e20e7928349c124848e922b2d843550d583680d7926f491d2392cb02eb0be82f30c743190c603132d1cc18305d23808c026d2d10b75062cb7d0624184 else 0x48f922e2444922246891724f4e3e39a0e3f23a8cd123788e5332ccd02374e67239cccf3328e2a2148854321485d3208853320c7981df8e481e48bf71e40bf538747912fd8e264a4d2904a2928549cd261495d24b48f522d1790cde17945ec179c6031804d9336c85823314cbc32fcdae)) else (if page < 6 then (if page < 5 then 0x2c04dff380cb053810ea93b4d2a04a71276493cda5293ca63299cdb42984a6936d8a6239a4a6636cca6b4a7529a4a552924a312874a0527549b1263496524d48fd22f35e4a1e2830a17284528f3b289c435b09f427dcecb27e4d6938b49f83aec9a826709a2269c9a54a6528b49d1258 else 0x40ad028409d02a40a50de4099007206881343d90f543d0fb81c487131c78718439d0cf43710ca43206a51a9c6d8436d0da43646623d8468e3d7cf5d1574fb112f84c113084cc1320545151054341d053f14f853d1508541150053c11c84714171058415c4183d50f533d4836c016cafc) else (if page < 7 then 0x3014c0945f8c0245a4b9445fcb9345f117b2d60f653d90f6342a8abf2b40ac62b0cac12c30a5329c911229d111444ed11029d509a29bd11544f10974444a7344e8a4b422d105293108d441d1354419146288507b41f507a41f907c44f49d827509d326d89af26c896125808ac22a089e else 0x46550ae3798da736ecdbd427d1b747791b536f109e477d1b64774da1423cda346a8da442491ac475d1d64794d8241fd0803564d523528d4e41a8d7035c906941b1068461cd7441ad186410cd1834091cd47291c946ecc9f329903140c102f460cc583164c5f4664fb92f00bc12f1cbc4))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x454920f47a920e456114a485cec83b1cecf3b4113f478513e4788ec144dd1d94768eb54480e9e3a74e9b3ab4eb23acd1273ad11284818e613988e6a4470e6b39b511739c911d47011bc4808e70446d1be442510a46b8e5f44311b047f110b46bd2083944e353934e4f43bd0ed46510ee else 0x14905231488521148051f147851d147051b1468519146051714585151450512143850d143050b141c504140450013fc4fe13f44fc13ec4fa13e44f413cc4f213c44f013bc4ee13b44ec3ca516345911f645951f748511593c94f213c80f1f3c70f28456d1f03bf8efa3bdcef6453d153) else (if page < 11 then 0x2fc4bed2facbe92f90be02c1cb032bfcafe2be8ae92b9cae42b88a64291c9a1268099f266c99623b08d921308441f5c7cc1f2c79c1e3c7821e0077d1ddc7741dc876e1db07371b3c6ca1a1c53b14e853914e053714d853514d053314c853114c052f14b052b14a852914a05271498525 else 0x1fd87f41fc47eb1fa87e41f886fd1be86f11bbc6ee1bb46e51b906e11b746db1918644190063e18f463a18e463718d86330edc3b60ed43b20ec03ac0ea83a80e9c3a60ae42b80adc2b50ad02b30ab82ad0ab02ab0aa4eac3804e0037ecd9d3594d6334a8cfa33e0cc630b8c002ffcbf4)) else (if page < 14 then (if page < 13 then 0x60416205481454b992db4b592d039e0dc53708d3c34e8d083418d05340cc95324cc90323cc8c3124c443104c3d30ecc382c98b242c84b1f2c74a972a4ca8d2a20a862a10a8329e49c9271c9c627149c327089c126f89bd221c88521fc87d21ec87821d086d21b0868200c7ff1fe07f7 else 0x1f20a3324a87501d3883520d073d22e48b81d0c82d17f04e913a056615904e3164458f1394599113456d0fe8d8f28e057515c83a0251060917e0263096c309095837f0dcc2570e3c37d053c14c0c8830f0c1c2b20aa825f09682590510142050016f057815b053814b052414305040ec) else (if page < 15 then 0x4411103439510f44390e6440507641d506f41c50223f4908c3e8512542d50b04061015403d03540b5025402502c408d0213d34f4b3d24fbf3d88f573d58f4c3d28f483d70f503d18f3233f495e33f0eba1f58c301b306d238b0e283870ebe3960c2d30a0cf73628d882c6cb181f28959 else 0x36544c30d805e60d4086b2854ac92b446f52c184d00d6c6ad43c8e9a35581083a70d5035502e30ce84c61c54174137cfde360c01f41e090e16c88101e5852d14b9130474521643f10fe469120a481d0e1438120047fd1fa47e520b4805190463d18c46350f945210fb451512443a50e8)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x2edc8121b7c75b3ce4dc324405d1244c4ad003427b3a488c63c8ce8b2804a502f248ff17309051e505ef286802917dca141a682062834f6c3fb89e32b28793366876817685dc0b983ee2af9196181419c3f681d7209c3dc0d74edc0f183433670c434408ee03f8c5cb3f9425e0b845d4 else 0x20a4d8732dccb837e0df93c992e24b7d2dd4b692d94b5d2d44b452ca178c81406809bb28201a314085b4206c72f009c9d6193c5ad2800aaa283c3fb275c0fe1d1c8a51930fd520082153f18cdf2bd41d527c441f074cfce0d14e913ba8cb439e4e9007f8bd017a8fd837c8fa5390816b) else (if page < 19 then 0x11f0bb60584f6b004836d12b0178111cf380ac02e918d08e22018513347cd0a4218bc22b08dc12af44d4060cbc5134c50f26282f90038fec39806240a4c2900a3c28a0088121069819d06941a7069019b04c812604c413304bc12504ac2960e7c0f938509dd1cc057c18bc62d158482a else 0x1be4fa805d4f5b24e87e900c40342a3066313dc65104d04f82adcde018a81713d6000b13d8f352418cb32308c4f2118bb13f4081c3cec35f0880f3421cc2163d38cb51f801cc2354df52a8cf4f37b88c3230490c141435713ac92332ac8511fb4e361420d3b37647031c10f6d25a050a)) else (if page < 22 then (if page < 21 then 0x70c1c81a5498f0cec3f61778fb316fc7672fe4fb21e548fa2400fd324cc5d22a68e842cecbc339fc8160e60ef4345cab43a14e8c280cf3e10b822105e81222ae81232410a8b32c4df12abc8bc2a6c74d25bc574159c7191c68ca50810a9d243c2543a8cfa617845602314ea2231c56a else 0x3f98d161e288b63718a183750faa281891d0cdc0323a3ca8f260caab3a2894224d4751250c94024c094504e060c0f103643c74d442020f153d1c811177ce300560fcb226096222706e30534eee2d700411c5c98b322cb641d98cce22b434f0d4479736b4e8308205a91aa0bbe3a90f51) else (if page < 23 then 0x14409213f1cab913d4af22efca6a1eb42013c4c9394ba038d1eb04ea05dc1793d64d132eac5af290c4342d9438b09943dd2470e9500dc9df06688d619f4e9f25d40ff34548a93fa44e71324dd7072c1351418a1c0f68509080c19907081390724e9617805f007042791088bbc41c101b else 0x42e10bb31cca7d3c30a7c2c58b152c5cff03044c1233990ba2da8f3d3cf0f4405d81152eccf3f10c04242eb427506e8bb52ed0fb4089c5483f08576074814705c854f1b9c6e8153813c16b03592864d68281cace1398e2f057c51124340102bc111f05ecdd609f001d13845c727c06da))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x4edd2f14dbd3da4c0d4954f014ca53a142452953ff4dd137d4ec54e655914854f10226151880106acc740bd49643c6c5a617b85f10714c682bcc96a23d892b1fd42c8365c7e316ec8b306607f207c41f007c8e8116b82281734d1b3199005261836942f4dfc3a5c54a3f30bcb42f0e76 else 0x59e176e56d57a75c715ab561974f5b9d5d05c155cb574560b5ad961c5c7d79e5ac9596570168356c177a568978a59417095a0574a5a09752594d6e657615765c516115b6558b5b4d5a358f56a15e4578856e95c45ac537f4e653a554f946c53b95694d6954d532d36a55393c954714d8) else (if page < 27 then 0x63ed8f764217d360e183265358bb63a1827609991c62858c8639d8d46361825609181e640d81062618bd608d90762918ef5af571b586975f5d256415e2d7975c5d579583d62057a972858e97585ca9730587972b5cbd6e35b596e9578d6ea56296e55eb57595c8d6ef5e716125ad5780 else 0x6d79aa36aa1a846995af868d99ec6b39a996935b0b69c1adc6785add6711b1b6779b056da1ad46b9d9c76c49a5e6d7da8f6601a9b6d119e966e1a2366e9b5166d5b4f66d9808633d873650d8d26511951627585061158ba605982162717cd60b58fc659983a5ff1802631585365857c5)) else (if page < 30 then (if page < 29 then 0x7e59e0b7e31eff7c2de987a5debf7b09eba7ae5e7c7aedf217809e037e19f7f7d9dde279adf3b7721e8d7a51ef877f5f6d7e39d7a72a9d27714dc2f75a9d057399d247419cc07449c4d742dc3073ddc4072c1d2375b9c42724dd017611c347069c7e67a99e565f9b48673d9d36ceda6b else 0x8315fd183ae0ec7f99fd7811a048811e0f683020c27efa05d80560e987de070841e1e187160f4877a186869a0b083f21c6865a01a840e0f184061e38061fe4851a04a83121e4813210886c20738391fe5805a0f0873e1bc82ca1eb8116042874e0d384f216f82220407fda1ad85c21d1) else (if page < 31 then 0x83420d782ba17d85ce19a81560b482f6166859e1a1825e12684b616b832e0cd7f0a1a384ee08f86ce120879dfc7803e091826600a8022043824a083843e09c844616d7ece184819a1047ee20fb85421a48066132805e15182da00d82e5fd6879a0747fc604d83bdfe280de0648189fcf else (if page < 32 then 0x851e1be81b216e81ba1ee835218d851614084fe06f826208680820317f7203c821e0ce80ca159816606885a20577f7a189817a14a854e09b81620a582b614b82b21498522095851216a82520a4836e09384f614d863e1f686420c880b201b80860d884360d17fe60e77ed60e283260d5 else 0x87f600b803207e845e141839a05f81de14281d61f07f6a1a2829e1f282aa13e))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2ec1f5006808903e41c20134112074817b07200a407100ef04341cd06181f705b01c0059417107dc08301740e001580e205b80c305f018000c41a404ec1b7063809f001410907d81a003a40c101f807706a81a101a414602a006c043814f052000002f01c900a808100b817803ec0fe else 0x4401c106b01f707dc1f707dc18407dc0a006941f707dc15a05c01f7043c1f700e012304180af003400b059c1f707dc1de04dc0c8063c06604141f7066800c077c04a00c814700f41b4034c0df000814c04001e2007405407400f1022809501bc15801e006501a0018073010103b81dd) else (if page < 3 then 0x12004b06741f707dc1f707dc02401381f707dc052005016907dc19803380d9017003b060813301e40c6037415000b409a01e808b022006e04c011e000404107dc16101540e407dc0f7046c02f01d402b064412102d0050073c1c507dc02602600c0040c12b06b41b0067810b06cc185 else 0x57414a06201f707dc0a906481f7046011907501f707dc0c707dc1f707dc07007dc1f706f41a201c81390590155009409901ac00a07dc1f701881f704941ee07dc05b06c81f707dc1f707dc1be07dc0fa07dc008050417f01cc1f707981f707dc0ac06b8067025c0d2044c02102d80fd)) else (if page < 6 then (if page < 5 then 0x4b41f706f01f707dc18a07dc1f7062412904d41ec0654194054814e03ac1f004f41f700b00ec056c15707dc1f707dc1ef07dc1f7071c1f704301f707dc1f707dc1f707dc1f707dc1f707dc01507dc17e07dc1f705440a507dc1f7075413607701f707dc1f707d01eb07dc0ff07dc1f7 else 0x7dc1f707a81f7033c1d305641f7045007d076406307681f707dc1f707dc1f703141e3007804607dc0ea07dc1f707dc1f707dc13e06341f707dc1f701ec1f707dc1f703081f707dc1f707dc1f707dc1f707dc1f707dc08200a00bf07dc1f707dc1f707dc1f707dc1f707dc1cb07dc168) else (if page < 7 then 0x65c1f703cc02907dc1f707dc1f707dc1f707dc1a807dc1f707dc030047c1f702a80bd024c04307dc05e0144013058c12c04441b505e403900d41f704fc1f7059809c041c1f2066c1f707dc10a05c81a904901f707dc1f707dc13c07dc18107dc1f700f81db000c1f700881f704541f7 else 0x7dc1f707dc1f707dc14506ac04505bc1ed07dc1f707381f705cc06006580b8062c1f707dc1f707dc108046804007dc1f705080b105d413a02b41f7015c1f705f41f7023815e05800b306e01e703e01a605b41a7007c09603f01f707dc1f702b81f700f019c02c81f707dc1f707dc1f7))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x7dc0d807dc1f707dc1d802e41f707dc1f70470154006c1f7024412a07dc12006e41f707dc1f702f81f7008c1f707dc1f7029c1e007dc1f707dc1f702841f707dc1f7067c00407dc1f702301f707dc1f706c403707dc1f707dc1f707dc0e703981f7017c0dc07dc1f707dc1f307dc027 else 0x36814b07dc193068c1f703a004207dc03a07dc17a07dc0d702980a2075c00607dc19007dc04707dc12e04741c6020016b07dc00907dc1b607dc0b5049801c016018702c0138013c1d6026c1f707dc1f701681c307dc06a07dc1f704bc1f707dc059045801701301f701c40ba07dc1f7) else (if page < 11 then 0x7dc1f702741f707dc0cb07dc03402401ca07dc1f707dc1f707dc0cd07a408605d003607dc1f7036c1f707dc1f705101f707dc1f7050c08706e81f7023c1f707dc1f7049c0850558122037808402480cc03281f707901af02ac13102501f700fc07f03c81f704101f707dc03305d81f7 else 0x7dc1f707dc1f707dc1f707dc09e07dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f702dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc10207dc1f707dc1f707dc1f707dc08d07dc1f704d01f707dc06404c800705700ed07dc1f707dc1bb07dc1f707dc11707dc1e8)) else (if page < 14 then (if page < 13 then 0x60c18c07dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7 else 0x7dc0c907dc1f707dc1f707dc1f707dc1f707dc0d107dc1f707dc1f707dc1f707dc1f707dc1f7003c1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f703c01f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7) else (if page < 15 then 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc01103100d007dc0e107dc0f507dc1f705341f707dc1f707dc04407dc1f707dc1f707dc0f4 else 0x7dc1f707dc16207dc1f707dc1f707dc1f707dc1f707dc0a307dc1f7054c1f707dc1f7012414907dc1f707dc1e507dc1f705dc1f703541f707dc1f703501f707dc1f705a81f707dc1f701d81f703d81f707dc1f707dc019038c1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc01207dc1f707dc1f707dc12807dc1f707dc01007dc1f707dc1f707dc19907dc1bf07dc1f707dc1f707dc1f701b41f707dc1f707dc1f707dc1f7 else 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707c41f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc07c07dc1f707dc05307dc1f703581f707dc1f707dc1f707dc1f707dc1f707dc1f7) else (if page < 19 then 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f700801f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7 else 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f700381f707dc1f707dc1f707dc1f707dc0e507dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7)) else (if page < 22 then (if page < 21 then 0x7dc1f707dc1f707dc06107dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7 else 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7057c1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7) else (if page < 23 then 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7 else 0x7dc1f707dc1f707dc1f707dc1f707dc14007dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7 else 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7) else (if page < 27 then 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7 else 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7)) else (if page < 30 then (if page < 29 then 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7 else 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7) else (if page < 31 then 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7 else (if page < 32 then 0x7dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f701d01f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7 else 0x1d100581f707dc1e107dc1f707dc1f707dc1f707dc1f707dc1f707dc1f707dc1f7))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x13405a01d007003501900900293405a01d007803801a8090029d406a02500ada81d407a035ea03d01a8057a80f406a025f406a02500ada80d4066015ea0350198057a80d4066025ea03d01a80ced4166035019f301b80d4067d80dc06a0339784a65e1199702b807c03001780a804c00e9702b80dc03001780a804c00e9702b80dc03e01800bc04c00ede03f017809e5a1299602b007803001680a804800c9602b00d803c01800b404800cf405a02b006da02b0128036ac05e02d015ca42332803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a007003001480980112805401a007003001480900115206901880a6a40d2029013d480a404e02593845ea414e029013c9814c06601b00b804e0220035380dc04e007a7017809c00fb80bc04e007a7014809c00f9c06e029013ee029013801ef014809c00fb80bc052027a501a80a404b9406a029012ea02d01480963005801c008003201600a002264032015004cc808403201599010806402f3201900b80566412e01900bd701b805c00f5c06e01900bd700c805c00fb806402e007f806402e0079904a806402b5406a01d00ad501a806402ba8074032015,0xe010d9d0d390d0b0cdc0cae0c800c530c240bf60bc80b9a0b6b0b3d0b100afa0ae40a800a1c09b8098a0974091008ac087f08520823080d07a9074506e1067d061905ea05bb058c0576054704e304b404850458042903fb03ce03a103740345031702ea02860257022801f901ca019b016d013f011100e400b80089005b002d0000) else (0xc502a813408b940aa04d022d5026812408b4109bd0426b41097d0425b41094d0423340040010407c03c01c00c004140060020008203e01e00e006140060020008203e01c00c004140060020008203c01c00c00418208102080860408203f010ff82fc0fe03fc105f810407f3e05f01f807e03a01b00b803d7e07f01f80defc07e037017ff01f80dc05ffc07e03b01bdf81fc08203ffe04101f807efc08203f017ff02080fc05f7e04101f80dff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07602fbd01e80d405b7a04101e80d7e810407a0358203d01a8076080f406a02df4076035016c101e80ec06b7207901c80d7c80e406a019f203901a80a7c8104072035f203901b80d66e1299b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016b703b80fc06fdc07e03700bf701f80dc04ff80dc04e017ee037019805fb80dc0660279a84be6a1299a8467c81d40720359a01d007803801a80c80480149a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803c01c00d4064014,0xd900d610d330d050cef0cd90cc30cad0c970c810c1d0bb90b550af10ac20a930a640a3509d109a209730945091708e808ba088b085d082e080007d207a407760748071906ea06bc068e06600633060505d605a8057a054c051e050804a4044003dc0378031402e502b70289025c022e020001ea01d401be0190012c00c800640000)) else (if page < 3 then (0x3f81840be01fc205f027807ff81840be04fdf030817c0af840be05700fff030817c0af840be057027ff030817c0b75c06e01f00ba05a02a0130039840ba05500ee102e815409b740b6055026e102e816c09b840ba05b02ad581ac07602f01600ae05200b6b81dc0ae017d703b815c08fdc0be057023eb81dc0ae053d702f815c0a7550a7d5429b550a4d542835509ad542535508cd501a807402e01600aa05200a5501a807402c01540a404400a5501a807402e01600aa04400a5481a407202d01580a604200953c29b4f0a0d3c25b4f094d3c2334e06701b80bc050027812808d4e06701780a004f025011801d4e06701b80a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801d4d0a0d3425b4d094d3019806c02e014009a04a02253019805c028013409404400653019806c02e014009a04a00653019806c02e014009a0440066d02e813401bb409a04b006dd026812c01b34096045006ed026812c08bac09e04d025db027813409749094d200d0058028012408c0440046481a4092009c9034812408b92069024811f1c0ae047003e3815c09e047ae04f023801e7812408e007,0xd6a0d3c0d0e0ce00cb10c830c550c270bf90b950b670b390b0b0add0aaf0a4b0a1c09ed09bf09900961094b0935091f090908f308dd08c7086307ff079b07370721070b06f506df06c906650601059d053904d504bf04a90493042f03cb0367030302d502a70279024b021d01ef01c101ab0147011800e900ba008b005c002e0000) else (0xb884a6e2119b802000e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030f103881a4063e207103681a7c4102071037f881c40de069ef03f81bc05fde07f037813ff81bc09e02ffe06f03380bff81bc0ce04fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f033813ff81c40de067da06502680b7881b409a02dfa0710368137881b40ca02de206d0328137681ac09a02de206d0358137a40f2069014f90348124053d207903881a7c81c40d2029f20710348127c81a40ca029f20690328127c81c40d2065f206903380a7c81a40ce049f2071034819ec2157b08556c214fb08536c2141b084d6c212fb084b6c2129b08466c008003081780b80580280082c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc0580280082c00e004001840b8058028008384102061010c081840be02181030817c0bbc20df030817ebc0de03f017c0b4056027007b7c0fe05f027ff02f815c09ffc0be05b027ef81fc0c205f,0xc8c0c760c600bfc0b980b340ad00aa10a720a430a1409e509b60988095a092c08fd08cf08a008720844081607e807ba078c075e0730070206d406a606770649061a05ec05be059005620534050604d804aa0494047e04680452043c0426041003fa03e403ce036a030602a2023e01da01ab017c014d011e00ba008b005d002f0000))) else (if page < 6 then (if page < 5 then (0x2040f2071020c081e40e20618103e81e40c30207f03c8106040fe079030c081fc0f20718103f81f40f37f0bcdfc2c37f0a0dfc25b7e07f02000fe07a03b01b80bd7e07f02000fe07a03b017807dfe07f02f80fffc0fe06f01fff81fc0de05ffe06f02f80fffc0fe07701fff81fc0ee05ffe07702f80fffc0fe077037ff03b81bc07ffc0ee06f02fff82040fe03fbc85c6f2161bc855ef2155bc853ef214dbc8526f2141bc84def2135bc84bef212dbc84a6f2119bc03e010007903b01d00d0058bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038bb854e040fe07903bdd81ec07e03b81c80cc05601b7b81e40ee057f207702b80dfc81dc0ce037f703f81e40effc0f207701bff03c81dc0affc0f2077033f903b81cc06ffc0f2077039fa81e40ea035f207502a80d7c81d40ca035fa07903a80d7c81d40e6035b88586e214fb88506e212f,0xb1a0aeb0abc0a8d0a5e0a2f0a0009d109bb09a5098f0979091508b108820853082407f607c70798076a073b070d06df06b0069a0684066e06580642062c0616060005ea05d405be05a80592057c051804b4045003ec03880372034302df02b002820254022501f701c9019b016d013f011000e200b4008600580042002c00160000) else (0xef05f82bc11fde0af053823efc15e0a7047f782bc15608fbf05782ac11fde0af055829ebc1560a7047f602f01600ad0550290119d80bc05802b415408c0167602f01600ad0520230059d60bb05682afac15e0ad055dd82bc15a0abe805c02c01520a60520222e01600a90530290110028e805802a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41720b1054f482e41520a5e905c82a414fd20a90538296c41520a7052f302b81500a7051021804dcc0b6057029c1440860135b82a414e027e705b82a414fce0af054829edc15e0a9053f202d01580a80528288049ca0ad0528216a414a085012f282a414a085ad054829410bb80bc050027412808c00e6c02e014009904b0250111700a004c825812808800c6c028013209604a0220031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c6c82e4132019d90508264033720a104c8067641720a104cec826412a019b904c82540334209904a80676413209700cdc826412e019a104c825c0333209704a80675c13209700bdb826412e017d705b826412fae09f04c825edc13e09904bcc825410a015d504c825410b6a09904a821674132095042e702b813c08f045021801d880a404a02301100850024081e40c2041,0xecc0e9d0e6e0e3f0e100de10db20d830d2d0cd70c810c520c230bf40b9e0b480af20a9c0a460a1709e809b9098a095b090508af08800851082207f3079d076e073f071006e1068b063505df0589053304dd04870458042903fa03cb039c036d033e030f02e002b102820253022401f501c6019701680139010a00db0085002f0000)) else (if page < 7 then (0x74832418a049e9064831c093d20d1064831f2418e0c5024f4832418e0c5d7064831c08fce0d7064831f3c1920c7023f3833c1920c7d7067832418f920c50428117941920c5042ea832418a085cd064831410b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b00500102000c105f02e01600a00204001820bc05c02c0140040c105e82e4083fc0bf05d02d815c09e01f7f82fc16e03fff05f82dc15ffe0bf05d80fffc17e0bb057ff82fc1760b7bf05d82dc15ffe0c105f80fffc1820bf04fe082fc15e03fff06082fc15ffe0c105f82df0417e0b704fe082fc16e0afc105f82ec07f820bf05d82dff417a0ad01efe82f415a09dfd05e82d415bfa0c105e80f7f41820bd04efe830417a0adfd06082f416bfa0bd05d82b7f41820bd05dfc03001720b605a02a0071820b90548267041720b504cdc82dc152099c105c82dc133720b705a8267fc1ee0bf05bfb02f81700b7059025806dec0be05c02dc14c09601b7b02f816e0b2053025806dea0b905a80d6e416a0a501adc82d4166035f305d82cc067e60b705980cfb817c0b005782a814c02eee05f02c015e0aa04700bbb817c0b0057829811c02e,0xde70db80d890d5a0d2b0cfc0ccd0c9e0c6f0c400c110be20bb30b840b550afe0aa80a5109fa09a3094c091d08c708980869083a080b07dc07ad077e074f072006f106c2069306640635060605d705a80579054a051b04ec04bd048e045f040903da03ab037c034d031e02ef0299024301ed01be018f01600131010200ac00560000) else (0x3c41d20e7064c001c20de06e03601a00a08003841b80d806802800c1c00df06d035819c09e02f7f837c19e05fff06f835c0bffe0df06b827ffc1be0d7067ff837c1b60d7df06d835c19fc20df06b817f841be0d704fff83841be0d7e106f835c19fc20df06d835ff41ba09d02efe837419a09dfd06e83540bbfa0dd06a8337f41c20dd02efe83841ba09dfd070837419bfa0e106e8357f41ba0db06afe83841ba0dbfa06f03701b60d2065016b641aa0c904cec835c192099f606f03601ae0d2063015bd81bc0d806b834812c056f606c035c1a40c604b015bd81bc0d806b831812c056f706b831c12fbe0d704b815f7c1ae0c702bef835c18e097f706b834c12fae0d3063825fdc1ae0d3063ef835c1a6057df06b834c12fbe0d7069831fd01b80d806a8348188094f406e03601aa0c404a0153cc1ae0d3029f9836c1ae0d3f306b83541a7b60d706a834ffc1de0df067ef034019e0ca063023809ddc0de068033c18c08e02777833c18e08fdf067831c11f9e0cb063823fbc19e0cb063ee034019a0ca0620230099d80d0066832818808c0267603701a00cd0620230099b60cf066832fa01b00d00648318188088d8068032418c0c40440123a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048,0xece0e9f0e480df10d9b0d6c0d3d0d0e0cdf0cb00c810c520c230bf40bc50b960b670b380b090ada0aab0a7c0a4d0a1e09ef09c0096a093b090c08b60860080a07b407850756072706f806c9069a066b063c060d05de05880532050304d404a50476044703f1039b036c033d030e02df0289023301dd01ae0158010200ac00560000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x4041fa0dd05ec041fa0f5076fe83ec1da0ddfd07d83d41db0107e83ec17bfe0fd07d82effc1fa0fb079ff03e01ee0f207302d80edf00f707903981ac0b603b7f83dc16e077ff07b835c0effe0f706b82dffc1ee0e706bfb83cc1ae0b7ff07b83cc1aff00f507903901a80b403a7e83d41aa0b5fd07a83941abfa0f50798357e81ec0f407983481640728003c41dc0ec07403401610007883b81d80d005801c2000f107703a01a00b00384001e20ec0740340160070f107482c40e3e20ed07481c7c41de0e9038f883bc1d20b1f107783b40e3e20ef07682c7c41de0ed074f803bc1d40e606702b80ddfc0ef075039819c0ae03777833c15e06fff07783ac15fe20ef05781bfc41de0cf037f883bc19e0afff07883bc0dffe0f107782bffc1e20ef067f883bc1ce0cfff07883bc1cfe20ef07581bfc41de0eb057f883bc1d60cffd076833415bfa0ed07282b7f41da0e5066fe83c41da06dfd07883b415bfa0f10768337f41e20ed072fe83b41d60adfd07683ac19bfa0f107683afe81dc0ec075832815406af807803a41cc0e405401a3a41920a9034f883a4192069f10748324153d20e506482a7c41d20e5064f4839c1920a9,0xd9b0d6b0d3b0d0c0cdd0cad0c7e0c4f0bf90ba30b740b450b160ae70ab80a890a330a0409d509a6095008f908a2084b07f407c5079607670738070906da06ab065505ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e002b102820253022401f501c60170011a00eb00bc008d005e002f0000) else (0x1960c904c812c092019ff06382640fe04700ce9831c1320530238067fc18209903f8104033fa0c104c81f4082019f106082640e204100cf6830413206d0208067a41820990348104033c20c104c8184082019dd06082640ba04100ceb830413205702080675418209902a8104033920c104c8124082019e105f82640c203f00cea82fc13205501f80672417e09902480fc033fe0bd04c81fc07a019ff05b82640fe03700ce782dc13204f01b8067c416a09903880d4033c20b504c818406a019d505a82640aa03500ce482d413204901a80670416a09902080d4033e20ab04c81c4056019ff05482640fe02900cf882a41320710148067bc15209903780a4033c20a904c8184052019d505482640aa02900ce482a413204901480670415209902080a40336a0a904c80d4052019ff05382640fe02700cf8829c1320710138067bc14e099037809c033c20a704c818404e019c9053826409202700ce0829c13204101380678414a0990308094033aa0a504c815404a019c9052826409202500cc041fc0f807803801800808083f41c20c18083f41e20c18083f41e20e18083fc1fa0c18083fc1fa0e18083fc1fa0f18003fc1f40f6077037817d0007f83e81ec0ee06f01fa000ff07d03d81dc0be03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fdfe0fa07b03b81bc0be03f7f83bc17e07fff077837c17ffe0fb077837e000fd07d03d01d80dc03e4001fa0fa07a03b017807c8003f41f40ec06e02f00f90007e83d01d80dc05e01f3f41da0dd05efe83d41da0bd,0x11c11178112f10e6109d1054100b0fc20f790f300ee70e9e0e550e0c0dc30d7a0d310ce80c9f0c560c0d0bc40b7b0b320ae90aa00a570a0e09c5097c093308ea08a10858080f07c6077d073406eb06a20659061005c705700540051004e004b00480045003f903a2034b02f4029d0247021801e901ba0163010c00b5005e002f0000)) else (if page < 11 then (0xf107083240e2061024f8835c19207102b8127fc1aa0c903f8154093c20d506481840aa049f106783240e204f024ff833419207f0268127fc1fa0c103f81f4083fe0f106081fc0e2041ff07483040fe069020ff838418207f0308107bc1c20c10378184083c20cb0608184096041ff06483040fe049020f883241820710248107841920c10308124083e20e105f81c40c203ff107082f40e206101eff838416a07f03080d7f41c20b503e818406be20e105a81c40c2035e106a82d40c205501aff832416a07f02480d7fc1e20af03f81c405fe20c905781c409202fe106482b40c2049016f0830415a06102080b7c41c20ab0388184057c20bf055818407e02bc905f82ac09203f015ff83c415207f03880a7fc1c20a903f8184053fe0c905481fc092029f106482a40e2049014ea832415205502480a7fc1820a903f8104053e20c105481c4082029e106082a40c2041014e4830415204902080a7c417e0a903880fc053e20ab05481c4056029f1070829c0e2061013ff830414e07f020809ffc1920a503f812404bfe0f104c81fc0e2019ff07682640fe06d00cff83a413207f0348067fc1c209903f8184033e20e104c81c40c2019f106b82640e205700cf0835c13206102b8067fc1aa09903f8154033e20d504c81c40aa019ed06a82640da05500cf0835413206102a8067c41a6099038814c033c20d304c81840a6019ff06482640fe04900cfe832413207d0248067c41920990388124033de0c904c81bc092019e106482640c204900cee832413205d02480675c19209902b8124033aa0c904c8154092019,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x1a80ac02a00b33815804e0166602b009802cac02180b3001580400165b02b006c02cae05600b8059fc0a803f00a3c01500700147002a00c0028d405401500519c0a802700a33015004c01454010c051800a802000a2d81500360145702a005c028ac05400b0051fc07e011f801c0047c0060011ea01500479c04e011e001000476c036011d700b80475802c011d400a0047fc07e009f801c0027c0060009ea01500279c04e009e001000276c036009d700b80275802c009d400a0027fc07e005f801c0017c0060005ea01500179c04e005e6013001780040005db00d80175c02e005d600b001750028005ff83f41e207f03e81c7fc1e20e103f81c40c3fa0f107081f40e2061ff07483840fe069030ff83c41ba07f0388177fc1c20d703f81840afe20e106b81c40c2057f107083540e206102aff83841a607f030814fc41c20d303881840a7e20e106781c40c204ff1070832c0e2061025ff83c419207f0388127f41e20c903e81c4093fe0e106481fc0c2049,0xb990b6a0b3b0b0c0aea0abb0a8c0a5d0a2e09ff09d009a109720943092108f208c3089408650843082107ff07dd07bb0799077707550733071106ef06cd06ab0689066706450623060105df05bd059b057905570535051304f104cf04ad048b0469044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 14 then (if page < 13 then (0x21801e3003cc00f6007e046efc9c63bc48611bf45e7fe07801f80e1fc0e003f0183c01c00700307f03580fc056f006b01c00adfc0d403f0153c01a807002a7003500c0054d606a01580a9fc0ce03f013bc019c0700277003380c004ed6067015809da80ce02a013bf819807e0267803300e004ce00660180099ac0cc02b01335019805402667033009c04cfe03f010fc00e0043e0030010f500a8043ce027010ff818007e0207803000e0040e00600180081ac0c002b01035018005402067030009c040cc0600130081800430207f02d80fc036f005b01c006dc00b603000db5816c05601b6a02d80a8036ce05b013806d980b602600dad8086036c005b010006dfc0ae03f00bbc015c0700177002b80c002ed6057015805da80ae02a00bb3815c04e0176602b809802eae02180bb0015c0400175b02b806c02efe05601f8059e00ac03800b3801580600166b02b00ac02c,0xa8a0a760a630a510a400a280a1009f809e009b109820953092408f508c6089708680839080a07db07ac077d074e071f06f006c1069206630634061205f005ce05ac058a055b052c04fd04ce049f04700441041f03f003c1039203630334030502d602b402850256022701f801c9019a016b013c011a00eb00bc008d005e002f0000) else (0x7a03b015fe03d01df102080c7880c405304062029e2031016c101880b7101680a7880c405f0406202fc405e029c405e02dc2041010e10108066080840338404201d8202100ec201d00ce1010807e0808403f0807c0337c07e01ffc03e017ba03d00edd00e80576c0b77603b9d00edb00ed402762031a1010e2021c4013080261006e80271007c200ff004c7803e780bc01f3c01e007bc01e0078d006cd01680366807401b2c0175802e480a401324032009a403200992009003d2009003e40120078e027003c700b801e700b801e3803c00f3803c00f7007801e3802400f3802400f0a005,0x723070306e306c206a10680065f063e061e05fd05dc05bc059c057b055a0539051804f704d704b60495047504540434041303f203dd03c803b3039f038d037803630350033d032a0317030602f302e002cf02ba02990278025802430222020101ed01da01b90198017801570137011800f700d600b6009500750056003500150000)) else (if page < 15 then (0x3c41620adc105882b6c415a0a9f105882bf041620afb105782a6c415e0ade1050826704142099a104e82668413e099bf04f823f6817409e04e02481157609dd0058028011c08c0446882c744143620a1d1046d882368411ba208fb1047d0823e3c11b9e0af047e7827c11f5e09f047e6823410b5a08d042ce823410b92099044e2829410b8a095042d2825410b8a08d042d2823410b2a08d042d182164c10b1608587042fb039814fb81cc067dc0e6053ee075039eb02580af681ac0979c08e027ee067013f7037819fb81a40cfb40d2065f3039f581afd816c0976c0a604bbe05b029fb02e816ef81740b72c08714087ec07602bfc076033,0x7c207a0077e075c073a071806f606d406b20690066e064c062a05e105cc0583056e05590544052f051a050504f004db04c604b1048f046d044b0429040703e503c303a1037f035d033b031902f702e202cd02b802a3028202610240021f01fe01dd01bc019b017a015901380123010e00ed00cc00ab008a00690055004100200000) else (0x3f41c20d806803040c005de1064826412c0940440062c20ce03701780a004f023003a820e004001840b80580280083f819c08003f81d80dc05e028013c08c03e0075882a408002ea083e010007903b01a00b0038fd07883041780b80500103f41c20c105e02e0160040f105c02a414c08803480a3c01c008103c8107841920b804c8258110018a703380dc06102b814009e0460076a029c0a8036014009fe817c0bc05d82c8155fe0f107603a01a00b00387f83781b00d706302dc132056a303180ac048023810804e006fd07883b81d00d005801c3d81bc0d806b833c19209602b7f83d81b60d806b835412c0569602b00d803c01a80c005a0290064b815c07f02780f806002f013003b6016e0a004c8250110018f106482a414c0a404400a2500a803400e006002f014801f601ae0b70548280132018e106f83681ae0ba04e0248115fe0fd06f036c1ae0d5065016b901a80cc064021008802400a0030013a01820b00548298148099b803c010007f03881a009e030f006001fc0e206c02801040700300178083f41600ad055029011802c8003c41d80d005801e40d2029b0038010006102e01600a0019b0038010007903081780a0019f306982cfd41e60d3fb07a83cfac1960abef07582afbc1d60cbfb07783afbc1da0ebef073829fa41ce0a7f7074839fbc1d20e7f50748397b41d20e5f3075f5839fc41a20c9e106883274419a0c9d10678326ec1660abfb05f82eefc1760abbf05e82efc41820b1f105882a7041620a9,0x113a10e4108e102a0fc60f2f0f000e9c0e460df00d9a0d5e0d080c970c4e0c050baf0b4c0ae80a920a2f09cc095b08ea0894083e07da0784072106be064205ec058804fe04a8044403e0037c035a0338031602f402d202b0028e026c024a0228020601e401c201a0018b017601540132011000ee00cc00aa00880066004400220000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x3a01c20d506803241100850247602ec1600ad0520230059d00c005c02c012a04001b00a2f00f804001e40d005802a80d40539a0c90520250110085e004c825410a07903a8182e00f004001c40d606802800c28007f038810407c03c01c0082e00f003f81c40d806802800c3601aa0b8050026411008500c5a02100e804401e00e00480140060027203501980c805a02100e804401e00e0048015e20ee07403841820b00386002fc16c0ae04e80dc05f0007f83cc1dc0db06b81fbfc1fa0f107703401600ad03850018008002080f8078038bf03c41de0df05782000fe07602f00fba01b00d70678324110048f8078038010007f03c81d80e2068030816008203c01c00c2e0160078038010007f03881a00c205802800fc060020b803c010007f03881a00be05001f80c3fc1e20ec074034016007903480a6c00ff06f833c10006102c01400417807f83dc1ae08003c81a00b0038a3810804401200500180092e05701b807c03001780980432907c02000f207603401600712e05701b809e03e01800bc04df00a804001e40e806802c00e00600290130022520f804001e40e806802c00e33815c09e047822810dfa0da06082f413c0920455e01f008003c81a00c205701c00dffc1e20c105f02e01400408003f41e20d005681e40d2029fd06e81840bb4003c818408203e01e00a6c00e004001f40c20580268082c007f03c81840b8058028013c0412c05601b006a03001680a80197809b03e016c07903b01a00b003801b80d404c01600ac001820bb05c02c0140040fa06f03701b60d20655be2c98278138061010ca40a00300100038018008da06082fc16e09c049022ad015007403400f007003501800b40520140047e83341780b005682900595406a03000f205c02c011008003500a50419c06e02f014009e0460077e83e01e80f007603801b80c005e02000f9c00d404001d00c205c02c01540a004401000525c0ef05701c407c030017809801dfa0d5068033419208c0368177f41b80d0066831011806d0264001fa0f107703a01a00b0056c001fa0f407602f015609e04e024811407cff06d030417e09c049022af20c0040010407c0380180083ec1be0bf04e02481152e07f03c41de0ae01f00bc04c009a6033015006c02e01400880280067c038010007903b01a00c205e02c0140070020,0x1a821a1f19c9196618f518ac185617f2178e172a16c7164b15b5155f150914b2144f13f8137a1324126611b4113610c610550fe40f8d0f290ec50e610dca0d660d1d0cc70c560c000b9c0b6d0b160ab20a4109dd092b08d4088b083f07e8079206fb06a5062705c3053904a2043103ce036b0307027c022601c20179010800970000) else (0x6102f382b0059b1c1b405ad8c69d067013b4f833809dc08dda0e00306ef0700183b583f80fdb18d3fa78cefa70ceb930c4b928c478e8c27888bf7840bd3690afb6007001fc0f206102b8140041fa0f105e02c015a0a404600b282050018008001c00c0047f83d81700b7053025807e036bc03e010007f03c81d00b005701c53c0a00300100038018008f806002000fa079034016008203801a80c00334006002000fe04101c00bc041fa0f105e02c015a0aa04600b3c41920b805482980513f021008802400a0030013d817c0b805b82bc15209601b4b015806c026810406a0300168092800c004001040700350168082520c0040010407c03c01c7f83c41820b704c8102c20f804001e40e806802c00e2800c004001d408203801a80c0040015f606082e016e0af054825806d1606b82dc0ac03600f005c024006e605702a014e0a204300bc053fe0ee05b82c015e0a904700ba500a803881240700290124001b40c105e02e016e0b0050027012408a8003f41e80ec05e02c015a09e04e024811808a03e00b2500a803400e006a02d0148023681740af04e024811e08abc838010006102f01700b0050b803c010007103601a00a0041bc816007002000c8058028008bf03f810007f03b01b80bc04101bf0035810007603081780b00570280118040016e004001840b805802800e004001900b0050011b40af05682ac13c09c049022a5c0ae03f81c406e02f013003bfc1e20e807082c015e0708003f41e80ec06e030415a07cee06f033c1940c60277f83dc1e20e806802c00fe0708003c41d80cf05802bc0e17105401a00700300148090011d00d80648318188048b003fc1c00df06b81840b80580280083681820bf057827012408af107083781b00c103068030415e09f0460223401920c606202200f2071034f402c01520a404400bc04e007,0x151314e114bc148a14651433140e13e913d113b913a113891371135913411329131112ad124a11f31190111f10c810310fcd0f6a0f210eca0e670df60d920d3b0cf20c8e0c100bad0b3c0ad90a760a1f099408e2087e082807c4076006fc068b05f4055d04fa0496044003dc0393033002d90275022c01ae0158010f00c600630000)) else (if page < 19 then (0xd806b830415009904400d8050018e506c03401920a9044021409171043013c08c037014806400fb40ce06082fc138092047822810dc80d406402100bc05202701100480140060026702fc15c08f045021801db00c105a82801320880428062500a803400e006e030014801f841ae0c905c026411001800be803141600a0047022010b4e06701b80a0046005d3019805c028011008600c9402a00d003801800a40477007802000fe071034014005fd80bc05802b415208c04280b2f00f804001fc0f206802b80e0033fa0f406d83601ae0d50620153f41e80d806a831013a08502a5bc2c98278139b00d706783241880880247e830417c0b80580280081c008d04281c40da0608003041780b70580280081b00d706082dc13208800c53819c06e02f014009e046003ec035419a0c90630220091ae0c906082dc13208800c5e01f008003f81e40d005801b8066f00f804001e40d005802a810406b4c07e83841ba06c028013408800cbb02d010804401e00e00480140060027e83841ba0ba04f0248115fa0ed036ddc0e406a0330190084022bb816807401e00e00480155f02d00e803c01c009002aba05a01d00780380120054fc0b403a00f007002400a8b810804401200500180090c05002300c004c02000b0038018008003dc40a0030010003801800896814006002000700300116102800c004000e0060022f2050018008001c00c0045540a003001000380180088c8140060020007003001171043011804c016007002000f29043011804c016007002000f61043011804c016007002000f79043011804c016007002000f55043011804c016007002000f19043011804c016007002000f41043011804c016007002000f5f012408a009002ac915a4124012ad008a043002800dc0c1d40e607201a80cc064c7462505b00daf31744150028ba05a5051027804401ebd05bf051008af316f4144022b4c57d04e00730917a415802c,0x161015a0153d14d9146913d3137d131a12b6125311fd11b3115c110510a1103e0fcd0f6a0f070ed50e7f0e290de00d890d330ccf0c790c230bb20b410ad00a5309fd09db0984092d08d6087f082807d1074706f00699064205eb0594053d04d90475041103ad034902e502810242021001d101780146011400c80096006400320000) else (0x78839c1c20c105c02a41100700146783241600af05002301112e05701b807c03001780a400fa00cf06482c015e0ad0500217a01c00b805802a41100850388180063820bc05c02c015e0ad053829014008c02000b2c9024811401200500180095a011400a0030012000fd07083601ae0d006082c015e0920450180081d20b405602a014a0a20127802a010007f03881a00a003701780a40332c05601c409a03c01800b40492906c035c1a00cd064822010c085024009802c00e004001e500a803400dc05e02900cc001820b805b82bc1400408003841b00d706782800c1928b260ba05102700454e06701b80bc050027809c00faa0c905882901320859e04d025810807402200f007002400a0030012500a803400d405a02900cea8324148099046022010b7007803841ae0c906002000fe0710340140080030ee070835c19e0c9057813afc0fe04001fc0f207102f00dc05fd80dc068033419208502653019807102e014009a044016ec035c19e0c904a822010a048d706a834c17409e04e0248115d80bc05d82c015e0ad04600b3541920ad0548250110085aa83380dc05e028013c08c00e9402b414a08503400e00600290046202b4152094046022010bfa0ec070832411e04e02600baf20a803400e006a02d0148023401920b0056828011c085ee06f036c19e0cd063013ab011e04e01700b2b815007f03701a007003701800bc05200e00453819c07f02f014009e046017c001fa0e106d83601ae0608003f41b40c105f02c014009e0490228081a00cd06482c014008e042fe83841b00d006683040c17e07f03bc10007f03b017806e02fbf03f810007f03b017809e037017dc01e007f03c81c40d004f0185501a807903a01700aa04401a80669c0ce03f814009e04a023003a680b403c81d00aa03c01a809003370078035019c08003f81c40d00540187703841ae0cf064823809d7007802000e2068028013405bac0ce06382b008e02cf807803bc1d20e405401a2f00f803c81d80d005501a8067f81f00e606f03601ae0c605b02580ec056fd07083541a00c906082800c1b20c906282e01600a90440214051d00c505c02c015208804280a33817e0a7047822810d7807c02000fe07903a01a006e035bc03e0100079034015406a019,0x19cf195f190918a5184217c5172e16d5169615f1159b151114ad13ee1397134012e9129d123911f0115a110310ad10080fb20f410eeb0e870e240dc10d5e0d080ca40c330bdd0b7a0b160ac00a6a0a2e0997093308dc085107fb07a5073406c3065f05ee058a0519049b044503e10398034202de025401f10181011e00d500640000))) else (if page < 22 then (if page < 21 then (0xb0814009a02d014808001c008b0814009a030016808001c008ce05701b80bc050027811807c030017809aa80d402e01600aa05202200d65c0ae03580f806002f013003b501680ae017006402b6007002000c205802b813c041c20c905c026412c09404450018007f03881040700370180082f00f803f81e40ec07102c00e0053700b005482901100790348127601820b804c82581280888003c41d60d005801e40d2029f806001e40d006102b810407c037018500180079030810407c0380187f83f41f609e04e02481159804c018fc038010007f03c81d80e806102c015c0a00380104001de0d006082e01600af05002301100408003c41d60d005802bc15a070e806b8340192088042812008bd00d706803241880880244001e20ec05802bc15608f0387e83c41820b0056829011802cd203901a80cc06402d01580a6042011004a000fd07d03b01aa0bc03e7983701b00d506202500a9fa0f106082e015a0a00207f83f41e20d005802bc15a070fd07883a01c20b005681c2f20c0040010407c03c01c6a832415a0a904c822010b3605b01fc0f204101c00dc04c0169402dc15e0a703400e00600290044a01980b605401a009803801800a400f6c08603b011807c03801b809802c00e004001e000ff06082f015e0a00207c021810007903b01d00b004601c009802c00e004001fe01e008003c81d80e206e03401600a00380184001c20d806803041700b005002481140600207703781a00cf06302bc09dfa0e106d83601ae0c10304001fe0c105b82a4140040fe07c037c10007f03c81d00b004f01c00dc05f0006d03041700b0050027812a0920450102e00f003f81e40e204f01800a6f00f804001e40e605802b80e006ba80cc030817403b928b260a20110077a01820b80548290110028f106482e01520a404400a3b81b60d0067831811c04e9402a00d003501800a404c0088003681820bc05782801380920450102e00f004001fc0e206c02780c2b4022805200a004c001e20ee07603a00e1c20cf058027c118088b0038010007d03c81840aa0500106c72df164c17609c00e7302d815c0a7051023c06e02fff07883a019e0c10387c03c010007f03c81d80e206802c014007002fa0020008203e01c00d406001d,0x199c193818d4184a17e61782173916d5167f160e159d153a14e414801403139f13491327128311f81194113110db107710140f8a0f330edd0e870e240dce0d770d210cb00c3f0bc10b2a0ad30a22098b08f3089d084707f0075906ce066a05f905bd057e052804d2047c0418039a033602f702ad026401f301a7014400fb00640000) else (0xff07e83ec1be0d704e0248115e80db06c035418809402a5e01f008003c81d80e8058014dc01e007f03881b00c205001800bff81fa0f807083781b00d00600280100060bc04001fe0fa07703781ae08003f01e40d005801c4001c20de06b8340132060cf064830415e0a00460223f81f008003f81e40ec06e03401780b003e01c5c01fe0ef06782000e206802800c25c0ae01d80dc06002f016809801dc80d4066032010806600a0030012000f1074033c1600af0387c03c01800810308102f00ff07c03dc1ae0c003a01a00b004001ae002fc1740b60570278081fe0fd078833c1600ad0385702b0150031ce05702b009c031ae05600c4053fa0f006002a0063e20ef06002a00fc031f006483000820319a02d013209504281d007803801a80ca3005801c00dc04001900a002000fd007203801a80d2066032012008402801170035010007403081600aa0500268110040014a703380fe06e030814009e0460077f83f41ec0ee06f02f80fdec0de06c035c1aa0c605d0270132092045015bf41b40b005782b414809e04e024811808a0164001fe0fa07b037815e07efd06e02b414009d04c823010bfa0bb05802bc15a0a404600b2c00f007002000e005802b813c041f00f007483981aa0ad05482641100850347983c01bc0db06c01c0032017003ed02e8142099049022bfc1600af055029811c02ea0030010004101d80e006e035ff07882dc1600af053023805d800b705782901320400144d816c07601f00e006e00f003c001fa0f4076037017607ce806c03401920c604401165c0ae03901b80cc06402100f806002f01680980440120050013a016e0b00548290110028bc03e01ea08003c81a00b004101ae7032418a08602a013a9c0ce03701ac0bc04f026811af00f804001fc0f206702c00e0053fa0f1074034016007f03801bc09fe20cf05f02bc14c02ebc05381f00ce04001fc0f206802f01600a004f02300fc07000ea703380fe07702f014009e04601f803bf41e20ee06802c00f2069014f7034019e0c604701fc0c205ffd07883b81920a90384a01e20e906480e00600290130023e01c007f03c81c40c205701c00a4041de0bf05b029c1440860137883601920c40548220091c0c1e0070d10620290128085,0x199c193918e3187f180e178416df16881632159b152a14b9144a13f313aa131f12c912731244120811d9119d11541118109a10290f9f0f080e970e410daa0d130cbc0c590bf60b850afb0a8b0a4209ec0988092508cf086b081407be06f2069c062b05e2057e050d049d04540388030a02a7024401fb018a010d00b70061003c0000)) else (if page < 23 then (0x16107c02000fe07903a016006e019a783c010007103701b00a0030da06782e8138092047822a000ff06082e015e0a00205a02a00e806802a80f006a03001680a40336007001e40c205c02c0140083e20d806483181520880247f030417e0b603f00ffbc17e0ab05102280552805401e40920410148090011fc0ef075039819c0ae03f5801c008003081700b0031ed4703fe07883bc1d607e007f782e815c0ab0510228055680a803a01a00aa03c01a80c005202400cfc02a010007903b018409203801b80c0052007bc82a00d003801b80c0052007fd06a82b414009d042fe83601aa0d206202500a9e00e806c031818807002450010007f02080f00700370168083c01520a504281c008203d9b02d80fe07601d80e006e03500b78038019c08003881b80d006102f01600a004f02378038010007103701a00c205e02c014001f800490200026a80d406001e40c2058026812408003500a5c01fa0ed06682000e206802800c3f41e20e80708334160070c002000180097807c03c018007903401840ae04001c00df380dc05e028013c08c0300100038018008a703380fe061028013c08c02fc00548294080035012fe83c41d80e807082c00e17807c02000fe07903981600700358b035c16e05f02b00d802e0120037a03701ae0d506202500a9fe0eb05f02c015e0ad04700bbf41b40bd056827812408ab0038010006102f0124040019df06c035c18e0a004c8250110018fd07883841b009d0305702a00fe06802780e006e03001780a401c00894821809e049013005801c008003d501a807903a01700aa04d02480d40334d07c02000f207603a01600712f05a01d007803801a80c80297807c01fc0f206802a80d40332805400e006a02d01480980119806c02e014009a044018008001c00c00454014009a03801a80c005a029013008001c008ce04301b80bc050027811804c016004001ec214e06701b80bc050027813408a03001000380110007e83c41d00cd05801c2c00e004001fc0c20580278082c00fd06e835410006102c014004129030814006002d00e8038011c80d4066032013c09a04b02100e804401e00e00480153605b00ec07003701a80bc04c016d806b834c1a00c9062025c110048de06b82f815e0a004f8267781ae0be050027c13208e,0x1a091998193418de188717fd1799174316fa16b1164d15f715a01588153f14e9145f13c81364131b12c5126f11fe11a81137109310090fda0f4f0ede0e880e590dce0d440ce00c970c410bd00b5f0b090aa60a5009ec097c0933089c082b07ad074906e50681061d059304fc047203cd0376031202a1023d018d011c00ac00560000) else (0x7f83dc1d40e405b828bfc1fa0fb0730390145b40ce066032c11404f026ff03e01e00c103401800a00480207f03981ac0ce06382180fdfc0f807802c00d006002801200819d8c9a042ce864b02164f0217402e01600a905302901440920457503681980cb045012ba81b40ce0658228095e40da06a034c124052f207503981c80a2e606b033818e0860236b83541820b804c8258110085d706a82e014009904b022010bd00d706a834019e0c905102481140859402a00d003801780a400f980920450218098006e806b83401920c105c02dc13208804281235c1aa0c105c02dc132088042cd816c0a703f81d8070037017805a6c0b603f81d8070037017809802dfc0e806b83541a00a204281f8091c80cc06402d010807402f01680ac04401e00e0048015580a803601a007803801680a404800c0047883a01aa0c904c822010a048e806a83401920990440214091ae0c906082e016e09904a02229007902c014009204602200a401164c1580a204e00b004401e00e6803041600a204c824811c08c0455a705402880b403a014008803d1802c00e004001900980229c0e806b835419c0c405401b80bc050014003800fd00d706a831015004f02380a000f88cafa0ba05402880b403a0140078039d00a804c815009804801474035415009902601200515007203501980c805a01d00a003c01c9402a007003501780b4052008003d0018004101f00e006a02d01053819c06102d814009e04d023003a520ff07b835c1000790340160071fe0fd077037817c07e03c81dc0af7807f83e010007f03c81d00b003f01c7e83841820b80568103e018008003f81e40e206802c010407003701800800337007802000e206e03601a29c0ce03701780a004f00b801ef00f804001fc0f207402c00dc0336107802000fe071034013c061840ba05a02a810807402200f004801400600258010006102f01700b0050020c001fe0f107603a019e0b09402a00d004101b80a400ffe0f1070835c132060ddc57d06d028813c09c049022809e04d025808803c01c009002b480e405a02b014c084022009002800c004e106b82dc15209900c58418008002080f00700300105e01f007f03c81d00b004101bfe82fc1700b005782b41520a40460220058028,0x19b7196e192518cf185f180917991774174f173716c7167e163515ec15b01567150414a1142413cd138412fa1297122611b511451095100b0fa80f450ee20e710e0b0d9b0d350cde0c390bc90b490af30a9d0a2009af094b08da086907f9077b07320681062a05c6055504f1045b03f703a003490300023201a8015f00fb00970000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x14803401600a00490218022c00e003c81840b0050026810808203f01d008803801200500180097902800c004000b0044d016807401c00d4048013ac03901a80cc06401600180097007802000e2068028013c05f2c05601ac07803001680900190007f830416e0b004c8103c01500790348127e01a80c005602a0100079034016008203801a80a00414107c02000f206802c0154082035f806c03001680a8050026412808801c0063c814009e04901c00dc06a03001780b40520200060022b015006c034010407003501680a4018008d405602a00d806802a013408203801a8022000fd07882c01500790348130093fe0fd07d83c41d20c90514b015806b02680d406002f016d3019806102d814c0a004d0220033e016c0ae05602a010007903401600aa03801a80a40115f41500a204e01680740280110078039ac0b605601e40ee02c94833010206c030814009a0440180038018008ea067033019608a0278136f20cc03601700a004d0220032f00f804001e40e605801c00dc06b0007f83e81dc0d705f01fb00158080036013408203801a80b4052020b004001fe0fa07b03b81ae08003f01840b00500105801fe0df06b82000c2058028008300100050026810407003501800b404000e0047e83b01a00cd06202740997907001e40c205c02c0140083fe0fd07d03e01e20ec07203541800b005101f00f206803081600a004c02080e006b0007e83e81f00ec06a83000f807903401840b005002681040700350184001e20ec06803001600a803f01040630007e83c41dc0e8068033816004e0166002b010006c02080e006a02d01480800190007e83e81e80ec03e01840bb5c0ac02080c40594006002d815c0ac04001040700350180083e018007903401840ae04101b80c005ff00c005402000f2058028012408203801a80c00520200070030011fa0f107681300594907c030015008003c81a00b004101c00d40520200046002a010006802080e006a02d01480800116107c030015008003c81a00b004101c00d40520200047f83f41e40f107403401600a203858418008002080e006a02d0105e40f2058028012408c0440148022800c005b02b010004101c00d806a020fd07983701b00d706a82500a95a41980920267e83541780a004e8264119f00e004001e40d006102c01540a004d02080d69c0ce03701780b6050027813401dfa0f207883b41cc0a2fd07883a01a00b004081e40da061ff07e83c41d00cf05801c37715f414405a02100e804401e00e6b83541920af05682a4144099049022ba01b00d706a83241440a10490228091fe0f207883bc1c80a28003f41e20ec07203701a00bc05802880f8070,0x1e551dfe1d251cdb1c841c211bbd1b591b021ac61a1519a4191a186a17e0175616e5168f162b15ba15091489144013a8135212ee127d1226119c10f710860fef0f990f350e290d430cc50c470bbd0b590b1d0a920a15093d0901084f07c5071306a3063f05ce055004ed04bb046503ce035d031402a4024e01db015e00e100980000) else (0x1ae0c105802a413208503c81a4092018ff07e835c1820bd05b826411c08503f6082d81600ae0548278132085014006000ffe0d7060827c13208eb003fc1fa0fa07b03b01c00d706081f80f807903081600a00419702b80dc03e01b80c005e00e003d402140500068003f41f40ec07003681980bc04e01f00b9b80d8062030013208503c81d4080035940300150079034010006a02f003c001fe0fa07b037816e07e01fca015007103400e006e029003ca01800a8034010007002f003ff83f41a00c0058026410a079034818409204001a80800112907c02000f206802c015406a0299403f41e00ee06002f816e0af05402380f206802000d405c008aa035013209504281d00b805802a8113fc1b40bf05b827010b700ad05482981100850147f83c81e00ef06482bc15208804282000e2068028013c0920370180058010007e805802a414808801b80a004e007d506482dc14009904280629c0ff07883bc0bc050027805c00f0007f83e81dc0d7067029c11e08a04301fbe01800a804001e40e806802c010006a030017802000f0007f83f41ec0e6072037817c0a203f4d816c07603a80f407003701a809802dfe0fd07883a01ae0d006002c0132085038012408a040d706a82801320960428063f41e60d706a831013209402a6b835414009f04c82140310007f83e81ec0d705f01f80bff00b604001e40e605801b80d404c016ae05601c4063cc0b6057029c14408601b801f380e406a033019009c0420030013041780b705782801320409402d81580a803400e006a02f0148022e00fd06a834019a08504001c40d005002600c3c010a0700034001fe0fa07c037819e0be04001f80f207103401600a003801b80c3e01e00ae04302000f207103401600a004f02480e006e02f004001ffc1de0cf05702000e206802800f805e0260077802b8100071034014009e03e017809a000ff07d036c1ae0be05b81fa000ff07d03c41de0e406f035c17c0a203f5c02d814009e04c825011008501b806000f700b605802b81520a4044021405e028003f883241820a904c823811008501454014009a03801a80b405202601000380112807e83c41820ad05402140d003801a80a404c0089403f41e20c105682a010a06801c00d40600290044001fe0fd07b03b81bc0c104e02140fd2c05601b009a03c01a80b4053fa0ec06a834019a0850267f83f41ee0f1076835c145a808502a001b3817e0ae0478217f41e20c105a8264081fe0fd0788304150079034812406e027003fe83541780a004e826410b4e06702a00e406a03301900c2050027813408c03a014007803800e8003f41f40f807603901780b405981f00e96007e83741aa07903081600a0041,0x1ea51e281dab1d211cd81c0c1b9b1b6c1ae11a6419f3198f192b18c71809179816cc164e160515af14b0144013ea137912ee123d11bf11411090103a0fd70f810f1d0ea00e710e0e0d9e0d480cca0c320c030b2a0a5209bb093e08da084f07c5073b06cb0641059c04f70479041503bf0369033a02fe02b5022b01d500fc00710000)) else (if page < 27 then (0x1fe0bf05b010407f7807f83e01bc0d806b831812c08003c81a00be05801c6b02d80f2077021eb01c80d406603201580840060025041fa0f1074033016008003801840b805802801340880200067f83f41600a80500124080009fd07883b81d80e105801c3f41e20c905782ac1520a404401c0051780b003f81fa0f8064826410a08003f01e40d006102c0140082035fe07e83e01800a804c82140fc079030816009204101a8023f81fa0c004c82140fc07903481840b004902080d4011fc0fd07883b01aa08503f0132800fe07e83c41800a904282000fc04101c00d4060020b003f41d80c905602140f206102c01400980410165802800ff07e83e01e80f0076030015208503e01e40c205802a0140082035ec05e02b41520850167602f015e0ad05202300596107f83f41f00f006002a010a07e03e01e40e2068030816009204101a8022c00ff07e83e01e00ec06002a013208503f01f00f207103401840b0049022810406a008b003fc1fa0f8078030015009904281f00f207103401840b005402481100820350140022c00fd076033419208503c81840b005002601065c12c07803a015c0ac0548264110070036010407603501800b4050007ddc57d05101840be04f02100e804401ce805a82c015209904280a2f016009b03fc1fa0f807803101800a904c822010a07e03c81c00c205802a014009a04101a80b40116007f83f41b80c904c81e40c205c02c01400834007803b01800a904282000e004101c00d4041e00b905482640e0036ff07e83c41de0ed064826410a05402480b2c00fd07a035419209904281e40c205802a01400832807883b01a80bc04281a00a803801800b0011f00f507903501680a503a7a03701aa0c904c82140a90007f83c41d80d404281c00a800fff07e83e81e20ee076835c19e0a203f6d03401740b004c8238118085b003f41ba07903081600a80500260107381800b605702b010007203701980c8050026811808203801a80c00580200027f83f41f40f107683a01cc0cc06002b815208804281f80f807903901c00dc06603201840b0049023011008203501800b4050008ff07e83c41920c005402140f2069030816009204101a80c001180080028013408203801a80b404000e0046b033016c07903b81330015c079037018408203e01c00c005e0260074001fe0fd07883bc1ae0d005802a414008c04402140fc070fe076037019208503f0133b01b80cd06482140992807f03f41e20c105402140fc06801c00d4060008fe07e83c41b80c904281f8099fa0f106e034019a0c90428133f81fa0f106082140fc041018dc02c00fd066832410a08003c81c40d006102c01400980410187f83f41f00f006a830417e0a004281f00f207103401840b005002080d7c0100071034014009a030016808001c00c0044001fa0fa07c03c01aa0bc03e01e40e206803081600a004101afe83c41aa0d0042813000de00ac02080c7fc1fa0c105c02dc15a0a08003fc1fa0f1077835c1a00b0054823c10a07e0387f83f41e20d006082d813208503c81a409c0499483e01ea08003c81a00b004101afe835418209d04c8216f20fd07883381820a804281a009c03801a80c00520089402a014a07102480e006a0298003fc1f40d706982f812e07e,0x250124c5241323d72367229b223821e22165208c1fce1f1d1eba1e081d631c701c271bd11ade19c418aa1812172c16ac16561515147d13e5139c1312126d11d5117f112910b8103b0fd80f5a0e5b0cc00bf50b6b0b220a8b09cc0976092d0888082507c2075f069305ae0517044b03f503c6037002cb023401c3017a00c800640000) else (0x7f83f41f60de05b82801380990470217b019c0bc054821409c02cfd07603041600ad0520214059800b7054826410a07102000c4051c20d505c026410a018ff06002dc1600a904701c40de04f0205d02e016c0b005702a414009e04e026410a07901c80d40312806082d81620a803400e006a0290044a02000ff078030415009904281c00d004001c00c2000ff07e83501820a002a010005c02cd80600280132094044010006c0188003f41820be05682800817907e83c01c00c0054821410007103401800a004101c00d4060020fd07002a410a06d030010407a035b8830015008003a81a008203801a80c0052020004760380152085030010407a0359404001c00a805002640d006002000e0060007fd07603801aa0cf04281800990007f83f41c00d7054828013208503c81a00c004001a80600110007f83f41ae0c105b828013208503f0103c81cc0e405d82bc1560a2b803fc1e00ef04001c40d00500187f03f41f00f1054026410a07e03c81800b004901ad581ac07902f01600ae04601b801ffc1fa0f106a834019c0c906383101520a204c825010c07002a011bf41be0d706a83101400990428150031b40d005d02c013a0990470216580ac036013408203501680a69c0ce03901b80d406603201780a00460070018009e20b101700b3fc1fa0f1077034015a0709404001fa0d0067030416c0b005702a014009904281a008003801a80a40112e07002b80dc06001f00c00520078003fc1f40f807703601ae0c0054028013809904281f807001800bff83f41f00f107002a013208603c81c00c005802a813c09204001a80a400f0007f83e81ec0de06d02dc13808503f4b01d00e605802b81580a904402140d804d02080d406002f01680a000f0007f83e81ec0e106702b811e08503f7403981600ae054829011008501780a000f2e05701b8082037017803800ffa0ec070030415208503000b3fc1fa0f1070026410a06002000a00310007e83841aa0d004c8183f41e20ed0700180059fa0f10708354132060f807a83ac1a80b403a5e418008002080e006a02d01053819c0ac035814009a04601780b001d4c07e83841ba06b028013408800cff07e83c41600a80380138098028fd06082f41680a803a01a007003501800a40480140044a016c0ae05602a00d003801a80a4011e00c004001c40d005002681040700350168082c20f807802b010007903881a00b005002680e006a0300030013fc1fa0f8078021410007903401600a004902000d40300098003fc1f40f607702dc0fc03ffd07603a01ca0d50548216980fd07883b40c2055028011005800cff07e83c41820a2044021408002800c001bf814409204502180fc006b705602a414e02e0166702000e206b034014009e04d02300c001d0007f83e81ec0f106f033c0fd9c05a027010807401e00e004800c004,0x20471fca1f741f111ea11e581ddb1d1d1c9f1bfa1b7c1b0c1ab519dc196c18c7186417cc1769169d161215bc154b14a71436135e12e1127e121a1175114610f00ffd0f8c0eb30dc10d430c5d0bdf0b550af10a8e0a1109ba0971092808df087b07fd078c071c066b05ed0556048a03cc036803120294020a01b4016b00e1007d0000))) else (if page < 30 then (if page < 29 then (0x2000ff07e83d81bc0da060827813809204501fbc01d00d5054026410a07002400e006a030013005bfc1e20e807082bc0e1fe0fd07883a01c00d003001040630007e83e81e20e006a818008203d01acb01c00ac038818009a03c0180093c01c00ac04001b80c005002680f0060024bc03e00fa0790340160082035014cb82000ff07883b01c00d005801c00c004101b80a7fc1fa0e005802640c004001880a65c0ff07e83c41c00d006082b413207003001000600299484001fa0f8078037018008003e01e40e206802c01400820350180083fc1fa0f1068030015007e03801000620298003f41f40ec06e01e40ea035c005a02000e804101c00d405a0290100052820b403a01040700350168090029e00e906481e40e0069e0607203501980c9fe0ee06b833c19208e0275841f00f006002a010007903881a00b0050021010406a02901000480153e07f82d80fc03f01d00d805c01eff07e83d81dc0de05b81f807f2805b02a00f207203501a00cc06401b00d4060006ddc57d09483801800a204001e40c20580280108082035018008a5c12c05702b008203c01d80c005e02d0130092e00f004001c40d605002781340614e06701c40d605e028013c09a00ebe05802bc14c08e03881bc09f0007f83f41f00f507703a41bc0d406482d01520a203f01d2000ff07e83d81c80de05f029c14407eddc57d05101840be05a02b810807402200e7f83c01c00ce06002dc1600a904702000e206803081600ae05002781180813407e830417a07401c00d4048014f006602d81580a804001c40d005001c00d806a029004748324150079034ff83f41e00c10540280080031ff07e83c01820a002000c40534f07c02000f207603a0160071fe0fd07882c015007e0380120082031b003fc1dc0e0068033c18c08e04001840b00570280083fc1fa0fa07c03c41d80d506483000fc07c03c81a00c2058028010406bfe0fd07883a01a00c005801c008000ff806002f41720b605400e006ba80ce05b02b815006e034015007c0380148023bc17e0ad055828811402de406601d00d806803281700aa0500268090019f00e004001e40d006102c01540a004d01a80a40414107c02000f207603a0160071fe0fd07883a01a00ad0387c033010007903b01d00d805c02c014009a04401c0033f41f007e03c816009203500c5001800a104001040780380184001fa0e106f03601a00ba050027812408aa0030010004101e00e0013d00e605802b81520a40440214050007ff07e830415209904281e408003901a8062500fd07883301820a804281a009803801a80a40112808003fc1fa0ce06082d81500a0034013808003801600a40115c07903901a80d204902100b802400a0030012000ff07e83c41d60e80387f03841be07e024811c00f4807f03f41ae0c104c81f80d006002c01540a0049003fe83841aa0c90608183f41c20bc04e826410a01c,0x20de20461fa21f591ee91e6b1dfa1d701cff1c5a1bea1b381a5219c8196418da1869182017e1178b16a5163415d1152c145e13c6135512e4128111c2114410b70fc50f540ea30e670e040da10d3d0cc00c0e0b290aac0a4909b2095c08c5082107bd076706b6065305ef0564050d049004060361029501fe01a70151009f00560000) else (0x7f83c41de0b6053821404da00c105c02d81600a504c822010a018003fc02d015008003c81a00b005502080e006e03501680a68013409402d015008003a01a008203801b80d405a0299704001fe0e006082f01600a00370180080030014801ffc1fa0f107003401820a805001e40e006903000e006a029013001ffc1fa0f807803241820b604c82140f206002c014009003801a80a0031fe0fd07c03c01c00c906082d815209904402140f206002c01400700350140063fc1fa0f8064830416c0a804c82140f206002c01200700350140063fc1fa0f8078035c1920c105a02c015009904281f80ee07403881a00c0055028012008003801b80d40533405a026412a08503a00e006a0320127e83b01820b0056821406a02c01480978010a0600037f83f41f00c104c81f80f206102c014007003500c7c02a010007903a01a00b003801a80b4052008e806082a414809904400a3f41e40f1076835c1920c70517f83c41de0d706483041320850388120031d20b405602a014a0a201a80a73815c09e0478217fc1fa0f106482fc1600ae056828010a070ff07e83c41d20d706a03241820bf05b026410a08003f01e40e005802a00e0060029d0067030417e0b00570288132092046022810bfe0fd07883a01ae0c906082fc13208503801235819806102e81580ab6008003fc1fa0f106b832417c0b005102000fc07003081600a0020b004a02000fd07d03e01e20e006082f015008504001e40d006102c01540a004101c00d4053fe0fd07d83c41920b005101c3f41e20db066832410a04c9403f41e20ec06e03401920c105402140d006102e81540700350148022580ce06602b00d804e01e00d40536009603f41e20ed07002b010006102f01600aa05001e00d406002994035016c0ac05402140a803801a80a7fc1fa0e106d83241820ba04f026410bfa0f006a03241580a804281e40e206102c01500a004101c00d40520089402b81580a803400e006a030014801ef20ff07e83e81f00f0074835c1a80c906082d01520a203f01e40e206102c014008203801aff83f41920c105b02a413208804281000500188003fc1f40e606f035c18e0b6053828812e08603f009ba018a0c105802a414c099042ff83f41f00f006a03241820b6054826410a07903081600a004802000e006a02900c4a01a80b605402140d005402080a6000fd07083781b00d005001840bbfe0e806b832418209f04c8214090018ff06b830415009f04c81c40de0289402d815c0a803400e0060029003ca01fa0ec06082c015a0a804281a007003501800a40117107c035016c0a804282000f206802c00e006a030014ff83f41ec0ee06b830417e09c04281fa000ff07d03e01ec0f0074835c17c0ae05401f80e0068b003f418209d04c821410006102c01400410007e83841bc0d806482e814009e049022bc01d00d706483041620a804c82140e004801c00d405202600c6c035c14009904a0220030017ff07e83d81ae0c105f02f413c08503f7f83f41f00f0077035c1820be054027813208504001f80f206802c014008003801a80a3fc1fa0f8078035c1a80c906082d815009904281f80f206903081600ae05002401000700358003fc1fa0ee06b830415e0a004c82140fc040bc82700c205501a80b403b5606b01d80c205b02c015c0aa016ab03580f206102c015c09e037003eb02d813c097042815ffc1fa0c105d82c0140040ff07e83a41ce0de060827010a07e,0x270326ad2623257224c0240e233622512152207a1f2d1eaf1e321e031d5f1cc81c721c0f1b851b221ae61a5c195018b9182217d9170015d915761520143a13c912f0127211f5111010920f6b0ed40e220dbf0cb30c420bd10b540ae40a7309c1090f089207e0075506ca05ff059c051f040602e0024801f10180010f00c600700000)) else (if page < 31 then (0x3e01d00e006b03501a20ce06483001700b7054822010a07903881980c806102c015c0a004101c00d4060028fd07c03c01d00e006b03501a00ce064830016c0a9050022010a07903881840b005702801040700350145041f00e006702d810007903a01840b005701c00832415a0a904a0230110085022d801c00ce06602000f206102c015c0aa050020e703300c205d02a813ba01c00d606883381920c005b02a414009904281e40e206102c01500a004802080e006a03000c7003581a80ce05b021410007903081600ae0540107003381980c005602000e206102c015c08203801a80c005a024c906002bc15a0a0044021409c040c906002bc15a0a0046022009c040b0038010006102d81600ae0550287f83f41f00f007003581a00c906002dc1580a004c823011008503f01e40e206c03481840b0055028010007003501800bc041fe0fd068033c1920c005b82a4140099047023010a07e03c81c40da069024010005bfa0f0070034019c0c9060021410007103081600ae055028010006002ffd068032418008503681840ba0550207403001700b7054822008002e0147f83f41f00f007003581a00c906002d81520a004c822010a07e03c81c40d206102c01540a004001c00d4060028bc83fc1dc0d6068033c1920b005782a414008804281e40e206902c015c09c0370140038010007a7838010006102f01700b0050fd07c03801ac0c9060026410a08003c81840b004f02000e006e035a003c01d00c005c02a411008504001c00700350140083fc1fa0e106b8324132060fd076036815a0a904f0214059fa0da05e82bc15a092047822a820ff07c03c01c00d706a032411c07903881a00c205d02c014009a04101a80c0040008003fe83c01a80a904282000ea06802a014008203d01c00d40580290130023f41f00f007003501a00c906002140f206803081600a004001a80a40417907e83c01a80c0054821410006802a014008203801b80d4060020afa0ff07e83c01c00d706a03301800b605802a4140099047023010a07903881a00c205802a014009e04202080e006a03001100380114107802000e206802e814009a03001000380115f41fa0f807803801ac0d406803241800a904f027010a07903881a00c205802a014008404101c00d40600220100062e014007e83c01a80c0054821410006802a014008203801a80c0058020f004281c00b403a00f0072e00fd07803501780a904282000d005402800c00596107e83c01a80c0054821410006802a014008203801a80c0041fa0ad05482140da04101e80d4059fa0ec068032418008503081740aa040afa0ff07c03c01c00d1064830014407e03c81c00cc06403081600ae05001c00d40600080038013e01e00d806a83401920a804c823010a0680247c03841920c005b02a01320960440214070018bc05801fa0f8078032413208503c81c00d006102c0140082035014de02c00fd07c032413208503c81a00c2058028010406a0290037f83f41f00f007083241800a804c82140f206102c014008003801a80a7f41c20c9060026410a07903a810006bfa0f407083541920990428152f00ff07e83e01e00d706a03241800b705402640fc07903881a00c205f02c014008203801a80a40117907f83f41ec0f006f030016e08003f01e40e206803081400820380185e01fe0fd07c03d81e00de06a030016e0a803f01e40e206803081600a004f02080e006a0290047c03801a80ce06601e40d006102c014009c04101ad801c00d606a033810006102c01500415f41f00f0070032418009904402140f207003401840b0050021010407003501800b00520220046ee2be85e41c00c005101e40c2058028010808203801a80c004528078030015008d04282000e005002080e006a029010001f3c1920af0568280118088e806c03401920b7050026410a04800c6ee2be83e01ac0c005101e40c205802b815408203801b80d4060007fd07c03c01c00c906002d815009904281e40b005002400e006a02900c5801fa0f807803801a80c905b02a010a07903881a00c2058028010407003601a80c0053f00f007003381980c906002d815009904602140f206903081600a004802080e006a030014801ea80f007403601ae0d406482140e807002e01600aa0480238053e01b00d506883241800b6054026411008501c00d4031fe0fd07c030413207e03c81600a003801a8063fc1fa0c105b02a413208502000a0030007,0x323e30e42f972ef22e8f2df72dae2c7b2bd72b0c2a9c2a2c29bb282d2721263c25bf254f23e822b42250217820c62070200d1faa1e831d9e1cb91be01a35199d1826174016ea164515791509148c135612bf1228114f10830f9e0f210ebe0d7d0c970b630abf0a41090b083d077e072806ab05d004eb03d1029e01d20121008a0000) else (if page < 32 then (0x3f81fa0f807803801920c0054026410a07e03c81840b005002080e006b920c105c02a414808803c81c40d3fa0e806c035c1aa0c9054828813209204502140a804800c7f83f41ae0c906002640c0040fd06b83541920a9050026410a0540240063fc1ae0be057828013e099ff07e83c01d00e006b83401980c906002a413208c04282000d006102c01500a004802080e006a028fd07303901ae0d5068033418809904281500997908003fc1fa0f0072035c1980c906002d81520a004402140fc07903401840b80580280104070035fd07c03c01c00c906002a410a07903881a00c205802a814008203801afe83e01980c906002a413208503c81a00c205802a014009804101c00d7f41d00d806b83541920a004c82140a804800c57d07c03c01c00c005101e40cc06403001740b0055028013c09a04101d00e006e03501800837615f414404201d0088039c80d406603201840be05a027810807402200e0048015a407203501980c806102f81580a604f0210088025fa0e807303401920ad054829014008c0440214058028003e002d810004101d80e006e035013005ac20fd07c03c01980c005482140f206603201840b4058028013c09804101c00dc06a03000e7f83f41f00f007403981c80d806b83501a00ce06603001520a404c823011008503c81980c806102e81600a8050022010407003501800a30016808003a01040700350168090040014f007003301800a9052821410007003081600aa05002080e3fc1fa0f8078032413207e03c81840b005002000e006a018b805301fa0f006d035c1980c906283001520a004c822010a08003401700a004000c5c01fa0d0064830010a08003881a00c205d02a8140081fa0f8078035c1aa0c906002a413208503c81a40c2058028012008003801a8063e01d00e0067030015209904402000f207403881840b805802b8140080038014001fa01ae0cd064822010a048ff07e83e01e00d606482640fc07903081600a003801a8063f41f00d606a83241800a904c822010a07903401840b005602800e006b4107e83e01aa0c904c821410007903401840b005002080d7f41f00f007003581a80ce066030015208504001e40d006102c01500a004101c00d4060020fd07c03c01c00d5064830016e0a904c822010a07903401840b005002000e006a018fd07c03c01c00d806a83401920c406002a413208804282000f206803081600a004001c00d40416007e83801b00c4060026410a08003c81d40c2058028010006a020fd07c03c01c00c906002a413208804281e40e006803081600a003801ad001e00d50648300152094044021410007002080e006a020fd07c03c01c00d6064830016c0a904c822010a07903401840b005602800e006bf00f007003581a20c906002d815209904402140f206803081600ac05001c00d7e01e00d6066030016c08003c81c40d005802801040700350168083f41f00f007003581a80c906002d815208503c81a00c205802b814008203801adc01fa0f006a83401920c0054826411008504001a00a0040cc06002000e205c028013408804101c00d405a020fd07c03801ac0d4068033c1920c005b027813808c04282000f206102c015c0a004001c00d4041fa0f807803801ac0ce06483001520a104c82140f206903081600a004801c00d4051f00e006b033816c0ac04001e40e806102c015c07002c0107e83e01c00d606703241800b604c8214100079030816008003801afc03c01ac0d406002d810a07903801840b005701c00d7fc1fa0ed06e033c19a0c905b8288140099046022010a07e03c81c40d204cff07e83dc1da0e406682dc145fe0fd07b037019e0cd06482dc140099046022010a07e03c81c40d204cff07e83e01e00e006783241800b705702a4140099046022010a07e03c81c40d206102c015c0aa05002080e006a02d0144b82580e805c02dc15c0ac054822010a06c02080f007603001780b405000e9702b80e407103681a40cc06402d010808203001780b404401e00e004801c00ab804b01e00ac04001c80e206603201840ba05a028013408403501800bc05a02200f0048015fe0fd07c03c01c00d606a033c1920c005b02a414008804281f80f207103481840b005002080e006a028f8070035819e0c906002d81580a9050021410007903081600aa05002080e006a0300167c03a01ac0d406783241800b6054828011008503c81c40c205802b815008203801a80c00513606b035016c0ae03c8150082038003f402dc15a0a90440214051f00e006b03381800ae05601e40e206603201840b0057028013c08203501800b0009b20d606803381920b805b82c015208804281e40e206902b813c051fa0f807803801ac0d006703241800b805b82a411008503c81c40d206102c015c0aa05002080e006a02d0147403801ac0d406703001700a904282000e206102c015c0a805002080e006a028,0x375636713601354334e03456340032c0322930e830032f1e2e872d5e2d052c552bb12af32a76294f279a271026522594248723d522d621ca217420b61fd11f121dec1ce01bad1ad419ef193018311732165a155b149c13f812c511b910fb10230f720e800e1d0d380bb70ac409c4089d0750063705110493043d0331025900ff0000) else (0x17807e83e01e40e607203801aa0c906002d01580a204c821410007903301900c205802a014009e04d023010808203801b80d406002c012008804001900900280094008c030010007502c010407003501800800320160044600ea05801e80e006a02000c80580117807f83f41f00f0070035c1a80d1064830016c0a904c82140f207103481840b005402801040700350160067301920a904c82140a804c0167f83f41f00f0070035c1920c0054828013208503f01e40e206903081600aa05002080e006bd00d806b82dc1600a905002641100850147e83e01e00d7064826410a07e03c81600a003801a8063f41be0d706a83241400990428150031fc0fd07c03c01b40a804f02140fc07902c01540a004101c00d7a01c20df06b83241320850240062000fd070836c1b00d70680282e01600a9052022006e027003dc01fc0fd064821410007e03881a00c205d02a8143f81fa0f807803601a00c906002a013208504001f80f2058028012008203801a8082000fd07083781b60d80680282f20fe07e83c01800a904282000fc06802801040700350107f03f41ae0d006483001520a004c82140fc07903881a40c20500240104070035,0xda50ba10aef0a71091608b3078d0703065205d5050a049a043603d3032e022201be00ff0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2066 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (8702+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8702 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8702 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8702 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8702 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8702 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8702 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8702 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8702 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8702 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8702 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8702 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8702 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8702 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8702 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8702 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8702 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8702 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8702 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8702 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8702 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8702 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8702 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8702 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8702 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8702 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8702 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8702 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8702 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8702 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8702 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8702 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8702 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 18, refAt (2048+i.val)<8702 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2066) : refAt i<8702 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8702, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2066) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8702, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2066
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b700df81a4c15ca05d102de8169c0c5e06e5039881cbc0e66028b01b38301413860bc70540822340bee0761059d80dd40dea01d103528405c125e0929049582354125a082f0029818741c9a07b700c982ea40da206ff062683f8a02df1015037280f240e8202810569814141f720fed00b781d440eae02a1014d80b5c03120f39064781edc188a0193016d81a4c0bfe02bd04de821dc06ee0feb06be83d340533024f079f4062605ae040502008405402de029b015081d7c0eba075703a8814140e820fb907f680a0415a608d3037280f240e62072f034081ccc1f86036705ac82ae413aa0a6304628039c198a03a102db8168405aa06fd005c82f94156a071301a780a6405b20387034d8140c06fe07b706228064c0daa0ac706be81c2408d2024f049c830bc03ee0e4900c440dfe0b9605f900ce80934040e022b01168213c03ee02090106801dc0e36093d063b8007406f3000b011240b66075a03b3056340a6605020298816bc05bc0ebe050503a083ee41fda0ad30140840540dca0379039781db40e62076b0530840540542075f03ab80a0415a608d301e481ccc0e820fc301b382d64180a09d5053183314071203b3015f8138406e603ad024982f9405330dd503d38093c040e0aa106b1405be0a0a074107dc83fb415a60281080a81b940792072d0399824ec080202d7079c8323c0f6e0c4500c981a4c05b202db02ff805bc0ef602bd03a281ef406fe037d02618140c136e09bd014c80a8c07820cdb0234812d406f702f3016740b6e15a6028104bd405be191e0693014081b9415a60f3906228234c079205ff03bd826dc0d5e016f01b280ddc1fd60f430073802f41e7601fd0127808ac1afa007700bec004c0039016f82ff81d140e1208370398817040e5e05ad048a817540c820ad3014080f240e66074104ac80e1c0caa037500be80b6c14c600e7037e802f401720c09049b83cec0cee016f012780814125e0d8501158046c0412020d00998075e03ae0e5c816dc20dc15a60281010183d0c114e081107f540b660e6205c10397816b4122a0281056983ce4188a05d50647819040792075503ad81d8406f6078f03c88195414e606ab03ef83d1205af0405020082b4c05021015037280f240e66074107e180a2c06ce0b59055c8298c118a0cc504c382f94144203870270829d417be031d016c80b6c05ae05f5061782754018a043b05f6c1d3c06010a75814980ebc076e101d061742886118a075503b082a0405b202d5015c80a4c0bea0c2f00658031408760300849dc14140e820fb907f682b4c050210150372829d417da0379879c81edc188a093b01bc817fc12f708c506cb8080c1a360fea81bcc130c15a603c903a081dec057a074507c480b740c4a02a3014e83d1c137a037906be424ee202a0281028281d041f720fed056981b941e7207b700c981c24191e069302e0816b40792072d042d83f2407020383032a83fac1442073901ba829cc0d56017d06cb83fcc1e860a63007381bf4017a093b079d8093c12f6022b01168213c04120f4b038ec1c7404490bed856980a04202a06e501e481d041f86028b01b382d64178e0a63046283314071204e104c380ecc075a045d056383514156f020706ea429d60a0a074107dc83fb415a60281080a81b940e62072f039981d540eb6076103c781e441fd60d97053a83ce40c820c8f02d6817040baa065502ff8311403260693035582454057a07bd07a183d1414c60469018e80d4c158e0bed03d281eb403c202f5817a8110214eb1015037280a040f220feb06cb81e3c0ec2075b03aa82b4c0792072d039881cbc0e66074107e180a2c06ce0b5904ea8298c01ce09c3066280e84057e00bd005c816dc0b4205cb02fe8321c130e088d034d8130c09c2101702fa830bc018e00c507fa82f040ece091304888002c19b20301018180b241bad098783a080a2c1386073301b980ecc075a03b505f282ff417be031d02fa830bc0196043b024941416202a03c903a08102c0a0a01bd00df829d40eba075f01548261c07010505820582b4c05021015037280f240e62072f039981d040b6205c502ec8191415060cb1048a819dc0d260f17060c8083c00060d4f07ea83f7c0ca2036503a383f240712010b01b680dcc102e050501c680e4408460413020f813fc0c0a0be505f48231407de00ef055b800721fbf016b040b803fc02160a5487eac1a4c1506067703228176415a60281037281e3c0f22065b032881aac02d60b75040b8069c033a01ab04958298c01ce001d0351804640dfa068f06a9804d21a9f0741014580d9c0a020fc905e383f5415010c19880a832c40d260281037280f240e820663014580d9c138606050462803e4034e0d4f06a28194408ba079107f880dcc07110a75820582b4c05021015037280f240e8201bd00df806dc0362085b07e48406414ea097d05e38295407060c8f032581ce406d6073f01b983f6416630fab07ef817fa14eb1019020581d04037a0fc901e48216c036201b700df82b4c05021015037281cc40e5e073303aa81d6c0ec20d51080b802440482023501268093c14c608c5007381edc188a0193036a8406c0dfa00bd005c820dc0e120c1903208323c0b5a05c102ea819540c4a05ff03498002c122a0e4d006580314057a0d61000e8302414ea0b310170810840cee102581648243a183308c501e481ccc0e82028b01b382d6413aa0c1904e182234076602bf02fa830bc06e600cb05f28407608760ac68048c06fc0816076106a881d6c0e8201bd07e480f2410b60ad3014081b94203a08c5000d8323c0caa064b034981aac1885001b80d3803dc01e600b703a083f240792085b014081cb40e62072f014580d9c13aa0d4504e1822340582021101ba827a400fa0231004182f640c920621000a8006c0122102383558245a203b01bf020581d841aa2075b03a0806f41f9203c9042d806c4036e0ad3014081b940d020733080d840740516036704ea8270c198a088d015f80b040bf205b702d08172c0bfa05f501b980dd42045) (ReplayFast.packedGroup 2 0x34f857281a0416860741014580d9c138605f707de818ec0dea078f03c8818cc0c6202d7835580b560d4a0d1680c4c1a04168606930572818ec0dca03c903a08102c037a01bf07e4818c40312063501078000c02d60fdf00c981d7c0ec2019d080b800740537000b030e406260d020b4301e48102c0e82063b00de8216c0c6606ab07e4818c40362))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2310272811ac092d0505864782cc40c95016f880a81b940792068100b7818ec16860ae5034980624069e04e1831a810ee1302024d01278064c02d60fcf01bfc1e440c61) (ReplayFast.packedGroup 0 0x1b460006014500a88092414c6))))
def a0 : List (Nat × Nat) := [(13,0x5e02820fd07c03a01ae0d506482d81680a904c823010a07903881840b0054028012008203801a80c005a019), (72,0x17807f83f41f00f0070035c1a20c906002d815209904281e40e206903081600a805002080e006a019), (183,0x1fe0fd07c03c01c00d7064830015209904281f80f206102c0140070035), (190,0x11804c825c0b00380100064028008), (196,0x1f00f0070035c1920c0054826410a07903481840b005002000e006a019), (235,0x1c0c0e407103781a80c804f), (332,0x2f214007e83c01a80c0054821410006802a014008203801a80c0058020), (333,0x1800b6020006402e007), (362,0x3c0100071034014009a030016808001c008), (363,0x7802000e2068028013c09a0300168080010007), (364,0x7f83f41dc0d7069831c17c07e), (365,0x16007e83e01e00c906002a413208503c81c40d006102c01500a004101c00d405a020), (378,0x7803bc1d40e606702ac14e06e), (423,0xfd07c03c01c00d806a83241800a904c82140f206803081600a004001c00d4040008), (444,0x2ec0f603f01dc0e406602b006402e007), (445,0x7302d81560a7051023c10c026), (447,0xd10648300098040), (541,0x1fa0f8070032418008504001e40e206803081600aa05002000d4040019), (624,0x1fa0f807003501920c004282000f207103401840b005002000d4040019), (642,0xfd07403981a80d006603241800a9052028011808804282000e205c02a014008804101c00d4050020), (872,0x8003fc1f40f807083781ae0d4060026410007e03c81d00c205c02c015408804101c00d4060019), (910,0xbb03d80fc077039015806c027), (1371,0x16107f83c01de08003881a00a0030), (1526,0x3b817c0b0057829811a02e), (2026,0x2be83c01c00d406883241800a203c81d00e006102c01540a004101c0064028007), (2031,0xe8070035c1a80d0064822010007403481840b00550280134040014), (2062,0x7f83f41ec0eb06f02f815e07e), (2065,0xa0821809e0460130058010007), (2066,0x703075039015e0a905381a80cc064)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65d032981e3c1fe103cd839681ccc0e5e073106c4818b40c36002f033780e24111a008503c7832b40cb90329833781bd40d2603c903a08139c09d2095905ac81974076a06ab04a6822340ca6040b016a4031e202a072d039981cbc0e62001906c481a4c0cde03c903a0818f40dc60ad3013f8031c0cda077103c982bdc07ca065d035580f340cca000301ad8102c037a01bf019480e0c1f920a55018e80dd40ca6073f03168310c00160607000e824640ef60cd681e6c1e4c0c7a027f03a080a2c07a609c30303823141886020303298349c168e040b00de821fa018f00190337818f404fe0ad3080a81b8c0e5a0733039781cc41b12069301e481d0400be0665006380d6c0816032881adc19bc0c7a027f03718400c13010329831e809fc0e5a0733039781cc41b1201bd00df8216c1f92065d032981aac18860607007fc1dec01bf02bd016e4031e0cca00030107818f40dc608f305b3819dc0e5a0733039781cc41b12069302e3816cc122a05db032381d040546031d03168002c003a00ef00a58298c118a00e705588031c0c0e00b903a2826f41812036b0047c05940289005f831e809fc0e660741014580d9c13860607005b8231401e60fc30205806f4179e0fc905408194c007702c104f440066202a0731039781ccc01fe076f025181e040642003b07a983b9c0b5e05c302eb8190c0cd608f503498245401be0c7101ac80d6c16f20629019680cac0652032f01a38202c0c2e0cbd00058180c0d9a06a90017800640cc2020f00018017c0dae06dd060480194163e0aea8042c1e040e5a073307fe806f4037e073f025c40066005e06a903668002c0642078101e481cb40e660741014580d9c0f5603a101e68100416b20019036b81b74059e04c5060480b8c00ca0aeb01608023c010900df801d83d4c0cd600ff01908128c202a073303a081b8c0fd60937037d81004080a040b05fe812cc0c0600b7024581984128e02410127803b41baa00df06254122e094603c9039881cbc0e820d07014580d9c17c204e905ac80e84076e03af0040c202c092d003b807f80c840f0204a303b7840540e62072f03728020418e2035901ad82de4065a032b019480cbc068e080b001d832c40c0a062b030c81a4c001606e90354800bc0f8e03cd834980c840f0203c903a080a2c06ce03a105ac8083c000604c5000e83284011602c104cd400ee01fe076f03c0802041d0604a3019080d6c068a0731039780d64065a080b075e8405418e20b79019580ca4065e03cd01f782984068e06e5039981d0404fa0cbd04bd8261c041e0981011e80934049e099b05058064c1baa01f5041b8126c127e048b02338391c007509b58505830cc0325003b816080c840f02072d0399828740f86003b01674261e197a03ef0647817fc0c4a0613034981aa4005e0ca9016a819540c96036d0655826d212f706e501e481cb40e62072f03a080a2c06ce0be101d082d640026051501078000c13020235011e80934003a099b00c981a4c095e016b049dc21dc17b103cd839881cbc1016034703728102c079a0cb10302818ac0c320693000581ba40d52002f03d581f1e0cc6005f81078000c003a006100458249400be004f04cd41eae0642078101e481cb40e660741014580d9c07420b59026281404097302df044680dcc059d03cd820581cc40e5e080b01f781b34068a0a61037280c840f0203c9039681ccc0e82027d07fe806f4037e073b039f80b0410b602df053482954111a079301b980efc076a02cf074f812e4088207ab03e380f34106e019300d281c040fcb020f04cd41c06191e003303f240206202a06e5007f80c840e66074101408134409de093702008101408160bfd0259824ec1a220cb1030281a4c016e097b03318083c000609810120808d4047a024d00768007401020e9b00c9800240e020e8b00b283cf212f7028103728128c0792074107e180a2c06ce0be10274803b416b200df0680424ee0e821015007f824dc080204b3020281ccc17fa040b027781344050206e501908128c0df6093b075b82604109e0c8f0349817fc016e092f04c3826540c96036504bd4261e0406020700768311401be049684bdc128c1baa0b470625831041d3d092f837d80a040f1e0791078e80b5c0c9504b3826080c840f0204a303b781cb40e660d0f01958336c06c604b30497424ee09ee03c9039881cbc0e820d07014580d9c1a2a0be1027480c940522093984e382d62126f04e7026080c840f0204a303b780f240e5a073303a082874202e02df039d81cfc057e04b3053482234077203bf01b983914125f03410167403fe202a00ff07a9819ac0c72027f037d81b8c02de04e503308379c130104e5831c819ac0df6074101458270c0c0608c506cb8080c0c9e02f383c8832ca02df06390371819ac0df6027f03988170c0e5e05af048a83b9c0d2603c9039981d04081601bd00df806dc0362085b07e4819640c9e06ab06218180c0ef602bd03a283e2405c202dd04ea818a4006602a303308002c137a020f0001800741fba036b00a583f9c028900ff880a80f240e8206e500b78141c098e077101f381e4c094203fd01e980f54106e04e5031d82b941e4e063503188000c102204010205808ac0492024f00a28265401fe05f7017981dec057a074503de420460c6a0003034082d0c0d26063101c080dac103a014b00aa800741396000b03d3c17dc1f12061c8272c05bc079203e703c981dc4094203fd01eb80f3c106e03d501e981d04202a050704be81b940e660281056981e9c0802040b05fe824bc092e04e5066e803a41fde081104c08198a125f0281023483fbc109d08118101809040fbf0dd5057a40bce0f26077103bd826dc0e8a02bd01e481d040a0e097d025080f9c098e072d039781ccc12b209bd015180b8c096e02f304c28391408d202ce83d3c2b4c050203c900b780f9c0f260771025080ff4106e03d501e981d04202a050704be8131c0dca073301c080e0c0e72036b039f80dcc17fa06d102828198a0da3028101f38083c0da1) (ReplayFast.packedGroup 3 0x12e606420781039681ccc0e5e073106c481a4c079207410260813bc09ce06fb025c8102c1302024d012784024032504b9839681ccc0e5e073106c480b741f92085b015e8194c0cba060700b581a940d5603cd849582dd2065300190337809f4202a06e5006380c840f02076f039681ccc0e5e073106c481a4c0e82028b01b382f8413860013030380ca412ae03cd028a8083c00060501000e80674046a01930115805ac0816048b87e48194a079b032103a082f5416e2066f01458270c0c0e06f5031682f8406ce0d07039681ccc0e5e073106c480f2416b203a101da822240c3606a9001780f34080204050205832a405aa))
def a1 : List (Nat × Nat) := [(12,0x3fc1fa0f8078035c1920a904c82140fc07902c0140070035), (29,0x2580ac054829410a07102680f006002d), (47,0x7f03f41f00d706a83241800a904c82140fc07903881840b005001c00d4060020), (64,0x4001fe0fa07b03781b40c104e024811407e), (66,0x3a01b00d706483041700b605702a411008503c81c40d2026), (71,0x15406a01d00c205b02c0154088014), (99,0x3f41f00f006b83241800a904c82140fc07902c0140070035), (111,0x7402e01600ad054822010a028), (127,0x3a01700ad054822010a028), (183,0xf807803801ae0c906002a413208503c81a40c005802800e006a019), (377,0xb803f41aa0cd06482141000710340140098030), (404,0x7e83e01e00d706a832415209904281f80f206102c0140070035), (429,0x3f81fa0f8078030015208503f01e40d005502800e006a019), (486,0x7001e40c205c02c01400820300100038018008), (581,0xfe074035c19208804281f8098048), (601,0x3fc1fa0e606082b41520990440214082019), (604,0xfe07e83e01ae0c906082a413208504001f80f207103081600aa05002080d4040019), (626,0x7e83c01c00d5064830015209904282000d006002800e006a020), (872,0x10007f83e81f00e106b835018009903f01e40c205c02c015408804101c00d4060019), (896,0x1a80a70428150050027), (979,0xe806002a411008502000d8058028), (981,0x1fa0e806d835c1aa0c906082d815c0a904c821404c019), (1007,0x1780b804001fe0fa07803781ae08003f01e40e206802c0140070030), (1010,0x9a02d00f205501e00d4048019), (1032,0x1d00d806a03401980c906002a411008503c81c40b8058028012008003801a80a0040019), (1175,0x3e01e00e006a034419207903881a00c205802a01400820350168080010007), (1179,0x7f83f41d00d7064830415209904281f8082019), (1180,0x7e83601ae0d506202e813c09c04a0248114054), (1181,0x1920a404a02481140880430214098006), (1213,0xfd07c036c1ae0d506483041700b404c821410007903401840b005001e00e006a019), (1219,0x1fe0f006d835c1a80c905b02b815808504001c40d005402800f8040019), (1242,0x2c010007e83e81e80ec07002000f206102c01540a0020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1902f7819140bb206e5056b829d40792073303a0831bc038a0fc9042d819440cb6016b023980a4c08d20517062282dd41a9a051d03c981284079e03d701e080e0419ba037301b4833320a2f06ab014081b94034e019d00d5824ac14c600e7000e81a8c0dfa06d3034782ea418110473853a818ec0bde01c503a0831bc1f920651014081b94196203c9042d8196c0d560c43030281d140e5a062b07848002c00520793000e80e0c06ea0918802cc026c202a06e5000c809f400b205e3031a806fc1e520f49071180dfa00b3027d004d840540dca0019056b829d408e6005902f5819040b5a05c102718396408d20c450790809f40dca05c102d6819040bd60e590622811a407920f1f0791819540f6e019b03c781dc4012b04a107554016604fa06e5056b829d4041e000304c080904046a023701268093c18f60a63007382eec003a0c4506ea807dc0dfa005902348395200b306d3053a81a04053a0967042281a3400b20095072b8187c1195029d814e833ca09c70c8f02f5829d40c4a0ead0005800a401e2004b08108211208e7027d004d840540dca0019056b829d40792073103a0831bc038201b700d8806fc1f92085b02da8172419e605e502f4817ac0bce020f0001805ac096205e10149811a409c60c4505ba835340a3a04a101e780f5c078a0cdd028882f9c08e604968271c17ac02d605e90355809f40dca01a700ce806b4049a01ab0103824ac14c600e7000e8052404620e4d035181bf40da6068f0393832120963016b00018083c04fa06e50005800740296019d00fe808d402920b7505c98393404620c4d00ad814440e1a0a4e804dc40540dca0019056b829d40e62072f039981d04013605b102e2817640c8a05ef031d82a0c196209150140819dc09c604b90796808dc1e2e0041078a812c413a904e3804d82a0c0cee063b014081cc40b8a072f02d8824541962001902f7819140bb203670145840540dca0ad7053a80f240d02073303a0831bc038a01bb00da830141f92085b05e3819440cb6075503ad81d840f260f33054081aac1ca20f0900118310c052604690023818140fae0027001682d6c0c320ab3066e83fd41139009b81b3840540dca0019056b829d407920681013e8026c168605e300df83ca40316061d0234812e4188a0193041b833bc199e022b03058093c06a203b0825cc0674049a019f0233c08ac00820a17003dc01ec138d018b82f181a041686097100148067c1f760844804dc09f4202a06e5000c82b5c031601c1046983f0c14c600e7005e8026c0a2a0981027180934049e0c4506408229c1baa0ac7028b8119c1032045d02064026e00320ad7013e8062c03820fc305318405411a6009b0372829d40792074103e3837540e52029301a982f7c0972075703af835741e610729800c82b5c202a06e507e18039c14c60a7506bf812e4049a0c230394833ca09730c4506a282b1c08ba046702064062e0136027d080a81b9400320a7501e481cc40e5e073303a08062c09720003028082604180a023500be82f7a09730019056b809f4202a009b00c583f0c14c608d301b380a2c14ea03c905ac81f1c127a0dd50149811a406a602d9025c429d60d3206930679424f604fa0019056b840540dca009b00c583f0c01ce0a63014581d04127a0cf30611835141e560211011a808dc108a004100398008c003a09d5043b802540e8a0e3c849ec09f4202a0019004d8062c0f8e08a7049f82b5c1baa028b01b380f2416b206e507e18039c14c608d30394808d4046e024d06a280844127a004104228288600e609c7834680072127b03c902f08032c05b2088d06ad835620e5306e5011582a8400ee0d4500ce8308c003a029d80058178203170367014582b5c07920731039781ccc0e820c6f00df8301410b60bc70446833cc0bd20bb705ef82a04076a0b59026a812bc0539009b813e840540dca0019056b8062c03820fc305318026c09aa0981027180c8c049a024f023481c96188a03b186ea82b1a0137027d000c82b5c202a06e500c5807041f8600e7053180d9c051603c905ac81f1c1baa087300fb801e40646046901a982b1c07ce0c4501fa80ec4049a0801011581c940e36009b01068089406520699061140ca60b9205e5049e401e6061e0079045f835120317027d01b380a2c202a06e5000c82b5c0792074101948062c0a2a050107e48216c178e088d054080dd4095e029d04c083f0c1826023704628179c0bf6069904df40a760006020f028a809f40dca01b700d8806fc19e605e905d881a4c0d56016b05ba8069c033a024d00d580694040e092b05318039c003a023105d4801fc1c9a06a3037e800240e520bae80c5c0064202a03290191811a4053a027d01b380a2c0dca0ad701e482d64031608d307e18298c06a607c706ea80b64111a069b025c41f1e049e02070281c2a841a8904b9813e81b940792088d028183574082b0c4501e040ca606ce028b03a08134c061a0a8105e34062e0516036701e482d6407420cc5015482b5c0e62072f039981d0418de01bf042d82ecc178e088d0679817a40eaa075b03b082a0406e603ad01d981a4c0d56030d062180c8c0bba0b5b01618337417ca0ac70580810540f5a00c7859780bba0033101501e481cb40e62072f039981d0400320d89006381dbc0f02032100c5819b4145a0793025482bcc146209e101fd80fa4098203d7041f80d8c1112097904118186c177e073706504062e018e032103c081dbc202a072d039981cbc0e62001906c481a4c0cde03c90372809f4065206650001812e412ae07c7020582604046a024d0127800741d36100900058064c0336062d03c9812a403161005041141f1e0006027d037281e040ede072d039981cbc0e620d89034980f240e8207c704c0808d4049a024f000e8402400160193031682536098e101683e3c0c840f02076f039681ccc0e5e073106c481a4c0792074107fe806f4037e073b039f8216c202e02df0534822340cba062d00198004c06ea06ab0262c2464003904b9813e81b940971) (ReplayFast.packedGroup 3 0x452c381c021e101101b581994051609d501e9826fc1a120b32844ec19bc0c7a027f07ff835b40f261006802cc006415ae1015053a81cc40e5e073303a0801641ea605ed0773816bc0b86066b031c81fac037e09150371830940c060745037e8285c137e068d04ea819841033000303ebc2294130106fd831c81fac0cd6064302eb803c4046e01ff00748039c0456022d0439807dc0dfa00b90104808340e36047387f28026e1cba08f6802cc006415ae1015053a81b940136005902f7818ec1962066301408083c00060473025c83cb40e5308450369c08d4138d0473880a8026c00b20663000182a0c0cee063b014081cc40b8a072f02d8824541962))
def a2 : List (Nat × Nat) := [(12,0x1fa0f8078035c1920a904c82140fc07902c0140070035), (44,0x3fc1fa0f8078035c1920c004c82140fc07902c0140070035), (60,0x3f41f00d506482e416a09904282000f206803081600a805002080f4070035), (61,0x4600ea05801c00d404e0250100064010007), (74,0xff07e83841bc0d806802800c205d), (77,0x1bb41c007203501980c8060), (99,0x3f41d80da05802b415409e049023011402c), (197,0x1fa0f807003601880c0054026410a08003c81a00c2058028010007003701a80c0040008), (334,0x16c0a804280a0032017), (404,0x5dc15007203501980c8028), (472,0x17007f83f41ec0f006f02f810007e03881a00a0030), (522,0x16007f83d81b00d7063025810006102c01580a0020), (563,0x17809404601f00a804001e40d005801c00d40600290100064010007), (569,0x2be838014407203501980c806002100e804401c), (600,0x1f00f006b835013207903881980c806102c01540a004f026810808203801b80d406002200c8048010007), (604,0x5841f00a804001e40d005801c00d40600290100064010007), (610,0x43016008c038013008003201600a0038010007), (625,0xf806a030016c0a804282000f206802c015008203801a80c0040019), (641,0x1780b003f41f00d5064826410a08003c81a00c205802a0140082035), (651,0x6ee2be858419c0c005101e40c2058028013c09a04202080e006002200c8050010007), (873,0x17902c00e004e02000c8050010007), (894,0x2be84a41f00f0070030014407903401800b005001c00d4060020), (914,0x1700b003fc1fa0f6078035c17c08003f01c40d006102c0140060020), (916,0xbc83e015008003c81d00d005801c00c005202000c8050010007), (995,0xb883f41f00d5064826410a08003c81a00c205802a0140082035), (1003,0xf804001e40d005802a80e006a02000c8058028008), (1036,0x7c02000f206802c0154070035010006402c008), (1102,0x3f81fa0f807803601920c0054026410a07e03c81840b005001c00d4040008), (1106,0x5201fc0fd07c03c01c20df06d035c1920ad054027813208c044021410007e03c81a00b0050024810407003501800a4010007), (1190,0xe807083601ae0b705802a414009904402140c2019), (1251,0x11802c00e004e02000c8050010007), (1296,0x4600b003d01c00d404e0250100064010007), (1338,0x540214032009)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x64b032a80a04073d03e180e1834c40bc503df83ca8387c0dca049f039982c4418160c210035818d4191e05ff0325819540502069301cfc1aac1a5d006b814580d9c1989005982048127c0f2a03c9039681cbc0e66074100de806fc17920a5501c18216c0bd60c8f039c80da40e7e037303c181f3c14360e1305fe80aa408620019866881d8a000f03c9039681cc40e5e0733080a8006400b200070035836240cde05f10336806fc0f2604a903ff8269c15e60a2d07018194c07d2066508088083c00060bf9070280aee01f6015380a98051200d70007002c81dbc202a0019053a80f240e5a0731039781ccc0e8204a307a983b9c0b5e05c302eb8190c0cd608f502f682454037e06f9003581984041e0003004f837641bbe0629002580534046e00a7009d8018c0016002904c78007408d6021f010a808840d6606d7036e8248406ea039f014380cb40e8602bb051b80f8407be061700a4805140c9e0b0701b5803ec01fa0c0907f2825640e1a08f7032c8392c1cb9039f87a983b9c0bda076f0251837640c520029033581be4073e034701a083a7c102a061681cfc3d4c1dce05ed03b78128c1bb2062900148002c14ea03c9039681cc40e5e07410278811d407de03f301cf80fd40ece065907418227c0ec2038701c180da413210475839881cbc07820497014882982013f0003010781b8c0fd6072904a3401ae000e0f530335800640bda06f900df83b9c00b2101501e481d040752062904b8808dc00d604e90107813540a02098f077681d840eb20f308035c001c1ea60ee7000c817b40cd601bf037c81d0400b203a90314825c400ae00a7011b800a4202a000b01b380a2c1a0e04a303b7829d407920731039782d640742080b023a808b4045e009f013f8084400d6006d069f80f6c0c9e0de9073a411d60e62072f068380e84101601ff07a983b9c0e8203a903148002c06ce066b03b780f240e5a046b023a813c407e6039f01fa80eb41baa0767032c809fc1d06089f03b080e1a000f1015000c829d40e5a0731039781ccc0dca000706c4819bc0be2027d00df81be40962066501078000c0e5209808258c405400320a750003819bc0be206f9037281cb40e66072f039883624037e027d025c801640e8203a90316800a4108a020f025740ea606360bd480fac0d9c05160a750337817c40df206e5039681ccc0e5e073106c4806fc04fa04b902778320409d20b7501d481f1c095e0aa1045381a24125204f300c6c047c1a4d0007880a81b9400b2076f000c829d40792073103978128c09620e3906ec807d40bde0cb103158002c005201c506f78012c046e00a700cf80074000e000303318341c06ce0b5901d08202c031a082d023a8234e07ce088a8452c01bc013d047586838128c0792072d039881cbc08d60221024b811d414c20ac5067c81e7606ea048d835782482031b0019080a829d40dca005903b7812c41c7201f502f7832c409460dd90315800a4001601c506f78067c0096001d00018198c095e073103978341c000e03c901b382d640742080b011b81cb4106e018d01d48084408ba022f02358088409e2079d01f980e7c075a048d041f8196c146e089f074e82d5a113f0509008082c520f3b03c9039881cbc0e660497023a82ff406e60ac48278c128c0e62072f062582bfc192d04af83ce82112038b0cb102f781b9414ea03c9039681d0418de01c5073e83f2410b6066303288196c041e000300b581aac003a014b07838246203eb005903b78128c09620dd9000c838e4202a06e5053a809f409e204af028883a841baa01f5049f82064041e09810771808dc00820df10011837ec1d1a0c58840cc1b940a2204a3053a8323c0c4a04b904b883a6c188a08d28288c29d4053a081902f5412be09e2027d002c81dbc094604b106ec800641c7210150372829d40e5a0731039781d0405160511028a8083c00060981011a808dc049a001d00c980a7402d60845002081a34095e093a8288c0d9c051600590683813c404fa076f0251812c41bb20019071c840540dca0a7501e481cc40e5e0b5901d08202c112e0dd502888312c14c20cf901f983fd40eaa075303a58325c174e0dc0844bc093c040e022b03cec08440f370b0d069f414460ede0e3906ea807dc1d4e0e908278c09f400b2076f0251812c41bb20019071c840540dca0a7501e481d0418de01c100db806c4037e0fc9042d816d40b9205e502f480a740bc205e7027683a3c0bd6020f0001805ac003a014b00ce807f4046a014900c98066c1c9a0c4d028883f8209db06e503b780f240e62072f03a08341c0516036705e381d540ec20793067c83a0c0ece03a105ac8000c02d6089e8258c01640946101503728006414ea04ef027b80a04096205ef065881bdc09e20e5f025c83a6c16ea0c450796813b41d0202370206822b40f36079d044b8181209e30cb10273813bc0dca03c903a083f2410b608a503288196c0cc606ab0001805ac0326019d053f800740c0a000b0465818aa09630281080a8016409de04a30372800640e5a0731039781bec096204f1049e826041826023701268093c1d360c4504538375409e60c9706ab811a40bce0bd904b883c2a127b1015002c812c409e206fb01408128c0dca0019053a817ac191e0ebb025c83a6c188a08cb075083ab41baa08d3811b8213c192d08cb83b780c6c1a1d04f1837d80a0409ee04e7025181dbc07920731039781d041a0e028b01b3813a41a320b5903e38375405b20c4b01c3829840eaa0cf88258c1bec05021015002c8139c09de04a3037281dbc00320a7501e481d0409e201b700d8806fc1f92085b02da8172419e605e502f48179c114a05eb02588083c000605e107ef80c6c067e075503b0833f406c508a582738128c07920731039781d041a0e028b01b382f1c09d20b59044681d54074203b301d6833e41cfd0059880a8006414ea03c9039681cc40e5e073303a082b5c00b20d890337817c40c7a01bf0371809fc184a0c27030381d14113a066d03b881e4c15ee100701f180fa41149) (ReplayFast.packedGroup 2 0xa5507e480e0c10b6063506478192c0caa073901b481cfc06e60281037381aac17fa04b1034a820e409ab0d2f02ff412c6191e049f03ca81cb40e5e073303a0817ac0f9e0783055181c041c260eff01a6c312c08ae034d04c28303c10c60d38823ac10240f2a03c903a081b9400b20e1f01ef81b0c0f060a7501f082f241f92085b031a8323c0bfe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x85b07ef81ce406d2073f01b98179c0f9e0bfd03c18286c154604bb015483bfc003104e983a082f240a020e1a823ac001c0812049f03ca80f240e660741023a8386c1792) (ReplayFast.packedGroup 0 0xcc127c0f2a03c9039681cbc0e660741013e806f4037e0521052a83f240706))))
def a3 : List (Nat × Nat) := [(3,0xfd07c03c01ae0c904c82140fc07902c0140070035), (12,0xff07e83c41d00d706a032413208503f01e40e807103481840b00550280080032014), (44,0xff07e83c41ae0c904c82140fc07903881a40a8019), (53,0x7e83cc1ae0d5064826410a054), (79,0x7c03c01c00a803c81a00b005502080e006a0300148064010007), (169,0xa483500e805c02c0154088014), (198,0xfe076037019208503f01b40ba00d), (226,0xf006b832415009904281e40e006903081600700350180098032016), (250,0x7f03f41f00f006c03541920c1054026410a07e03c81840b005002080e006a019), (349,0x14906a01d00b805802a8134092014), (422,0x10007f83f41f40f107703a01cc0d706803381600af053828813208c045021810a07e), (463,0x6002000a004f02681040700350168080010007), (468,0x35c1aa0c105b8264110085), (495,0x1fe0fd07883a01ae0c906002c013208503c81c00c205402800e006a019), (496,0x3fc1fa0f1064830015008503c81a40c205802480d4060008), (570,0xff07e83e01ae0c9060026410a07e03c81a40c205802a0140070035), (582,0x94823c10c0460130058010007), (599,0x2c00fd07c03541920a804c821410007903401840b005402800e006a0300148098040008), (600,0xff07e83e81e20e8073035c1a80ce064829013208c04281f80a8028), (618,0xd406002b0100054028013408203801a808001c008), (628,0xfd07c03c41d00d5064826410a07e03c81600aa035), (630,0xff07e83a01ae0d5064830413208504001840b0050026812008003801a806402c008), (648,0x1f00d405b02a010a08003c81a00b003801a80a0040019), (973,0x16007e83d01aa0c904c821410006102c01500a0020), (974,0x2520d7064831c11e0860130058010007), (1036,0x3fc1fa0f8077035c1a80c105b02a013208504001f80f206803081600a805001c00d4060019), (1099,0x17107e83e01aa0c904c821410007903401840b005402800e006a020), (1103,0x1de0ce064826410c05e028013c09202600c8058010007), (1106,0x26c0b603b01d407003701a809802c015), (1125,0x1fe0fd06082dc15a099), (1129,0x16007f837c1ae06102e01600a0020)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe1f03728127c0792073303a080f7c0eba075303c1829d402660bc9014580d9c13b604d301c482d64095a03a101d680ecc076a02c505ef811740646095d06ff836e20267063502f5817fc023b028106124016600320007024f81e540e66027d002c8386c1e06011d02038317c0896015b031a8323c0bd606e7034a8308c188a049b02348213c046e0eac808ec127c0f2a03c9039681ccc0e820bc9052a83f240706085b031a8323c0e720369039f82a7c0c96037301ba81b9c0df606ab05fe812c40d2a0c4302ff81dfc083602ed019a8115c01ce0433009f8080c11b601fb0060c047402650059813e80064000e049f03ca81ccc0a1600590060813d41182030f062f8112c02b6081901a5c1be40bd5030f853a8142c0f2a03c9039681d0417920a5501c18216c191e05eb031282a7c06ea06f90185c002c0052022984b88065e0d5609208060c001c00b20a75028581b9404fa0019024f81e540e6600c1062f8112c02b6063502f581bec09c60c2302348311a02b703c903a080a2c06ce038705ac80eb40766049a8060c001c00b20a75028581b9404fa0019024f81e540792072f039981d0417920a5501c1818d4191e05eb039c80da40e7e0373037d8138c09720c2505fe811a4188a05ff024b82b040936077f03de80d2c099e0b62802cc142c0e820407026582f24069a0c8e800cc001c093e0795039981d04081200c1077281e140dca00590107813a400060019070f82814162207db06108049c08620a75056e8042c025a01c300dc8141c036601090630816d40b920cf302f2817a40bba06ab00a1404b60e66078503ca81f84192207db021883b24140a049f039681cc40e5e0741052a83b440e72049705df80fcc1081010b80858295a00b3078502048127c0f2a0733002c8387c162207db0610810c400d606130647817fc0c9606e9035481a4c0d4a0825009382eb40bd5012783c281e540fb6076f024f81d04126e032106868255c193e04c3076840306000e0409024f81e5407920681039981d0408ea04e9025d8386c14aa0fc901c18216c0e72036901b581cfc06e6037505fe80304024e0e09070f82f9408c6015b00ac81b040eba07db03f082b540862041d0096818bc0b7a05d105a18178c0bee06310319838b40d2a01bb00da8050a025b0715052a80dac1f92072d039881cbc0d0202810096833cc17b201bb00da805ac18920c7705ba817f40be601ab03568368202b3071503a0829540e7a03c901c183c44056a02af01da80c8c061e030b022c4050e02d606a5038a8249c11aa092b058c829e41752019700e480564074e0a4e8096c118c0e2a02810373804b40d2a06f700a1817ec118a001f00788069c008e0c45001382b040c1d015b83ca81d0414aa036901e480e0c06e60733024f8382417ca046305fe81ce40e7a085b03b880f9c1cf60db5078880abc093607630191838ac061e044502ad812220287016b037b806d40d2a06e70140819fc0cf60715010783f7c032601a700d6809340356019f04628039c14f2023102fe801cc02b603a7035582ea4008e0143001480896045202248096c1b9c0502067d033f8083c0bce05dd00b5823140d4a012d01208049402420231039081c5c0e320acc8093c127c0e5e0733013e807cc037e05e302f381b9c02d60fab02ee81dfc083607bd022b821f405da0431005e82d8c01ce054b03fc40306000e040903ca81d0409760e1b052a80da40e6603c901c180dcc17fa0375039f80dac0e72073d042d83f2408ea04e901078127c0e5a0731039781a040f0600c105a182f64050206e700b58111c1c3e0a8d03f08308408660d0d020e81c540ec6077107ef8064c0d8a01a700d680934035201ab0462829e40462012704b5817e40b96015b01d381c3c1711044780b581b9c0502078301ba80dcc0812072d039981d0403e601ed00db806c4037e0fab03e782a8c088e0c4505ba81ff40a5e0eb28223c05ac0dce0281010781a04034e01ad01268298c01ce0a790118835fc017a072706258111c08620d61069a403060f06074103ca810240792038301ba8295406d60739042d83f24093e073301a6806fc0d2a003f041c800f4152208530686810740ec60771006081b04102900c1820481e54037e0c21038a8214c083a0a910218810cc093e0839014081b9c0182064902fd8183c0d5608c506958069c019e0ecc8060c1b9c050201b500dd819f40cfe0679033d8083c02d60fdf06248064c000a05fd02f9806ac0d56012f069583684175206d50060821a2069b078303ca81d0414aa0369039980f240706037305fe81cfc0e72085b024f81cb40e5e0e1303e7810c4069904bb80038102408ea04e901078127c0f2a03c9039681cc40e5e0681039981d040dca0003025d813cc16860cf301408070c0dee0a5507e480e0c06d2036b05ec80dcc02d60fdf05fe81b4209e70007023a8102409d204bb053a81e54041e0003000c8387c0dca03c903a0813cc0bc605f700e18399c14aa0fc9042d80dac0c62063300b581a940d560927040e413ce000e04750204813a409760a7503ca8083c00060019070f81b94093e03c9039981d04050204f300e181bdc14aa0fc901c180da406d6037305fe820b40bf6016b036883f7a105b08c50077803c4003a068d058d413ce05020a750372810240bba08c50379803bc1a62001d07e481a1c09e30d2f02f3412ee041e0003000c81b940812049f03ca81cb40e62072f034081d040f060a8d05888343409e204bb05a182f6405020fde825dc1e5408120783024f8083c0006001905468343409e207e1020e82c441c3e06e503a081a4c097604c3001f812fc14aa036b0279820560bee0e2d031881c360d4a016b058c413ce000606e50107810240f2a0281073183f7c185104f183a08141c0ee2096d052a412ee0e66020f0001800640812079503c1830840e2a0a8d0218810ac08660ec903f08127c16220e1f037280f240e820693070981cfc150a01b900858141c0a1a01b300848339405020fdf052f834cc0bf500198372810240031) (ReplayFast.packedGroup 2 0x49f03ca81ccc0c6a0c8f02f5804cc050206f7061181dfc083604e30766821841a7a035101a9810cc0c2603a78013834aa02b7040303998317c093e079500358300c02b5030f83728127c0f2a0733070f80c3c0ede07850502804b4024e0b1103ed81f84184204e706ba810c41a8e006b046082b740bd60613032a8192c0c4a06a5063340c3e0f2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4b9076680cfc1da903df80038006400b2030f020181ccc18be040701ff8127c0f2a03df00358056c181e0c0302868134c08aa0e2f03bf8276c1db605e281efc29d40dca) (ReplayFast.packedGroup 0 0x88b03df03c2829d40dca049f039980a041c66))))
def a4 : List (Nat × Nat) := [(12,0x3fc1fa0f806b832413208503f01e40d206102c0140070035), (44,0x7f83f41f00d7064826410a07e03c81c40c205802a0140070035), (96,0x29c0ce03701b40a004f026811801c00d), (133,0x74035c1a00c904402140d2045), (142,0x6002a00f2068030810407003501680a4040008), (147,0xff07e83c41d00d7064830415209904281f80e0019), (150,0x7f83f41e20e806b832418209904281f80e0048), (153,0x6a03001580a803c81a00c205401c00d4040008), (161,0xf3070035c1a80ce06601980c806102c01540a004f026811808804201a80c005a022010004801c008), (172,0xfa07c03d81e60e806b83401920c0054028013208502400e006a018), (173,0x7f83f41e20e906b835419209904281f80a8048), (203,0x94821809e0460130058010007), (274,0xa983d80fc07703901980ac036), (276,0xa804301a009e04601c00dc0600290130058010007), (389,0x5402180d004f02300e006e0300148064010007), (391,0x3fc1fa0f807883a01ae0c904c82140fc07903801a00c205402800e006a019), (421,0xd405401c40a8031), (422,0xff07e83c41d00d706482a413208503f0120050007), (467,0xc005701e40dc06102080f807003001780a401c007), (495,0xff07e83e01ae0c9060026410a07e03c81840b005402800e006a019), (546,0x1fe0fd07c03c41d20d706a032415009904281f80f207003401840b0054028012008203801a80a4032007), (632,0xcc06002a010005002080e006a02d014008001c008), (902,0x6601b00c20550280134088030016808001c008), (1046,0x1800a8040016008203801a80b405202000c8050010007)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ed022e8185c1a7e002701ed82c5c0c9d001980038127c0f2a068103998006400b2020f01878044407fe0407062f8100c009e0e1b07818022c168605e3073380e34071e0237009d8036410f20ae3011781b040d7206b3037081b6c04f6019100c7813dc1b86048e827bc1e540792072d039781d04089204330218810bc0c66012f01ba80e1c0e7a0739015a81d8c052202848247c0e340f2a05e307338127c0792074106258126c07de03f301f88123c08aa0779027b81f44050e0cdc827bc1a04168605e303058009c1896069501e481cb40e82061d0570821940f0e0dbd04f3833c2091f063302f1817dc003e0057009d804a4071a068105a181a540ba205bd02d3818bc0f2a0733020e8303c0832082f05e581c540c620c53037f838940246036b008981c8c070e086901ba81c6c025d038f82f181a54115a0ced02fb83714148e060a806cc08dc033e006305718234c092e049b0560810cc0c1609fb006c80d4c0c39038d83ca805ac1e6a0161820c818c201170403062f8101c093e028104a381b9c071e0241012681af401d203df0625811241d99004f80038044408060733062f8101c061e0059000c8127c0f2a03c901c681dbc0f0a04ad027b8230419160e830223810cc08860c030218810bc009e032b076b80d72009f076f053a8000c0dca020f056e8013c1b820c590025808dc00c6008d013d80074131e029700b080144003e0e3f01ae81224091e006183d980f1200a305f502f9817f4004a009904234013e15ba0a7500018083c19e605e902ee8177c053a05e1035580074005e006100458249400ba004f00288266a09ef06e5024f813bc09ee028104a380934188a0cf7028fc110c0935038d853a8000c0dca020f024f81e540d02073301c782d0c0bc60e6701c6817dc0efe0861056f812b40866043103198182c0f9a004b009d8018c003a09fb00058334c0c3a03f5067540e360bc6068105a1829d4000606e5024f81e54115a004b011b8067c003a0ae3034681a1c00160b170412818740c6206a701b2810641d8e0c4101c683cd419ba03d50279c222c092d038f824f81e5405020947012080934118a038f03bf8106c1d9a03df061c803a2071f0281024f80e3c0bba0469025681de418b1011181878016400320007024f81e540792073303a0838241c3e0111070d83c0c14aa0fc901c181ce406d2037305f282ff408c6038f0318805ac09e605198360805640f060d290546413ce0e820fc9031881e541c3e05f7035280f2410b60633034082d0c0d5604f302f18399c0d2a05138412822b209e706a503ca81d0414aa036b07e481e0c069a07e1037881a54083a0b1881c7c0a04128e06e7012080934118a0c45024b82b0407be05f30376803a202230007002c813a4061e0795070f80064093e072d039881cbc0dca0003008881dbc0f0a0a0500968049c162207db027381a6c086208c101c7837040096014d000e80e4c0c42000b05ec40e4e041e016b059140e3e15ba069b0396833cc0bce05e902ee8177c053a05e10352804040d56002f049840446000606e503ca8387c093e0e0901e481cbc0d020741027982d0c0bee06930289814640bc608ad0025805340222001d05a481a3c0c620bc301b2810640e8e0ec701c782a9c141e04ff01c982fa20a330795070f817dc093e0783054682c440fc20e2d0664810c40c62041d0305805ac0d4a06e9058c4144e0d020b43034981b94041e0795052a83f2410b6036b0318818cc02d606a503558267c02aa0249049380484130206c30606413ce0dca079503a080a04128e0241012480934118a04f302838304c0a1b0c2906b2413ce041e0a5507e480dac0bf603bf80b58267a061f0059010780064000e049f034081ccc04fa022b0120808dc061e0f0301df8101c18be044b062581364168605e3067681be40c16097101a88187209b306e7037d803a407bf035306bf40efe061e0f03070d8006400b2020f013e808ac046e0007024f81e5407920681039981d0414aa0fc901c181cf40e720369039f80dcc17fa03df01df82d0c0bc60ced034a83b8c1b8a060b025dc17dc0862080e81dfc3c0c041e027d0115809340482049f03a081b9c0df600e9007383114118a00bd0258817ec182607fd02b080efc092d04b183bf8237207bf030f070d8001c0f2a0741052a81cfc06d6073907e483c0c003200590107809f40456024f01228127c0e5e0681039981e0c07be0b4307e7818c4069a09cb02fb8106c0f7a087d022b814c408b3043105b140f7e061e0e1b000381e540e820a5501b481ccc0792038301b982ff41e060019002c8083c04fa022b012680904093e06e7037d803a4188a03df029981116194a0c4a81efc1e0c0f2a0741052a80da40e6603c901c180dcc17fa073f07e4809f4093e072d039881cbc069a07cf055182f641afe0c130625814bc1dfd030f800c80164041e027d0115809340492023500038127c0e6606e50290813640a32000306228064c02d6030f02268317c0896040304da8126c08c604608187c14640a16051f03ca80f240e5a0731039781d0414aa0fc901b582f64028e0693028980074052e000b01e2811a40c410059800c8001c093e0795039980164061e0e1b078180f7c080e015b02f5818d4191e0695014081b9c0dee0133061181dfc083608610766834f40866043103098009c019e0d2a81efc1e540792072d039981d041c3e0bc9052a83f240706085b02ff818d4191e073901b481cfc153e064b01b981bcc050206e7035582ff418860695025840c3e00b20019000381e540e66030f02038317c08060a7501ef81dbc0f0a04ad02228139c1d0604590223801ac1805044583998001c0f2a0059000c80c3c080603df03c2812b4080e0a75062f8056c088a04588256c127c08c60c91023ac300c08a9045983b781e141d0608c102f58127c088e04330218810bc1c520347024b80d7407e60e928223c1e14093e073306258115409360341074f834ec07de0c8d06e541116000e0019002c80c3c080e015b02f581114191d) (ReplayFast.packedGroup 3 0xc8c0b041c250059800c8001c171a0639002781e541cf20ee701e481cb40e82027f002c8386c14aa0fc901c18216c0e7a0739039f8193c06ea065903558022c037e0695043c80904031e06c1078880ad40c520297001482472031f063906218180c022300e7006cc02f40961008b85c683b9c069a05ec802cc2e340c720795073c83b9c093e03c9039781ccc0e82050b034981b8c14aa0fc9042d81ce40e7e064f032c81aac1886060303bf8106c0f7a087d022b8133c08b1004f800c8001c171a0795073c83b9c093e03c9039681cc40e5e073303a0819841792028b01b382f7400d60e1b034d80e240cb2050b037180dcc06ea06ab07048387c18420dcf05f28180c0ef2))
def a5 : List (Nat × Nat) := [(12,0x1fe0fd07c035c19209904281f80f206102c0140070035), (39,0x7f83f41f00e806b832413208503f01e40b00540280104070035), (40,0x4b819c0b605702b00ee06e01800b0052017), (44,0x7f83f41f00e806b832418009904281f80f207102c0140070035), (48,0x7b03d41e60de06c035c12c056), (69,0x7f83f41e20e806b832413208503f0180090028), (108,0xfd07882b414808c02080f406a02c), (136,0x2800fd078830015a0a4046020008203801a80c0058020), (176,0x1fa0f10768300098040), (199,0x14007e83c41c00c005202301000600280134070035018008001c008), (200,0x1d00e605802b815208804280a004a007), (454,0xfd078832418008503081740aa040), (455,0x2500ff07e83c41a00c005401e40e006802000e006a007), (457,0x15406a01e40c2055026812406a019), (479,0x2a80d403c81d00c2055026811006a019), (495,0x7f82fc08203f), (546,0x2000ff07d03c41c80de06b82f814407e), (547,0x1fe0fd07d03d81e20ee06b83401820ba04c82140fc070), (570,0x2000ff07903c41d80e406802c0144070), (598,0x1fe0fd07b83c41c80d706802c0144070), (600,0x3f41e20bc056829011802c), (605,0x4001fe0fd07883a01a00c005802bc08002c), (620,0x14007f830017e0800388184082038), (633,0x2c010007f83e81ec0e006b82f80fc06102e01600a0020), (646,0x16007e83c41920ac04281e40c2058028013008202c), (649,0x5401a00a003801a80c005a0290100038018008), (652,0x8003fc1fa0fa07c03d81e60f1074035c1a00c9060026411808804281f80e004801c00d4042018), (655,0x10007f83e81ec0f107683a41bc07e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b024b822b40d4a0ee30094830340241049783c2829440c0d012b832981e14094e0a91041c8299c0f76060705b5810740d4a02ff009080d740256048f81978325209170785025381e540792073303a0819941792036700358386c0a160389076f81142088f0785025381dbc0f2a032104158255c088e04490235c130c1c35044981e481cc40e5e073303a08295410b60739039f82efc0f8602fb817d83232007b032103c281e540e5a073303a082a440386003d052a82f5c150e0eb08223c0c840f0a076f01e481d04193e1017046681da405f60b7101aa40fce000a072d039981cbc0e62001906c48001c0f2a03c903a080a040dce0d1d0187817c40d2a03c305e7829541f92085b033280dac0ca6065d00b581aac07e609470207c08dc1a4503f3832981e14094e083903dd8181c083a03f1835282c62078704e7070d40c3e0ede079501e481d040642030f029a81304068f0a55019ac1cf4055d030f819081e140ede079501e481d04143a1017039f83bf409ce0a848185c1dbc0e820bc90273821b2000b072d039981cbc0e62001906c48001c0c7a02810373800140812040702f881a540dee0c2306128181c0e8a01ef04a380904046e048f0073407be0e8a06f7039681ccc0e5e073106c481a540502074103328057e1a8a015b84ea8013e1542023704df400160032063d037380a040e5a0733039781cc41b12000703ca80f240e82004f0002817c40d2a06f706b682f3c14aa0fc9042d819940e72073f03298197402d606ab06978181c0efe0a4502588064c066a0b848002c013c0032063d037380a04000e074103c1801540cca000504a3809041ace08c5037b81bb40c0e061b0096c0af40e8a0d7103de4001600320007002a819940f06004f031e81b9c0502079503a08042c000a0a4505a28181c0ca608c5002fc1a9402d60d768002c0064000e005503328083c009e0a8d031e81b9c0502079501e481d0400be0e1b052a83f240706085b039f8194c06e6037500b583f7c16ea000500d3806ac1ace06f7039681ccc0e5e073106c4819740d560783031e823cc16ce067702e3816cc122a05db03238384c15460439031682ac401170d5300974017e0cca020f031e81b9c0502072d039981cbc0e620d8903a081a4c00060d6b07ef8122a00ab063d037380a040e820bc901458270c1c36069b0303835ac1f8608c48027c00640c7a06e7014081cb40e66072f039883624000e079503a081bec009e05f100df81a54184a0d6d030382f3c14aa0fc903a2819940e7e065304a38388c0962024102af8039a009f0019031e81bec0dce0281000381e540e820d67002f8069c0482066504a3806f41f921001032981dc4009b016b00c940066000e079503998127c00320b8d0773801340ede0f0303c28013c081203ff02038317c080605ed002a8134c095a020f00018022c1d060e6d02238377c08660063004683bdc1cd60127871f80266003e06028045c083c171a05ed026881bdc02be06030034c02dc16ed005585c68101c0bda0733062f810240ede0ee7024f8112c09ea050b037c8312c1bbe015b01a380d04046e0063030b8260403de09fa8027c1e14171a0ee703ca81cb40e66004f0502804b4024e0c21032c8139c0bda0dbb003581982009f0b8d077381a4c0f0a079501e481cb40e8204f50285823040706085b0045818a406ea065900df8132c1cda030a8026c0064000e0b8d07738127c0f2a0733031c8013c081203ff02038317c080605ed037b81a54061e0069070d8056c041e015f0301802dc1dc608ad000f8026401c60237002b8018c0d8206b9035981b7c045e0c65002a831cc083a004d0219810c41b7d004d82358018c00ae0b8d030183b9c0bda0695031c81bdc0e6205c30397816bc122a064302eb81e540792072d039981d040936045501f780fc40ef2061700138016c1c9e004d038d83f9411ee031901b280e1c06ea03b9049080ad4050e0dbc818cc19640c9e0bfb00e98103c121d015f85c6817b40dee0ee7024f81cb40e62072f039981dfc083608610256810cc0862061703e6822dc046e00630738827ec1cde03df03148125c052608d9065380fcc0622031905978320a01330b8d07738101c0bda0695020180ffc0812063903ca80f240e5a07330456803c4046e013b003182eac045e03df02358312c092e044902198110c18060431021780fd41cde0617032c8334c13ba06290356822dc12420293018880dd402be008783da80f0a00d30007000c8013c061e0b8d07738101c0bda0695031c81bdc08060733062f81024093e079503718134c00060069030181dfc15be086102568196408660431030b81f340096013b00318007413f60cd301ef8330200d300030107818e40dc605ed037b802dc13ae001f05b0803c400960237004682eac003a098f004380f7c052e00990235801a40c520315818c80c5209a70b8d0203817b4080603ff024f81e540e66066100ad801ac09a60c030607811540efe04cf876d8276a061f0b8d07738101c0bda0695031c81bdc0e660c5f02048127c04fe044b062580f7c061e0e1b00ad8083c10f20ee30120808dc0c06085f03a28123e137e00d880adc2e3402b60660822cc3b9c0bda0695031c81bdc0e820c2500748180c01e2024103a2826fc128e00588187c3b9c0bda0695031c81bdc0e8206e30612803a40c0600f1012081d14137e0981002cc27540cc1004f800c8001c171a063907738127c0f2a03c9039981d041cf2004f002c838241c3e0603013d8386c14aa0fc901c18216c0116073d039c80da40c9e0373032c81a54003e0bfd05f281aac08c6051903528387c093e092d046d8231c1756041d01ef81144092e075d0595409ee171a0795070f8180c016e020f073c80f240e8200030371806440bda001f013d8134c03860b60813dc17b41dce069307e48216c0c9e0659035281aac124a09c7058b406460dc60ee7034981e541c3e0603005b839e4093e0783054682c44181607e10215810c40c9e0659020e81a940d56092d046381f540321) (ReplayFast.packedGroup 3 0x917006b05ac818b417ca0c0f0014835a409160e1b02858002c08aa0425021382d940cba0b2506e04122e0e5a0733039781cc41b1205f1001481a540ede079501e481d0412b20387032e80dd4076a06ab015a81b9400160c9d04908111e193606068140c1cb40e66072f0398836240be206950140834741a46023700cf835ba07e70007000281e14094e072d039981cbc0e62001906c481e5407e6044702f881a54091604e902688386c0a1601c3022882c4408360653030380e4c029a08ac8268c001c0032000502458083c0e5a0733039781cc41b1203f30223817c40d2a078503b781e5407920741052a83f240706085b039c80dac0e7e065301b982efc02d6))
def a6 : List (Nat × Nat) := [(2,0x1fa0f806b832418009904281f80f206102c0140070035), (12,0xff07e83e01ae0c904c82140fc07902c0140070035), (30,0xfd07883a01ae0c906082fc15209904281e40d2029), (38,0x16007002000c205802a814009a020), (39,0x3e01ea0ad0528214100079034016008203801a80c0052008), (42,0x1fc0fd07c03c41d00d5064830015209904281f80f206102c0140070035), (44,0xe0064829013208c04402140c0054), (47,0xa083f41e20e806602c010007003081600aa050026811005a020), (52,0x2d0150074034015408203501800b4052019), (67,0x7b03cc1b00d706302cc12c056), (69,0x1bb8afa14e06702880dc061028013c08c04201d008803800e), (76,0x1c00ac03000d4052025), (147,0x9a03f41c00c105e82b00e806001c00d4052014), (149,0x3f81fa0f1073034019c0cc060828011e07e03c81a40b8050022010006a029), (150,0x7e83c41920b005782b415208804281c0058028), (173,0x3e01ea0d506482b413208c0440214100079034016008203801a80c0052008), (175,0x5801fa0f806a832415a099046022010a08003c81a00c205802a014008203801a80c0052008), (200,0x3fc1fa0f107403801920a904402140e0060028010406a019), (247,0x5801fc0fd07c032415a09904281f80f206803081600a805002080e006a029), (317,0x1fe0fd07883a01ae0c904c82140f207003001600aa05002080e006a019), (320,0x1fc0fd07c03c41920c1054026410a07e03c81a00c20580280104070035), (381,0xce05f829c11e085), (389,0x1e20e806c03541920c105c026410a041), (391,0x1e20e806b83241820a904c8214082007), (394,0x7b02f816e0b5059026412c036), (396,0x70307d03b81d80e607203801b40ce06602a811406d03501980c002d), (410,0x6c03141700a004c822010a018), (419,0x7403601ae0d006482e01400990440214090018), (481,0x3f41f00c906082640fc07902c0124082035), (504,0x3300d805c0280134088030016808001c008), (505,0x1fa0f8074035c19209904281f80f206102c0140070035), (519,0x17907f03f41e20c105402140fc06801c00d4060008), (547,0x4a01fc0fd078830415008503f01a007003501600a404c008), (548,0x3a01ae0d0064830417e0b0054826410a048), (556,0x7c03801920c0054026410a08003c81a00c005801f00e006a020), (565,0x3f41f00c905482640fc07902c012406a029), (581,0x8003f81fa0f807883981c80d806b83541a00c9062030416c0b0054028814009904a021810a07e03c81a00c205802a014008003801a80a4010007), (583,0x2580fd06082f415806c02680d405a029), (587,0x7f03f41e20c105202300fc02c), (615,0x7483541920b405882b01500a204c821406a029)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27901e481b9c069a009581078038c188a0519004a806520a33027901328096c09fb0e2105314104e161e0f7500c94038e04f200e281a6c1b9c15a60005013c8104c0cc604fd02c0806f4069904fd820981b9c15a60005013c80f240e82085b032a805ec09fa0f39058783114012b0b9303b881e4c012904fd82098198c000a03c903a08216c0caa01d9064781aac02f60fc90569809e4037e01b700d88134c14aa03830085825f40e72073f01b980dd41fb2012f027bc06ac172504d3837380f240e820793000b82c3c0c4a044180d3829ba08270019000280f240e62072f03998104c1962019700de83fea0827036701e480a2c16b2074104e181b9c00320005013c81cc40e5e073302208295417ba0389034b80dcc076a02b503ab82754057e041301b3815d41fe10441814581d04138606e7000c8001404f2075f03c781e441fee06970209c104c037a01968209c19440cb6039f03024006615a60005013c81b8c0032040b020983d4c0cd604e503308251c0482024f0048803a2082706e30569809e40e82052307dc83fb407eb019701a6c3ce405ef01950131c0984043f025b05194065e15a6027907e181f1c14c600918131807da00330005028782b4c04f203c903a08216c0032020f004883d4c02de0659033580536045600e58127826820123020f028781d041f920ad3013c81cb40e62072f02918024417b2016b05ba8038e034e024d05d18298a0123052300018083c0a3603c9028781d0410b60fc9026681b8c04f20091052a80e0c06d604fd040b805ac0ca206490052c05ec161e06ab0049c07640ff500918398819ec0e5e0679048a81a4c0006020f037182b4c04f203c9039981d04002e0fd50003818840c46016b00bd82c3c0d5601d9040b806ac1625008d808c804c2003306e30002809e400320f5300b7801be09ca0660800cc0014099a050f037182b4c04f203c903a08006419620c8f014582f1c138600170037801c614de0c1a8037c00140a4602790120802441f85001981e481d0410b60fc90371809e40e5a0693000483e24002e0a5505e382a7c0c96039f02ff4005e0ebe0761080b400260d2606e3013c81d04000e0621031181aac1a5e06250520817d2000f06930371809e4043600c900058298c01de00f90120800740142006f05cc40016079207410002802ac015e00a90003818f412a2062c8003c0014015e0e1b0054802ac015a00b101e481a040e82000902f182d0c000e040701a640026015200af0055802b41c22097e8003c0f240e8205e3030e818ec0f960b870149811a40d82075d03af818e405660ae5043d81cec0e7a028b02008102c155a02e304ac80e1c0c6a060b0166818cc06ea0c7500ef832a4169e020701a980fd403260ac700b583cd4088204130318400160792072d039881cbc0e660741000381e5400320d890002819b40ee204a505798369c07f609ad04f080fa40cca03d5032e8083c0ca606ab003881e14107e00090645828c413de095301908186c050a062d06e9817c4004e0bbf017b81a540e72001f058d832740702023700468065c0812022f000b8024a0013072f03988001c00320005033681294079209ad03ca82bcc07d20071041f81cb40e660d8903b8827840cba06ab01fd80f540ca60da703328083c07b203eb03a0834740786021f0004817c40812014b034a813241a460951015a808dc0c5a03b9043c800a4070e00e5039c81cfc193a04d08038c1cb40e66072f0398800641b1200050003819b4094a03c903b8827840cba06ab03ca80fec07aa065306d381994041e03d9057980fac07d209ad03a0818f4043e0dd302f881a540dee000902048052c099202af015a81f4406460e2b014b80ee40c5a030d01c3800a4171e073901b582114029a00a7026880514193a007100718029209a304b10303413260be206f7039681ccc0e5e073106c481a54051a0289013f8122e016e0820813fc1cec0e6a073103978181c042b0b2f02584052e0dee0695000181b8c0296068f0348800740097004b05454052e0006069503558083c0272001d034682a2c029a013b010a820920273020f009c8052c124a0215809a80464133d0009800c8087c0be206f7039681ccc0e5e073106c481a54000e000506e9819b4094a03c903b8827840cba06ab03ca80fec07aa065306d381994041e03d9057980fac07d20b2904d6823cc16ce067702e3816cc122a05db03a08085414aa0383000181b8c06d6037504cf8052c02ae0927000e804d40d46000905c54087e0032000503368001c094a03c903ca81dc407f603d503298369c0cca020f04f08197407b20af301f581cb40e66072f0398836240e82040703c1808540d26000303718087c07e6099f00948052c02ae0249031680074128e101705cd809fc099207da81f9c0dac01f60a84810fc1b8c0cca0003039681ccc0e5e073106c481a4c0f0604070107819740f2a03c903a08042c133e012900a58055c0c5a001d080b82e6c09920a90810ac386c201d0129810781a4c0006099f03718002c016b014b000e4001600320007000280fcc0812040701408122c041e0447070d81cb40e66072f0398800641b12000701f98101c0be203c9000281d040812028102458083c088e09510316800a41916069503c281dbc0bb605c70323816cc0f2a02f703788007c115a014d011b804a4011a022f010f808540126019701b380d940e72036b032982efc02d606a50357829e4104a012105858316c0db601c900e9821a400cb00650041c02d40105019784ac80e1c0cba037500cb4024e052e0093077580ad205ef0785025381e540c0e074501958106c14a209b701ae80bbc0e7e0769017b825641db10447839681ccc0e5e073106c4817c40d2a06e50001813440c5a0029000580074009609d7022341346191605f103c28129c0ede031b04a98292413c6032f030382b6416ed048b800380064000a03f302048101c0502072d039981cbc0e620d8902f881a54080603ff03c28129c0ede079501e481d040cca028b01b380ea40915) (ReplayFast.packedGroup 3 0x1905698001404f2034d07a9819ac0a66020f02ad81974037a067b84a38093c0f820965033cc37540cb206170336c1d341cb5065d83988170c0e5e05af048a8190c0bae0ee7047a809e40792073303a08216c07020383032c81cf406ea06ab00ec817c40c520b8302ba80904048e06d9036f82ac4025e018380c1830220be3029302bdc0c740565057585c18158604820a6e82afc1d040af60bc682adc19ac15a60005013c80f240ebe078f03e5819640c5201d9006482e0c0482024f02a5c217c1bca01f88299c19ac15a6027901e481d040cc2028b01b38270c16b20603005b814bc14aa038900de80ed409ca0531836080ad20a5f066b03c781e4415020659032780b0403b20e7281a6c2b4c000a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x22c81fac2b4c000a027901e481b9c012a06e701a68102c00320ad30002809e407ea077102c082e1c1fee0625010d83d1c045903f5837382b4c04f2074101fa83ee2069b) (ReplayFast.packedGroup 0 0x19f61486))))
def a7 : List (Nat × Nat) := [(2,0x3f41f00d7064826410a07e03c81600a0035), (3,0x1f00c005b01fc0f206102c010407003701a80c0032007), (4,0xf806703301920c005b02a413208503f81e40c205802a014008203801a80c0032007), (11,0x1d00d806b834416e0a904c822010a028), (12,0xff07e83e01e00d7064830015209904281e40b005002080e006a019), (37,0x11907883a419203801800a404c008), (50,0x13405a01d007603801b80d405a024), (55,0x7e83c01c00c906002a413208504001a00c005402800e006a020), (56,0xa0030016c0ac04001fc0e204101c00d4060020), (65,0x13405a01d007603801a80c805a024), (70,0x29c0ce03701780a004f026811401c00d), (72,0x2e00ff07802000fe071034014007e030), (73,0x16106701fc0e205e028013c08c00e), (74,0x7f83f41f00d806b832418009904001fc0f206102c01540a004101c00d4060020), (82,0x70033810007f03881840b00500278118040007), (90,0xaa816007002000c8058028008), (113,0xb083fc1f00c003f81e40e806102c0104070030), (114,0xbc83c00fe07903881a009e030), (148,0x6a01e40b805802a811008203801b80d4032007), (156,0x11906a03380f205e02e01540a004f026811806a030010006401c008), (165,0x3c41d20d406703240f205e02e01600aa050027813408203801a80a4032007), (166,0x7c03c010007f03c81d00e206802c013c070030), (193,0x1bb8afa0a203f817c09e04201d008803c01c), (203,0x7f83f41f00f006a832418009904281fc0f207103401840b00540280104070035), (266,0x1fa0f106d02b414809e049023011402c), (271,0x1fe0f807802000fe07903881b80d005f02c0140070030), (305,0xff07c03c010007f03c81c40d005f02c0140070030), (319,0xfe07e83c41b409e04a82140fc02c), (379,0xb003fc1f00f007002000fe07903881a00c205802800e0060020), (422,0xff07e83e01e00e806b83241800a904c82140f20580280104070035), (505,0xf106c0324152088042815409a045), (506,0xff07e83e01e00d7064830015209904281e40c20580280104070035), (521,0x5801c00ce06602000fe06102c01540a0020), (544,0x16106001fc0e204101c00dc060020), (547,0xfe07e83c41820a804c82140fc07403401840b005502000e006a019), (581,0x5a02a00e806802080e006a03001680a4028008), (612,0x3f81fa0f106d02a013c09904a82140fc0740340104070035), (616,0x7f03f41e20bc05202300fc02c), (617,0x74035c1a80d1064830015209904282000fe07103081600a804f02080e0060028), (635,0xa782000c205e02e01600a0041), (638,0x7c030010007903b01d00c205802080f8070030), (652,0x7f83e018007f03c81d00c205f02c0104070030), (663,0x3c01c00d106483101580a904a021410007f0300140078030), (664,0x36013209604a0220042018), (665,0x3f41e00e8070035c1920c0054826410a07f03c81800a805002080e006a018), (677,0x2e014007e83c01c00c0054821410007103701800a004101f00e006a030), (685,0x7e83e01e00e006b83441920c0054826410a07903a01800b005002080e006a018), (687,0xff07403541a00c904c82140fe055), (688,0x17906001fc0e204101c00dc060020), (698,0x7c03000fe07903a01c40b004101c00dc060020), (701,0x6c02dc15209904b0250110018), (760,0x6c035c16e0a904c8250110018), (814,0x3e01d00e006b83401920c0054826410a07f03c81d00e206002c014009004101c00d4060018), (822,0x3fc1dc0d7067832415e04e), (828,0x2e00ff07803801ae0c904001c40d0060028013806002e), (829,0x1fe0f807803801ae0c904001fc0f207103401800b0055028010406a030), (830,0x3e018008003c81d80d005802080f8078038)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20f040c807040456024d0127816740d7e0b690587820961f9e082183c7818ca1033063b013a80f240e82081903c781e440f6a0633031882b5c0bc6017b00b582894103b020700cc420660c760275040a806f40456024d012783f3c16d2059c840ac1a0416860fc9042d80e0c0c62063301ba805ac02f606ab00ec8203e1eb2012e83dac09d40792074103c781e440c66063100bd805ac0332024d0115808c4037e021b000b818720f0f0005000c818ec04ea068105a180f240e82063501b38025404f601c101f782b5c0bc6042b02878167403fe089704b881b0419aa061c82cec18ec12ca07c106ea8182c0cda06328215c18ec12b20387031980dd4031d03ef831a80a2c000a063b013a80f240e820fad01278225c045a06e5010d817c40c390095831a80d9c0516063b034082d0c0f1e0a81004a818cc15ae05e3034a806fc144a035180118223a04f7063b013a81a0416860731039781ccc0e820bdd05e3818cc037a010100c7c05ec01c701d905a7402560c760635014581d04138605f7037a809d40d020b4303af81e3c0f2206330318805ec0d5601d900e8807e4040a0207009781edc02020ff6800cc00140e62072f0399809e400320795024f8038c171a0ee7004a8063c08120407062f8251c0ff205ed011b81a54171e0a8b05ed822b4008206290016837140c2e06030011811a406a20aaf021881d1409620749024e80fbc165d018f8002809e4003200e3004a8083c171a0ee7024f81e540792073303a0810ac0bda069500c7809ec1c3e0e09030183b8c03860fc9042d80e040706064f032c80da406e606ab05fe82f941a5e0463036080562031f00e3000c82e341dce042b02f681a540f2a0e790002809e4012a020f01e481d040b0a052900df83f240702094704228193c0e7a0739039f809040d12002900c7818a40abb06c103e8410ae01c6001905c681e541cf20005013c80254041e0ee7024f81d040f06055d05468387c0fc20b110215810c40c06041d03278185c016e00cd042f803cc192a0db682aec2e340f2a0585029481972012b0b8d07738127c0f2a03c90399819840516036700358025416b207f902f681464081203ff062f8100c181e0e77060180ecc08aa077903bf8185c1d72054380668230a076703a101b380a2c093e079501e481cc40e5e074102c2816740a520387052680eb4076603b5024e80ad40f0e0ab4828cc1d041792058503da4038e0032049f03ca8001404f203c903738150c0aba020f03fc8038c0a320717062282e4c0ee20eaa83fcc1b0c0dee06ed037981bec0bbe0a4702ee41c5e0dce02790071814640329055d82a181b9c0032049f03ca8001404f203c9038b81dc407ce055d0291816040b3603fd01e9820dc191e05eb034a81b4408120c230099820c4102906d1864781dc407920741078881b440701071782a181b9c00320005013c81ccc0e2e0409062f8100c0ff2080f0647817ac0d2a0c23009982c3c102b077f056f81952101f0005000c8150c0e2e040903998317c080607f901ff81b9c093e0795013c801ac1f860c0f06018231411a20dc5022a41fe60dce049f013c81ccc0df6059d0227811340faa0c8f02f581a541846019300ca816541cca051883eac127c18760c3c838bc150c0dce001903ca8001404f20717070f81ed4191e05eb03d9817fc0d2a077904628184c01e20bac83dac1e540792073303a082f240516036700358143c16b20389061080ed40eba02b4838bc1b9c0f2a027901e481d040b0a085b05e381954191e05eb058781c5c0d2a0c2282a1c00640f2a0005013c80f240e82040703c18150c0f6a07710291816040b360899042d80e040e7a073903fe81f360ec60291076c41ed6041e06e7024f81e5404f207b5070f81f6c16220c0b02188104c0f8701a703ddc231411a205f283dac1b9c04f20585037d83f2410b600e302094150e0f06040703ca80f240e820095064781ed40a86058102cd8226407020383030981cfc06e60db283dac1e0c080e06e703ca81ecc0b0a085b01c1802960caa0375005241ece0dce0e1f0605817fc0caa0727846281c86034e0b0e838bc1e540b0a01ed042d80e0c0caa03750387c05ec0cf306ab02aac1fec161d009583c18101c0f2a073303a082f2400d60585061040066000a0279056980064012a0f530773819ac0bda069500df815540cc2020f043c82114049e0027033c415560032009507a9817b4000a027901e481d040daa06c10371821b419aa032302aa83c320dab066b02f6806fc1dce069503988170c0e5e05af048a82b4c0e660741037e830940d8b00410351c180c07eb002300cbc1d1413a9009585698001404f203c90373802540dce001905698001404f203c901fa838ec032e077101f381e4c094203fd01e9820dc0cc60c8f02f581a54184606a305c94065e0dce0ad3013c8065c0cc60c8f02f581a540d890197836a8065c196206ff834a817ba0dab06e70569809e40e62072f03a083f0c032e08c502d8817140bb2064502f783c64122903f5800c800140792074101fa81dc40f26055d02918160410fe0f11052a8323c0da30f2f031280c8c0e7a0291065140fd60dce001905698001404f203f503318323c0bd6069500df81b16184601950351c09840a320de300fb40fd607ea06e7000c82b4c000a0279039881cbc0e82067b063783f0c032e08c502d8817140bb206450658817bc122a0697078c419ee07920731039781ccc0e820bc70602833541e0903f583738006415a60005013c80f240e820a75028783f2410b603f5033d817ac0caa01bf061182c3a0cf7000505698006414ea0741028783f240792085b01fa81b9c04f2036701a68065a07eb06e7013c81cc40e5e073302d8817140bb206450541832c40cb60651048a819dc161e01a7028b822f401c5034d80df833cc0bd2017b035580764161e01ab05dc4006615a60005013c80064069a040b01fa83d4c0cd6069b033d819820cf307c1033c41a6e04f203c903a080a2c138605f10301818a4016e067f810d803240cf9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb4302e8816f40c5e03c9039981d040b2e0e1f0704817dc0a32020f02af81e1c0bc60695037883b8c07c2010b00dd806d41f92085b01c080e0c0c62063301b480dcc06ea06ab05fe82f9402860463036081b9402b1078781c681e541c3e05f7024f81e0c0fc20b110605810740c62063301f981a9402f6059d8090806a603520198828cc14640c69059783ca80f240e820585040a82f240c6904a18002800640c76027501e481d040f0e077101f381e4c0942052302c080ff41e4e083701e780f5410320597011580914049a024f02ce81afc15ae083107e8825640c650819813a81a04168603c903a08216c07060f11031980dd40c3a017b03558076404360e35009741e1e000a0019031d809d40f0e) (ReplayFast.packedGroup 1 0x63834082d0c07920635014580d9c00d60b5906018303c0766038f022a808dc00c606c303bc808b40c16025d012b827ea0287001907fc81284093e07950002809dc0d02))))
def a8 : List (Nat × Nat) := [(12,0x1fe0fd07c035c1920c004c82140f20580280104070035), (49,0x2000ff07e83e81f00f107303901ae0d006483001500a204c821410007f03c81a00b005402000e006a029), (74,0xfd07803801ae0d1064830013208503f81e40c20540280100070035), (82,0x3801ae0d4067032418e08003f81c40c205802a0140040007), (113,0xf0070033810007f03881a00c205e02c014009e046), (161,0x3fc1fa0f807403801ae0c9060026410a07902c0140070035), (199,0x78038019c08003f81c40d006102c014009e046), (203,0x3541920ad0520264110085), (212,0xa6838010006102f01700b0050), (317,0x7803a01c00d706a83401920c004c82140fe07903081600a0040), (422,0xe8070035c1aa0ce06202a010a08003f81e40e206903081600a0020), (424,0x17105402940d003801a80c0052008), (503,0x3f41f00f006b83401920c0054826410a07903401840b00540280100070035), (506,0xd506482b413208804280d4052025), (533,0xf007003601ae0d0064831018008804001fc0d006102c0140090040), (592,0x3fc1fa0f8078035c1920c004c82140f206102c0140070035), (673,0x94830010007f02080f007002f), (682,0xe006702000fe06e03081780b0050027811804000e), (686,0x36016e09904a0220042018), (718,0x70033010006c03081780b8058028013408800c), (828,0xe006702000fe06e03081780b00500278118040007), (829,0xf8074035c1aa0c906002a013208502400e006a018), (831,0x3e018008003f81e40d005802080f0070037), (845,0x1f00e006b83541920c0054826410a07f03c81a00c005802080e006a018), (849,0x3801aa0c904c822010a06001a80b0052025), (866,0x9403801aa0c90540264110085034018007003501800b0052008), (872,0x7c03a01c20d706a03401920c005a02a013208502a0120070018), (874,0x1f00f007003541920c0054026410a08003c81800b005002080e006a020), (895,0xf005401c0012007), (903,0x70033810007f03701840b00500278118040007), (907,0xff07c038018007f03c81d00c20580280104070030), (912,0xa0838010007f030816009e020), (915,0x70030010007f030816009e04101c00d405a020), (985,0x1fe0fd07883a01c00d4068030016008003f81c00c205802a0104070035), (986,0x7c03a01c00d706883241800a904c82140fe07903a01c40c205802a8140080038), (989,0x2800c005702b010007f02080e006a020), (993,0x2c20c005702b010007f02080e006a020), (998,0x35c1a00ce05802b814009904b8230110085), (1002,0xff07e83e81f00f107603901aa0c005802880f807903401840b005002080e006a030), (1020,0x3fc1fa0f106802a0082031), (1031,0x70033810006e03081780b8058028013c08c00e), (1034,0x1d00e006c035c1a00c9060022010a08003f81c40c205802a8140090040), (1036,0x7c03a01ae0d0064830014009904281fc0f207403881840b00500240100070018), (1038,0xb8838010006102f01700b0050), (1040,0xd1064830009c040), (1042,0x2e00fd064830010a08003881a00c205d02a814009c040)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5013a8070401c20f53077380b44041e022b011b8093c12ca061705bc80c841c720dde8168c3d4c04ea04a303b780f240e62072f03a0819841a0e028b01b380ea416b2062901d08086c10160a03030b828dc1fea083e8070c021403820005013a803b4003204a303b780f240e8200e10107808ac049a024f04b280b4412a204f9071c8375410de07c100fb824fc04c204bd035d80654188a019b03c983aaa097b066d0115808dc09460ee306f882124008104a186fd826ca05a30275029181b940f6e01930130820dc02d601f705ce8297c0a4e0d248070c021403820005013a803b40032076f01e481ccc0e8200e104a8825cc09f20e3902348330c05a204cd074181df413b6052b04f6411a6191e05eb031280cfe0ae609708168c1dbc0792074101b3815bc12b204a08070c021403820005013a803b4003204a303b781cb40e6606e50070813b4063604dd0149811a4067e09e30189812f40f4602d08276c00140a4606e5000c81dbc01da027500428070401c20e39028780d1406b203c903a0813b412b20367039c8189415e209eb0309413b604ea065503118225c043601f701308200206b3027505128081c161d03458002809d40792074102f580d9c112e095900d2c1f040bd100e1825181dbc0e62072f03c080c8414560e8301ac82de412ae032d019580384068a080b02668261a010b008500d28137e1ea6066a80d2c0214196200ed000c8128c0ede000501e481cc40e5e0741013b80694041e04df04a8813e40c560e3902f78086c00520b5f011883a5c1d520fc9042d809341d060651032d805ac02f6019901f383a6209bf020f013b832c40792074102878148c000606e5034983f2410b60413032d80674049a01ab00bd8007404620257812b82e6a034b0cb103a08198c0752056d03158143c0d26000b07e4813b40ca100858076800640946076f000280f240e820275004283d4c1dce01a501078137c12a20629010d808c4046e084300df838dc0d2a0ddb06ef4210e1de205ec826fc3d4c04ea04a303b780f240e82050f07e48216c0c9e065900ec8137c0456024f00fb82654173a0e390293836ba09bf027503b781d04037e05ed03c080c841ffa02bd016080d6413ee04df0739406961ea6076f03a0819840ada050f05e381d540ec20cf9074181332010b0005013a803b4003204a303b780f240e82008501078069412a204f9071c8096c045602370127825941baa086f03e0824fc0cda084306c9822cc1dc60df10424c008c1c1a0dfb0423c26cc1cb50843825183f2410b60649030882654146e08358195817f20cdb05e903368177a04b7020f013a831bc036e01b100df83f2410b605e106798179c0bd2021b00b5805ec0d5601d90118808fc048e024d07258277417360131041882d44197e0113037081b6c175d01a581078001404ea00ed000c8128c0792074102878148c000606e507e48216c0826019d0126806ac034a022b0118806fc04ae025b041a829d419e605e90420c2e6c0039083583b781d040f02032107fe80d640f5702c1071f4021601da001903b7800140792074100428254409f20e3902b3815b4191e05eb0312815c60436052d8296825c20adb076f01e481d040516036706638330c16b204cd01da83a0c0ec2038882b3c31bc037e05418231817aa09f303c9000c81d0412a200ed03b78001406420eb50436815041d5d00858002809d401da001903b780f240e82050f029181b9410b60085071c829d4069a04a105e38323c0bd60655025c82c3a0943076f071c809d40946075503b0833e41d060c710250813360792073103978341c05160367049c4021604ea04a303b780f240e62072f03a081e0406420a2b02668255c05be02dd01ac82de401c20345025e80af4107e008503d58261a01db0019025181dbc000a03c9039981d040ace04f9013c8254401da079503c2815c41d92035702048101c0fc20947011b815b4171a0eef031482e3c1dcd056d813c8251c049a02370120815c40f0a04a30373815b418260b0f00ca8367404ca0835005e83b2a0fc3027902b781e1e191e05eb031282e3c0ae7021b0424415be0792053b83a080ece05160367066382c1416b1035783c281e540ede03c903a083aa410b60381022981ce408620ed903b1403b60792001903a08001409f2095102b3803b41ea60ef3031483b9c0cd6053b00df8086c0a5a0b8e8076c0f24003207410002813e412a2027902b381b9c0ada03b302b7803b40c56021b0400805ec0cb6095901b380d940cc60c130328403b6000a001901d9815bc0ada06e701e481d0409f2095102b9809e4094606fb007680d5c0abe094701268093c0dd3019502cbc098403ed055f82f5818941d5a021b0296c08dc14d9035783b78330c0946076f039881cbc1a0e086d053080d5c1a290519837d809e40bd605e9012ec1f1c134100ed837d815bc0ada06e7013c813e40ede072d039981d040a760781019081004055e086d039d80b8c0a5a02cf01a080d8c017a0859010d809740c4a0c6b007640ece0032000502b681b9c07920741027c8254404f2056703b78216c076605190658817bc0c56065b034a81bdc043600c9001482c3c034e024d00cf803b404620075002340ece0f0203b2828cc1bec07920741042d83f240dce0005013c81464041e041301268251c170601bf02f04146607920741042d80014069a04630250c17ac0caa0ea105124118e07920fe881a6c06fc0bd6036701a640ece09f2076f029d80c84028702af0031c1cec05b90019800281a0400320b4307fc809dc0942079500318166c1e4e014302048101c02b3084301c74050e1ff2059b02c08148c0ee20795034082d0c07920741042d80e0c1e220e1f073d818cc06ea061d02fb8182c02f600d700178079c0dd20a7a8031c00641ff204a10002809dc0d020b4303a08050c0812040702f181a5400c6020f01c6821e41dc602370126817dc19ce019900c981d140c16017b036083daa00c7040702f18100c0e660c5f01ff81024093e079507fc809dc00c5) (ReplayFast.packedGroup 3 0xbfd035980ee4050a0341024e414ae0a5208c103a0815141d69052782cd8137c0a520585013a82304079207410204806fc1f92085b075a817840bce05e9010d805ac02f604f98454808c209bf052902c2809d41182079503b7815bc01c2054500df813760df204688070c323c1e0205ea8042c038409be008500708397c196200ed000c81dbc000a03c903a0809dc0a5606630107808ac046e024d026e8254409f205270315413760a4606e5026e8064c06ca056d80b5819420a570005013b8021401c20e5f0658803b40032076f03a080d9c0752062b010d808b4046e024d026e813e40a4f0e390276c25c40bdd04dd81e481d040a1e052303728256405a30b0f032d40386010a00ed000c8128c0ede))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19503368098404ca055301a0c1aa419e9028583c281e540946076f01e481cb40e5e073303a080e0407060ea907e48216c08ae073d039c80da406e60413064880ad40ec6) (ReplayFast.packedGroup 0 0x49d833682da4005e05530425812720a8b079502ca805ac139a05e6824ec166c161e))))
def a9 : List (Nat × Nat) := [(12,0xff07e83e01ae0c9060026410a07902c0140070035), (49,0x7402e01600a904a822010a028), (66,0xff07e83e01e00d7064826410a07902c0140070035), (112,0x3fc1fa0d406082d813208502a0100050018), (118,0xff07e83e01ae0c904c82140f20580280104070035), (161,0x3a01b00b805802a41400990440214050018), (172,0xff07e83e01e20d006002a010007903a01c00d005802000e006a007), (210,0x2e00f006702a010007f03881a0060028), (299,0x29c0ff06701fc0ee05e028013c02e007), (301,0x7c03c01d00d806b832416c0a804402140fe07903881a40c205802a8140070035), (302,0x7e83e01e00d5064826410a08003f81e40e206803081600a8050027810406a030), (322,0xb003fc1fa0f107703a01c00d7064830413208504001fc0c205802a8140090018), (360,0x2c00f0070033810007f03801840b0020), (415,0x7c02a010007f03c81a00b003801b80c0052007), (416,0x9702b80dc03e01b80c005e007), (418,0xfd07c03c01ae0c9054026410a07903881a00c205802a014009003801a80c0050020), (422,0xe8070035c19c0c9054021410007f03c81c40d206102c01500a0020), (427,0x8003fc1e20e806b832418209904281c0090018), (428,0x3c01c007f03c81c40c205802780c0052020), (473,0xfd06c035c1aa0d006482801320880428150090018), (561,0x3f41d00d706a83241400990428150090018), (564,0xf806a02d815008504001fc0f206802c0150070030), (590,0x2c012e07f83c41dc0e006b832415008003f81c40dc06102e01600a004e01f00dc050007), (592,0x1fa0ec06082c014808f042813805c02c), (606,0x7f83f41f00ee076035c1920c105b02a014008504001e40e806802c013808003801a80c005c008), (614,0x1fa0d706a83241820ba04f026410a054), (622,0x1f00d405b02a010a08003f81e40e206802c0150070029), (623,0x7f83f41f00f106b832418209904281fc0f207102c0150080038), (630,0x12807802a00e006801c00dc060007), (636,0x7c038010007903b01d00c205e02e01600a0038), (652,0x3f41f00f0067032415009904281fc0f207103401840b0054028010406a028), (659,0x3fc1fa0f8078835c1920c104c82140fe07903a01c40d206102c0140080038), (661,0x3fc1fa0f1064830415209904281fc0e2040), (662,0xf805401fc0f207603881a00b003801b80c0052007), (669,0x7e83601ae0d506803241400990428150090018), (672,0x7e83a01ae0c9054028013208502a0120050018), (674,0x7f83c41d80c905402140fe07103081740aa028), (687,0xf806a02d815008503f81e40e206802c0150082038), (691,0x1fa0f0074035c1920a8050026410a07903881a40a8018), (694,0x1e00cc03801840ba055), (695,0x3f41ae0d506803241400990428150090018), (696,0x7c02a00fe07903881a00b003801b80c0052007), (715,0x2e00ff07802000fe071034017c0a0030), (822,0x7f83b81ae0c9054013805c028), (884,0x2e016007f83c01c008003f81c40d006102c0140060020), (963,0xf806a02d815008504001fc0f206802c0150082038), (981,0x4d01fa0c105e82a414a08503a00e006a014), (1008,0x3f41f00d7068032416c0a8050026410a07f03c81a00b00540240104070018), (1050,0x1fa0ce06082f409c02c), (1056,0x29c11806701b80bc058028013c07002000c8050010007), (1059,0xff077035c19e0c9056013805c02c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74100e08216c1f9201bf037182b4c00120005013a8006402de077103c982bdc10fe010b01c080e0c07d60c8f032a8192c0e72073f01b980dd40d2601d9035581414167e012f008f82df200130005013a81a040dca000905a181a4c03120345000182c74046a023701268093c003a0965014b8002c0d1a060b030e80f9c08620ad7050b8178a08630741018e8131c14e2073b055640f9e161e082500c940d1600120189034082d0c0d2606e50002809d407920741031a80d9c112e0965030580d1415ae05e303e0807dc0972063300ee81e3c06da095903a682a3c0a0e0b2c81a2c18d4079203ef03c980d3a031306e501e481d04038201bf00de83f240bc6063100c481e4c10fe0635001ac05ac1021000983728001404ea0ad30004810c4006a0b1d012080934049e0a6304688229c0f8201f7049f8077404aa025f04008066c02d609bb06ab800e6132e0648801ac00140dca0ad30004810c401da0a75013a8124407ce0771028e8141c068a04bd0120808d4046e024f05318234401ce0bbb04b38010c008201f70068812dc00e601d5000e81a3411720039001a412f604ea0c23056981d041542022b06a28378c0266096503e081d1409470613022dc3c4c0ca903e780028002408620ad3013a8116c09220293000280024086203e68248c00140dca0ad30004810c401da027501e481d0409c605e101b383f0c0f8e0a250531807dc0c460255012f825640a0e08008218c29d40dca027501e481d04038201bf00de83f2410b60cf302f3817a402f601d900a48000c02d60b9301a6c06740356084080a4c0f24037a074100e08216c037e027502f580d340f260bc68004c2b4c0dca0005013a80f240e820009000d80a4c063a014907f682c740a0e0a7101208093c0e7a08c500738229c0f820959005e824fc1bf90149800482b4c000a027500a4810c408b7024101268093c14c6085503db410c60292000500048006c052603e78569809d40792022d055082584043a026106a280f120293000500048006c0dca0771026380522078b06e5058781edc074706550142c06040fb10261813a8069c040e0a630128c095403ed01498002809d40526031d00a482b4c0e820bdf079c80b6c0bfe077b04db8336c0d5e02cd01638184c019a01db06954052615a6000503a081d7c0f26078f03c882f7c1e3a0f3905874006e0dca0ad30076809d401c20b1d01208093c118a00e7000d8229a01db027505cf403860e820625014583f0c13860c1a8004c0f240e82040b00df806f400120085814980c74002e0381039e81cfc0572007183ae82a8a001303c900de81d040816085b07e482b4c0dca0005013a80024041e057503118188402f6016b05c98069c040e08c500738284c00370f3702fa40026079201bd03a08102c10b60fc903728001404ea0009064780a2c1386001b0120801c20037000500de81d0408160fc901e48216c00120c8f003580a2c06ce0bc7054080afc0e66088d01b982f940e2601bf03b0835440eb609c300d8806dc0dca0275034082cdc18ee001b046240066000a03c903a0800640ede04a30076802140f2a08c103c280a14097a0433007082e340c520dad07738086c1cda0029077a8377c046e00a70116808bc04a20875074a8027201c30005000c803b4010a02850219812f40ede07850741823040f2a04a3013b810c401c2020f0115808ec048e024d00a480d5c11260581022d8098202930005000c803b4010a0285025e810c404ee08c103b781e141d06043300708083c0456024d0123808ec04920795025180f240e62072f039981d0407fe040302568137c07460261022d80f9c0b2603fd041b82504052202b501e280a340b1a0148822dc09dc041e022b011b8128c04ca0453035d81afc1dc60a17064c817d41c1a002502178211a08a7020f011580934046e072d039881cbc03260e23041b80eac17b20621052f825c207570795068f4099604ee020f011580934046e079500bd82c3c033206bb041b805ac0a510261821981dbc0f0a0e83046081e54094603c9039881cbc0e66074106c58178407a2026101f38164c07fa03cf01eb8250410160cf9014883fd40e9603c102ef817a406ea0b3c8130c0eac0d6606bf00cc8098402f6026502f4810bc1cb6066d03a6833d207a30795041b805ac1a3e05e681d5c2c3c0326016b06ce40e8e0ede03c9039881cbc1a0e028b01b38330c08b603a303b380f44075500e183b780384198604cc8070c128c0ede00e1023481bac0de20dec8219c1dbc06420a8d0248820ea08630785046081e540946073303a08102406ae0a05070f8114c19fe01c300848342c0866043106c5817840bbe017b056e832240a1f00d7053d412f6050a0019004281e1401da08c103ca8128c0ede000502878149c097a0b8d031483b9c0bda021b00148002c1dea0e6d06ef808dc014e022d0288c0944013904bd800c803b4010a000502878149c14ea08c103ca809dc0a4606e5025e8083c0a360003029282c74046e024d00c9820dc02d605110294c3b8c1c1e0c2904e64149e0f0a079503b780c84080e0449041d414960a3606e50291809dc0a1e03c903a0814941f92085b07ef8104c16fe0620825ec1b94000a0523013b8143c050a0019004281e1401da08c103ca8128c0e6604bd020480ffc080e0403026f801ac191e062502888086c00160949001482004047e0265004e4137e18060c0f022a412f60f2a03c903a082f240706085b02298323c06ea0655021981c3a093b017b02aa40a160032008503c2803b411820005013a816140a5204df029580a141dde0b8d0314806fc1cda087905ae83b9a050b0005000c803b4010a052b026f8083c0b0a0529076e809d41182076f03a08166c0a4e022b011b808ec049a02850226812740df2054502a981aec19320cb5025e4154e041e0275011580934046e059b03ca81cc40e5e0193071181654139a05a9060b828441c1d054582cd81e5402f60b0f00cc81aec0b2a0ec4824ec166c0e660d8b02f0815140332026100bd809940939) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb9b00b7c0a3400390169837182b4c00120005013a800640792068103a080704036e01b100df806f41f92085b00c48083c0aea016f02f6816d40b920cf302f28167c0bce05e903b881e4c15ee087f035580764030e010b01c180eec06ea03ad0097805a4048e0b3680b7c000c041e03c900de81d040382085b07e4806c4036e00090002809d40032068100b781dc40f260af7043f8042c0702038301f580eec0772073d01ba80eb414e2031d030f816940b7605cf03118188403b20169010982cdc04e2024901348051e0e56014680b4c000c041e043100ab80814133e01470726805a4149d0431809782a740d5607c480c4c06f4037e01c1000481d04031205ed02f580d160f26087e80c4c0f24037a) (ReplayFast.packedGroup 1 0xebe075e0aa105ef8093c063a01fd83e08188a031307410647819540c4a069300ec826840526031d00fe8081414e2))))
def a10 : List (Nat × Nat) := [(4,0x7e83e01e00d7064830013208503c81c40c205802800e006a019), (12,0x7f83f41f00d7064826410a07902c0140070035), (13,0x7e83e01e00c906002d815209904281fc0f207103401840b005002080e006a019), (26,0x7403601a80d006603241800a904402140f207103081600aa050026812008003801a80a0040019), (28,0x7703841ae0cc064823809c04c), (56,0x3a016e0a90520284110028), (66,0x3a01b00d706482dc1520990440214090028), (112,0x7e83e01920c005b02a413208504001e40d006102c01500a004101c00d806a020), (118,0xf806001fc0f2071034016008203801b80c0040019), (163,0x15406a01ec0e807302c0154088014), (164,0x1ae0c9054026410a07f03c81c40d206102c01500a0020), (180,0xfd07c03c01ae0c9060026410a07903881a40b005002080e006a019), (183,0x23009904a82140b0038010006402c008), (196,0x1e00e106b835019c0c9054826410a07f03c81c40d005e02c01500a003801b00c0040019), (254,0x2e00f006702d810007f03881a006c030), (296,0x2e00f004001fc0ee071034014007e030), (304,0x16107803000fe07903b81c40d00610280104070030), (306,0x3f41f00f107003241820a804281fc0f206803081600aa05002780e006a029), (322,0x1ec0d806b833c19209603f81840be056), (418,0x3a01c20d5064822010a048), (422,0x16106701b80bc058028013c07002000c8050010007), (465,0x7b03601ae0d406482580fe06102f81580a804e), (469,0x3f41e20dc066832410a04c), (471,0x3e01ea0f006f835c1aa0d306702a4140099044021410007f03c81c40d005802080d806a030), (482,0x16007b03801b00d706a032412c08003f81e40c205802b01500a0019), (488,0xfd078832415008503081740aa028), (499,0x1700b003f41c00c9060021410007f03881a00c205802a8140080020), (536,0xa703380e406e03301900bc050027813408c0420110048014004), (537,0x1fe0fd07883241820a904c81fc0e0040), (553,0x3f41f00f1070032416c0a804282000f206803081600aa05001c00d4052020), (557,0xd406482bc15a0a004602200a804e), (590,0x70033810007f03701840b0050027811804000e), (593,0xd406482b414008c044015009c02e), (606,0xbc03f41f00f006483001500a004c82140fe07903881a00c205802a014008203801a80a4040008), (623,0x4001fe0fd07903c41cc0e406802c0144070), (647,0x6702b80fe06e02f014009e04601b80c005e026), (648,0x26c0ff05b02040fe07601c00dc04c016)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93f00ee8097c0336083700b582734137600388210c0e740ee20005000a82b4c0dce0523013a80024079207410210801e40bd60c8f031281a540fa20133025e81cd40482024f046881f040945007983b881b9c1f860df7066a8039c00f203228210c1b9c170e00e081cec1b9c15a600150002809d4073a0947012080934049e053281cec001404ea001902558005415a606e70291800240792074101ce814a40a32036d02a2815540bd606410647816b40b820625054481a541cb20293009983094032a074500c080f04043a07a1050182164081a0613005e8108405860d5e82aac1b9c15a6027507e181f1c14c601f702a9c097c04aa080082a2c0db40dce0ad3039881cbc0e660bdd042d80e24154e05eb03208323c0b5a05c1034e80d941cb20c27032582dd4021e0833041b81a441cd20a16828cc1b9c15a60275028c80d640caa05bf02d5818fc1f8607c7072c814ce10ae0a628295c097c03290529837381d7c0f1e051901ac8195419aa062281cec0014002a0ad303738148c04ea000901e481ccc0e8200e103e580a4c0be2075103ab81d740ebe073b039e80a2c1e720b0f00ca8237c05b6065500c0817fc06da039d03de82a3c0782038903d781e7c08ca0405820282f920a470275010d81fcc14dd00158002809d40012001900e0806f4002a05230293818e20a4701bf000a8178c037a01c10004800141f9a063501078148c0ee20793040c4148e04ea03c903a081ed41029001580de806fc03820005013a8002400320ad3000a8149c0bda052301078156c0cb9052781e481dc40f26100f057b4148e0a6605ec800ac2b4c0382074100de83f240792085b00d8806dc000a0275000481a040dce001503b881e4c10fe0383078880dd4014a020f02ba8187c0b4a05bb02e78188c0c42017b00ec805ac1726024d00d58134e166e04308052c1b9c191e0655031281aac02f601d90097804fc14dd0015837382b4c0382074100de83f240792085b00df806c4036e0005013a80054029205b502e4833cc0bca059f02f48179c082606ab00bd80764034e024d00d58392c02620a63007382cdc022600d10061802e410d10015837382b4c0382074100de83f240792085b00df8001404ea0009000a8083c0826057500d380934040e08c504688298c01ce02310069802f4043a025500fc824fc1ac205f502f980a4c063a08c8800ac1b9c07920741042d80054178e038300528323a008706ab03fd4005607920741042d81d7c1fee04d3032a400260032000501e4800240c760cb1013c82b4c0dc60693000a819ac0ee20793057b80fa407ca03e3032d81aac0086052302f7830940c0a015b01078000c0e520b1c80adc1d140e82066300ad83c920a47066b065881a4c0c7606e30569809e40e62072f023e82c740482092904628234401ce06a7030281864017a00b905a981dec0a4d047d833581e4c0c76066306d583c941542047d01208352a008700090658800540cd6001903c980f240ee20005031d809e415ee03e5032d81aac07c603eb01f481a4c0dc60ad3039881cbc0e820e5f00858010c041e00030292818ac0a4605ef0637820b4178e0a5501c183f240c0a0739039f80dd40ca20b2f008d8234401ce0619005c81dcc0a4f0e0105614046e041e013f00a88236c133a011b04cf4149604f200c9040482e0a0a470e5f032d81e4c0c7606e3013c80f240e820293018e829c40e76073d01c08130c02120a6b07aa81dd4027e051d84d781862008703c903a08198c0516036705ac80eb4071100158004832c40d26063b037182b4c000a0279000a8146c0bde0c23079680904046a023700738010c144200408039c01cc0039051b831d809e40dc60cb10349805a40ee20a83033b82b4c0e6205c50397816c4122a064502ec81ccc0e82051703318000c163a0241011a8091c1a9608c504688298c01ce001d03028186401a200c3005c81a3c0d0e07450211830241e26065105d48196a0a2f063b03a080a2c1f860fb680b4c2a0c0cee063b056981cc40b8a072f02d8824540c8a05d9039981d041e2e0fb904a382a840bde0663061183512002b0cb1034982a0c0cee063b0569809e40e6205c50397816c4122a064502ec80f240e660741072f800540f26050705e38216c1f920663032d819440006016b00bd8145c17250015872f832c40d260a83033b818ec0dc60ad3013c81cc40b8a072f02d8824540c8a05d901e481ccc0e820f1700b4831bc10b60fc9032d8194402f60b0f00d3806ac0a2e0a6300738005400ee01c501188141604aa09dc80b4c1ccc0bb20a83033b81cc40b8a072f02d8824540c760ad3032283c5c1cbe06e3013c832c40792074100378198c041e000305cc83f540c560fdf018e8194406ca0fc901c48130c06da0f5503908196a00df063b039881cbc0e66074101458270c0c0a08c500d382c3c0cb6078f05ee400260032000501e481a0404ea0009003782d0c0c72077103c983c9c15ee03eb01f2818cc03b206ab00b4808ac048e024f009781f04020203af836182fd202d3068105a180f940c6606ab00ec80fac0f26027501e481d04038201bf00de80e0c0bc60a5501ba80ee40e7a012f05388091c063a0b99030e401be00120005013a8006407920731039782b4c0dc601690037829d4075e0b1d0120808dc049e08c504688039c114e07c1005e802e4127e04e303b881e4c15ee0e0101f480f9407c607670308817a40bfa02e703b981d14137e02f08271c29d41dce009f02f640ebe15a60005013a800640792018903b881e4c15ee03e501d780904046e024f04628234401ce08a703e081844017a093f02f4817f4096f07730248c1d14077709bf017640ebe15a602750550808ac1e4a05eb032a8378c14490189836a8198200df0169037182b4c00120005013a800640792006f058e80904049e08c500738229c0f8200bd049f835841bc205fd03b881e4c07ca0af68037c00140dc60ad300b4803b400120275000c80f240e82006f03b881e4c15ee03eb01f2806240516036705ac80ebc1e49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x611029481aec0a8a05e9002083b8c004605fd03a282cbc1abd054585c38188c019200eb005b814ce1ea205fc8294c09d40a4608c500738188c0bfa00bd03e881d140ee60519839d80bb2097b027503a0825540c2e065903a681e3c06da0a19025e81b040d760f1304fe8180c0eea0ee302f6412f60c2e08c500748180c01a60773018180b9c1a7104a381ce82b4c002a0005013a80024003203c903a08128c0ee20793057b80fac07ca101306478195403b207c103558093c040a022d00978086c06ea0101031280e1c0957073d03e84128e15a60ee7033081a6c0bda06d50360833540843033f031440e7615a600150002809d40dce039d03c981084128e024101268093c11a20a63045381f0403ee) (ReplayFast.packedGroup 0 0x2a2c1dc40f260af701f480f9407c6))))
def a11 : List (Nat × Nat) := [(4,0x1fa0f8078035c1920c004c82140f205802800e006a019), (10,0x3f41f00f006b832418009904281e40e206902c0140070035), (33,0xb083380dc05e028013c08c007), (55,0x1e00e8070035c1aa0c906002a413208504001fc0e006102c00e006a020), (57,0x23005801e80e006a025010006402c008), (60,0xfd07c03841aa0c906002a013208504001e40d006102c01500a004101c00d4060018), (82,0x1a80ce06002d810a07f03881840a80500230104070030), (141,0x14106a03380fe07902a814009e04d023011006a030010006401c008), (173,0x7e83e01e00e106482b413208504001e40e006802c015008203801a80c0052008), (180,0x3f41f00f0070032418009904282000f207003401840b005001c00d4040008), (196,0x1f00f007003241800a804c821410007903001600a805002080e006a020), (462,0x7e83e01e00d7064830013208503c81c40c20580280104070035), (471,0xfe07c03c00d00600280120080031), (477,0x12807602f01600ad04602140d003801800b0052008), (514,0x3c81d40e907303241520a2), (528,0x1f00e005b02a010007f03c81a00c005801c00c0052007), (574,0x1fa0f807803241800a904c821410007903801a00c005802a00e006a020), (584,0x9403b01780b005682140d003801800b0052008), (593,0x7e83e01e00d7064830013208503c81c40b00540280104070035), (597,0x6c031416e0a004c822010a018), (603,0x9403b01780af05682140d003801800b0052008), (606,0x5001f00ee070035c1920c004c82140fe07903a01c40da068030016009c04101c00d406002e), (617,0x5e029c0f806702000fe07903701980c805e02c014009e04d02301080700350110048014004), (625,0x3e01e00e005402140f206803001600aa04101c00d4060019), (642,0x29c0ce03f81dc0bc05002780fc04e007), (651,0x3f41f00f006a83241800a904c821410007903801a00c205802800e006a020), (652,0x7602f01600ad04a823010a02c), (653,0x1fa0f807803241800a904c82140fe07903801a00c205802800e006a019), (654,0x29c0f006702b80fe07002f014009e046), (657,0x7c03000fe07903881a00b004101c00dc060020), (658,0x3e018007f03c81d00b004101c00dc060020), (659,0x1fc0fd07c03a01c20d706483001320850400180090018), (660,0x5001f00ec06c03381800af050026411008503f81e40e206802c013808203801a80c0040018), (661,0x2c00e004001fc0de06102c014007e020), (665,0xfd076036819c0a904f021409c02c), (674,0x5002500fe07e83e01d80e106c035c1920c004c824811408804282000fe07903a01c40d006002c013808203801a80c005c018), (681,0xf807002000fe07903781a00c205802800fc070020), (682,0x7e83e01e00e006a832418009904281fc0f207103401840b00540280104070035)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2af043681cd40c4a021b0501808b40c26024f05788266200df00150002809d40012076f03a081b9400de025d037a81bbc0df205dd02f58177c0e8a03a90578817840ae705e9027fc086c081b017b04004097600de06e5000a8001404ea0009012e808dc049a024f03db8064c161e096500fb821bc0302083700ee810340caa0613022ec1e3c06da0a2e8206c24fc14ea03c9039881cbc0e660741014580d9c16b20d3f01d08084408ba03ed03c780db407360bdd04ac822540e9e040d027f8204c0983079705f540fb60c2205e903bb83b8c00820ee902fe4097600de0a75037280054000a027501e4808b412c2021d012e8323c08d205eb025c80a4c0789025d800a8001404ea022b010680844045a021704a482cdc00de0a750372800240d02074101d48225c1a7e05e1030f816940b7605cf043980f740f8a04b900c9401be0dca00150002809d40012076f03a081e040642006f04ab809740dea06ef01f681304049a0e9b0587813ac0ab6061302ff8159e0e8a0af082adc0f240e62072f03a080a2c06ce0b5904e180e840a8b0889065e413ae0e62072f0399819540bfa0c070308413060dca0005013a808ac12920211026040fb60752033b819d8184a04bb000903b780c840f02006f04ab81b94002a0005013a81d0404ba078f01b680fb4049a024f03db8064c161e096500fb821bc030201dd01cd81d3c0e9a061301458204c1386060f04ca826ca07db036d03728001404ea000901e481cc40e5e07410116808ac12920961010e808440982029305e280cdc067a03c1014380fb40ecd04c18002809d4001203c9039881cbc0c4a0d0701b38225c12be096504448182204bb06e5000a8001404ea000901e481cb40e62072f012e80934049e0e9b0587825940caa0a9f030880a2c16b203a10444409760dca00150002809d4001203c903a0808b412920961010e809740803027503128188c112e07c08037c00240642078103b780f240e62072f039981d0409ce04c1003781e3c10b60959020081cf406ce0739039f82f14177e09fd017181894140e06128037c1bec0dca00150002809d40e62072f0399801bc0482024d012781edc161e096500fb819540c22025f0603821c407c700b702fe401be001204eb037d80054000a027501e481d04045a0949010e801bc04bb029301d480f14172e06548037c1bec04ea0625012e8188a002b000903b7800140792074100e0806fc037a085b07e4801bc002a095101f18096a002b020f013a81b940006041300ce809340356020705cc800540bd20cf3053a8076402f60840800ac1dbc0f020321000a8405c143a06f5015e817d200df01bf00e081dbc0792074100378159c07c7032101bec28740293073b0157401be0382074100de83f240792085b00df809d40dca01490190828740e76073f015e829a4111a03b505ac8323c0caa064b02ff81a4c0d560b0f037a829f2002b076f03c080c84202e0a1d031181884057a0a1300e8817d200130019000280f240e62072f03a080024002a063b0658809e415a6006f033581dc40f260af701f480f8c06fa051701078251c04820271011b809140a8a06b9035d81b640dbe055b02f782f6c171e0ee30020818640c560605001181f440e8a0773014382b0a0ab703e5032d80fac15060677031d809e40e6205c50397816c4122a064502ec81ccc170e062b010d8032414520ab100758099c0c320c09005b802f416a60711038581dd40c0a0d61040f824fc0246065082a2c1dc40c760279039881cbc0a4a08c504688039c0c560605030c802f4017207d103a281dcc1c02073b05614145e2026066281bec00541962006f0335800640f2603c903b8800140c760279057b80f940cb606ab01f582a0c0cee0ad30398817140e5e05b1048a819140bb2000903998397c06fa05270107831bc02120b8703158086c0192052505c181b640dbe024101388091c1562026704ce812f60e220c088037c00540c760ad30002809e4001203c9039881cbc0e8206e7003780fbc0ee2079302158083c128e05250120818ac14c608c504688039c0fa200d10061818140c3200b9039a81cec050e0f3d03b9826dc157a04a38366822aa085703ef031d81b9c15a60663028b801e207df063b0373832c40e820fb9037f805a200df0015031d81b9c15a60009000280f241cbe006f03b881e4c06fa020f0292818ac170e039d863783c4206fb03c903a08198c012b028b01b382d64198e03b501c4401be1cbe063b037382a0c0cee0ad3013c81cc40b8a072f02d8824540c8a05d901e481a040e660741078b82cdc00de0663010782e0c0462062b038c80254031605ef0637806ec0706085b07e480dd40cb606510209805ec034e01ab02188095414c5018b81e481d040f9605f1018e81d740e76073d053580e02012b0e5f031d81b9c15a60279065880f240e82075f03c781e440fa207cb032d8104c0e7a0c6f00bd81aac034e01ab05ab8298c06ea0a928037c397c0c7606e7013c801bc18de067a800ac0064000a03c90340809d4002a039d05a1802540c72077103c983c9c15ee022b01f580f94048e024f03198274c03b206ab0361804bc02020bf4804ac0e74002a0005013a81d04012a020f011580934049e096503058062c0ee2079307e78274c0d7e06f5041880c8e1eda05f6813dc077413a1018b84b28182c07ce06bf03e0807dc10de063300ee824fc0f1e036d03a683cd4151e0198804ac0e74002a0009031a802540ee2079306fb83c9419aa03ef022f80c8a012b039d031a80d9c0d020b43000a8001404ea000901e481d04012a03ef021582b5c0bc6018b0360833540c3a021b05af4062e000a039d031a8025404f6074101e4809d406ce0015021580df4169603ef02f182b5c05160b5901d0800240e62072f044b80d640316096500fb818cc0c3a060b00ee833540e9a0ab5054780d24032a019f067040e76002a0005013a80024003203c9039881cbc0e820ad301ce8128c041e09470120808dc049e08a704b281f0403ee093f00ee815140979) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x27503b781cc40e5e068103998097406420469068380a2c06ce0b5906638330c202603a101da81004046e024d0127825940f8201f700ee816140c4605ab02e9818fc0bd205bf047c825c411de09f105f98244c11d6095b03398241411c60671048382394104e08e900c98065417e2070902c6c23b411fa08fa82c2c0d9c0792074103c7825640736074f03a6827541a0605de82c0c1cc40e5e068103998188c0b5605d3031f817a40b7e03ed047d825c4142208ed06c08244c17e20a1e8200c09d408d207410116808ac0436021102f0834fc07ba03db020081aec1c7a074504ea826fc033e01ff00cc8094e04a601f68200c09d4112e040101ac8259403ee078f030480774145d025d813a81dbc0e82) (ReplayFast.packedGroup 0 0x803))))
def a12 : List (Nat × Nat) := [(4,0xfd07c03c01ae0c9060026410a07902c0140070035), (10,0x7e83e01e00e006b832413208503c81c40d206102c0140070035), (55,0xfd07c03c01c00d7064826410a07903881840b005402800e006a019), (74,0xfd07403601ae0d5068032414009904402140a8018), (164,0x6c02e014a0a004c822010a018), (197,0x3a01ae0d006482dc15209904281e40d2018), (297,0x2e00f004001fc0ee071034017c0a0030), (302,0x3e01e00d806483041700b604c82140fe07903881a00b005402800e0060018), (317,0xe106b833c1920af03f81c40de04e), (401,0xc906002bc140088042813808002c), (413,0x1a80c105f82dc0a802e), (446,0x3a01b00c105c02a41400990440214050018), (462,0xf007403601a00c905b82a014009904281e40d2018), (497,0x19c0ac027010407a035), (502,0x4a01fa0f807603381820a804282000f2074034016009c03801a80c005c008), (503,0xfd07c03c01c00c9060026410a08003c81c00d006102c0140070035), (512,0x3f41f00f007003601ae0c906082d813208503f81e40e206803081600a805001c00d4060018), (518,0xf807002000fe07903b01a00c2058028013c070020), (533,0x1fa0f8078032418009904282000f207003401840b005402800e006a018), (558,0x3b81bc0d7067832415e04e), (593,0x2e815e09c049023c11405b), (606,0xddc57d05101ec09604201d008803c01c), (608,0x1ce0da066032c11404a), (629,0x1ae0ce06482a413208502a013805c02c), (639,0xf807002000fe07903401840b005002780e006e020), (651,0x3f41e00df06b832414009904281c00a8018), (674,0xda06082fc15809c04902280e2031), (685,0xfd06b83541920c105f82a413809904281c40a8031), (691,0x6783241820af0568280110085), (697,0x3e01c00ce05402000fe07903401840b005001c00dc050020), (704,0x1b182500fd07c03b019c0c105b02a010a08003c81d00d005a02c013807403801a80c005c01e), (706,0x9403b81bc0d706a833c1920c6054026410a07102700e006a02e), (710,0x67506d03380b404e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65b0328805ec0d56016b00cc80674035a024d00d5808c40436062b04a580ea40dca000304cf824ac003a01190347804d206c30e5f0335809dc1962076f01e481d040f02032101b0808c4047e024d01f681b940dce0951015780ac412ae062b039d80a5c01b6040188058027207db066b05878064c0cb6016b03c780db40ca2036501c440d8606420781072f819ac04ee076f01e481d040436021d03158252c05260bc5080b81b941176073d00e18186410b60fc905ab8196c0826037500bd806ac135d01c58002800540cd6027706588002407920741033180ea40c56021b00e2808b4046a0237011f809340396032102764072e0c56021b0145819ac04ee0cb103b7829a410da0013037281a4c0f6e001d05a8805c402fe0001079e407160e82066301d4818ac1962076f072f800cc0bde0c6f00148118c001601c48019c198c0516036701e482d640742074101d4818ac1962076f039681cc40e5e07810190829a410da0013014880ed40d2604cd041f82d5c071204e70261804240f1e0361016f8196c067204b50355828e2002b000903b780f240e62072f000a800cc0f2604a9051682bcc07f603e901eb820fc039606fb037781be4039e0a1501908177a0397072f039880024079200150019828b40f2604a9057980fa4107e076f01fd8250407d609e104d381ffc13160005013a8072c041e032501158093c12ca07c10437819240c22093f00e881ddc0bfa03cf83a282712064b020f03c9809d40792074100e0806fc037a010b0807829540706099f039e81cfc077202490770829a417320205818d8178203970793013a80f240e82006706478195403b207c103558093c040a022d00978086c06ea0101031280e1c0636073d05e2400ce002a000903b781d04006606c3037d81bd40dde06f903018185c0bda02bd03a280cac064209f50171400ce002a0005013a800240ede074100e58083c0066022b0127825940f82086f012dc185c0cb209550578400ce1dce027503b780f240e5a074100e0806fc037a05ed042d81e040642101707708196405be0629039d81cfc0d560033010d80abc00de023103498002c06ea091c80e5c3b9c0e82066101d4818a4043601cb02f6806fc0a5901cb83a08198407520629010d80a2c06ce03c905ac809d4064209c305f08180c076a006f01168093c0f82086f04ca81964127e0ddc8037c0704037a088c800ac001404ea000903b780f240e62072f000a81e4c0952006f01078096c0456024d012782594039606bf037d81bd40df20e9b08068073c064205dd02ef8075606560a1480e7c1bec0d860731039782e840a8a095680e5c001404ea0009000a81e4c00de025b0107808ac049e0965011e808dc0952076f01e481cc40e5e068103a081f0403ee087304378077403aa093f02008117412a2097300e680f3c06da03e504cb81d2c0e9a03fd02c281d4c0e9e09bb04a0818340b7205a302e68177c07ae01cb00e782654064a0ea503e2817cc05da0715017780b0c08c2080c81e7c08ac049a0237025481dbc0e62072f0399817a40b5605d3031f816fc07da06bb050883a6c0336091300c0805c402fe03fd01e7823f411f60581047681b2c17e209de822ec083c045602370124812a40f26076f01e481d040a2a0507053a80fb407ca095901fe80dac106e099e8200c1e4c0ede03c9039881cbc0e66074103c080c84080202af039a81cec177e09bb04ca812820803032103c0812a40f26076f01e481cc40e5e07410001813bc098e0ba103f78255c10560e3f016080b8c0802072d0397817f4130a099504d48192204b703c903a080704037e01bd052a81cf40e7e0ee1012d8097606360bc48037c0024002a04a903b780f240e62072f03a0809740d8606fb037a81bbc0df2006f02c9817740bd605df019582d6c051603670197c2d6407420a148037c09740df206f5035f80024002a006703c98001404ea03c90283801bc049a0e9b0197817740bd6042383a283cc2065f06f5037d81b0c0ede032105d08255c0ab605fe812ec0024002a0067025481e4c000a027503b780f240e82032f04a8809740642046901e98404c07f9032f80048005400ce0005013a81b9400de023701268093c1d36096503e0807dc10de01dd049f80cbc14ea042301b680f94132e074d02c28184a0847065501f680d0e04220f248197c135c09de04a903c981dbc07920731039781e04064207ef04ab820ac065e03430200c0f94132e074b070b40d0e0e62072f032a8184412f608888037c00540a0e000902778019c095207930002809d40ede03c903a0808ac1292021107928323c0c4a031b05e28278c0e7a061304ac80e1c03b606a904b28195406ea020505644019e0f26074100e0806fc037a087f052a817ac0e7e0ee0800ac001404ea000903b78005400de020f011580934049e0965003381afc0d8606f505b482c3c106e016b02114019e0792000903a0800140ede00150037809d4041e022b01268093c08ba095104b2808fc046e001903e0807dc10e6086f00ee80754127e0401035d81b9c0dc206db003380fb40f1e036d00e680664151e075303a68177c1d460c5880e6c1cb40e62072f041b805ac1a4a05e7051d82f6200cf093f01e481d0412a2076f039881cbc0d02073303c080c84055e02b104ab81cd40e760287014b80a440686078f057882efc0c1a05a303048086c01b60355004e80284064a078908058019c15d202f100e6826ca06870781039881cbc0d0205ab02e9818fc0c2205bf031180d0c1112021b004e81b3416a2100b0435410060f82019300ca820dc02d6018102004117604ea0965037281edc03260b0f00c0820dc02d60401036181bd408470a5f03c8826a41a4a042304d94100612ca01f7043780774127e0d250307811740c91006f800a8001404ea000903b780f240e82006f04a8810040d7e06c3037d81bd40dde06f902c9817740bbe05e103a282bc40ae5059383b780c84055e086d04ab81cd40e7605ff05c08184a080303c9000481d0400de0951000a810040009) (ReplayFast.packedGroup 3 0xce0792072d072f800cc0bde0c6f00148216c08c60b57032d8002c06ea01c5848f82c3a02330005000a819ac04ee0cb1000481d04038a020f008c808ac046e023f0126802740bde0bdb04b8818640c56077701c58252a013b0cb103b780f240e820781019080e2c12a202af0158818ac0e760297010d8402c013a0a3f006d8255a0717066b013b82a0c0cee073102e281cbc0b6209150322817640ede0733037281edc1d360b0f00c9805c402fe065b041b805b402d60c0903c7819440d96036503a3826a40722038b05bd40466038a020f0002800540cd6027706588002407920741072f80d840bde0c6f034a8216c1f92))
def a13 : List (Nat × Nat) := [(10,0xfd07c03c01ae0c904c82140f207102c0140070035), (25,0x3f41e00e006b83541920c4060828013208804282000fe07903b01c00d206102c01500700370100038010007), (51,0x1c20d7064830413208503c81c40d2054), (55,0x3601920c606201e40e2069), (78,0x2c013607e83c01c00d7064830415209904281fc0f207002c01540a0038), (140,0x1fa0f807803801ae0c904c82140f205802800e006a030), (226,0x1c008604001fc0c2058027811804c02000b0038010007), (229,0xb004d82300f007003601aa0c105c02d813208804281fc0f207002c0140070035), (230,0x12807e83b01920b605402140d006102e8154070030), (231,0x1fa0e106d03041700a004e02140e2031), (234,0x4001fa0da06082bc15a0a004e0248114040), (258,0x1820b9054026406c028), (301,0x3801920c1050022010a071036818009c02e), (302,0x35c1920c105b8264128088), (402,0xf8070837c1ae0d4064830413208503f81e40e206902e01600aa035), (407,0x8003f41b00d706a83101820bc057828013809404902280a8040), (417,0x1fa0e106a832413208503c81d40a8035), (432,0x3f41f00f0070035c1920c1054826410a07f03c81d00e006902c01540a0038), (453,0xb003f41e00e0064830416009904281fc0f207002c01540a0019), (487,0x7602f01760b005782b410a02c), (502,0xb003c01d00e006c035c19208804282000fe07002c01540a0020), (512,0x13605c02d81600a905202200ec03e01c00dc02c007), (529,0x7c03c01b00d5068032415a0a804c82140d0048)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x695048a81bec037e03a30107821e41dc608450120808dc0c06002703a281dfc137e0617055e812c4017a033300738217c0d8206d9036f8030c136e04a3060440f9e0d9a076681d1c17b4037e0639037d83b9c0d2a0741033080e8c046e08ad036240e8e0cc205ed00df818e40df6073102e181cbc0b5e0915077381a540c8605d7013a81ccc0e82022d011582cdc15420a9b010d808341a7e062901ed8193c04be0c2506f1811640c0600c3012a81d1403f609d500e3826fc1cba00f1047b8039c01720fe4812fc1b040dc60cd48021c07cc000a0275000481e540792068103a08097c041e00430115808dc049a024f01d182d0c0bc6038d01f381a5417b608ad00cc81b040c1605f706e2805ec136e074d031940e8e041e0275011580934046e0241039681cc40e5e06fb03738304c16ea08c504688039c18520d5701e883714017a0d6505ec81d140ae602ec8021c1e54081201ed00df806f410b6038302f1833cc07a205e901ba82dd402f60042812fc07cc00120005025080e8c0482023701268093c04be05e3031a816160df203f4812fc128404ea06fb03738298c118a08d1007380654161e00d10061802f40172018100b88097c03f6041d02c28323c0bd6069506a1416161b8a0795039881cbc0e66056704b38166c06da0585022582f720b37068102fe816ac0c7e05bf03a280bb410d60573834a826fa0acf05df02b9817a2074705670004807cc09420005013a80f240e82022b010880e8c0bc60635037c80a2c1a7e03dd01fa8067c03260595836081b940fa103f582f181a041686069503a0822b4008203f502fb40e8e001201f302508001404ea022b0108808b4043a021902b380a4c079206e702ca83514032a0b0f01d1416560dce06fb000481284000a02750115808340422022d010b82cdc0f2a03c9034081d04034e01ab00cf8081c14c608c504688039c04aa025906e2802f400ea01fb020e8164c184608b3035881a54191e0d1301b38071c12b2038701ba8371a0b2707310397817ac0bba05df014580d9c0e8a02ef057e8257405ce076702c0c1d241a7105678004807cc0942000503408159c04820237012681604168605e30674818720b0304a1013a81b9c0abe04b500ca82c3c11a201810311818240ae7036d021a816120acf02750116808ac166e021b010b80844041a05e10312818741a7e06f906a283f0c0f8e06e701ed8067c18460a63031081a5404aa0e5300e3807ea094307410204806fc037a0bc902f5407ce000a027500048118403e60629031c8086c019206fb025081984041e02310120803ac0ab700b70296c36a41bc104a1831c8101c0e820bc90285806f40d3501f3800481184000a027501e481d0403e604a10107808ac047e024301268093c0a5a061d060982dd40c420545841b80eaa0a5b07830203809d40f2a0681010d812d41686081501c680f9c0a7e0b4b00cc81b0402f6063301b680e24154e0739039f8043c13fa07cf03478132e17a6060a8250c0014001201f302308101c04ea079501e481cc40e5e073303a080cdc0436022d012681284096a0635014580d9c16b20bdd01c480ed40c6602b50263c1b04161d04b5837d81b9c0a4504a181e481d040dca050b058782f2410b606548230c0f240e82031d01d6817c40e76073d050d811760a7e0a8481d6c1e0c080e074102858132c150a0347839f82a8a066f061d03738038203e707830203809d40f2a03c9034081d0403da01b700d8806fc03e601bd05e482a1416e6085b07e481cfc06ea0aa3000a8083c102a06e70209815d4049a01ab03108188c0c3e05cf02d2816ec166e003380bd810c2002b00a5031a400260032000501e481cc40e5e0741000481dbc002a0cb1001981e4c0952100d008c8083c068e033702f781a54075a09a7057980fec13c2065101f4825040cb6045d013c8089c17f2022f0080803ec1839045d8658817bc0d2a04a9039881cbc04560ee3011b8181417b6074503be8186413de0abd037b826fa075b0cb102f781a540952076f039881cbc04ee022b0771808dc049a060505ed80cac0c3203ad04a8818ac171e0a1501f6c1b241c0103ad825481dbc0e62072f0372813bc1d360a14819bc0024002a0033008c8083c0792076f03c9812a4201a0019000281cc40e5e0781019080eb415e603fb04f0828c407d203d704a08196c04f2083f01b180cdc1112062b051481862075b0009019081e04000a0015001980d1c0232020f01e481dbc0f2604a90806832c40e62072f03a0809dc04560235011f80934075a095103f4825bc1dfa02af031580a4420160a3f051340eb606420781065881dbc0e62072f0372813bc06c20e9b04ab8208c0c550347808c8083c0792076f03c9812a4201a0cb1039681cc40e5e0741072f8042c068e098b03ff82bcc13c203e9032d820fc0d5603ad02f7831bc0d2a0a5501c18403c0e7a037504cf809740c56002900058246a075b04a903c981dbc0f02032103f780d8c089204e7067f40d1e1cbe020f03c9832c40792072d03a0809dc068e05ef063781a5410b60a5501c18196c0e7a03750355809740c56021b0014808c4123a0297000581ff204bb0741012e40d1e04ee0e5f010781e4c1962076f01e481d040f02032100e5818ac04360231011a80d8419fe034681b0c1b940006069305674072e0f26074104a58141c17ad0119825481e4c0ede03c903a08198c1c06028b01b382d6407a603fd028b80276075a050701c3400ce002a0cb1000481dbc000a07410335809dc023206bf00198083c0396022b011b808fc049a0b69004e82c3c02d605ef05ed8196c0ca2061903a382bc2039706bf0335809dc0ede03c903a08397c06c203ed02f7809340dee06eb0378808c40c320605010d80cac196e062a8019c04640d6a06bf035e80014002a066b013b832c40012076f01e481d040cc603a903158086c006608010116805ec046a0237011f809340cb601cb0190817bc17b608ad030c8159c0c09003383a08198c0752062b010d80d9c0cd60277065881dbc0065) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4301e480024094a079503b8800140032033301078128c07f603d9013a82bdc07d609e106d3811840f06040703a0807b4037a010b054282dcc0a4e073901ba81b8c133e076302928055c0d5e012f03114128e08c207830203812940ee2079501e481d040a42057f054282dcc201e085b040c81ce406ea03fd037d81b9c0ec60837029281abc0c4601d900bd81fec106103338230812940ee2027503ca80f240e8201f306d382bdc13c2063506478189407d60655010d8032403b206ab03fb80dd402020b7280f9c1184080e077103ca80f240e82052102bf815bc16e6085b031a80dd4018706fb000a4010e000a0275000481e540e62072f0399807cc00860ee702d78170c0bae0643031c823d40bda) (ReplayFast.packedGroup 0 0x166e0df6))))
def a14 : List (Nat × Nat) := [(4,0x7e83e01e00d7064826410a07902c0140070035), (10,0xd4067030016c08503f81c40c20540280118070030), (25,0x14e06701fc0e406e03301900c2050027813408c0420110048014004), (33,0x1fa0f8070035c1920c004c82140f207102c0140070035), (78,0x70837c1b00d706983401920c404c82200c2019), (97,0xd4067030016c08503f81c40c20540280118082038), (140,0x1fa0f0070835c1920c104c82140e0054), (229,0x1d00e106b83241820b805b826410a061), (249,0x3f41e20e106b83241800a904c82140fe07103081500a0038), (302,0x1ae0c906082dc132094), (303,0x3541920b704c8214082021), (409,0xfe07e83e01e20e106b83241800a904c82140fe07903881500a0038), (411,0x1fa0f8064830016c0a904c821410007903401840b005402800e006c035), (419,0x74031416e0b0054822010a028), (432,0x11803081600aa03801b80d4032007), (465,0xfd07c03801920c0054026410a07f03c81c40c005802a0140070035), (470,0xf106c032416e0a904c82140e2019), (499,0x17409e04e024811405b), (502,0x1fa0e105e0274132085), (506,0x9403541920c0054026410a06802000e006a030), (558,0x7883601920c405482200e2029), (560,0x78835c1920b7054826410a071), (592,0xf106482a013208503c81c40d2054), (593,0x1fa0f807883841ae0c906002a413208503f81e40e807103081600a0038), (602,0x3e018007f03c81c40d006102c0104070037), (611,0xb0038014208003f81840b004f), (613,0x4d81800b6057029c0fe07602000e006e016), (662,0x1fa0f107002a410a06002080f406a02c), (674,0x7e83c419a0c904281840ba04c), (685,0xfd0788380152085030010407a035), (691,0x4a01e20de06b83541920a804c82140e204e01c00d405c028), (697,0x128056829410a06801c00c0052007), (704,0xda06802e81600af04f8264118085), (706,0x12806a83241800a804c82140e206802000e006a029), (713,0x3f41e80ec06c03401920bc05802a013208502a00b8058028), (714,0x36016e09904a02200c2021), (717,0x7e83e01ae0c906002a413208503c81c40d20580280104070035)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdde80e3c0024008602e7025381dbc000a027503ca800640792072f03a08071c201a052102c8815fc12a201ed01078163c05da022b012480914048e039b01ed80db40b1203e504ac8216c07fa036501b580ffc08960837053c822540b16058701e382fac043a0799023840f6e0df2020f013a808ac046e09670126814e40c460971029f80f6c0a8b05bf039881cbc0b56068104f88244c0c7e0733074d8066c02e2017f047e823ec11da0bf104ef8287c1285053f841b805ac07560648829cc1be4041e02750115808dc12ce024f01268076402f601fb02ac81074039a0831035d81b840db60ee3064c813760b32048581968380207370795067980f440a16095901c3817a406ea01d900bd8253a05db076f013a81e540e82040900df816a4070203d1010d82c840a1501ed81e481d0412a2076f013a8019c0ade04dd02f54071e00120043017381dbc000a027501e481d04038e020f00f6808ac046e023b012280934090a039b037c8259c05da06bb037281b840db60ee3064c8254418b205f50578825c40e8605988176c1d040792000500048010c05ce01c700f6809d4041e022b011d80914049a048501cd81be4046e096701768129c0ede045300c9806541d36031b04a58278c02da017f05248275c1d72059881cdc0db405ce079501e481d0419e603d100cc8064c0302017b035981b9412a205e1028580e240896039b03a68113c0bbd050b83c280d940e72036b039f8179c13960a5102ee41216041e0275011580934046e0333037c80994076e03db835d83b8c193205fc81dbc104c03260e2302a240cce07a205e9010bc05ec033101ed813a81e54081201ed00df806f419e603d1042d80e0c0bd2037500bd81aac101d01c7817680024008602e70002809d407920741025080ccc0df201c7010b811a41296025d028582722042f03c903a080d9c042e050b04ac4071e066606f900048010c05ce04a10002809d40e8201c70647811a40caa069504a5805ec0dca04b903db4071e066606f900048010c05ce04a101768001404ea074101d48085c0dca0a7500e38188c1a0a0948810bc0a2c06ce03c905ac80e841a0e0785025381dbc0f2a0731039781d040ade0cc708098330c0afa058301da80edc158a083f01c480d74089a021383c582932038f017b00ec81be40942027503408225c1002019500fd8086c042e02130126806ac033e061f02e7816940b76022b0108808341a7e03db031080744038e043102fa8394c0d0a0691064d40cce001200430173812840ede0005013a81e54079207410679817ac06ce03a902f08086c045a0237011d8091c049a033304ac8142c0aee101302b381aa40aa2044f80178226a066705eb0679809d40bd201d900bd81aac0f6e012f0080815ba05db0009002180b9c0ede0005013a80f240e8204f503738159412a202ed010780ccc128e0453012680f3e07a20b748199c1b9c04ea03c903a0810240b52085b07e482e0c049a04128176c1e54094207e08173c1e140ede079501e481d040642040700758255c0892050b029f80df201d7032103b7813d40a72037c8021c001404ea000903ca8006407920731039781a04008607710252803ac0666020f02278369c16520af701fd8278407d203eb01ea82504090a02e705a18178c0c6606f900ec8156205cf02750115808dc048206fb01e7817a405ce06bb0456801040bfa002303a281dfc083602ec8173c234401ce08c506e281844017a05fd017381d14119d03cf837d809d40456024f0123808dc0d9601d900fd81074079e06bb035981b640dbe013102e98259c115a05590020816640046074503bf80bb6064e02ec82e9c1a840e62072f0399816d40b9205e7048a8044c18ad03cf8115808dc0482079500748234401ce08c5006883714017a00b901e78259c0ab2059902cdc1d140b3609b682ccc1cc40e5e06810399816840b6e0bc104f94156604560247034a82774108903cf863680f3c0bbd048581e4812940f2a077101fd80f6415ee03eb04f08369c041e07410204807b4037e01bd008580e0c19e605e9029380dd40d5609c104cf4113e0666020f00758010c0ee20005013a800240f2a03c903a0814840ab2057f063481cd40e7a0a5504ac80e1c0812044f01ba808ac0ec602470357812140c66048780ec82b22090b033301078001404ea00090021815fc0f2a074101e481dc401d6052102ac831a40e7a0a550204808ac049e024d01208113c12b2059902c7812940df606e7007382314090e00bd02424121e04ea08c5046881bec0c2205fd020d814a2090b027500ec820c403f6083700b5810740756048702fd812140f62074506a080bb20b9b06e704a380904118a08d106e28093407a20c6d02ef820c40e8a05b984fe817a20b5307950204806fc1e2205e08199c03ac00120043025281dc4000a027503ca800640792073103978128406660da7057b80fec13c206350647817ac07d203d5032a81bec0d2a0941032580764094605ff03a281dfc083609b701938166e05de055f817383b62094708ad00e8807fe03fe01fa8230c1cc40e5e05ff03a281dfc08360327045740cce001200eb02508010c0ee20005013a81e54079207410290815640afe056f031a8323c0abe05eb036881bec0dce07d1034a8113c184a0735039d81cf402660763025882564070e06af005e8195406ea00e700ec8077602f6081a8075c0024008604a503b88001404ea0795000c80f240d0207410203811840666020f02518369c15ee03fb04f080fac07b203d5007582d0c0c3a0633031881aac043601d901f9808c40492024704cf804bc020205268075c1cc4008603c90004812940f2a07710002800640666020f025180fec0e5e0275057b80fa4128206cb01ea80fac13c2046103c18101c201a0681037d8166c128e024101218091c0b5206bb035981b640dbe06e30293831fc01d605cf02d2816ec0c46062100ec804bc0262010104ec403ae0df60275010d8032415de00eb00ee80764016e0c3682d4c1494118a05f502d1c106c1ea1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3fb04f080fa407d60941041f807b405da020f0115809c4048a024701cd80f1c12a2097300e88188c139e061104f7815941df6100f02fe811340b3501d1837c809d40456024f013881cbc0e6204a703ca84034110e03e9041f80fec128203eb04f08269c0f0a072d00ec8156403f60bd9020e807440b3605f504e780f6c13de05f281edc086c114503c7837c8083c04560237039781cc40ede04a708068221c07d2083f03c2829d409ea0c9904f78254c18b1039b83ca833cc0a1605e900ec81aac025e032581ba80404070d02ed813a8323c0bd6064b032a81a540df201d902ac8128c041602110230407b6064a006680dfc1dbc04ea07410773817b4037e06f9019f818a4129603a9027a8198419c6) (ReplayFast.packedGroup 0 0x6fe05ce01c700df84034131607ff04d38221c1652))))
def a15 : List (Nat × Nat) := [(33,0xfd07c035c1920c004c82140f207102c0140070035), (117,0x1e20e806c030415209904402140e2041), (223,0x10007f03f41f00f106c035c1a00c906082c0140099049022811008504001fc0f207102c0140070035), (238,0x14106701fc0dc061028013c08c00e), (255,0x9482000e206e03601a00a0030), (265,0x8003f41d80d505f82f017607c), (267,0x16007002000fe06102e01600a004f), (371,0xfd078835c1920c1054826410a071), (402,0xd806b83401920c4044013c08e007), (409,0x5801fa0f107003381920a804282000fe06102c01540a0028), (475,0x5801fa0f8078838019c0c904282000fe07903401840b005502800d4052020), (487,0x2c00fd07883801920a804281e40c205802a8140082028), (493,0x17e07f02000fe0790370178082037), (551,0x9702b80fe07101b80bc01c007), (560,0x8003f41e80f106a02ec13c09c04281f00a802c), (578,0x3f41c20c104e826410a01c), (579,0x14e06701fc0e2061028013c08c00e), (593,0xa804001c40dc068028013407003501800b4052008), (622,0x3f41c20c1056026410a02c0110078038006), (645,0xa603f41e20c9062830415008503881700a0028), (671,0xfd078833819208503081740aa04e), (674,0x16007e836819c0c104c821410007f03081700b00500270088040006), (684,0x7c033815008003c81d00dc06802f01600a004f01c00c0052007), (687,0x3381760ad055827811e085), (716,0x56027010a02c0110078038006), (717,0x76034019c0c905e02ec1600ad050027810a02c), (721,0x7e83c41b40ad054827810a02c), (724,0xf106c03241500a004c82140f2071034812006c018), (732,0xc905802bc1500a0046022009c028), (742,0x1fa0f807883501920c0054028011008504001fc0f206803081600aa05002080e006a028), (745,0x1980a804e021409e04b01d00a003c01c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5eb037380a2c06ce006b05ac82f741f8603a101ff8100c11a208c5060782f940bbe0dc502ee81d3405d20745069c80c9c05dd0023801b800fc000a027700048008c041e022b012680ccc05da03b70373818ca00470037001f8001404ee0043000481e5407920681039981d0400ea002305a1818d40c66028b01b3801ac02f6015f01ff8100c181e0be500f682c3c0f6e01990360820dc18d20243822f834fa03db068105a181a54049a019f01158339c115a0cef0305837140bee0a59017481d1408fe02ee80afc05ec0d560695013b81e540e820bc900808057c161e07b703608025202bf017b00d58067c025e0b3d04568043200470075001b800fc000a0277000481e5407920731039781ccc0e8206e7037b8057c0d320695034e806fc191e03ff020180a2c06ce006b05ac83f0c0ade0c0f05f280e1c074208c5007381d5c0eba0ab501da802f413aa02b3001180c34058a01d1817580bba02bf06f70373809dc0e820c23061282c3c0bfa065503a28057a037f0741034a81a7417920c8e803ac00dc007e0005013b800240f2a03c9039881cbc0bc605eb02f481b9c0516036705ac83f0c161e03a1046882314049a05df02ee8371415420745020d8164c064e05810597400de007e0005013b8010c0012079501e481cc40e5e073303a08101c0f060a8d001b80db410b60bdd0216810d4086e0389055381cf406ca073f003a8083c0456023b012180934026e069707098043c0986068b034881a3c0be201bf01c68182c0c3a0b6900e3c035c00b501bf813b8083c0456023f0609828fc0c410137839681cc40e5e068105a18304c17b10075831a8323c0c2600cd037681aa411020d2a801bc00fc000a02770004800dc041e022b012680bb40c66053f05ba400de0086000905468101c007e0005013b81e540d02074100df805ec03d20137001b82d0c0c6a06ab05e48130c02020095009781b04009301ab0587400de0086000905468001403d2017b0203800fc04ee001903a081b9c0dee01fb058782004066e01a701268067c043a0293018e8234401d200e701158034c00ea0313001b80b1c00920613034e82f22037f0005013b818cc0caa0fc300e8404de0086000905468101c000a0277000c81a040e82017b00f4804dc16860635035582f240202012f0123806ac098e01ec809bc101c04ee074103738071c161e031d07c48069c119a08d104628361a007f0005013b8010c0012079501e481d040812003f01e3804dc10b601c302f180f440dce0b7500d382344118a05df06e2810d40fb5013783ca810240212027700df806ec036a01c307e480e040e72073f009b818cc0a7e06e7037b82dd4034e08c50073803640bf901378107809dc0f2a068100bd80bb4034e024d00d582cdc04620b3d009b818bc0b4e05bd02e88182c0c620779054c810c2026f017b037381bdc118a00e9007380954017a013704b5812c40e0e05fb02e5816dc086101bf83ca8178c19e6033302f481b9c034e01ab00bd81aac037d010981ba80424070503c78204809dc0f2a03c903a080f1c03860bc907e480e0410b606350647819540c960739039f81b9c0dee0695035582c3c1a5e01a70088817fa078f040903ca81cc40e5e073303a08178c19e605eb037382f2417ba010902f4805ec0d560b0f00d3806ac037f08d10462804bc021b0dc5054c400fe0e82000903ca8102402160005013b8010c079207830546806fc041e010d001f806ec036a01c3054282dcc17920fc9042d81cfc06ea03c700c580c740dca000301728104c102e0fdf0163806ac0a7e0b3d030740f1e041e03c703198188c0dce052481e3c083c04ee068100bd807a405da024d00d582cdc15f6096b009b8086c0e0e05cf02dd810c40c4102ed80bd82c3c033206e701c640436037e020f002180024151a078302048001404ee079501e481cb40e62072f034081d04021a036d0216810d407120365039f82a8c1c260b4305ec81b9c02d60b7500d38093411a20b83030440436037e020f002180024151a078303a081e540812010b0002809dc003203c9034080e6c0316031d055181b94000607ed039f80b2c058e0a85028080424021a0509040b810fc0a7e0713058780bb4049a0b3681cdc083c073606330311814fc187e0b8281cdc083c04ee017b00e381874071a021b027c4071e151a01e903c1809dc0dce01fb05878069c11a208c50304804b40be901bf802180024151a04090002809dc0792072d03a0806fc03860a8505b982f2410b60a9f01ba818d4191e017b00f481b9c0cf101bf802180024151a0783020481e5407920731039781ccc0e8201bf01b682f74085a043501c48323c0e7e0e1280dfc010c00120a8d02048001404ee001901e4806fc0482024d00e8805ec161e07b7036081b9c0f9601c7030e407460c6606e704688231409d501c783ca807a4038e01fb004a818d2037f0043000482a340f0604090002809dc0f2a001901e481a040e820b3700f681b0403a201bf00c580c7415460f8903f681cfc059602c7016682a140212010d00dc806cc0a12043f038980bb40c66063f030882b6c197200cd0354834aa05db027700bd82c3c033a01ab05dd825ac025e0b3d0355818341c1501d183ab81b0400860009054681024000a0277000c80f240e5a0741010d808c4042202ed031981954153e028b06a2826f4034e01d08176c1b0404ee0731039781a040e66017b00f482c3c03f601ab05a1818d40d560c050084804ba03db0043000482a340f060005013b81e54003203c903a08405c03da01bf004a818d404eb06550137c07a403f5009581e481d04012901fb80bd809dc0dce03db013782c3a037f061d0373806fa03db027703a081b94037e0b9901088071c0c66065506a280a2c034e09c300e8c23140bf901c78372809dc0e5a068103a0805ec161e01e90137806ac07b60b43031a81a4c173609dd044f82f22037f0741030e818940c46028b05878270c034e0c1a8021c00240f2a0019000280f240e62072f03a0809d40086076f025381e14037d) (ReplayFast.packedGroup 3 0x8760d020b43034a809dc032a01930547820dc0e9a0cef030581bac199d010f803a8008c06da0037001f8001404ee000901e481b9c0dee010f0647811a40d2a029306118309402660195046f8106c030203c1010e808b4048202370073802f41a85010f80048001404ee003f001b8008c00ea06e700878100c07fe06f701b681e540792073303a080d9c00d60fc304ac82f9411a208c5034e8109418460b0f06a28065415420a8f011b81d3c136609bf04ea4043e0dee036d000481e5407920731039781ccc0e8201bf01c48216c17ba0aa70613830940e72073f0647817fc021e04b10348802f4142e015f80788039a00eb0023001b800fc000a0277000481e5407920731039781ccc0bc6))
def a16 : List (Nat × Nat) := [(17,0x3f41f00e006b83381920c004c82140f206102c0140070035), (27,0x3f41f00e006b83241800a904c82140f206102c0140070035), (31,0x3f41f00e006b832418009904281e40d206102c0140070035), (33,0x7e83e01ae0c904c82140f207102c0140070035), (36,0xa7838010007f030816009e020), (58,0x7e83e01c00d7064830013208503c81840b005402800e006a028), (74,0x3f41d00d706a83401920a004c82140a8018), (132,0x7403601ae0d006482200d2047), (134,0x1fa0f107403400fe070037813c05c02c), (135,0x7e83e01c00d7064830013208503c81840b00540280104070035), (155,0x1f00e0066030010a08003c81a00c205802a814006a006), (175,0x94830010004101e00e0060020), (223,0x7883a01920990428150052009), (227,0x12e05701fc0dc03701800bc04c00e), (232,0x7603ac1780bb05802b411802c), (246,0x2c20fd07c03c41d80eb06c03401880c0054026410a08003c81c00d005802000e006a029), (253,0x1fc0e003f81e40dc06102c013c082037), (270,0xb003f41f00ee07003601a00cf06303101800a804c82140fe07903401840b005002000d4052020), (289,0x7e83701aa0c905a826410a054), (311,0x1fc0ef07001fc0f206102c013c082037), (314,0x7f03bc1c00d406701fc0f206102c0150082037), (461,0x1fc0fd07c03c41c00ce064830016c0a904402140fe07903801840b005502800e006a028)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x639013c8083c016e01010314808740be207cb014680a240d820e62810ec000c097e06e3073140826080e0741029e82f2203a70783031c8083c03a60603020d83e241bc2010103144074e1aa20639013c8083c016e010103148405c154606c1039d80b04118a05f1007b8266a020302790078c032414860b828018c008c0086000903ca80064000a03c9039881cbc0e8200bb013c800c4043a07710252840341b4e0af701fd827840bd60c8f01f480fac07aa0941032a81bdc0d2a064b036581aac020204090234803c40e8a077f020d826dc165e0d7302cd83b6405f20d2f017881b8c0393073b03e8403c60caa064102ea817040b5a05eb013c817fc18c600b7069783b8c115a01c900e981b640dbe02090078808dc0276085f054d808b410d2025506084040600120023010e8369c008601010136c0bac0bfd010180048008c043a0da70647812940792077104f0819540d56079501fd80f540c9600bb0018817ac0d2a00190002809e415ee03eb005b8007c1a5e06e302938070c02020b6d0078808dc02760a95042f4087600120023005d800c4000a027901e481cc40e5e07330773817b40cc206f7034a80a2c06ce006b05ac80e84043a040901ff8100c067e0c0f05f2818a404be045906128033401a60603030b837140e8a02e9021380c0c04d70f4f01774087600460661003580d9c1dce0009005d800c40bda0695037b8001404f2004303ca80f240e62072f039981d0417ba0bc901c48196403860373035580cfc0c52025f022c83094185600cd030181a9c0c2e0dc504ea81f6c0586020b821382f920177063906d3818d200630043000482a340f060407001181e540032000501e4809e4006201bf037b802ec0ee204a506d382bdc13c20b45052282ce4191e03eb032a8192c0bfe041d0355807a418860dc90371809ac170e03db0312402ee080e0741033082f24038604c3034d400c604f20a8d03c18101c0f2a03c903a0800c40ee204a506d382bdc13c20a45080b80fac0caa05ff0312807a4016e005f806480f6c006f026d042f400c6080e079501e481cc40e5e073303a083b9c0cc2028b01b3801ac17ba09c301c4819640c0603730355807a40de600b706078363c17ca0427030b8033410be00f506d88016c0c520031018e8233200470043000481e54000a03c9039881cbc0d020277001181dc4094a100d001b8082c041e021d002f82d0c0d2a00bb0204808ac1dc6023702fb8339c0e8a077f020d826dc0c160d7303a480be4018d00bb810e81a0400be0b43034a800240416038d0107800dc00460005013b8010c01760ee30175817da0177068105a181a54094a077103ca80f240e5a0741041c80424038605f707e480e0410b60631039e818cc0d5600bb037281f440ffa061d014b8034600520921058d402ee14fe0830802fc08740416020f001b80024004604a503b88001404ee004303ca80f240e8206e7037b8149400be040902018251c04820237012682344118a00e900738259c1b8a00d30068802ec017a00b9070080f040e8a041b04db80bbc09620a53039d826fc0c12069903e840f061b8a073302fa817cc0b320695051e82a5c0bfa02b304188046e106e0c00802fc1b9c04160009001181294000a0277002181e5400be094701208093411a208c506e28291408a207db02f9810d40565005f80028082c041e06e7010e81bdc0a4a074101e48008c006e03270004812940ee20277002181e540216083900848070c1f920381042d81cf400be0779008d82314016e001f007b804fc076e07d1026b8266a076f0623059e81822023705fb02fa817f41b8a07d1046881ab414ea011a802fc083c0dce06f70292809dc0e5a0731039781144083a03b5002f830d4189207d1035b82f640006082c81dac083c0bf602b302fa805ac035a099f03e8408760e8203c90011800dc0416032703b88001404ee000902f180874081205cc8193c1dc40516051502ab831a2043b003702f181b9c0012020b01e88008c0ee20005013b8010c0f2a03c903a0808740b9a010b019380e9e05d605dc8193c178c041e06f304628149402a205e104cf8051405db028d03e84082e006e00090011812940ee20005013b8010c0f2a03c903a0801d40bd60635064781a540dce06f7004e80bb40812013303bf8106c136e0d7303578082c086a0437030980334074d020b83a28323c0bd607710806809dc0e62072f032a805ec03d2083102ac820dc0416021101fe82afc061b0aa903e440bb6008e02eb83bf82912008f05eb031a81bdc0dce0c8f034a804cc0bfe01c304628007c1f9200f100238192c0d120c42804ec18d40bd601a7061182314107205fe803ac1dc407920741014580d9c16b203d301fe802741b99003780048008c094a077100218001407920741020381e0c16720a45001b801d4129a0b86803ac083c083a0783020382c4404ee007501c6818c40bee061d01f981a9404360e1c803ac083c0f0604070588809dc0dce0075017581bcc00be052501f98188205d706e702fa80acc0a4a0ae706184017e0dce020f013b81bcc118a0525002f81882058b06a506bb40ace185205fd00b5820c2043b074102bc82f2200eb01a7012682314170605f4801bc00240046004303c18101c1672041d05228129416220005013b81d04006e06350647817fc0c9606e7037982314016e06a500798014c0582003f061a82a8a007f06350462803e40de60625010d803240a4a0aab00368310c0d0600a2801bc1dc40f2a074105e48141c012900238002809dc001207950340800fc006e0023003a8083c0456023701268043c03da0b4301c681a5419ce019307718182c1b8a06c104fc817da03db020f011580934046e0241039681cc40e5e06e7060981bdc118a0c290073835941aae00bd03a282f640ae604b08087c0f3c0bc50075801180db4006e003f0002809dc0086000903ca80f240e62072f034081ccc0e820075008782d0c0c6a028b01b3801ac17ba03ff02018303c17ca042500f6808740d8206bf037280cfc1bd5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x74503bf8106c0fb6045100c38251c108a0241011b8009c137e0617025881ef405f200bd070c81d8a030f0603020d81dfc0e8a0639037b809e40c8605d702e1816bc0f2a03c9039781a040e6607410084806ec036a01c307e480e0410b60383032780da40e7e065901b9812c40f7a087d00f4802f408fe047703d6810fc17ca0c51017c81c540ec60d39036080e9401ce0829009f8061c086102e58773817b40d2a0639013c80f240e8200b70771804040386062907e480e0410b60293032781cf40cb206ab0697809560d8206e3015a4074e0c72027907738083c07920741020381e0c151a01d3037b809540c06041b015e8378402020629018e80b94058e06170066807ac13f602c3807a8217a04ab) (ReplayFast.packedGroup 0 0x5cb001903a080b940c06))))
def a17 : List (Nat × Nat) := [(17,0xfd07c035c1920c004c82140f206102c0140070035), (24,0xfd07c035c1920c004c82140f205802a0140070035), (27,0x5fc18008002080f8078038), (31,0xf806a030016c08003f81e40b005402801340700350168094040007), (35,0x74035c1a80c906002b015008804282000f206102a0140070035), (47,0x3f818008003f81e40dc05e02080f0070037), (58,0x4001fa0e106b83541a00c904c82140c2054), (78,0x16108003f41f00f106a03401800a804001e40b005401c00d4040008), (93,0x3f41e20c004c81800a8040), (104,0x54021808c03801b80d405a02900b0038010007), (120,0x3e018008003f81e40e805802080f0070037), (128,0x1f00c003f81e40e805802080f0070037), (135,0x2c00fd07883801920c005402140f206102c01540a0028), (141,0x10007e83c41d80e406802f01600a203e01c00c205d), (195,0x10107f03f41e20ef07403801ae0c9060026410a07f03c81a40c005001c00d4058029), (228,0x6c02dc14a0a004c822010a018), (233,0x1fa0f807883801ae0c906002a413208503f81e40e006002c0154070035), (246,0x1fa0f807883801920c004282000f206803081600aa05002080e006a029), (260,0x7883541920a904c82140aa029), (261,0x3c81e20ef073039015e0a2), (270,0x6002a413208003a015408203801a80b4052019), (298,0x36013209604a0220082021), (309,0x7e83b01b40b005782b4154092047823011402c), (310,0x7e83c41d00e106a01c00a802c), (345,0x2c00fd07883b419c0ac03f81e40c205802a8140058020), (353,0x4bc18008002080f8078038), (354,0xa083f41e20e806602c010007003081700b0050026811005a020), (370,0x7e83e01e20e8070035c1a00c906002a013208504001fc0f207403801800b0055028010407003501800a4010007), (373,0x1fa0f1074038415a070), (374,0x6c02dc1400990440214030015), (390,0x10007e83d01d80e106f83701b40d704e024811407c), (403,0xf807083601aa0c005402641100850308154070035), (467,0x7e83c41d00e105401c0058028), (474,0x3f41e20ed06c035019c0cc056028013209404401fc0f206102c01540a004401b00d4058020), (475,0x14e06702d815c07f030814008c036)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5cb02fc816840b6e05dd013b80f3c10f20265011a808dc049a05fd01b680f6411220add02f983ae41266042d04a581b9414ea000303db82794003a08df059a410b610f20237022981aec196903d982fe817740c060277043c80934046e044306148388c02d606bb03728066412a20a8f065a826ca079f0277020180ffc08120785025381e540e66074102ff80ea400d605f5060782f9404360455021381094045a05f302fe809c4078f017b04d240ed601a60009001181e14094e004303ca800140792074103ed8114408360c290301809dc007a05dd01a48083c02d603b50711808ac04ca06bb0372808dc0bfa0951057383662076b0603013b80f240e62072f039981d04021201c301c08216c0e7205fd05df805ec03d206af040740d260836079501e481ccc0e8205ff0104c0d9c00d60edf01c4400f61852041b03c281dbc0f2a03c903a080c8412ae07f102248120c0902010d0107805ac07e6030b0104800f409860879015780c9604920cde8185c0c840f0a076f01e481ccc0e820c9f080b8233405fe05f503d28281c0be5010d869f817fa01a70009001181e1400860005013c800c401a60409008683b9c0c0605ed03a2829440dee073b019f809740c51010d80048034c080603ff02048010c00460005013c800c40f0a04a703ca800640e6606e700868304c128e0c29012682dd414160d65041b80cac1801010d813c81e14094e07950399804340e8a032b020d8294405de0455039d81eb404ba0be5003581e1a026b06f702f5404360f0a04a703ca81ccc0e8205ff01d4801ac0bea0c0f05f281154084a042900fd817f201a7000900218008c000a0279001881e14094e076f03ca80f240e82045105888106c1852060302ee81b9c01a6020f0609805ac021601c305ba82f240702085b012681cf4170603b48069c1dbc0f2a074102ff82f2409ce00948018c1e14094e076f01e481cb40e62072f03a080c84080e030f018582c441dce0bd9064781b9c07e6016b01078205c004f028d000180aba0047000903ca8001407920731039781a040046003101078009c0ee204a5080682ca415e609e101f481d9c01a6010d0204804d4168605e3034a806ec06230ee30182c089c036901bb80aa817da026b000900868102401a603c9001381dc4094a0795080681cc40e5e0023059482bcc07d20767036580fec07aa03eb04f0800c4041e000503a0809e4128e02410123806ec016e08c50080838540d6606d9036f81b8c1dc60cf302f4817840ba607d1009a81cf4064901bb8002809e40012010d0204800c4128e023701ff8034c0792002703b8812940f2a100d039881cbc00460b29057980fa40ece03eb04f08083c0086072d0399805540bba05fd02d0816dc078206f70489824441422055905c782f6c1d7201e902fa8371406920a3d018280a4c1ae6078d06078055e08ca031080aac1e540e62072f03bf8106c027f0b2f02cd4043601a60027001180f24001204a503ca81dc407f603d501ec82bcc07d609e106d3800c4041e0043000281a040e8202eb008682d0c0bc606330318817dc0d5606950352804fc044e01b50085804240386100f04cf8055402ae012100978107403d20a0e80dac26e4045d013f80048010c004e02eb0086817dc004603c9025281e540ee203fb01ea818c40d4a00d302f181bc40d020b43034a827840c6606ab02e8816f40b4e062f080681cc40e5e0b29057980fa40ece06cb01ec8369c0062020f000c800140e82030307718149c021601bb00da8267c02aa02490493804941b3e0b37036b81b741611010d80048010c004e02eb006980f240ee204a503ca840340e62072f001182ca415e603e903b381b2c07f603d501ec80fac13c20da700188083c0032000503a0809e4027e010d01818149c07020003037180dac028a015180a882312060701c3034e83b8a021b000900218009c05d604a5001180f240ee209e103ca800140bfa030300f3804320607072d00048010c004e02eb02d081cbc0b6e0731039980f240ee204a503ca8403400460b29057980fa40ece03c104898244413c205fd03a08001400620da701f580fec07b203d503658034c027e06f7013c8083c0606055881e0c172c0bf20bef033a8239c1202090704ad8241411fe03a5833980e8611d6036985f9823bc11e20331847e81b1c1411030380048010c004e02eb02db816840bf2002301e4812940f2a077101fd80f540bf609e102fe8172c0e82000500188369c16520af301f580f64201a0731039780fa40ece06cb0069804fc04f2020f000c81a040216010900dd806d40386052704cf8055c049204d2809fc17a419e606ab013c817740de600b7018181de40bbe00cd00f38217c01ea013f0183c277400b5030382f3817740d4a05e9013c81e540fb60b3900f48107405ca09470636809140db206df0174c174c024502e582f4833cc0d56010b00848200c0283014100974034e004e002301e480024094a079503b880fec07aa03d9057980fac13c2003101078010c000a068103a08101c0f060a8d052282ce4083a01b9006982d0c0c66063102fb818740d5601e901f981a9404360121012280504045e01d38084804ba03730783020381dc40792074105c380a4c063a10170261829c40367073d05424034e000a027900048009c0086040703c182ce4083a0a4505468008c079204a503ca81dc407f603d501ec82bcc07d609e106d3800c4041e0019034081d04005a00b700808187c0b4a05bb03108173c0c4603f30352807a402420155012280504133e0947059b8149c021201b900d9810c2005b027902fa817f4170601e9013880f6a004f003101078008c00860009000280f240e6607410773818e404f201d302f681bdc0d2a02e5020480ffc08060947019f83b8c108a0241011b808f40c5206030013800b4137e029303a281dfc0c2e04b103de80ba4066200bd05f28039c10be0465036081b8c01a6031103e880c1c15a102e5801183b9c000a00090021800c403a605ed034a818e40dee0279010781e5405c9) (ReplayFast.packedGroup 2 0x85b02fe805ec0059003d83b780f240e820321001e814dc09de037c8069c002400460785025381dbc00860795000c80f240e5a072f039981d0401a6026503a280cac08360a5104db80bbc06ba0953022a81cfc0d5e0769052982dbc0f12097501aa8151c12b10265800480ed4080e0409001181e14094e004303ca80064000a03c9034081d040c06))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e901be8070c01f608790122809341b1a06b9041840df60ede03c9039881cbc0e66074101c080e0c0e72037305df810fc110a02ff04d5409960792074102778158c12a2) (ReplayFast.packedGroup 0 0x99604ca0277001e817741852016b020880f240ede04a703ca840340bfa))))
def a18 : List (Nat × Nat) := [(17,0x7e83e01ae0c9060026410a07902c0140070035), (19,0xd805c0280132088042815406a015), (22,0xfe07c03bc19c0b605601fc0f207402f016008202c), (24,0x7e83c41c00d7064830415209904282000f207002c0140082035), (30,0x3f41f00f107783b41d00e106b83241820a904c8214100079030816006a02c), (105,0xfd07c03801ae0c904c82140f205802800e006a02c), (134,0x7a03701920ac04c82140a802c), (154,0xd40540150082031), (159,0x3f41d80da06803381920bb05802b414009e049022810a02c), (160,0xa683380dc05e028013c08c00e), (168,0xaa830010004101c00d405a020), (170,0x3f41e20da06703241760ad050027810a02c), (171,0x79835c17c0b7059029812c036), (217,0x7883601920a904a822010a048), (218,0x7c02a00f207603a01a00b003801a80b4052008), (220,0x7883841ae0c905b82a4132085), (221,0x7e83c41b40ce06483001760a004f021408002c), (233,0x29c0e806c035c1a00ce06482200dc06902f014009e00e), (260,0x1fa0f107683a01b00d706a83401920a204c822010a054), (306,0xfe07e83e01e20ef07683a01c20d706703241820b0056026410a07f03c81d00c205802a814006a02c), (370,0x1d00d806b834019c0cc06482a011008503701b00d205e02e014005000c), (372,0x5301980a804e02140d805c028013c09a03a014007803800c), (385,0x3e015008003c81d00b004901c00d405a029), (386,0xf805402040fe07903a01a00b003801a80b4052008), (387,0x14e097033815c06e02f014009e03e01800bc01c007), (389,0xf107783a01ae0c906082fc1580a904c8214058028), (392,0x7c02a00fe07903a01a00b003801a80b4052008), (402,0x2f20d404c825410a07402e01600aa044), (408,0xd8e5be2c9836817609c), (420,0x1fa0f107683a01ae0c904c82140a802c), (436,0x1934b7c59306d02ec138042), (446,0x2000fe07e83bc1d40e806d035c1a00ce064830416009904281b8090040), (464,0x1894b7c59306d02ec138042), (466,0x1844b7c59306d02ec138042), (480,0x2c983681760ac051027813802c), (483,0x2fc0fe07782000fe076030813c06e02f), (487,0x3f81fa0f807883a41ae0c906082b013208503f81e40e006102c015007002c)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x100f00d080ff4106e0831031181924058a0b5480e5c0c6c03950121829b80ed2005b000900218008c0f0a0b39020e8129c162208670002809dc00420795000c80f240e82002d006b817a419e605e7010780f4402f606ab00f481a9405ca022b01228091c02420425809780dd4154d002d83c282ce40822086701e481d0406420c9f07708028c13fe08cd039f80bf4005900318002809dc00420009001181e14094e004303ca80f240e66074100188102407fe040702018067e033e036d010b81094086a020f077181aec0d3209510229410d6004206f10002809dc004603c903a0801ac08d20c8f04a580a4c08ca06950372812e411be03c48212c001404ee002300048006407920731039781ccc0e8205b502cf824540666020f01e8806040456094b012681ee2030308e102e4809dc0bc2021b0116808fc049a019900c98060402e2017500bf81b84131a0297014882d4412120bbd04858240c07bb067103b282ed411c903338035817aa042f0c0f05f28109408a9019f8002809dc0042002303a080ccc042e094b01d481b9414ea09d707718067c041e0b0f032a4085e06660005013b800840012021701078114c0d760ee2810bc0084066606f10002809dc0012002303c28129c0ede004303ca81ccc08d2006b060782f9408aa07a9021a808dc033e022d01158086c1cca062301ee8085a086b08ad04eb81a740add03338002809dc0012002303c28129c0086001903a0817a402f6033302f08252c075207b702f5809341639033382f4805ec04ee079503998086c045a027101268268c066605df02f5801ac181e0be502138115200630005013b800840012002303c28129c0086079501e481cc40e5e073303a0800c406da085b05ee82b9c07120aa7039e81cfc04ba00bf03788070c0d3a035f0216c316408d1035f83b781d040642013d826180aba017f000900218008c0f0a0795025381144083a0b110002809dc004207410770817840bce00d7010d81a9402d6020f070e400c600620009001181e14094e076f03ca81cc40e5e0733005f80c6c04ba09e304ab81cd41da500bf800481e54004604a703c28010c0fb6003101af80ed408a2041d05888001404ee002103b78006407920731039781ccc0e8203d9010780c0c07020383039c80dac06e6037505df802fc0c460649029f8086c0d4a0c4f057d402fe0d5e06f1020881e14094e017b00f4804bc087e013d00d580bfc1d8200bf01ae40f66004206f10021800240046078503ca8129c08a207db0002809dc0792073303a080f3c0412046881e7c1e540792074100848070c17920655075f8323c02f601e9009d8253a076b076f01e481cc40e5e073303a080c8412ae0449026180abc05620735014882efc14b60ed881afc00240086002303c281e54094e0451020e82c440fb60005013b80084079207410051817a40bce017b00f481a9401ae020f01e880ccc05ca08be806bc1e540792073303a0808240bd500a383c281dbc0e5a072f03a080c84193e0957035780bfc12e9003180048010c0046078503ca8129c08a2041d058881f6c000a0277001080f240e62072f039981d040dce0031005b80cf40146036d042d82f740712073905df81abc06be030301078035a06bf06f306798179c0bc2069701aac1a9411b60b548051c1bcc0dce02ef005140cf60e82031b04a58139c17ad02ef805b81b9c03420b0f031183b0c03cb00f305aa40686016e01a700d082d54192a0620806bc06fc191e062503258034e00520c9c8051c33cc0bd205e70355805ec03d20b0f0352806ac125606850097400860012002303c28129c0ede004303ca80064079207410069800840e8a032b020d82944148a09b70177835cc0e76073f01ff8294c04ba00a304438278407d20ed88051c1eb40e5e0733001680d740f12076905b78152406a9002d82b1815ac12b2043e8010c0f240046076f00048129c0f2a00d3080681e14000a072d039881cbc0e6605a102db800b40812040702ee80084131607ff04d38221c165203fb04f0817ec07d203eb02fe82504078209130488828440d5600a304f7809940be60ad90593817d2014705fd02ff8101c0bba040901e481d0404f206f700a580cfc12a205f48010c0024005a040702ee810240792002303b78129c0f2a00d3080681e14008600190002809dc079e08790138808dc0476002106b98028c04ca05f500f2817f4112205f306cc8009401ae080480f2c09dc02f601e900f2409960ede0731039780c6c04ba0957019e8289a03cb076f039881cbc043609a50577817cc01b6035d041f80fa4160500a3801080024005a040702ee81024000a0277000c8010c004603cf043c80934046e024102e58034c07920741027781b9c0dee0951074d807340bea0b93006480cfc02fe0a0102cc400860012002d02038177408120005013b800640086002301e7821e4049a0245011f808ec046e020f01ff816840bf203c903b78129c0f2a00d3080681e140e62072f034081ccc0e820443060781c5404ca035f01f280ff407ae048304a9828540bea05f3056c83ae41b32021b006b800940d62004500518016c14ee002100f282ba206bf0c2900b581064083a027702ee817f4056606b9035d81afc0dca012100918211412a200fd008a817d4067e030b8015831da04cb0c2900b58106408220277037382e4c0566083100c080db4112a003d82b482faa005b05b702d080f240046076f00048129c0f2a00d3080681e1400860019000281cb40e62072f03998219c1672041101a48083c007a0887059480fec13c203e901f581d9c090605fd01e0807a4122609110355809941422002d04f7828c412a6037d02f982b64064205f500e1826c2005b05fd00f481e540e820279018781bdc005a0559018d8070c17ad026583c28177406160321018780d7a007b000900698010c00460785059c80d2410ce04a7000280f240e820277001e8177404ca085b05738141c0386069d04a88316204cb0005000c8008c01a60009002181e1410ce0b3901a48083c04c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd7300f482e6c02620aef013482d440e2200db05de80d74065a0902806ac33cc0bd206ab03ca81ccc083a04190607820bc0bce0803038a8048c06d600fb007e804540226038701ba804bc03c60baf006a804860e060266805fc01d40bd5002d80188001404ee002100048008c0f0a04a703b78010c0f2a03c9039881cbc0e66074100e5800b406da085b05ee82b9c07120aa7028381cf40e7e02af005f80c840de2069d00e1810b2005b002300188072c0012004303c282ce40822086701e481dbc094e079508068001404ee0021000c800b4024203d9010780c0c0342037d00f5c07ac03d202c5821c818420343074101e481e540702036b00e581e141672041d025382c4404ee076f027781b9c016e) (ReplayFast.packedGroup 0 0x1b7026502f08086c01aa))))
def a19 : List (Nat × Nat) := [(16,0x7e83e01ae0c904c82140f205802800e006a02c), (22,0x1fa0f8074035c1920ac04c82140f206102c0140070035), (24,0x1fa0f8070035c1920ac04c82140f206102c0140070035), (30,0xea07083681980cb06082280c2041), (81,0x3f41e20ef06703241820a904c8214080028), (95,0x8003f41c20d7068032415009904281840a8028), (105,0x54014009a03801b80d405a0290100038010007), (106,0xbf053829812c07f03f41e20ed07303601ae0ce06482b015008804282000fe07602f01700aa05001b80d406002d014007803800c), (107,0x3f41e20ed074035c1920a804c82140a8028), (109,0xafa17e0a7053026c12c08003f81fa0f807883981c20da06c035c19c0c906082c01580a8051028013208804282000fe07903801a00bc05c02c01540a004f02000e006a03001680a004401e00e0038018007), (144,0x17e07f02000fe07602f00f807602b), (158,0x1b00c905c02a414009904a0220092029), (192,0xafa0fe07c03981c00d806b831816c0a805102640fe07903401840b805802800e006a028), (207,0x8003f41f00f107303901c00d806b83401920c105802a0144099044021410007903801a00c205802800e006a02d), (242,0x12d04001fc08203c01c00dc05a020), (245,0xf107783380fe06f), (267,0x4001fa0f207883981c80d006782c0144070), (306,0x4001fa0da06b83241820b7058026410a040), (354,0x1e20ef06701bc09c02e), (375,0x38019c0cc05b02b010007f03601840b004101c00d405a029), (389,0x158072035019006e02c014809c00c004), (409,0xfd079835c1920a804c82140a8028), (414,0xe806b83401920c105b826410a041), (426,0x8003f814009a04101e00e006e030016808001c008), (431,0x6c03241820a904c8250092029), (474,0x4001fa0ef074035c1a00ce06483041600a904c8214080029), (487,0x7883bc1d00d7067032416c0ac054026410a07f03c81a40c205402800e006a029), (494,0xbce57d054028813a05a01d00a003c01c), (530,0x29c0e806c035c1a00ce06482200dc05e028013c08a00e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f80ca8006604b2005a8004c00140792072d039881cbc0e820019000481e540086002303b78129c0f0a0021001480cac083609b7022881154081203ff0203800ac201a00410378801141316088705948278407d202690012825e41db2007f030f816940b7605cf031180d7408720279000f401160e8a072f0399815340a9e035d017f8389c191a02f1039f82562008303c9001181dbc001204a703ca800ac201a004303c2800a40836045102038102408aa09b7019580064000a072d039881cbc0082088705948278407d6026904bc817a40bc2035d00f48086c04f200c90577401060056000900218008c0f0a07950253800a40836045102038102408aa076f04db80cac0042054d00f1800b60412035c8015c00240086002303c281e54094e0029020d811440806040701ff810240042000501e481ccc0e820041013b8067a0053002100048008c0f0a04a703b78010c0f2a0019000280f240e62072f03a0800b40082100d04c58221c165209e101f4820fc04d200d50378809c40052040901ff8100c00fe020f0015835cc004a061f02d2816ec0b9e062300f48007c04f202730645827bc06ba043f0403836940911001f81078007c0de203eb01e481a040e820ee30181821e40ab206b1034c808dc048e084d0022804bc06ea07dd01c380ef40e7a07fc8012c1dbc13c2100d039781cc407d2083f013481bc400fe020f000f80fec128203eb010d806d4045e0699011b825cc008a00250091809e404e609ef01ae81844100e01e9024483694087d0123800f81bc40436022f011b80114004a023d0120827840e62072f077c827bc06ba0611019c807a415dd002b81078007c0de204a703c281dbc201a0b29039781cc4110e03e9041f809a407f6094101f582784134e07ff034081ccc083a0c0f038a800ac0c3e05a502dd8173c0c460621035283894024602790113827bc06ba01b5011781824067206b1034a808e40476024700f383174135e005b009dc1c7c0f89012384d3818840d4a05cf02dd816940c3e020f000f81bc40ffe0731039781a041dc60879034a808dc04720245002283724105e012304f781c8c12ee06088015c083c003e06f103b781cb40e62072f03408086c036a022f035b81a640d2a0237011c808f4048a082f04b982f64008a096704a281a7c18f20e250091800ac0e0a00a7839181f1200ff073103978323c0caa0625023481a540d56027904f782c9c0c25002980048010c004604a7001680f240ede000500108010413c2072f039881e54201a088701f4820fc01aa0271000f81e141652026901fd8250407d609a703ff8262c10ce0b39020e811ec0052020f003f80c440d32069d0807401fe041e072f039880f240ede04a703ca8403407d2083f03c281cb40e66074100858070c07020383080781cf40e72037301dc8000c133e0bbf0607829a4029e0ed904bc80be4063e007f002bc0c240fc50029800f81bc4191e064b032a818941d7e06a50355807a40436002900cd8029c02760057002982e6c1995027183c28129c0ede079501908101c151a03b501b1814d4089100d5801180024094e078501e481dbc0f2a0005002180084005a0041080682ca40e5e0731044380fa4107e026904f0800640e82023f006a8178204d3076f039881cbc0493031b0458403560f2a07ff04d38129c13c2088701f58262c0bd6020f02f381a94049204090679817a40d56072f03988403407d2083f01fd825040f0a021b0117808ec01aa027904f780d7415ba05df019c800bc0fa500d583ca81ffc134e088701f58083c0bce06a50124810240436022f01238091404720271012080ffc0bd20785025381cc40e5e0a2902ef827bc0de600b7006482d541402085d036c803541ae502498679817a40d56078503ca8219c167201e9020e80b9404920267811580996044e022e8124c17a4048a024702128200a047f0785025381dbc0e82032105468327c06c60209817f8323200830ee7001881bc4003e0695006d80824081203ff020180104046e023f010780c1410f1023f8773800c401b6069503c28129c0f2a073303a0819840752006b03148303c17ca0217022a810a4084e0659030b81aac136102098773800c401b60695000f81bc40f0a04a703b781e54079207410228803f4041e020903148086c033601b503558070c10b606588104c083c0ede0741018d8252c04ba033d05eb8254c0006028900e18366a0337069501e481cb40e82021b0014806d41636010900e18248407020125814b8002e00160113839e80ad201fb079501e481ccc0e82020903304036e0f0a04a703b781e540792074101908101c151a030f04ab80ed40892036d01af81cf407110031877381e140ede03c9039681ccc0e8205ed01908101c151a0c9f080b823340c5202fd03d2832ea005b002100048008c0f0a04a703b781e54000a03c9039681cc40e5e068103a0809dc0062100d001681024080e00fd006d80f9407fa083701eb80f5403c606f1000f8044c041e0879018183b8c046e023d0122809341d160959035b81aec0d32069504b381ce406d6019b04b982f64141a09690092805c402fe0c7904a081a84128501e381e480024004604a703ca81dbc07ca03fd01ea820dc07a607850806803f4000a027700108010c0e820cf3005f817840bce020f010d8260c0d4a02350124808fc048a0361007d80514128a028d020e80ad41122029700e5c177c022b002f05e8403ee06d600fb04ac4036e00460009025381e14006203c903b781e54201a00fd00168101c08120005013b800840e5a073103978036c0de201130107821e41dc60237012681aec0d2a0967008a80686106e016b01d582f62022b027704188151202270277003a811a201fb074104a5813bc04c900db8004800b4080e03ff020480f240046076f025381e540062100d0002809dc004207850021800640e62072f039981d040bd205b502e4833cc0b3e017b035582454017e020f01e8808ac04e20239011f80914048e024d00cd82e4c0d7206bf037081b6c01b5) (ReplayFast.packedGroup 2 0x20704898209c032a019300b8805fc172900258315818940c52072d039881cbc0e660985031182efc03b2017b03c882d340c42016b00cc806b40356020700a2804c40047011705ce400860792068103a08178c16860639030e809dc0f9605f1036081d740e76087b050d80b8c155a040b031d80b340c160df900ed825940d52024f0103808040466))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x61f02d2816ec0b9e0625039a81cec050e028d0148809dc0f020bef07708286c05c60957033a8102c0c56090d03398238c120e002504fe837cc0c120cfb03658259413e2) (ReplayFast.packedGroup 0 0x14c2544055e02b10436818a40bc2))))
def a20 : List (Nat × Nat) := [(4,0x3f41f00d7064826410a07902c0140070035), (5,0x1b00c5050026412c08804280dc02e007), (12,0x25c0ae03f81dc0dc05f01800bc04c00e), (15,0xb004b81c00ae04001fc0ee06e03081600a0030017809804000e), (16,0xf8070035c1920c005c026410a07f03c81d00b005002000d8050018), (17,0x17007802000e206e0340134096045), (18,0xf0070035019c0c906082fc16c0b0053826411808504001fc0e806802c014006c014), (20,0x1fa0e006c035c1920c105c0288140099049022811008503f81e40e8058028010007203601a80a0030004), (22,0x2000ef06703041780b0050023c10a040), (24,0x3f41e20e006b832418209904281c00c0028), (43,0x3e81e60be05e02ec154033), (83,0x1c80cc0640258108056022009002800c004), (109,0x3f41e20d7064830415209904281c0052007), (125,0xd806b833c192088042815409a045), (126,0x3f41e20ed07403801ae0c904c82140c0054), (137,0x6c031414009904b022010a018), (138,0x13605b01fc0ec03801b80bc02c007), (146,0x1b00d7062828013208804280dc02e007), (157,0x1c80d4064023810804e022009002800c004), (208,0x3f41e20c9049022810c08503081740aa006), (229,0x4d816c0ae05401fc0ec03801b80a002c007), (260,0xef06702fc11e085), (287,0x3f41e20ce06483041780a904c82140e0028), (292,0x4001b40c105e02dc1600a004e026412408a), (306,0x17807c02040fe07903a01a00b0038), (307,0xbc03e00fe07903a01a00b0038), (308,0x10006d03041780b70580270132085)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a9005cc0034122d00b383e881d8c0d26000d0044c1abc122d0077831d81b9c15a60a83033b81cc40b8a072f02d88245419620005033381ccc0e82062b07d0808841e1e028b01188270c04220605060f8351200b7000f03c7809f400b606c103ab81db40ed601650044801dc026e020f0115802a6049a024f07e78064a00ef031d03b581db40eae07510360809f40f1e0005039681cc40e5e068103a082b4c1fda0077079c8197c0b5a05c102ea81904191e08df00ca80b6c122a066502ff83d04057a0f89066d80a840d26000d014180b1c059a03770309838c40d52012f06ea401de1fda0ad3013e800140d0207410145815541f8607c707e28270c118a00e900738229c03ee087302e58181c0bf205a102db80d4c017200b3049f83f1c15da00a9003b8359401ba000d063e401de033a024d0115808b41446020d003b81c6c18ee017183498059e001a001c8044c09f40f1e000503a083ed40112061d07d482d04049e0fac80b2c016c0ed6076d03ab81b0404fa000f03c7800140e8201c100de80414178e038101c181cfc06e202dd01548047c02c60fa9031b4058e041e027d000282b4c028a057500aec189c029f0219052e4051615a60005039681cc40e5e073307e3819a40b660d8902e3823cc0c5a091505b3819dc1e1d011f80028197c191e06250110800441142017507e38199200b7027d000781e3c000a0741002d80414023e0637009b8083c0456024d012783f3c032601990372805d41f8e063c809bc1d040c6a0fad07df81b94112d011f83a08003c0f1e005b0082809f4000a0ad3037383fb4023e0555079c804c611be065e808fc1d04001e078f002d804141fda06e7056980c7404fa000503968047c1e720665032f8323c032a02db07e381a4c001a05ff04db8336c0d5e02cd009783cec017a00e701208048c122d012f81278248c0247015d01164047e1fda06e7056980c7404fa078f000281d0405160cd507e181f1c1f8a09c3015c8231401d200e704538004c0b96060702fc816840b6e093f057681364015200dd008bc324c1fd500dd8059802e404fa07c7045381b9c0d02011705ba806541a8a0c7d00b38047c02ee0aa10349824d4125206a9006e4045e033a024d06ca808ac0d26101e8054c136c185a09b3005440416038201bd05518040e0e7e0380802dc09f4001e078f000281a040e82005b07da802241686061d05a0808d4049a024f07d6818d406c20fcf00cc8032602ea009787e9818f201130741000283ed404fa0ad3037383fb41f5e00e1014580d9c0aaa0fc303e380884107a0a6506168032c138601f704008093420060c2f021e80fdc1902074d018080b24158e0a4b02374016e04fa078f039681cc40e5e0681039981d04038201bd05e380e040706073d01b281ce406d6073f01b781d8c13fa02e103a58384c059e0b43064782f6415a606e70107805ac0326081700d380934000600e9011880ad4012e004187428189a001f000503408010404fa000f036081d44011200e3002d802ac0c6e063d05a1802be0c6601030720402ae00b600e3013e800140e820ad307f68032405160fc304e1823140155005b813e800140e82005b07d1402260082000500de83e9a0083000503a08199c1962063b07dc8196c0fd606e7072f82aec034e01af07aa83a1c1a91000f800281d0404fa0041007180704037a000f005782f1c07020fa307be80d9415a600b1032f4003e008200e3000281e440112000e8071c09f4000a06810082818dc1686063300c28040c01c50105813e8001415a60fed02aa80322001f0791013e800140e820fa3056981b9c0162002b0145815541386000e8058c1b9c04fa020f0209815d4049a0043846b8189a0083027d000281a04008600410057802c40c6e063d05a1818cc1fa6069300b981b94069e0195031a80356049a09808058c09f4000a0741056983fb40192028b04e1802c2019306e7079c83c6a01630fed037382b4c063a027d000281cc40e5e074107e280a2c06ce0fc303e380ae4118a00e90073807dc051e00ab0303817f406a600bd00f081d3c02e60a73060a82004049a0a61023682a8409260afd01fc402be0e8201c100de80224015b036501c04010604fa000503a083e8c0dce0041002dc3ed41fda0faf007080a2c1f86083d04e18231400b500418002809f41f4606e703a080704036e01b100de82f1c0702002b07be80d94008206268021c09f4000a075503ad81e440086008900568083c1fda01370115818dc0c7a063303558040c048e0df503f3402b60d0200ad031e82d0c1fa60635034981b94069d00ad813e800140e820ad3037383fac1b2e00ab015e827541f8100ab813e817fc0c0e05fd03e38375418ea00a9845a817ca0113031d013e81cb40e8201c107c482a8c05be073b039f80b04059602c703e8801bc197a06e505f18264c00fe06370082818ca00ff08c5005b83dbc01e609e903264010e0f22027d000281d041f4606e7002183ecc1fda0fb107d7803840516083d04e18016e049a00458539817f200870005013e83e8c0dce0ad303c881d6c0e8201c100db806c4001e02bd016e827540056020f00208189c0c5a062107bb83f1c02d601ad015183de4133d004181078001404fa0fa3037382b4c0d02004100c980674049a02070118831341a5a0d7b01108195c0cd20e4d07e380d841af1004183738059402da016b0326819241fb60a728015c3dc40cbd000f8002809f41f4606e703c88003c041e002904628069c1ef60ecf05ba400a61f4a06008007c06f403820005013e83e8c0dce079103ad81d041ee6000f0462802dc01e601a7012083c6c1a8a09d5010880b04046209e906964003e04fa0c5502fa817f40bfe0601014580d9c16b2017305398003c1142006f027d80026035e01628002c1cc40e5e074101e480024016200ad0055802bc0152000503b881e4c0fd202af014980a440c3a05e1025481e040043100d051340016001200a9005780224015600ad00588001407920731039781a040e660741001081dbc0051) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2210107808c4046a024b01268093c06c2009700ba837440332010700b5818c406ca088307e74016e04fa000f01e581d040dce016500e0806f400b6012f03c780a9c0556098900b180e1406e2011e80b2c00140e820faf07da404be0dce0ad3013e8003c0796000503a08354400b6007701078058c000602ad016e81cdc057a02c104fe83e3c1cc20c2e803bc3e340cbd005b86a881b9c04fa000f01e5800140e82002b01078058c000602ad016e80af405820fd700144003e000a072d039881cbc0e660741000781e3c00b6066702d8817140bb206450541832c40c760fb9048a819dc0fd60ad303738397c1e2e0077018e82a8c1eaa02df039f8069c058e02cd01c480e0411be061901b881a5c1c36) (ReplayFast.packedGroup 1 0x11f83008077c0d5a08c5005b801fc1a5600f703c8803341336088307e382fda020f0f81032f4016e04fa000f01e5800140d020741002d818dc16860fa3030e818d40f1e))))
def a21 : List (Nat × Nat) := [(2,0x1fa0f806b832413208503c81600a0035), (4,0xb083580ec05e02c015c0a4016), (7,0x1fa0f807803801b00c906002c015209904281e40c205802800e006a028), (16,0x4001fa0e106c035c1a00c105c02c014009e04a8248114040), (20,0x1f00e006b033816c0ac04001e40e806102c00e0058020), (21,0x7003581a80ce05b021410007903081600a8020), (32,0x1ac0b604f025c10a036), (33,0x5e01f00d605b02000fe07903a0160070036), (34,0x2c00e006702b010006102c015c058020), (45,0x3f41f00f007003241800b605802a413208503c81c40c205802800e006a028), (59,0x1f00e806b035019e0c906002d81520a004402140f207103081600a804101c00d4060028), (63,0xe006b03381980c005602000e206102c010407003501800b4048020), (68,0xa0823c10c0460130058010007), (75,0x3f41f00f0064830013207e03c81840b005002000e006a018), (84,0xbc83f41c00d0064830010a08003881a00c205802a8140080020), (85,0x1fa0f8078038019c0c906002c015209904702140f207103401840b005002080e006a020), (86,0x7403601a00cd064822010a048), (87,0x1fe0f007003381800b705802a411c08003881a00c205802b8140080007), (88,0x1f00e006b03381980c005b01fc0f207103081600aa05002080e006a030), (89,0x5041b00d005b82c014009904a023011008602b811804c007), (92,0x141043015c08c02600c8038010007), (100,0x7e83e01e00c906002640f206102f81600ae05002000e006a018), (106,0xb083e0100079034015406a019), (110,0xfd07c03c01c00d506482f815809904281f80f207103401840b005702a014009a04202080fc07a03801b00d406002200c805802400a), (113,0x3f41f00f007003381920c0054826410a07f03c81c40d006102c0140070035), (129,0x7403601a00c9052822010a048), (130,0x6c03401920b705802a411008503c81c40d2028), (131,0x3a01c00d606a03381800b8054821410007103081600a805002080e006a028), (139,0x7e83e01d80d506803241800a904c82140f206803081600a80500260104070035), (143,0x3f41f00f007303801ac0ce06483101800b405702b013208804302000f207403881a40c205802b01540a004f02080e006a0300178098048020), (145,0x2f00f804001e40d005f02c015c08e038), (152,0x2c00e006b03500fe07903081500a0020), (155,0xfd07c03c01c00d0064830016e0a904c821410007903401840b00540280100070035), (162,0x1fa0f807803241800b604c82140fc07903081600aa05002080e006a018), (167,0x7c038010007f03c81d00c205802b8140070020), (174,0x1f00e006b02d810007f03c81d00c205802800e006c020), (177,0x7e83e01e00e0064830016c09904281e40e206102c01540a004101c00d4040018), (178,0x3f41f00f007003501920c005b02a413208503c81a00c20580280104070035), (179,0x11802c015c07002000c8050010007), (184,0x8c01600ae0380100064028007)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd0036c0f2c179203ad070d4003e00b606e7037d809f40f0604070110812d4107a0a65040080904049a00cb00b9805e41ace08c5007382dd4017a083700078127c0bfa010d0657811e417210003837381bec04fa000103c18101c000a073303a08000c041e001d00a78014c063a0aa3016f80afc0596006d05ba829cc032a083700b5814fc02f20d21021780326093e00b785fe8028609360317024a401b6080e0783016f80b2c154602bf03ca804141f1206e7037d809f40e6601a701268359c118a04d901188127c17fa0223024c810bc025d005383738083c003a014f03c18101c0f2a005305ba829cc106e016b029f834840756042f024f834b408ae023106d1830a200a7078300d380934118a00e70118802f4001e0c54800ec1b9c0f06000d00c98069c118a00e70300802f4001f0745020d8258a001b083700b580eac0c990003800081d04080e01bd05e4807c40dce06fb013e81e0c00060aa307c480b040bfe08c500798069c118e064b069b80eaa0007000103a08101c037a0bc90647800140cbe01f1037381bec04fa078303ca800ac0c4a00770110800440eda076b00018110411bd0003831281b9c0e62072f0332810bc093e0a61022b8106c083205ff032582314016e06a50079803e4034e02410029821440462006d024a80f7c01410001800281d04001e06c303ba81dec000606670658818ec1f720619030281aa40fd606e7072f8231401de00f3007a8069c16ea0195046f81c2402ee066f07e381a4c001a0d2f000e8194400020d57079e824fc1aa90003800781d8404fa000303fa80324019e020f011580934049e0fcf04b28064c0dca00968067c00140c6e0741031a804dc1f5a0337012782d020193000f000181fd4000a0637013e81b0c0ec2074100e0806f4178e06350107803240dca009700ba808640462024d0127806641ec20af88064c003c000607f5013e81d840d860005031b81d04038201bd05e3818d41ec6020f03bd817dc0eb2075303ae8053c0c7a0f5d07b283d9a0007027d000781dec0eea06c303b081d740dce000307f68004c018b0f39016d817fa0027027d006480c741fda005b037381d04051603cb02aa833541f8607c7015c8231401d200e704538004c0b9605f902d0816dc0be600cf006280374127e01168064c1b9c185e0fc300b24016e000a074107e28197a000706e7013e8003c0ef6077503ac81b0c0ec2075d000281cb40e62072f039981d04038201b700d8806f4178e005b00648083c029e00f7018e8000c1f8e05b30323836240b8e05db04798181c0c360915035482d9c118a00b7033b803cc01ea01a7012082dd41ed201950511805b402ee0f9507cb830220007027d03738016c001e075d036181d640eea077b03b081d04038201bd05e380324041e014f039681cc40e5e073300018058c1b12060703498003402ff08c500778007202c7017f015280a7c001e075d036181d640eea077b03b081d04038201bd05e38016c019200030002803dc063a0163013e81b9c041e014f039983e640be6019b015f80b4c033e0b75041b805ac0bf60d6507ce83e6a033f06e7013e8069c049a00e9026c808c4018a019d811180c4a03370681043b80a0c0bf6036b0565405fe0e820005000781d840d86077503bd8016c0eba075900e0806f4178e00c9007b80c7402c6027d03738083c029e0f1101c08000c06ca036b040b805ac0335016380d8806dc0d020f8307c3817f201ef027d03738016c001e075d036181d640eea077b03b081d04038201bd05e380324041e014f000281cb40e62072f039983df4185e016307c8803bc1b120361031640326036201b70373809f4000a073303a0816b40b8205d503208323c0c2605ff0462803cc01f201a70101809041f160b75078d8065411be0a23041b81c2402ee066507c98192c1f3e0d56803ec107c17fd005b800781d840e8201c100de82f1c0dce027d03bd81dd40eb206c303ae800140cbe061503008083c118a01a701018090416ea0231041b805ac0c9a0d57049f807e40f7e01df03348195c1f22046d07cd4003e000a0741000780f2c00b60667031d83ee40cc60fa103f581b9c1cbe020f018e8053c1aa20aa307aa819bc16a602c1007b8266c1f8d005b800780f2c000a027d003e818dc0c6a020f002d808ac049a024f00bf81e3c1f9e019300cc81b940191017f8002818dc04fa00e303198025c0dca0a72802dc003c0796007d031a8083c00b60df9034082d0c000a063703a080c741312027d039680704154602df07af81cec059a06a900bf81e3c1106037100ce81b040d7606e5004b80adc04320295051a40676041e014f004b8000c030b069300068131202ff068105a1809f40e820f6307e5805ee0f22010780b5818c200fb074100078016c063a0989013e80f2c000a0ad30373801f41fda0f39032f80b6c11be05ff033281d14137a02a507e3401f60dce0ad303a08003c00b6031d04c4809f4000a0731039781ccc03820d5107c482a8c05be0737016080b1c059a010703c78220c02f6020f00bf8053c030a02ab07e3816cc0c8e05c702ed823cc0c0e061b048a82d9c118a00b7033b803cc01ea00f700d38393c00fa0b7507b4806540d9e0e4280c2c09f40dce0005000781d0400b6031d04c4807041f120aa3039b80b04020e078f0441805ec041e0d51016f80b1c02fe014f03b180e5c07320395010781e3c0e8201c107c481b9c15a6027d00c282dd4106e016b01c88066e0bf60f99032940616034e024d0462803a4046205f303038033c1749017f810781b9c15a6027d0002818540c0208c5005b803cc01ee01a704f48266c0c9a0d57049f81efc1f8e066880bdc1e3c0dce0ad3013e80f2c0e82065f02ff82314016e00f300d3827a411be064b069b80e440cca039507e38047e055607628083c016c0e82031d00e080b7c059a02c7016582a8c05820f8906a8806c4036e0ad300078262404fa03cb00028041c023e0f7f07c1804be1f0a05fc808fc083c0dce0ad3013e800140e5a0741032b8047c0c29) (ReplayFast.packedGroup 2 0x2cd05fe8364415490003813e80004080e000503a081bec0dce000300078304c128e00530120809341f1208c502864003e000606e7013e800040f060407000281ccc0e82005b000780384063a0aa307c480b7c057e02cb0163802f4034e024107e18065411be022d033283c6c02f20223024f82ff41b0500bd837d8101c0e8208c50074817fc0be6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xaeb065f82f32001f05d102de8169c0c5e0783034081ccc029e0193031e809340346049f02178288c04620b9101118088408360417030e817dc063a02df07af80b2c058e) (ReplayFast.packedGroup 0 0x2f8125809341d12019900ba818f4093e042f07ad82e440c16041b0017801740bee))))
def a22 : List (Nat × Nat) := [(0,0x7e83e01e00e0064830015209904281e40c205802800e006a028), (1,0xfd07c03801920c0054826410a07903881840b005002080e006a028), (6,0xfd078835819208503081740ac055), (7,0x7e83e01e20e8070033c1800a904c822010a08003c81d00dc06603201840b805802b814008003801a80c0050020), (9,0x7e83e01e00e006a83401920c005702b01520a004c82140f207103401840b005002080e006a030), (14,0x1fa0f107003581920c0054821410006102c01580aa05002080e006a030), (23,0xbc84b81fa0f807883a01c00d6068033c1920c005b02c01520a0044021410007903b01c40dc06903301900c205c02c015c0aa050027010808003701a80c005002200f007002c0120070028010007), (45,0x7e83e01920c0054826410a07903401840b005602a0140070035), (54,0x7e83e01e20e806a832416e0a904c822010a07e03c81c40b0035), (62,0x7f83f41ee0ed075033416e0a2), (80,0x4001fe0fa077037816e07e), (91,0x2000ff07e83b81cc0e406f02dc14407e), (98,0x3f41f00f006a03241800ac054826410a08003c81c40d006102c01500a004101c00d4060020), (100,0x1fe0fd07883b81cc0e406f02dc14407e), (103,0x7e83e01e00e006803241800a904c821410007903401840b00540280100070035), (131,0x1980c003081740aa040), (143,0x6c83401600990470230110019), (189,0x3441920c003081740aa040), (191,0x6002000b004101c00d405a02000c8058028008), (194,0x2180b005702300e004c02000c805001c007), (205,0x1c00d406482b0148094046022010a08003a01840b005502800b0040014), (206,0xbe05c02dc14c09603c81dc0ae036), (207,0x2c20ff07c03001700b705302580f207403881840b005702080e006002f)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x17c1b84002306b3035d81b040ba205bd02d3818bc0f060795030e83d5c044200110118808ec005d
def a23 : List (Nat × Nat) := [(8,0xfd07c03c41d00e006b033c1920c005b02a413208804282000f207403881b80d206603201840b805802b81540a004001c00d40600280108078038007), (23,0x7e83e01e20e8070035819e0c906002d8152099044021410007903a01c40dc06903301900c205c02c015c0aa05002000e006a030014008403c007)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2067 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2067 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2067 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2067 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2067 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2067 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<2067 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 55, outRef (448+i.val)%2≠0 ∧ outRef (448+i.val)/2<2067 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<503) : outRef i%2≠0 ∧ outRef i/2<2067 ∧ newAt (outRef i/2)=i := by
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
      · have h := routePg7 ⟨i-448,by omega⟩
        rw [show 448+(i-448)=i by omega] at h
        exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<503 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<503 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<503 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<503 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<503 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<503 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<503 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<503 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<503 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<503 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<503 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<503 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<503 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<503 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<503 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<503 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<503 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<503 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<503 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<503 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<503 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<503 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<503 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<503 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<503 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<503 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<503 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<503 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<503 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<503 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<503 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<503 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 19, newAt (2048+i.val)<503 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2067) : newAt i<503 → wantedMask (newAt i)=get4 s24 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
