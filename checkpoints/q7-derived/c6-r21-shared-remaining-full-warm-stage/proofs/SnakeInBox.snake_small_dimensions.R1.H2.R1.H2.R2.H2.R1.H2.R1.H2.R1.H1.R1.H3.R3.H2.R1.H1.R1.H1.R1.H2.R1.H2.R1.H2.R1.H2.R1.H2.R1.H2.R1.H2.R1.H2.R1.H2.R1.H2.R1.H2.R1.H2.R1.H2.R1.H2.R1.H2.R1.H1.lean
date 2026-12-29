import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xbe42f40cec338050443e19003de0f746e10ff03fb1c203fe0ff41c30804200190863f153858d164413a164c137163858c02dc0b4153c0b302c854d02c4444057415e058026105ac1f80c683190c980d904a01240c903200c783170c58122048412007e81fc07d408101fc07e044c112 else 0x3618d830520d8136000d103380cd0330d57032cd560324d505cb97195c0874f1fb8c091f94a371f9c7e93018c7d270c70c2eb070e26d09b31c289b026fcba326c86781974af819c8b9719c4ae5196570115ac56c218856d15c456e165859a21e05581558a592970a5f29616ff0bb4855) else (if page < 3 then 0x3dc850413a8e1c139ce191398e183b604f83b584f73b544da3820e0713fc4fe3ccc4e5384ce123b38ecd3814f423cd4d760d3834d0d18d8f0d14d8e3994344362cd8d5d157305c6d7040a742b50a9d7385cbd71a5c0cd3f07381d2074c1dd07602093564d545c556fa35fc0ec052c149 else 0x3ce507241090ae1c60f411c4cf3f4110715410cf3841c0ff11bbcedd3b7108e1bc4ee53b8cfec1bb8fe83b6cfe13b6906e3f806961aac69538b8fdf1a986923880fdc387ce2a4100e293f60e1e3f5c57b16a8d9716b8d9216b0d915d497473518535152053614ecd5f5c34f701428508)) else (if page < 6 then (if page < 5 then 0x2fdcbfe2fe91623048c112f3cbbd2f38bbc489cbcb41291434800fff2c752152cd4ffb44e11fe5d557495cf97335c7d7082888a322898f7427949d327749e027909e33d2c9dc277ce3f38ece3d5d957605d517485cf57325c797105c1cf591f147da1f587cd1f207f41fd87f54161047 else 0x33f0d07343d11847b8d1244712725dd17735dc576e5da575b5d317415c8970b4284c6b31a4c6831990b4321d0b55dc97705db57635d5d74b5d017215c28c3e3134c4c3120c3f310cc55424509245f8c3130bd07745e12025dbd76c5d897565d2973f5cd17205c457092fd90543010c02) else (if page < 7 then 0x4f6889655a55681fed4e6523d4db537d3f31804627180c60b1aed4091af86b850186bd52f14051ae540853254071af058316d45b453285b24f413cf4f3856552f938b52ed3ea0eb83b3146030f0c403524f293c3082d40b500d37a4eed3b933cd11933dcd034444cfa4448d0d44591ec else (if page < 8 then 0x35bcd7435cd39735c960c582d51f3308cd53314d18345d52531c150e322d59c5424c8d574150b56615dc56695ce53b4b7955c54d0533d5b4534956f2b18add29315b129f95b056bd47125fc980262148327ad56e51fc9ea55b547e55b092024dc922504087021b93de4f753dc224c897 else 0x3da0f6b3de8f793dfd4a05268f7c52656363df949d594163258c549f527965d58d1633593564c58c165e3c54f173c84f1f3c6548a59154883b14ea93ac8ef551b1618585546d3964e7439c564139c163f58f96374ff8deb37b0df33958e5558d56105894da04f8cd9e4f893e13520d4b)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x5445664598168b4211088421d0854219097426d09d540d09842815054269656427168759496555a196515a756545a1506841594f241954f853c506353d54ef53d14f753c14f653cd03a409d02e40a54da535567c41410513efcfca3f00fc23f1d009402161d4028f823e656773db0f67 else 0x47e967347e167159d51f959c96ce4615192568159e568d6694651198567d5a459a919a56856665b215a259a16d645ed1705b3d1504531166459d58058f157955f557c58e16bc55fd57e58e96c554810fc441910244050fe448112459b112759c1695429d0bc42e5661598d68c597d0bb) else (if page < 12 then 0x4d355f557e15f657e55fb57dd5fa57f53354ce55ee57bd5f14cf533f5ac92f54bcd2f24bbd2f14c192814a352914a4d5e1576526c49a92695a6527a5a5d27d4891223488122148b95d248c16925a4120d48695c348715c6572121b57155c757315c457295c9569d1e1476d1df47751f6 else (if page < 13 then 0x13183ec0fa83e30f8432a4d1d6f34ce16f25bc16ee5bb522548396e05b751525acd10f5ab10a95a510575a2103e5a0d67659acf6d596cf2c3b2d63d396ce015888d7e581ccd957a8c7457695cd2b8d593265893f21cd5211f8062d531458a153148c51cd3ff5dd97814d1934b4d315f4 else 0x3418d0433eccf833d0cf133b8ced3378cdc336cb282c38b0d2c30b0a2c20b062c08a7829dca7429a4a68299ca6629949cb26b08801aa06981a4c68c1a2c6881a1c6861a146821a0067e19f067b19bc66b19a0666197c657194864e193464a192464816744f513484d0133c4ce13344ca))) else (if page < 16 then (if page < 15 then 0x3c948333aecdfe20c482f264082b20a52b748f91bb4364eb837f54ac20fc3940e4438f0e383880e1c3840e0c3820e003cf0dd83700db03690f383640f3531a09692b548f425846c0257095901e3edc2533c302523a8825137f024f5158b6a092c97b0924247514544e09743c80910d0e else 0x36f0db836d4db136b0da534e92f949bcd374790d364424d3440e4d3234b8ec13800d2b2d78b5d2d60b542d48b4f2d34b4c2d28b492d1c97125c096f25b896c25ac96a25a0964258c9602570908241890423b88ea23908dd23548c922ec8ac227c83c4b3483a46fc839441c83640e0834) else (if page < 17 then 0x9182d4023c0000b0808e092024304ec12303080b902d8083020007d05400d403140c0021d7a65e957a15e7129848e123546a11a646850c8431d0c54311014404d012404100c3eb0faa3ea0fa33e80f9c3c20f053c10f033bf8ef83bd8e933a44e903a3ce8a3a10e8039dcdc33708dbf else (if page < 18 then 0x4e053633e54ee93ba117c45d4e6f366920445e913939acd3134a46e72c00c511b98afe3090c22254ca64308c4a328e84a226ac48626a91800b4cc570b408500b3084e28f82cf28e084b25602cd2550849253c959253494c21440c321300c120b03310c9c32f16486e341e8c321c64c28 else 0x57fd5bf56355b656295dd562d5b556a9577517d46f51a1469558558c5621587559155f555d556555550f533542c577d45851554ae52ad515543545053f944f53e94aa52994a55199387518d383515d454513544c4f7d3d24f453cb4f193bd4ef13ba4ee13574f813d84f353c14e55389))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x2e78c651e90b9324d4adb43754430b10aee2bf50fb31481e50afcbbf2dec4254754cce2bbcec456dd5ba56e568156e16e65b9165a59656db59616d5563d64a56416d75b4d57555d15735b1961f5af56bb552560658156d858116ca580d6c259fd6a0592167e591d67d5a716025805600 else 0x52d094a2ff535c4b6d3a63340a42075848e41f128930e8e15389940143cd0ef25e07cc1624a514740f2e0ffceac1edc02947d0ab21ea50050eec7a82a8952b41f51e8475056717f153c31d4ed72afce062165533078d43226143ba2b454004c594335008be15104bab50d55813b787c1) else (if page < 22 then 0x3910cb7199cdd532f49873c809272f90d3528a067d0ed049e5e74ceb43f4a3109a05f7073d1d134bcacc551d38f0a48d403511105332c93637d50dc4dc8cea439943b51251c34724912062d1cf3e852ea50d0cd324746102484dff545c2b43c4951c0b1458b21c53a12820cb30ed4cc8 else (if page < 23 then 0x8c03e03842413080b8026549943470d1d349cd263494f2b443510e41ad06a41b4fd43f553374bf17a25e8179e5e697985e5d7965e557945e4d78e5e3578c49c03253aa10da43acec25170bc23f8d1f34544f000bdc3e50e5521043c05d1278888402b454240c117f3ef0e0c2fac4db else 0x4aa9429552837946d838c50c49b61828c604d909c45e453a827093a33f691b1247102815c0ff5506544a5509548505cde73774bb14e4cf403f9c0844b152eb4204df24ab52b132f90001a5d254211c845251c28f0a542de0a0c05f0164060017406301846fb1be882620946df1b786dd))) else (if page < 26 then (if page < 25 then 0x47085ea478d5cb473861317c02a34db4adc3d612113e78bf12fc12d44b5cca850f14364dd13822dbcde2372cddf31847ba1774ab4207d5534db11721854b9c4b5489b4b08ecf28f11dc506079f4af87af40687a036a82eb1f6d2e14688ba640455843f10fc32b38b911ee47b10ea88a2 else 0x38109b814083c1282415446dcc3d188d3e9244472c4768bb2009152f08e152e3cbcb233c6cb18333c5e00ddcebe3d8912817592ed208481e111d4de05f07cb3f3502c512c9492dd55fe0d7435c0e242d233449cd312c8c722c82870f0c35f553cbaf0d8519143c89864dd8c1b374c61c) else (if page < 27 then 0x3f64bee07b45c549383812b584dd186c75c06613c03ec900e221c173456553957786f847a492d282ccb82c944494748f5618a513d112062b32c8dfa51006c832d093b4ec48b334908fa0ea03a928b80a601b48a122d4b2617e06244bdc5fd05bc15b30f0dde02602d5191819b46387b2 else (if page < 28 then 0x13f06f428bd37f4f505f632854224f9c1d11e941d43d941660a94dce37d12e002b92e52e1c1ca50e97a82b240c74af502b4aa014602a525953ec5d7191519e01dcfee07ac7c31bdc61118109e145680d24b2019c20707495548218243c420076d41b4db8f0202ec0af4ef86702b205dc else 0x1d74751099d43e1884a022a790e2269d51806fd4e1072417e26a0262128044044a90f14edd2732b5cad936a1241507cb7842413fb2b603621868af7260ccc74a953690c481e42948e271c6cb7457083bf48e90cb183ca96057c056185816906c81ee244c47714453f0496c5f442ac5fb)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x142471218991494cd952d30288c803714a352902280888006004001d006401600503cc0f2c03308900e6347804320042113b20f9d4b99247187943f32e53f232891cd1794ce21f3cc76447d5194ddc7d454692b251190d64d792ba064d2bb0d8c172269019656085441ad8aa11d6ceba else 0x11a8b56317011b3c608e33a585063ad87a32aa04d8105d0b142bc214141c1b82d814530c8404c287c0d700f47c2140c27024cd05d02e817a2d4529c3a50b624328fb02d2d147281ca143ff0eca07d81ae368d1be23e045e23e523c46acad408d88d401c92ff54d88e638b123b1314faf) else (if page < 32 then 0x28006c46948d1027040a1b508c1100048806b50182fe0b5740185473ff50f41364505026cb7e25cc23906f90f50c600f8003861921608574380b4820f4a991008fea18a81c72268f0a23481f905c4e7548a0097284c06a00b0ea148e530e0c7536a09809984fc4516034c8d00470efb else (if page < 33 then 0x2178b8d4b2d1ba10e008a232c21c1f4c26a2358a8454c94b50548478027c8ec434cd1334541554958d6209986c453b003b096c0e812ec4eb537491e02584414d6cdc54d6010925f810a2a702130248de609ec412238009d05a8e8e02506dc390c4c90278e4257048d709ac8e809e8071 else 0x637187563898e65eb97f963c58b064bd8e96474f5c34300a31170074029d3b41168e8d116d1a401c008604305453bf0e4c0664bec201cbd62e245cb10a4f0100981c115ccfa23eed20f03c02d70134dbb27e410702f4bb03bf499b30d0f9b4674bc7191d3fc0838b9f26bc90e115043d))) else (if page < 36 then (if page < 35 then 0x66dd9b86645a5d6621a9767dd9f56601a1968859c168819f46925a81672da7c672994a6a81a3169359be69b59bd6929a866a95a3f67b59616731aa164b58e55f298b3632d8725ff983d628d7c163bd81c5f6183a6059871617984761058a463c182c62897d760f97b45fe1901639d854 else 0x731dc4970d5c377129c67700dc867111c4573e9b456b49ac36b05abc6d29b7f6d45b1c6b85aee6cb5b8a6b89b556e21b046f85ae06ae5abb6c61b0f6e15b4e6f89b586df9b3e6d49aeb6e51b286d69bda6c85ba86bbdaf56bd1adf6bc5b666c21b116e099a36a599b4669d9b26a35981) else (if page < 37 then 0x77c1d8275a1db174f5db77785e897661d347a2de9a7781dea77b9def742ddf77795e4f7791daa777ddae7635e9874d5cef72d9c9e6fbdc6e71bdc6d7299c16726dc517211c927335c707185c626fd5c3870e9c8073c5cce7181cd66fe5bf77389c476fd9bf8718dcd97245c33723dc8b else (if page < 38 then 0x7895d9075d5e6279f5d6575b9e2275c5d7077d1d6b79d1d6a7581db97599d7374d9d857775db5795dd83782ddca7619e6e7429e1b790ddc37865e487a39ea27a19e857999e6f76f5dba74e9e1578a9e567a85e6b79e5df37829e977a29d4b7869d087a45e2f79d9dfb7969da277d9dde else 0x7aa1e3f77f9de977add5f763dd9a7995d9b7671e7b7a11e9e78b9e827695da87a65da478c1dec7825e0c77b5e187805e517545d947741e60))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2740b3009010901f80df040803b017c097040005d004804400dc06603f002501a804a018c089019c0e8023405800d008403700b20070095021c0d8046802d02ac0c101d409e00a00f600bc0d503f8114008802e011405b0144088041c0dd007c05c01ac0a501d0094027c0a601880a7 else 0x1340c200a41040260146049403102ec146019414604ac06400240a1049c13302e0057003413603bc0d2001005204c014604640ea00cc0f500540ce02c003d024803c0184145004c04301b0000047404203d00480334071024c03203b4123038c05900c002b020802c005c0c3006c027) else (if page < 3 then 0x458146051810505181460518146038814602d414602bc146044c085044014601dc14602dc14604f814605180e9015014601380e70518050049803901fc146051814605180eb02701460518129051813102b40e10518146051801a0518146051812c04c8040051814602f80560328124 else 0x51814603dc1460518146051814600381460518146051814605181460518146051814605181460130146051814605181460518055012c1420518080033c00f0518146051802a04a014603e00680518146023012d01bc14604600cb0518146051810101b81220518060051808f03e40f0)) else (if page < 6 then (if page < 5 then 0x20409005181460078146051803f02c414605181460518146051814605180c403cc14601f407c047011e006400202e412a01ec01001e00c5016814604e8041042807a02b80bd042014605181460518146051814605180e405180f10518146033008a051814605180b401a40790518146 else 0x5180f2051814603181460518146051814602e81460518146051814605181460518146051814605180c00518146051813d051810d0518146043c1460518146051809a051813f05180ac032413c0244146028c006051814602fc146021811705181460518146051814605181460430146) else (if page < 7 then 0x31c1460084146051814605181460518016051814603ec1460320146050001d04e4070028014601d8099051814605040d100d414605181460518146051814605181460518146051808e04e014601c81460518146051806d0178146014c14600800de0518096005014605181460518049 else (if page < 8 then 0x5180460518135050c1460518146051814605180a205181460518146009814605181460518146051814605181460518146035c03a02a414603e8146051814605181030518146034014605181460518146000c14600f814605181460518146051803802f01460518146051812f0518146 else 0x1403605181460518146051808b013c14604d01460518146036814605181460518007051810e026c146038014605181460484146051800b051814605180db006013b011c0e6046c0e50518106020c0d6051814605181460290146051810b03b012e03640ee05180b605181460518146)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x51814605181460518146051814605181460518146051814605181460518146051814605181460518146051800c05180aa0518146034c146051811105181460518146051814605181440518146051811204541460518146004414605180010518120047c0d40518137051800a00200a8 else 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146) else (if page < 12 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else (if page < 13 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146))) else (if page < 16 then (if page < 15 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else 0x51814605181460518146051814603fc146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146) else (if page < 17 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else (if page < 18 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146) else (if page < 22 then 0x51814605181460518146051814605181460518146051814605181460518146008c1460518146051814605180fd0518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else (if page < 23 then 0x518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814601cc14605181460518146 else 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146))) else (if page < 26 then (if page < 25 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146) else (if page < 27 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else (if page < 28 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146)))) else (if page < 34 then (if page < 31 then (if page < 30 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146) else (if page < 32 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else (if page < 33 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146))) else (if page < 36 then (if page < 35 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146) else (if page < 37 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else (if page < 38 then 0x5181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146 else 0x518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146051814605181460518146))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x25c0ae03700f806002f015003a5c0ae03700f806002f013003abc0de02f007ef01f80bc01f4e037013801f08104042011c20410108067080840320118202100c80470810404201dc202100e80460808403a011c2041010807f0808403e0118202100f80463005801c008003201600a0022640b2019004cc80e40320099902c80840333203901080666404201900acc80840320179904b806402f2e03700b801eb80dc03e0179700f805c00f5c06e01900bee01f00c805ea80d402a005aa01d00a8016a80d4032015aa01900a8017500c805400b5403a01900af4032015002e102880840231004800c00400110070030011100480140040011007003001110048014006001100700300111004801400600200088038019100480140060020008803001122021008802644042011007d1010804401f2208f008803e1c08e02700b803c00f005001a3c05e00f003de01f007801e3c09e011007c780bc02200f9e02f008803e7807c02200fbc03e011007c7804401e0079e011007801ef008803c00f44092011004c48124022009920190088026480640120059201100480172011004801648044012007c8044012007,0xd6e0d0a0ca60c770c490c1a0bec0bbe0b900b620b340b060ad80aaa0a7c0a4e09ea09bb098c095d092e08ff08d008a108720844081507e707ba078c075e0730070206d506a7067b064d05e90585052104bd0459042a03fb03cd039e033a030b02de02af02800252022401f701c8019a016d013f011000e200b40086005a002c0000) else (0x19c0ae049023e3813c0920479e049023801f3813c092047ae04f024811f140aa045002d5026811400b8a04902280172812408a005c502a812408b54092045002e502a812408b34092045002d5026812408b4109bd0425f41088d0010004101f00f0070030010608204082021c104081040738204101c808704082039018e0810407a021c102080fc0438204101f80e70417e04101fdf81fc07e02ffe03f017807efc0fe03f01bff01f80dc03f7e03f01b80bff80fc06e02ffc06e02f00ffe03b01b80bff810407e02ffe04101f80de080fc06e02ff204101c8067c80e406a019f204101c80d7c80e406e019f204101c80de080e406e019f203901b80d7901b80d403337088cd80ec03e01c00dc06402600b4d816c03e01c00dc06402600b4d816c07601f00e006e0320134d816c07601c00dc06402600b4d816c07601f00e006e02600b4d816c07601f00dc06402600b72037013805f901b80cc02fc80dc066027b501c80d402b6a0350198056d4072035019da82cc06a033b301d80dc0676603701a80ce5e1119702b807c03001780a804c00e9702b80dc03e01800bc054026,0xcfd0ccf0ca00c720c440c160be70bb90b8a0b5c0b2d0aff0ad10aa30a750a5f0a490a3309cf09a009710942091308e408b508860857082807fa07cb079d076e0740071306e606b8068a065c062e060005d205a405760548051a04ed04d70473040f03ab034702e3027f0252022501f801c9019a016b013c010d00de00c800640000)) else (if page < 3 then (0x6881c40c2051e20610288047440a2049008e881c40a2049e20510248047440c2051024e10288124023c40c2051024e881c40a204de20510268047440c2051026e10288134023c40c2051026d10268124023c40a204d024e10288134093c40a204f008e1028813c023c40c2051027d10278124023c40a204f024e1028813c093c40a204f026e1028813c09b4409e04d024ff037817c09fc40de051027d3819c06e02f014009e04a02367817c09e00fde05f027803f7813c08e00fcf02f813c08f7c09e047007ef02f813c08f9e05f027812e7812c08e00fde04f025811f7814409e047a685269a137a684be9a111a603300b8050026812808800ca603300d805c028013409400ca603300d805c028013408800ca4850692137a484be92111a403200d0058028012408c044a403200b00500248118088008a403200d00500248118088008a403200d00580248118088008a403200d0058028012408c008a403200d00580280124088008c90348124013920690248117240a2049022d1c24f47087d1027812408f4606301980ac04e023810800d8e049023801eb812408e007,0xcef0cc00c920c630c340c060bd70ba90b7b0b4c0b1e0aef0ac10a930a650a370a0909db09ad097f0951092308f508c70899086b083d080f07ab077c074e072006f106c3069506660638060a05dc05c605b0059a0584052004bc04580442042c04160400039c033802d40270020c01a80179014a011b010500ef00c1005d002e0000) else (0x3f817c0ae04fdf03f817c0b7fc0be05b02bef81fc0c205ffe06102f807f7c0c205f027e102f813c03ffc0c205f027ef81840be057c205f02b807ff81840be057c205f02b813ff81840be05bdd03e81740abf40ba05500eee81740aa04dfa05d02a8137740fa06102efd030817403bba06102e8137e81840ba04ddd03081740ab840ba05500efd03081740ab840ba055026fd02e816c0ab740b6055026fd03081740b7840ba05b02af902c8124033e40c205900ce102c8124033e40c2059024ec81e40b2055f205902a8066c8154092019f205902a8127c81840b2055c205902a8127c81640ae049f206102c815f081640ae049f205902b8156c815c0aa049c205902b8156ac0d603b01780b0057023005af815c08e017ee05f02b811f5c0ae05300bf702b814c08f7c0ae05300bdf02b814c08f550a6d542935406a01d00b805802a81480895406a01700b005502901100295406a01d00b805802a81480295406a01d00b005502901100295406a01d00b805802a8110029640aa053022d4c22b020710308147440e2051008e881840a2011,0xc8a0c5c0c2d0bff0bd00ba20b730b450b170ae80aba0a8c0a5e0a300a0109d309a409760947091908ea08bc088d085f0831080307d507a70779074b071d06ef06c1069306640636060805da05ac057e0550052204f404c60498046a040603d803aa037b034d031f02f102db02c5026101fd0199013500d100a3008d005e002f0000))) else (if page < 6 then (if page < 5 then (0x17807c01e40ec07403401600717807c02000f207603401600717807c02000f20740340160071f207903a81a6040f207501cf903b81d4073ee07f03b80dff81dc0ae037f703c81dc06fe40ee05701bfb81fc0f2077fe07903b80dff81e40ee057fe07903b819ff81e40ee073f503c81d40abe40ea05501afa81f40f2075fa07903a80d7e81e40ea055fa07903a8197e81e40ea073b88536e2149b88506e2137b884bee2111b802000e206e03601a00a0030b803c010007103701b00d0030b803c010007103601a00a0030f103881a40a3de07f03780bff81bc09e02ffe06f03380bff81bc0d602fef03881bc05ffc0e206f017ff03881bc09fc40de067017f103781ac05fe40e2069024f90348194093e40d2067024d842af610aad8429b610a4d842836109bd8425f6108cd842236007002000c205e02e01600a16007001840bc05c02c01400416007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041c206102c8087840c205d010e102f8174043840be05d02cef81fc0be057,0xcad0c490be50b810b520b230af50ac60a980a690a3b0a0c09de09b009820954092508f708c8089a086c083e081007fa07e407ce07b807a2078c072806c406600631060205d405a605780549051b04ed04bf049104630435040703f103db03c503af03990383036d0357034102dd0279021501b1014d00e900ba008b005d002f0000) else (0x8103f81840830207f0388106040fe079020c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa079bf85f6fe179bf85c6fe161bf855efe14fbf8526fe141bf84befe111bf03f810007f03d01d80dc05ebf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03eff03f81bc0bffc0f607701fff03d81dc0bf7d0bcdf42e37d0b0df42ab7d0a6df42937d0a0df425f7d088df010007d03d01d00d805c01e5f01f808003e81e80e806c01e5f01f808003e81e80e805c01e5f01f808003e81e80d805c01e5f01f807d03d01d00d805c01e5f01f808003e81d00d805c01e7d03a817407bf40ea06d02efd03d81d40bbf40f6075036fd81fc0f603bfe07d03d80eff81f40f605bfe07d03d81aff81f40f6073bc85c6f2161bc8556f214dbc8526f2141bc84def212fbc8466f2111bc02000f207603a01a00b0038bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038,0xbfc0bcd0b9e0b6f0b400b110ae20ab30a840a6e0a580a420a2c0a160a0009ea09d409be09a8094408e0087c081807b4078507570729071306fd06e706d106bb06a5068f0679066305ff059b053704d3046f040b03dd03af03810353032402f602c8029a026c02560240022a021401fe01e801d201bc01a60190012c00c800640000)) else (if page < 7 then (0x2dc1520a7043d782a414e027e705782a414f6e0af054829f04142099010f08304142099c10508264123820a104e82670414209f04cec02e014009904b0250111700a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904a0220031b2099044806764142099044ec826412a0199904a8224033b209904a82268413209500cec8284132095a104c825411332097044806764132097044ec8284132097a104c825c1133209704a80675816c09e04b824810c016d704c825c02f6e09904b805f5c16e09904bcc825c10e017d704c825c10f6e09904b821e7c132097043da826412a015d505a826412b6a09904a8216d413a09904ae802c01400910470230111600a004882381180880086802c01400910460220021a20910468046b813c090047822810c00ece04f024011e08a043003abc11e087007e782bc11e0879f048823c10f52099044802724152099044d48264122089a904c822410b52099044821e64122089043c081c40c20418082040f20618103c8184083020790388106040f2071030c081f40c20418103e81c40c30207d03c8106040fa079030c081f40f2071,0xd6e0d3f0d100ce10cb20c830c540c250bf60bc70b710b1b0ac50a6f0a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607600731070206d306a406750646061705e805b9058a055b050504af0459042a03d4037e034f032002f102c2029302640235020601d701a801780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x66831410a045d5066831408baa0c90628117541920c5042e6832418a045e5066832418baa0cd0648316000c105f02f01700b00506082f81780b805802800810006082f81780b80580102000c105e02e01600a00204041820a1020e082fc14204180830417e0a1fe05f82e816c0ae04f00fbfc1820bf04fe082fc15e03fff06082fc15f820bf057827f0417e0b701fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc1760afc105f82ec16f820b905a8267d817c0b805b82c812c036f705f82dc14f7e0b7053825edc1660a704bfb82fc16e0b3bf05b82cc12f7e0b7059829ef01700b50590290128034f405e02e016a0b205200d3c81740b60598288124032f305d82d41676e0b505980cfcc16e0b5059dd82dc16a0b3ee05f02c015e0aa053023af81600af055029811c02eee05802bc1540a604700bbb817c0b005782a811c02eef05f82bc11f7e0af05380bfbc17e0af053df82bc14e08faf055829c05fde0af055829ebc1560a7047df82bc1560a7b805802a414c0a404400a3a01700b00548298148028e805c02c01520a404400a3a41520a7044f302d815c0a8053828804dcc0b6057029c1440860137382dc14e087e7057829c10f6e0af053821ea414e087013db82a414e027,0xe830e540e250df60dc70d980d690d3a0ce30c8d0c360bdf0baf0b800b500afa0acb0a9c0a6d0a3e0a0f09e009b109820953092408f508c608700841081207e307b407850756070006aa0654062505f605c70598054204ec04960440041103e203b303840355032602f702c80272021c01c60197014100eb00bc008d005e002f0000) else (0x78034419c0cc06402400a1e00e00688338198090028788344122051e106882440a3e20e10688147c41c20d1048f88344192091e106883240a3c20d10648247c41c20d1064f8834419a051f10688334123e20e10688337c41a20cd064f0834419a0c9f1068833c123c20d10678247c41c20d1067f8834419e0c9e1068833c193e20d10678337841a20cf066e8833c19a0c9f1077834419fbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809ddc0de067832818c08e02777833c19608fef06f833c197a20cf065823fb01b80d0066832818804cec06803341940c40460133b01b80d0066832811804ced06e833409bba0cd0628237b41ba0cd062f6834419a0c5dd066832c11bd40da066032c18408a02575833c19604bdb066832c097d60db066832f3c19a0cb025f5833c19a0cbdb0678334197e20e90688327a01b00d00648318188088d8068032418c0c40440123a01a00c90630310110048e806c03401920c60440123a41b20c9024f48344192049e906c8344193d20d90648317a41a20c9063f3835c18e047e7064831c10fae0c9063811f5c1920c7043e7832418e087d4066032018a0c20420113901a80cc0628308108044,0xe570e010dab0d7c0d4d0d1e0cef0cc00c910c620c330c040bd50ba60b770b480b190aea0abb0a8c0a5d0a2e09ff09d009a1094b08f5089f084907f307c407950766071006ba06640635060605d705a80579052304f404c5049604670438040903da0384032e02d802820253022401f501c6019701680139010a00db00ac00560000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x1c20df067827ffc1c20df067f0837c1ae0cfe106f836c1afc00dd06d035019809c02e7e03801ba0da06a02700b9f80e006e836819809c02e7e03741b40d406602700b9f80e006e835019809c02e6e833413a05dfd06e83340bbfa0dd06a8177f41ba0d504eee835419a05dfd07083740bbfa0e106e8277841ba0cd02efe83841ba0cde106e83540bbfa0e106e8357841ba0d5066fe83741b60cdfd06e836c1abba0db06a8337f41c20dd06df083741b60cde106e836c1abf40de06e036c1a40ca02d7c03801b20d606a03200b1f20d90648267841b209902cfc83841b2099e106c8324133b20d504c8167e41b20d504cec8354192099e106c8354133f20d906b8267641ae0c904cf083641ae099d906b8354133ec0de06c035c1a40c602b7b03601ae0d206302580adec0de06c035c18c09602b7b03781ae0d206302580adee0df06b825f5c1a60c704bfb837c1ae0d3d906b831c0afbe0d906b815f701b00d50690310128054f406e03601aa0d204a0153d01b00d50690310128054f406e03541a40c404a0153d01b80d806a8310128054f506a83140abba0d50628157d41b20d5062ee83641aa055f206d03501a60c2049014b6c1ae0d3029ed835c1aa0d3f0070034419c0cc0640143801a20ce0660320120050,0xea50e760e470e180de90d930d3d0ce70c910c3b0c0c0bdd0bae0b7f0b500b210af20ac30a940a650a360a0709d809a9097a094b091c08ed08970841081207e307b407850756072706f806c9069a066b063c060d05b70561050b04b504860457042803f903ca0374031e02c80272021c01ed01be018f0160010a00db00ac00560000) else (0x8083c41d20718083c41d20d1f107683a40e3e20ed0748346020f10778347c41de0e9038f883bc1d20d18083c41de0e9fe07803bc1d40e605701bbbc19e0af037ff83bc19e0afef075833c15ffe0ef07582bffc1de0eb067f883bc15e06ff1077833c0dfe20ef06782bffc1e20ef057ff83c41de0cff1077839c0dfe20ef07382bfc41de0e7067ff83c41de0e7f107783ac15fe20ef075833ffc1e20ef075fe03c01da0ea07203300d9f40ee07603ac1940aa0354041f20f1074fc03c01d20e607203200d1f00e907303901900a8034748324152069f107482a40d3f20f107482a7e41e20e9064f483941920a9f90748394153e20e907282a7c41d20e5064fc83c41d20e5f9074839c153e20e907382a7c41d20e7064fc83c41d20e78003841bc0dc06c0340141c20de06e03601a00a00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00307083641a2061e106e83640c3c20dd06c8346020e106f8186020e106f8347841be0dd06cff03801be0da06b02780bdfe0df067817f7c1ae0cf02fff837c1ae0cfff06f836c19ffe0df06d835f7c1b60d7067f0837c19e05f,0xda00d700d400d110ce20cb20c830c540c240bce0b9f0b700b410b120ae30ab40a850a560a2709f809c9099a096b093c090d08de08af0859080307d3077d072706f806c9069a066b063c060d05de05af05800551052204f304c4046d041703c00369031202bb028c025d022e01fe01ce019f0149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0x10107c83041030107c83841830107c83c41830107e83841830107e83c41830107e83e41830107f83841830107f83c41830107f83f41830007f83e81ec0ee06f01fbfc1ee0bf03fff83dc1de0bfff07d83bc17ffe0fb07b82fe020ff06f81fe020ff07781fe020ff07b837e000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd07a83740fbfc0fb07903a81b40ba03d7f83ec17607bfd07d83ac0f7fa0fb07981eff41f60f305dc001f20f607a03a01b00b88003e41ec0f406c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c4041f20e906cfc83d41d2079f907a83a41b3f20f707a81e7f81f00f707903981ac076fe07c03dc1e40e605b01dbe01ee0f2073035816c076fe07b83c81cc0d605b01dbdc1ce0d703bfb83cc1ae0b7f907b835c0effe0f907b835fe41ee0f306bfe03e01ea0f207203500e9ea0d505a81d7d41ca0d505afe83d416a075fd07a835416bfa0f507282d7e41ea0b503afc83d41aa0b5f907a839416bfa0f907a82d7d41e60d505afe83d41e60b5f907a83cc16b0007883b81d80e806802c2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107603a01a00b00387883a41a2071,0xf0d0edd0ead0e7d0e4d0e1d0ded0dbd0d8d0d5d0d060cd70ca80c790c4a0c1a0bea0bba0b630b0c0ab50a5f0a0809d909830954092508f608c70870081907c2076b073b070c06dd06ae0658060205ac0556052704f804c9049a046b041503e603b703880359032a02fb02cc029d026e023f021001e1018a013300dd0086002f0000) else (if page < 13 then (0x3241820910248104023920990488124032011c104c8244082019008da826412203500c8046cc1320910198064023a2099047814403200f804101ff07f7fc0fdfd07e7ec1f5f907c7dc1edf703b7d40e9f10787bc1dde90347841c1e103077c1bddf02f7641b1d902c75c1add702b7541a9d30697441a1d102873c19dcf027734099cb06572c095c902471c18dc7023714189c10206fc17dbf01f6e4171b705b6d4069af0576bc05da901469c04da10506840419900c65c12d9700b6540299104863c11d890444001fe0fe07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e3070037c1b80db06d03641ae0d406983401980cb065032018e0c44041fc0fc07c03c01c00808083841820818083c41820818083c41c20c1,0xb060abd0a740a2b09e20999095009390923090d08f708e108cb08b5089f08890873085d08470831081b080507ef07d907c307ad07970781076b0755073f0729071306fd06e706d106bb06a5068f06790663064d06370621060b05f505df05c905b3059d05870571055b0545052f0519050304ed04d702df00e70090006000300000) else (0x1fa0f106081f40e2041f907883040f2071020fe838418207d0308107e41c20c103c8184083e20e106081c40c2041fd06f83040fa05f020fe835418207d02a8107e41aa0c103c8154083fa0c906081f4092041f106483040e2049020f083241820610248107c41be0b5038817c06bfa0c105a81f4082035fb06082d40f604101afc830416a07902080d7c41820b5038810406bc20c105a8184082035dd06082d40ba04101af882fc16a07101f80d7e41e20b303c81c4067f60d705981ec0ae033fb06982cc0f6053019fe830416607d02080cfec1820b303d8104067e20c105981c4082033e106082cc0c2041019e9830416605302080cfe41920af03c812405f820b5057810406a02ff905a829c0f2035013fc835413207902a80677c19209902f8124033aa0c904c8154092019fd06082640fa04100cfd830413207b0208067d418209903a8104033e20c104c81c4082019e106082640c204100cef830413205f02080675418209902a8104033a20c104c8144082019c9060826409204100ce2830413204502080675417e09902a80fc0330105a826410203500cf882d413207101a80677c16a09902f80d4033aa0b504c815406a019c105a826408203500cf882cc13207101980670416609902080cc033be0af04c817c05e019c9057826409202f00ce0829c1320410138066fc14e09901f809c0336a0a704c80d404e019c105a825c08203500bfd832c12207b0258047f418209103e8104023f20c104881e4082011f106082440e2041008f7830412206f0208047a41820910348104023aa0c10488154082011,0x124111f811af1166111d10d4108b10420ff90fb00f670f1e0ed50e8c0e430dfa0db10d680d1f0cd60c8d0c440bfb0bb20b690b200ad70a8e0a4509fc09b3096a092108d8088f084607fd07b4076b072206d90690064705fe05b5056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 16 then (if page < 15 then (0x33814604ece027008f3014604cc8051812320090023b601b008eb814602eae017008ea0050023fc04981f3e0126078f004981c380126060cc049813320126048c3049c9808ff812007e0087e02400f8010f804801e0021e00900380043801200600086b02400ac010d404801500219c09002700433012004c008640240090010c3048004240086010b604800d80215c0900170042a012002800851824002120023008498240021fc08b03f7f01f8017f808b03e7c022c0f1f0078005f8022c0e1e0070005f00180017ac08b02b6a022c0a9a8054005e7022c09d9c04e005e6022c0999804c005e4022c09190048005e1822ed8116036b601b002eb811602eae017002ea005000ba3045c9822e4c0172008b008480040017fa0f906081f40f2041,0x90208e008be089c087a08580836081407f207d007ae078c076a07480726070406ef06da06ab067c064d061e05ef05c0059105620533050404e204c0049104620433041103ef03cd03ab0389036703450323030102df02bd029b027902570235021301f101cf01ad018b017601540132011000ee00cc00b700a2008d006b00490000) else (0x3c01900700247003200c0048d60640158091a80c802a01233819004e024660320098048fe03f010ff018607cf806181e3e00f0043f006181c3c00e0043e00618183800c0043d6061815b500a8043ce027010f3018604cc8061812320090043fe05b01f806df80b603e00dbe016c07801b7802d80e0036e005b018006dac0b602b00db5016c05401b6702d809c036cc05b013006d900b602400dad8086036fe05701f805df80ae03e00bbe015c0780177802b80e002ee0057018005dac0ae02b00bb5015c0540176702b809c02ecc057013005d900ae02400bab808602eb605700d805dfc0a803f00a3f015007c0147c02a00f0028e00540180051ac0a802b00a3501500540146702a009c028cc0540130051900a802400a2a0086028b605400d80515c0a801700a3f80fc023fc05181f3e00f0023f005181c3c00e0023e00518183800c0023d6051815b500a8023,0xa6e0a3f0a1009e109b2098309540932091008ee08cc08aa0888086608440822080007de07bc079a07780749071a06eb06bc068d065e062f060005d105a205800551052204f304c4049504660437040803d903aa03880359032a02fb02cc029d026e023f021001e101b2019001610132011000ee00cc00aa00880066004400220000)) else (if page < 17 then (0x3a00b8d006cd00680166804401bd0088036200d002d600bf005c700b801ee00f003c501280162805400b2805400b14012005a802400ba009002c3801e1400b0c00b18016c00bc08ddfbb8db7b10d63a68d0ffc0fc03f01f3f81f007e03c7e03e00f8078fe07801f80e1f80f003e01c3e01e00780387f03800fc060fc07001f00c1f00e003c0183c01c00700307f03580fc056fc06b01f00adf00d603c015bc01ac07002b7003580c0056fe06a01f80a9f80d403e0153e01a807802a7803500e0054e006a01800a9ac0d402b0153f819c07e0277e03380f804ef806701e009de00ce038013b8019c0600276b03380ac04ed4067015009dfc0cc03f0133f019807c0267c03300f004cf006601c0099c00cc0300133581980560266a03300a804cce0660138099fc0c803f0123f019007c0247c03200f0048,0x9b609a4098f096e094d092e090f08fc08eb08ca08ab088a086908490828080907eb07d607c107ad079a0789077107590741072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 18 then (0x4582161c10bdc0e6053fa06d026f10368137e81c40dbf40da06bf606b025f7033811fcc0e7d606be5032df02d812e9810e2810fe80f403bf407a035fa04101ec101e8076080f406bf407a03b8203d01dfb01d80afd80ec067ec07a03be2031008f102080c6080c4023c406202fc405e01182031017f681b768037680f7d006ed012ca00df404bb406388037d018e2025da02bac01be80aeb012e202bab015eb01780afb01780ae9404b9404a005ca035012ea025002e6023be01f007fc02e00f8403e00f8403e017ba02100eed816eec0773e01fb603b,0x6b3069e0689066806470626060505e405c305a2058d057805630542052e051a04f904d804b70496047504540433041203f103d003af038e036d034c032c030b02f602e202ce02bb02a702940281026d025a024702340220020d01fa01e701d401bf019e017e016901480127010700f400d300b4009400740053003e002900140000) else (0x18a0c3c105e82d7ec1760abfb05d82ceec1660abfb05f82eefc1760abbf05d82cfc41820b1c105882a7b01780b00550290119da08da5046d58236ac14bd60bb055f582bc157760af055f282d414b6a0a9052d9828eac1474e0a3df05f827efc13e097da05d02781380920456d82ef6c1177608bdb049dd824f6c13f7609f9f045dd8276741173e09db3049cb824e541279a09d046e6823410b3a091046c8823410b9608bab045c7822e341178e0a7043e3825c10f4e097043e3823c10f2e08f043e3822410f4e089043cb822410f1e089043e1028812408a04302130c10f4608793043c5821f0c10b26085,0x7550740071e06fc06da06b80696067406520630060e05c505b0059b05860571054f052d050b04e904c704b2049d04880466044403fb03e603d103bc03a70392037d03680353033e0329031402ff02ea02d502b30291026f024d02380223020e01f901d701b501930171014f012d010b00e900c7007e00690054003f002a00150000)))))) else (if page < 29 then (if page < 24 then (if page < 21 then (if page < 20 then (0x17e07f02000fe07a030815c07c037bc83f810007f03b01b80bc03efe07002000fe07603701840bc05802800f80417807c02000fe0790340160070037e805c02c0146028fd07c82f01700a301a4001f20e106e03401820990307e83841ba0ba04f0248115fa0bc058028c02200db883e010007f03c81d00d003701adf01f808003e81b00b805501e00d6000e106d83601a00a00307c82e014604101ed20190079034015c0a004f02480225c06e01f00c005e02600700375816c09e04b824810c05701bfc835c14609901b44012004f02680bc0400118003c41d00e106682c00e10006082f816a0a90205e01f008003f81e40e806801b80d7701a00cd0650310099e60d3059fd83cc167ee0f3059fb83cc1a7ea0f3059fd83d41e7ee0f5079fe83b419be20ed066fe83c41dbda0eb066fe83b41d7d60cb055fd83ac197de0eb055fd83bc1d7de0ed075fb839c14fde0e7053f4839c14fee0e9073f4839418bea0e9072f683a41cbe40ea07303901840a2f3061f5830fcc1d7ce0c3f3073f2830fcc1cbf60db069fd837c1b7be0db065ef836c1a7ba0db065ee836c1a7be0dd06de9830f2c1878e0c3,0xd390cc80c640bcd0b5c0b200ad70a730a1d09d4096308f2089b085f07ee078a072706eb0694063d05f305820539051704f504d304b1048f046d044b0429040703e503c303a1037f035d033b031902f702d502b30291026f024d022b020901c001ab01960181016c01570142012d010b00e900c700a500830061003f002a00150000) else (0xf406082e016a0b20520253a81660ae055828811402aa483e010007903b01a00b0038cc04e024011a08a0424001fa0fa07c83b01780b503e6b832414c099047022010f0007f83041780b80578103e41780ba05c02d816a0a4051025012403401952019006802b81400920440047703781a00cf06502b813c090045013805e011be03f010007d03d01d00b9fa0fb04f027012408a03ddf01f808003e81e80d805501e5801c008003e81840bc0550280127901a80c80628308108055024e102a414409904902281130007083781b00cd0500182000ff070836019e0cd0500183b818e0be057821c05d1107002000c205e02c0140041a60c705b027812e09200b7d82d81660a204900ca000f907883b019a0c905801c2c00e004001840b805702a814009fe00ae04802000e206c028013c06002f0130080023d80dc067833418808c0265801c006102e015c0aa0500278083500fa06102e80e803c0060027bc0fe071f405e02e016a09904280d2c00e004001f40c20550280124041dd03e8157b414009104702200216007002000c205502801340920208003e41e80f306c02f01700b505201e0069f20f707a83a81840b5053828a000fd07a03b01c00d406602f016a09904a81f00b90007883b81d00d00387883b81d80e80678334160070d8067832418e0c205c02d816a0a204f026412408a00c005be41ae0c205c02d41440a004c824811408800c7c83d41d40e606102d41450006082f01700af02000ff801200710288136f01700b5052024c0696007002000c205e02a814009a049f207883981c80c205f02d815e0a805100b804de40f107783901840af05152019006803081540a004d0248023f41f60eb04f027012408aee05f02bc14c08e01768028012208e0440043d01700b50590250069840a204c824812208a044c001fe0f1075837817c09e04e024811407eff07d83ac13c09c049022b241840a204c8248114089fe07c02000fe07903b01b80d005e02c00f8071fa0dd06d035417409e049022b041780b805802bc14007f01f80dffc1fa0fb04f027012408afa05f02f01760b20557203501980c506102100aa04db0038010006102f01540a0020,0x18cc1876182017bc1773170f16b9166215cb156714d01479142313bf134e12eb1295123e11da1191112d10d7108e102a0fb90f150ebf0e4e0deb0dc80d720d010cde0c950c240b990b360a910a4709e40926088f083907e207a6075d06ec065505ff058e053804ef04a6045d0407037c032602d0023901d60166011000c700640000)) else (if page < 22 then (0x8003c41d80e806802c00f2069024fc83c41820bc05002640817807c02000fa079034016006a019e806c03401920c40438123e41c20c105e02a4140040ee07682bc14c08e0177703841ae0d0067832411c04ef906482d41600a904400a3e01a808003e81a00c204301c5501a807d03c81840877007802000fa07103401400616007002000c205c0280124082019f1064828012208c0440042e00f004001c40d806802480c0023ac0d137c07e01f40f206c0308154083fe0e106e03601a00a00305041e008003881b80d806801844013209002c81400820190088033e41c20c1050026412808700c534190058028012408c0440044001f20f10668324160070d406601d00b8058028010fd01780b805a82a4128034ff07b83a81c80d7061028b841aa0bc050027410b4d03600f006002a01200329a0c803401600a00490230112980cc02e014009a04a0224001fe0f907083701ae0a00307c83c41820bc05c0280081f20f105c028c051e20e806c035419a0c90440122000ff07083701ae0a004c8183541920ab04c822010b7c07e01f40f206c02e01540830007e83841b00cd06482800c1fe0e106f82e81380920457502e815c0ab051022bc41d80e806783241600af0387f83f41e20e805802bc0e1d00b805802a414808701470024010007f03081600a004f01800bc0400110047e83c41d00d006082c00e1de0d406781bc0a90007e83e81c20cd05e01f3fc1f60f304f027012408ae106082f81780b80580103a016a0b00548264110028d805a82801320960440063e41920b505802a41480880146c03401920c606202a4091fe0fd06082f816a0a90505301fa0e106e833018606c0280124019dc0de061823809de20e106082f81780b80580283c41a00c300880372012e056024006002fde0b605702a014e0a201363029812c08e044021fe01e008003c81d80e807103601a00a00380184001820b50580280132040f1070828012208c0440043f41f20c105c02c0140040,0x169c162b15d51564150e14b8146f140c13b61353130912a5123411de116d115510f1109b10370fc60f630eff0ea80e520dfc0da60d5d0d060ca20c4b0be70b910b550af20a8e0a4509e1097d092708de087b082507cf072b06d50699064205ec0596054004ea0487043103db035d032102be0282023901e3019a010300ac00560000) else (if page < 23 then (0x57e045021810800a0030012aa022810800a0025540450218014006aa408a00566031b82e80758d8c1a0b601b6122ea82b805d840ba60ae01768a32f83201840480216610640308090042d14661061010b44197c184042d0c65d061010b45833809dc08dda0e00306ef0700183771b141b405add86c306d016b6d83680b5b68d620d402a6b306a0153b583f80fddac1f807cdb46b3d8469bd6468bcc463bcbc637cb8635c74613c70611c6c60fc6860dc1c5d3c185d1b50581ed60f803c6a033815c054008803fb01b80cd0618230099c20dc06b833c19a0a004c8183841b80d706a833c19a0a00306e034018604cdc05a828013a0990465f81fc08003f81e80dc05e01bdf01f808003f81f40e805b02ae082f01700b005002040fa071f807803ac1d20c80347f03c01d20e106b833418c0ae04701c009d2e05701fc09e03701800bc05400ea004001820bc05c02c014008001e00e0032011a204902401140860420042f01700b505202500fa07903ac001fe0e106e033c19a0a003070830c13a09402a0063e01c20cd06302380f007103780bf201520a702400dc04f4806401a00b00550280124022005aa03500fa07402c015409a04900a7f83d81c20d806b831812c056f006601f40dbb80d806a830c128054e4066032018a0c204201340937807c02000fa0790340154092038a603300d805c02a8134092011,0xfd30f7a0f3b0efc0ed70ea50e730e410e0f0dc30d840d520d200cee0cc90c970c720c400c0e0be90bb70b920b6d0b480b300b180b000ae80ad00ab80aa00a880a700a580a400a280a1009eb09a2095908f608930864081b07b7075306f006a7061d05ac051404be045b03f703ae033e02f50284021301b00181013800d500640000) else (0x4001fe0fd07a035417409e04e024811407cdf06b833c17409e04e0248115fe0fd07d83981c80c20517403601a00c905002441100870240042000f107603a01920910384001e20e806482801220880380043ec1b40bf04f027012408abf03f810007f03b017809e037017eb82e014009904a0220031fc0e004001fc0f407603081780b805802800fb10148094046022010b7e07f02000fe07602f013c08202fc705d5c605b82bc13208e044021f041780b805802800fe03f017f3832415e096047022010fd302b8157c019c0ae04b823c0e16e0b005782a414809904400a3fc1b00d7069031812c056f805b02000f207603a016007c03801b809802de00bc05c026410a07903a81c00abfa0fb07883a41920c205102781380920457d82b81560a20457903c41d40e90648308145fa0fb07303901b60c20517e83ec1cc0e406102cc14409e04e0248115b00d0064830c110048d7068033c1920c404c82200917e07f02000fe0790370178082037ec06282f01600aa042ff03580c205f027c001fa0ef07603981c80c205e02880f806102e8156a80d403a01700b00550048016000fd07783b01cc0e406e03081780a203e4001fa0fa076035417807c8003f41e80ec07003501980bc04e01f00b9d00d5068032418c0880247f83f41e20d505e027813809204501f3fc1fa0f407882f013c09c04902280f9820bc05b82d415e0a00207c82f016a0a904a01f40ea055f806a01640920198003e41d00e106a82e016a078bc83900e806c0340194088024b083900e806c0340194088024bf82e80f403e01e00ec06402a8881b007803001500900197903600f006002a01200322209e02f00f804001f00b003ac209c02e00f004001d00a00329a084022009002800c004001622084022009002800c0040016aa084022009002800c004001682084022009002800c0040016f2084022009002800c0040016c2084022009002800c0040016ea16a414409e011007ae9169c14409e011007aea16ac144022ba45a9051008ad5160413801cb5057f04e0072d315f413801c,0x1793170816a5164f15d2157b150a14b4144313ed1356130d129c1284122e11cb11751152110910a610500fb90f490ebf0e830e2d0dd70d4d0d040ca10c300be70bab0b060aa20a1709c0093508df086207e5078f072c06f0068c062805c40560050904b2044e03ea0386032202be025a01f60192014600fa00c80096006400320000)))) else (if page < 26 then (if page < 25 then (0xff07883b01d00c105802bc0e1aa0c105b82801320880438063fc1e20e8068033c182070d983cc16bfe0f1076034019e0c105801c3601aa0b5054826412c08800c6c035416e0b504c822010e018a603300fa061027813408800cd506482d4122088042ea82f01700b505902900694d07002000c205e02e01600a1700b505902500fa07903afe03d01c00dd06c03541980c404e02500b8054bc03e010007d03c81a00c205501c5e01f00f504001e40ec05802a80e2000fd076035419a0bc05a81f2000fd07603701aa0bc05a81f2000ff06d03041780b004e026412408a0207f83681820bf04e0248115b40c105f82bc13809204566832416a0990440217f41d80b505802a8118085ea07483901840be05c02dc16a0a6051025806dd00d506803341920990440123a01ae0d006482641100870246a834019a0c90630264110048fe07c02000fe07903b01d00dc06802f016007d6007002000c205c02c013c041b00c105a82801320880428063f41f20b504c8214069740afa0a204f0270045f20f207883a81d20c20516202d41320910440217fc1f40ec075832815e06af906c035416a09904b02200317e07f02000fe06e02f015c07c0378003f41d80db06a82f016a07cee05802a81500a604700b8051fe0fd07a83c41de0c205a82880f9f40ea06f03701b60d2067033018408a02d013c09b4c06601700a004d02200c7fc1e20ec0740340160070fd07d83981c80c205f828813c09c049022be01c008003c81d00d006102a814009a0380107f83f41e20ef07303901840b505101f2c00e0030815c0aa04f0268083d81bc0d7064826410e056f807002000fe07903401840ae04d01c00835c1a80d00660324184099044021c0aa04d0244b815c03e01800bc04c0250075e41c008003081780b80580104001fa0fa07983b016a07cff07e83c41a00c205a82c014409e04e024811407c0387f02b808203f01bff03e01cc0de06c035c18c0b604b01d80adf40ee07603ac1940aafd06d83601ae0d506202500a9b80db06c035c1aa0c404a0153d01780b805a82ac128034bc03e010007903401840ae03801bd801c008003c81840ae0500278082c00e004001e40c205502801340419e0c906102c01440a004902441140880085f81fc0a804001e40bc057027810405e028,0x1a1c19b91956190018dd187a181717b41750170716b1164d15f7156014ef147e141a13b6132b12d5127f123611e0114910e6108310200f890f250ec20e790e2d0dd70d8e0d380cd50c640c000b9d0b2d0a890a3209dc095208bb083e07da078406fa066305ff059b05440493045703cd0384032102be026801f701860115008b0000) else (0x14806401a00ae055028013c09a049e605b02b814e0a204300dc05fe00b504c822010a0700308144023c20cd05802801220880087c03c010007903a01c40dc06c0340160070030aa811004802280a0030017808002200a0044001f20f10760324122070be03f010007d03a01b00b603cd806102e014e0a2050026412c0920450063841920b0050024411c08c0445c02c01520a4047821c05140040010407803701a80c005e0208003c41d80e706802c00e17e07f01fc0f4079037010406f55011400a0030013e41e40ea07483081520a2aa80a9053822805e0270057903c41d40e906102a41456007002000fa06102b81540a004fbc03e010007903b01a00b0035ee06f033c19a0c6047013af80fc04001f40d806102a80d7fc1fa0c105e02e015e040d806282e014009904280633418a0900248114021b80cf066831015604cb803c010007103701a00a1c0c0e406a0330193e01c00d406402e014009904a02200b00188003f41e80ec06d82f00f9748afe0a204f0270045980afe0ba05102781380228003041780b805802640c2021008ea83341820bc04e826620090028008002200e0045801c007d03081780b00500107c83701aa0c405a82640a9ba0db06c035c18c09602b7782fc1560a20455b02cc15c0ab05102481140320157982f81700b7053025806d98c185380700240060021380800380120030010c105082640c0010be03e41ea0b504001f40d805c006ff83c41820bc05c02dc160040fe07003041780b8058028010007f03b01840b8058027813405f7c07c83d416a08003e81b00b803ce806402e016a0b004401200516c0a803c8104072028b082700fa05c010007402800cf106682801220880085c02c014009904a02441180880438060021e40f107683981840a2bf03f810007f03701780ae04101bec03401840b8058028814009904902441140180087883bc0fe06f8003841b00d50680334140060ff07882f815e0a604700bbb41aa0c904c822010b8e418405a02100ebc41d00d806783241100870246c03541820b50500264110018,0x1799172816c5165515ff156814db148414201396133312dd126c121511b11172111c10c3106d0ffc0f980f420ede0e880e320de90da00d490d0a0c800c290bdd0b840b130aca0a730a0f09b90963092708b708610849080d07c40788071706b405e90578051504cc0468041f0395034c02db0237020801a4014e010500c600630000)) else (if page < 27 then (0x5e01f008003f81e40e806802b8156f00f804001f40f207602b81540715501140490088028013b00c205e02e016e0b5054829c14409904902280680188003fc1fa0f907a03b41b00c205c02880f1600a004882301100610288124021d20e506a82f01700b505202640694c06601b00c20550268124023aa0c906082d414009904400628008003e810407c038018008220090026812406002000880233c19a0c20548288140092048822810fe80dc06c03541920b50428153d81e00de06c031812c07002b7802a414e07001b809e2009003081240820300088030011e00e903c81c00d3ea0ea07303541840b50517d03b81d80eb0678334177978b4e0a201d008803dc0c1e0070f106483081700a9052028812408a0147f03c010007f03b01c40d806102780f80610007f83041780af04c8102f808003e81e80f206c02e00d7f41e20c105c02640c2021008c001e20ee0760324160070b0038010007d03c81840bc0550286b83541700b70500264128018e0607d03901b40cdfa0f106082e01600990308084023ae0d505c02d414009904b0063fc1820b50580280132040e806b834019a0c906102881320920450123f41ba0cd05d027812408aa802d00e805001e00e7e83e41820b005002640815fc150028cf06682c0140091044021ef80fc05402000e806c02e00f00518e418409f0217883a41500690146783081600a2050024812208f0450220021a00c205782881400920488228110010b804001e20ee076034016008003701b00a0030cc06401b00d005c02c014009a04900880169a09502200d4018008002df81fc0a804001d80e205e01f00bc051820bf05400fc0517c07e02000fa079036017006bae0c905c02d414009904380635c1920c205c02d41440a004c8248114018fd07c83d01d80dc06081f3e41b00c104c825812208800c4400c2050027810406002f00880300115502900c804501a00b0050027813409200a0047e03e010007d03c81d80e806c03401700b003cf907883401920c404c8220091100480140092030010004400b2e08802b812005001f00c005e026010004401d3605b01fc0ae03e01c00dc04c019e004801f40f206102c014009a0300100044011e20ef05701f80df6007001f40f206102c014009a020,0x19c7195618e5189917e8175d16ed167d161915b6155214ee1471140e13ab136212f112b5125f120911bd1198111b1091103a0fd60f730f1c0eab0e480e090d990d360ce00c560c000bb70b610b3c0ae60a750a430a07097d0900086807de0787070906cd06690606057c052604c3044503ab031402b1024d01b5014400ad00710000) else (if page < 28 then (0xb803a41920a904001c409a011ddc5a706102880b404201d008803d70074832415208003881b00a0030cd06483081520a204a0248114085da06082fc15e09c043ec02e014009904a021c031fa0f9076030416a0b004f027010e07c0207d836816609e04e0248115e40f1077839019e087b083200b00500248118088008b003800fa06102a814009204101052019005802b814009e0490220022000f107603a01c00d1066032016009003801433012006c02e014009a044018008002200c00453019807d03881540a004d02200336019e0cd06483101100870247c83c41c20c90630220091fa0f907603841b80b503e52019006803081540a00490088016000fd07a035419a0bc03e5e01f008003c81a00ae04901c00dfe019008003c81d00d0058028012408803800470837c19e0ba04e0248115da8e07e80bc05b82d414809401a7403601920c60440154090045002ff83f41f20ec07303901840b505101f3e41e60d806b835418c09602b4001fa0f907602fc1780b504f027012408a03e52019006802c0140092044003d2019006802c0134092011002c001f20f606c03541820b503c6a83341780b50500277c01b00b8050025811007000c4d816c07902b80f80700370130067d41e00b503c81d40e1a808403a01700b005502200f4028008002c001c20d806782800fa05d02ad54045006402200a004d801c0080030816c0b00500106602d3836c14403a011007b541700a004c8258110018d8060826412c0940440063fc1e00ef03801bc05ff20f007481c00d3e00d506281c008a0058003fc1fa0f907303701840bc05101f220090030813406002000880237715fc1840a2021008a8007f03e81040700370180083c81de0ed07503a41840a2aa80cc04802280d805c02a81340920300100044015700af05482901100870146602400d805c027813408802f0100046900c803401540a00490230023fc1f60f507303901840a204f027012408ad506682a4128088042f803b81bc0d006302380e004ed805c026412c08802a805400b4806401e40d00550280124022005cf064830816e0a6051026412408e045021ef00f804001e40d005701c00dc033760b805b82d414809401a6c02d415209904b022010a018,0x1978191418a1183017c0177717211697164115f81594152314b2141a1383131212af125912031192113b10ca10330fdd0fc50f6f0eff0e820e1f0d870d230cbf0c5b0c120baf0b3e0af50a6b0a0709bb095708fe08a80852080907cd0784070606a2065605f2059c04f5049f042203be033402eb0288022501b4012a00b900630000) else (0x2f208003e810407c0380180082f208002080f807803801800822009904801640a003000c8044019c20dd06a830417e0af04f0248115ae0d505c02dc16a0990440063e01e008003e81e40e206802c01540a00380185e02e016a0b205201f40f207501a7e83841b00cd0648304140060f807802000fe07d03c81c40d005702a80c005ffe0e106082dc16a0b005052019006802c015409a0490088023fc1c20c105a82c015e0a004cfc0320100079034015c0a004f02480e006e008b882b812006e02800f806002f00880380117007801fc0f207103601a006002fb082400a0030010004401c00cb803c01000710340134060011d805c02641280880208084023c0c0fe07d03d81980c9fe0fd070833c19a0a003067832416e0af04c822010f820bc05c02c014008103e81e7e41aa0bc05a8290132034f906a82d416409901a7c83dc1ea0d806a03301920c606102201080550268122000f9074035416a09903c7d836815609e04e0248115ec0be05c02dc15e0a904b00dbf41ba06102eea83241700b5050026412c088fd06a82d415209901a7883841b00c205c02c01440a004c824812208a00c0043841aa0b805a828013208800c5e01f007d03c81a00c205801c00d7b81d60b0057829811c02efd07083041700b00500102000fd07883b01d20d506483081780a204f027012408a03e6a8324152099046022010b9c0bf053823c114086007520190068030815409a0490047b83c817e0ba0598288124032e906a032018a0c2042015409340040010407c0380180094041ec0be05b82d414c09601b7e83d01d00e506a832416b9a0c9058028012208800857f07c02140f15fc1c00850307c838418209904a0220031c00bc05c02c814809403000d220061024810406001100700300119006802c01400920440120050018008002f083241820b804c82581100188803401600a004602200a003001000440180088802400c204d02080c0022008aa808a0248064014009f907882d41600a904380a3f81700a905201f80c20510140046000e106082e016a09103080474019a0c1050024411c088fd07c83a01b00c105a81e3841920c206082dc144099049022810e018fe06f833c0fc06102ff0835c1840b805a82881400990490228110018,0x19ba195618f21881181117ae171716a7164415ad155714e6148313ec136112f0128c122811c51179112310cd106a10140fcb0f1a0ec30e6d0e0a0ddb0d780d2f0c7e0c1b0baa0b540afe0a3f09e90993092f08cc0869080507af0759070306d1069f064905e6057504eb048803f0038c034002ea027a021601c0016a00e000970000))))) else (if page < 34 then (if page < 31 then (if page < 30 then (0x36018608803881440238e418405a021007f601700a004c824c031f00f007482a413209204502240d15fc1fc07ef207503a41920c2054828be01780b805a829012604101ccc8224090028aa03500e805c02c015c0aa04d02100e804401e00e0050014006af855304957e2aa824a2e05a01d007803800ae406a03301900b404201d008803c01c0055a02100e804401e00e002800c004e406a033019008402200500180095302100880140060024cc084022005001800917021008801400600243c0840220050018009600aaa0920480042bf154c1240900085a02100e805e02200e004401e00a0027f03e81ec0cc064021008803c01c00545812c05600f006002e006a903480e405a02b014c0851404a00d003801800a8012640b203900e80680330115001800b403a0108078038018008002abf8330099a241b40d402d0152000fd07c835419a0bc03e4001f20f4074032418209903c7c835416a0a004c8220031fa0dd066830417e0b704f0248115fa0f106082f81600990206b83541700a004c82581280888003f41e20d506082f01700b5058027813809204501f0081fe0f106783341820b00386b835417009904a022010e018be03541820b504c821410007d03c818409a041bc838010006102f01600a0020ff07883041780b8058010007ffa0e006e83681a80cc04e0187fc1e20c105b82d41600a0d506682d4152088042d801fa0e006e82000c20580280083fc1fa0c105b82d41600a0ff07e83d01d80c104f027012408a03e7f83f41c20dd06082fc12408af907883841b80990488183b01980bc05802a814809c04802281090007f83f41d80e606e03081780b505101f32012006802c015409a0490180080022008ff07e83c41de0e907303241840b505101f3e41b00d006102d41440a004c824812208a00c004220090028013c06002f00880300117004001fc0e206c034014006002fcc04801f40aa04d02480c00400110047d03cc17c0bc05d82d41555406a01f40f205802a8134092014f9070830416a0b004c81e4033aa0bc05c02d410a07501a50010006d02080f80700300107d83c81e20e906e034019a0c406102a414404c,0x189a1851181217c91759173416de167b164c1580155b153614ec146313f41385133b12f112a7125d121e11df116310e7109010390fe20f8b0f0e0ee90eaa0e530def0d990d290cd30c700bb10b5b0af80a6009fc0999093608e00897082607d0075306f0069a061d05920508047e03da036902f8027b022501b4015100fb00970000) else (0x788354150099044021c0c205102400a0023fc0f8073035817c0b805b82bc13208703b00dafc0fe07883b01d00d005802000fe076030813c07d100480140060020008803000f0107f834019e0ca063023809dfa0f505a82a00a8028cc0430210099980c80308144023ea0ec06c83541a00cd0460133d41c00d505a82000fa07903081600a004d01e0083f01f00e406a02f01700b5054826410a07901a7703b01b60d0066832011c08c0308144090011fc0640308144092048022810c07c03401600a004902200c005e020008ff837c0c205fff06f83380c205faa80c8048022810c06802c014009204401800bc0400110057803200c2051008f0024010006102a81340920410088023d81840be05c02dc14408a043021006dd80bc0580290117dc0d006180bc02200fcc049022810804c0027c03c010007d03c81d80e206802c01540a003088024011005002401080600280110080030011007002800d5f812408a042002800960078038019808003c81c00c20550280083c01d60cb03801840a2011e004802000f206102b813c06002f0100044019e20c905a82a4132028d406401e40c2059b805a8280132096044015402a005c803401600aa04d02480c00400110070023801520a7042018006df808604201f3701a80d006402881240860420132d810c08401b700218108060d404302100a9dc0de066831816c08e02700dbe01e00e907303201700b505902a41320850347c03c01780b805a829012808003e81e40e206802c0140070030f807802f01700b5059029012808003c81c40d806802c0140082030fd05e02e016a09904281e40ea055fa07703ac1b80d00678334099160190088027c012008003881a009a0200088023f016a09904402140f804c02457f0780308144070f105a82a413208803480a3f815c0a804001e80bc04f02080ec050011f807802a413208903480a3e015209904481e3c010c0840387b83cc1700b504a00d3e81c80d406603201740b405502100e804401e0057883701a00c40540230098028c804801a00b004d02480c00400110040017f81f80fb07903a817407f03efa83981aa0cf066832c1840b50515f41f00d605402000fe07903a01a00aa028bc03e010007f03c81d00d0057024fc02a413208a04481e2f814c07e03841ba0d805c02d413208a04302101000790360124082011d40450218108054,0x1aff1a7519de193918d51871182817f917bd175a16b6161f158814a3147414381377133b12be1241120511bc117310dc101d0fd10f460ef00e590e100dd40d640cda0c910c620bf20bc30b940b650b020a6b09a008c8085807f507c6075606f306b4065e05d4057e0542051304ca042703c4033a02d7026701dc016b0122003c0000)) else (if page < 32 then (0x3f41e20e506603201880b805a82a013207902e016009204401a00a0022005d404201e40b805802a811006a00c0040016000fd07883901b80d006102f01600a203e01c2000f1070837019e0cd06202a01320700300130051f00c805402400f207102a812406002000880173015009003e815409203001400800235007f02d010407e02800e7883a01b00c9054022010e04e02400a2b812008003881b00d004f01800bc04c020008ff033810007f03c81b80bc057028013c08c04101780478019008003c81a00c205702781240400110046b02181080568883e010007903a01a00b0038f8054829c10807801b4001fa0ec06a82d415209904b02200ab5408003f41f40ec070835017807902a8134092014bc05a82a413209403c81d40ab0007e83c41c20d806682800c10007f83c41d80c805801840a2048008c001e20ee07602c00c2051008fe83c41c00cd064031010007903401840b005502480c0040011002d7f05b0288138036ae043021005d5501cc0b605702a414e0a2045021805e00acc06401f40d005802a81340920110044001fa0f1070837819a0a003052019006802c0124088021008803f2010c06802c015c092044013005801c008003f203501980aa049022810804400a0030013841ae0b705a828013208800c4b81fa0f107783981c80b605a82b814407c02080d806002a0134b81e20ef05701fc08203001780a804d0007083781b80d004c8183201520a7042012006d52099044808fc01aa0b505482640f807001a7802b8120080038814009e02f01300800230007e83e81d80d406602f00c205d02af0835c1700b70500264128018f007083501900b805a829012808604201e40d0050027013009204101a00c0050008f807802e016e0a9052026412408a04480b80519c086042013b841aa0c905c02a4148092044021810804c0146702e813c09c0428138092011004f80240100071034014009e0300178044018008e106e03501900a2049022810c0840270133dc16e07903be402400f206802a8140092030010004400be00e106e833410c08404001e40e206802a8140082030fc06a02100fa07902e01600aa0440208050018008002c9022c10800600270835419208b0267c0218108078fe04302100fd9009e04e021409002f008803f841920a904c824411c088042d702400dc05001f00c005e026010004401c00cfe07c03c016c08003e81e40e206802b815406c030017ec02e014009904982233815c09e048023c114011e406a033018a0c2042015400be20d10540138098028be82400a00300100044018007ee068033c18c08e03f81840be04e,0x1dce1cdc1c521bba1b151a7e1a0119ab192e189717e6174f172016bc167315f5155014ed1489140b13a712cf1290126111d4115710f310820feb0f620eff0e330db50d5e0d150ce60c830bf90b7b0b180a0c0975094608af083f07a8071e06ef066505b4050304c7048b045c042d03ca036702d0021f01d60180011d00d400700000) else (if page < 33 then (0xfe07802b810007f03c81d80e206802f00f806002f0135e01f008003c81a00ae05501c00debf83f01840a203e4001e20ee0760384122070e006602000fa06102a8134092020008fc83c41d00e006c03301700b705402000fa05502780a004000c002fc83d01e20d805c02dc15006102c81240515501c00cd06402d413208a04402000fa0680308154092020008802ac00e006e835419a08003081600a0020f9066031016a0a804c82400fa04902200c00500200088033e41e40f1074834019a0c6054023810e04e0145f01f20bc05c02d41640a404001f40d805c01e00d2000f207883b01d00e4068030815e0a2f405d82e016e0b50520252aa032016a09904a82280d005802801240880240060028011f20f107402a013208804381840a2028008f0032010006803081700aa049010004400bfc0df05401840be0288003c41c20d806782e814009c04902280c1e00e004081f4083fc0f007002040835502c2090045014006002f0100044014008ff07e83e41ec0e805c02d40f1f80f9070035416a0a404c822010a07d030815008b1005a82640a004901a80c004001900880337715f41840a204e016808403a01100780390007c83d81d00d505c02d4133bb81840a20490228108042011002800952099049022401726053011c06c028013808800d7c0a603e41ea0e9073032016a0a2045821810808003e81b009203c008d3019808604201f40d805502480478419a0b504e8267e41e20b50548264110028c804801a00b005502801240600200088017841b00b504c82581100410108046a90218109900860420123d01840bc05c02d41480a2045021810910048014008e020008802000fe40f1072030817c0b005782a814408e01770032012008003401840b80580280124040011004001ff01f00e906a02f01700b504c82140e8034aa80c804802280b00500248118088030017808002200ae006602a00fa07902480a0040011002f883941a00cd064831816a0880244001f00f107603801900a804881700b004902201040500110065801c00c905b82a013208704001e40b005002780a0040011fe05401840be04f0147883801a80d0066828011008003a01840b805802a81400600200088016200d006682c0140091044014006002000880300110007e83d41e20d006783341920c205a828810e07002670033015008003c81c40aa028010004400bb80cd05e02d414009d04c8072000fd07c03c41a00b005401e40d2049fc07001f40f20710308154082011e006a024010007403081700b005502800c0040011002c001f00f107603401600a803c81a4093e80f1076039419a0c905af903c41c80de068031815008e04381380511006302dc150099048023c11008702800c00500200088033781b60d806a831815009602b00a3f01980a803e81e40aa049022010405001100644419808402e015409a04900a0044010005,0x20d820271fb61f771f201ea31dcb1d411c661be81b2a1a9319ee1970191a185917cf174516fc1671163515f9156c1509146513da134d12e91269122d11c910e3107210360fe00f560ee60ec10e920e150db10d270c760bec0b380abb0a4b097f08c00877079206ed063b05b1054e04d0046003af033102db025101920122008b0000) else (0x17e07f03841be0d7043021010007603880fad3830814409204302100fe07d03d810804401ef9078038419a0c805a8204090041c6e0da06102e80fe07d03d810bf81f40f6042011007803800a0030013c015c09004001c40d805002780dc05e0110046c02d414009904b02200b2055024f083401900c604701c40de048017fc838419a0b504302100f9f20e106402d40f804c0247c83c01c20cd05a81f00e10007803841b80d806883301900a004801800a1f00f107303901c20cd05a82c010207c03c0107e01c20d4066032016a09904b02200fa0780340134060011002fc03c41c20b805a82a413208103e01e009a04101b80a0023c20c805a82b813209604401fc0d0055027813409204101b80bc04c0110040016000fd07883981c80e106783201840b50580288132092045021c0f807003601a00c00550268124022005cf063029813e099044021fc41c20b805a82a413208704081e40e004c024810406e028008c001fc0f107203841840b505802880fc07c0380133e01e20e105c02d415209904382040f207002681240820370140046000fd07883901c20cd06102f01600a203e01c35019808403a01700b005502681240280110040016aa03301900b805a8280132096048022811007903401700aa04d024810402200a002de419009003401600a004901000440100078003f41f40f807603841a80bc04001f00f2076034015409a04900a4001c20dc06c028010c084030013b901a80cc0640314184049d4066032012008604201a00b00490180080022008bc03e01780b5054826412808003c81a00aa04901c6112ea15fc1840a204f02700b40420117302d815c0a7051022c10c037bc03e01e20e607203841ac0d406102d414408003c81a00b004901c00df841840b805a828814009904401e40b204900c44019809204802281080500260124060020008f883b81d80e106c833c18c0b004701c009d4c06601b00aa04d02480e804401e00e004400c004f006402000f2071034015409a04900880226c0b603f81e4082037013005bf41e00e106c032416a09404281c00a9fa0e106c03541880b504a0152000ec070833416a08604201f00f2075fc04301f000d7905702400dc05001780980400110077e021c0f8004f1072038419a0c805a82c00f80700247c03c010007d03c81c40d005802a814006e030c804301a00aa04f024809802c011004001ed315f413805500a8016fc0f8070837c19e08003c01b80ae04101bf083781b00d0067833418c0c505002380c004ef807802000fe07903a01c40d806801c00dc06002fbe05501a808003e81d00d805b02c015408803ce106c82640ac054f005e02e016a0a404c81f40f207503878038418c09904b01e40ee07001bcd816c09903b016407c03801b8098033c20d505c02d414009904b0223f81f40f6066032010805e02200e004401e00abf03f810007f03d01e40bc03e01bfc03c010007f03c81c40d005802800e006e02fe106682e01520a404c82441100870147f032015c08003c81b80ae04f024010407c026008f083601900b805a829c1320880240104042011,0x234922be222421b4214e20d2203b1fcb1f5b1f051eaf1e591dc11d2a1c5f1ba11aa2195418fe1833178e16b6161e157a146b13e0130712961240119c10f7107710140f2e0e970dff0d750cd00c460be20b650b020a840a5509d709a8092b0894080a07be0733069c05f80560052404a7043703b9035602c0024f01b8013b00970000)))) else (if page < 36 then (if page < 35 then (0x10007f83e01b80b5054026412008403e01c00c004901c00dc0600280100047e01e20e1066832016a0a804c82100f804901800a0040011a603300fa055028013409200cf106c03501a00cc06483181840880420120089c00cc04001b00c205b028013c09a0200067f83f41e80f107303901840bc05101f3f41f00f5070037416a08003c81a00c205802800dc041f00e004001e40e806803081700b005001b8082aa02d4132091045022009a049022802b541700a804c82501100870308164092028d605401fc0c205f0147c82a01320610288120050011d505c02a0132094044021c0f206102c80a3e01c007d03c81a00c2055028012406e020b083e010007903a01a00b0037f905e02e016a0a405102641140860420153e41e00a904c81840a2011a4038019a0b5054826411008503401800b00550287c838015209903881800a2011a082e81660ae04802280fc07a030817c0b4056028010407803701780980380110030013741b00b805a82741320960447f03c01cc0de06783341920c605702380e204e017fe835419a0b805b02d41520a204c82480f8037fe05702000fe079030813c06e02f0130047f41d20c8062830816a0a904c825811008402a8127f815c08003f81d80c204f01b80bc04c011bc03e010007903a01a00b0037fe07c03981bc0d7064831816c09904b01d80ade60da05a82cc13c09c049022a820f804001fc0f206802c00e006fe20d506402e016a0a9053826412808003e01e409004101b80c0041f00ae03c004401e007e005a82641100850388144023f20d505c02d414009904b0223e41b00d505e02d415209904b02200f3f00e004081c4083550220090045014006002f010006402200a002ff833c19a0c604701c40de06102f813805fe00de064826410e07903b81c006ffc0a803e81ec05001e00e780320100079038815409a0490088023841b00b804c82581280410108047c41c20d505a82a00f8028bf83f010808003e81e80b804401e0050018008002d5016a09904a81f40e805802a81340934c06601700a004d0220094019f00c804001e40ec06802a81400920380088016000fe07883841b00cd05c02d4150099044021c0fa07602c015c0aa04101f00a00420118802400a004f01800bc0400110065401fc0fa07b0140078039b00b805a828013208700c0057fc1f20e106602e016a0a804c82201080810380154082028008f083301900b805a82a013208803e81a00aa0300140047fc1f20f107482d415007c0147c83c41d20cc062830810804d024c001fc0e106c034019a0b805a82a013208804381f40ec05802b815408203e0140084030011f9070833416a0a803e00a3e019008003c81a00b005702681240700370088016000e106e03601a00990208084023fc0fa07b03501980c8042011004401e00d0050013f01e00cc048021810807f02a81240820220088023b81bc0d00548288132092044813a18108043bf05301f20e106c03301700b5050021810808003e01e00e2060024810406e011,0x22392146208820241f8d1f031e861dd51d3e1cbe1c341beb1b881afe1a741a1019861930188b1828170e16ab1607157014e6144213b8135412bd125a11e9111110c8106510020f850f490eaf0e250db50d5f0ce20c720c1c0b770af90a9509fe08e40873081d07ba06ef063e05db056b044403ee034a02d902360192012201000000) else (0x7c03c01c00810380107c41c20a00488238110010b505482641200840408104050010f805a82a4132090043820408202800854828813208900878030814409c04902280fe07d03d81c00c205f02d0073c01c00d606a033019008804001f40e006803081600920420140060028010006001bc01700a9052022010804101880a2000fd07a03801a80cc05e028013809104702200f80610084001e80f007003501980bc050027012208e04401f00e0010fd06682d41600aa0520233e01c008003f81e40e806803081700b005702a8083e019808003e81e40d005802a814009a04901b80335816c09e04b824810c037003f0032010007d03401840aa0500248110040007c205b028813c09c049022810c0360035c026412c09404882200c2041010fe83c41a00cd06282e016a0b0057029014409904602140fa0349702b80be04f02380f806002f0137c0350198092045021010007d03c81a00c205502480e00290007e83e01d80e006a03301780a004e024411c08804001f00f2068030815409a04901c0050021e20b8054829014009104402100c205102480a0021e00c2051027012408a038016807402200f0073981840b605702a414e0a204f027012408a04300dbf41e20e006402d41520a004c824411008704001f00f206803081340920360140060021700b505782a411008401b00a3f01520a704201f006d0007e83d01d80e006a03301780a004e024411c08803e015409a010fd06a82e016a0b20520252000ff07e83e01e20ec07303901a80c205e02d414409004001f00f206803081600aa04401c00500210e04701fc0de02f00f004001e00a0037c03c41cc0e407003501700b605a829014409604802000f8068028013409204101f009803c01c00c0050020006f806a02000f207403401700b005502200e0029fe0f1073039016a0a204801f00ea010cc054829c10804c01b7030a083e015c08003c81c40d005802a80f807003701800bc04dfa0f507503a41920c205a82a4145f20b505802a413208803801200516c0b505482640f805401b00d2c00f807002d81520a704202000aa05002680d80412e05701c40d603e01800bc04d6a0a904c82400e004801400435016c0ae02a010407ff80f804001f40f206c03401600aa04d01a8067e01d20b5054826411006902480a3981860b605702a414e0a20435201e80ec070834419c0cc06403081780b805a828814009904b024811408803e01a00aa0500248063f41f20e106c02e016a0a903881a40936a0a904c82400f206902480a00210007c03b01c20cc05a82c015c0a4051026412a09004202000f806802a812406e010f807883a41cc0e106682d41520a204802000f806802c00f806e02f0084001f00ec07083501980bc05802b81480a204e024010808003e01a00aa04901b805002170078038418c09004702000fa06802480c005e010fe07c02000fe07903b01c40d005e02c00f807002fff077038419a0c6048023809c010f9070833416a09003e0043601780b705a82a414e0a004c8250110034fc07082e01520a404c81f00900280084001fa0fa07303701840b505101f38419a0a90500244110010b80518264050010d0050022c1100108003c41c20d806b833c140060aa80f106c03501a00cc0648308144097049022811008402a813409000a,0x2587253e24e8247823fb23bf230e2202219220d320141fbe1f1a1e761e131d7c1cff1c8f1bc41b531a95196118bd182617821669160615bd14e4148e134d12cf116810d11054100b0f3d0ecd0e5d0dfa0d550cf10c8e0c450bae0b3e0adb099a091d08ad07a006bb05a104fc045803e803920308028b021a01c40188014c00e80000)) else (if page < 37 then (0xe105a82a013207902c81540510007c03201820a8050026410007403401600ae05502800a0042011e106683041500990140042f80fe07e02a010007d03a017005001e00e554070033012008a04001b00c205c02c014009a0300100044015c00d5066832416a0a804c82400f207103480a0041d00cd06482a013208703f81840be0480147f83f41d80dc06082f013c09c04902280f9d00d506683241700b504c822010e04800c5241e009004001c40d00500100044011fe0fd07603701820bc05c02c014009c04902280f9fe0fd07d830417e09c049022b041780b805802a014004001f80a2000e0066832416a0b0054028013209004401e40e205c02c01540a0028f406e036c1aa0a804c82500ac0540147e83341920b505402640a8028aa03f01f00d4066832418a0bc05c02d414809904201e40e805c02c0154018005b5054029013207d03c81d4051c20dd054017409a028f907803841b80cc064030414009904801800a1f20b5054028013206102e8134051f20d506082f016a0a404c81040337c07e03e41ea0b505402000d805c01e00a2a00fa05a01e80a003c01cf907083341820b505002641220880438046000da06082f01700af050027012408ab882b8120071028013c07c02f0088023fc1f20e806c035c1820b803c7f038010007f03701840b805802b814007c037f9066830416a0a803e01840ba028b0833012006c02e014009a030010004400bc00cd05a82a013209004402000fa05c028012406002801070035419a0b5054026412008804001700a004901800a0041f20e0066830416a0a804f024010007c02e014009203001400830016a09901455405a826412208a04401540920450057b03781b00c605402580ac028f906102e016a0a8051028013209204502200ac02800c7302d815c0a8053828810e02f0147f83e41e80f105c02a013206102c81240510007e83d01d80bc030817409b6007e83d01c00a804f027013209404001fc0c205802a014009a0280107a03701aa0a804f027013209404902280b405602a00a003c01cf406e035c1aa0a804f027013209404902280b40540140078039c00cc04001b00c20550280134092020002fe83e41e20b505402640fa06002480a0021fa0f907082d41500a004401f00e002800854029c10e02f014009e000fd07c83b01cc0e405d82d413c09c049022810e07c8003f41f40f405e01840ba04dfc07002a010007f03601700b005002780f005001e00e7a03701b60d706a8264128054e006a03401980a804c822010e080036014009e04801400178019808003c81b00c20550280134040005fe070037c1ac0cb04f01fc0c3e20cf06102881400920488228110010e006601f40f20610268124040005ff07c03d41a80c805a82c015008003e01c00b805802a814009204401c00a000bb40a804f027012408a02d00a003c01cbb05c02dc16a09403c81d40ab4807083201700b5054026412208f04201e40d00500268124051f00e105a82a013208404001f00e00410140043841a80d006602a013208f044021c090028f9070033016a0b0054826411008504081c0082028,0x23642301222821d2214720791fd51f4b1ec11e371db91d151cb21c421b5c1adf1a7c197c191918d0183917c9175916ce167815ee157014f2148f13f8138812fd123f118110b6108710070fa40ef30e830df90d950caf0be40b190a8f0a05097b09320880081c076b0708064a05c0055d04e00470037102f4029101c5012e00a40000) else (if page < 38 then (0x10007c83541820b5054829c13209203c01026c0f907a03601ae0c105c02d814207802080dc06a032013005bb41520a004c822c021700a004c825811007902c8157e01c00c105a82c014009904081c7e01e00e005a82641140860340180050010d906a82641200560084041fa0f807803801b00d506203041700b5054829c1480a004c825012408002a01039816c0ae054829c1440900430043a41920b505802801320910440214021f00f006402d41440a004c822811008603400a3b81bc0cd063024011c04e0087c03c01d20e606402f01660b0057029014408c04501a35419a0b805b02d41520a204c824812007c01b80438019809004001840aa05002480c40400108003f41e80e006683041700b505702a413c09c049022810007c03081600aa05001b80c0041fa0f9070033016a0a904c824410e07c03080a00219a0b0050024411c0880084401e00c8048022c10007103401600a004d0238044011f20e906082f01700b004c82501100610108047c01920b5057826411408604202000e205802a0140060028ff07c03981c00b505782a413208a044021810808003e01a00c205802a81400980280107e83701aa0c905a826410a054fe07303241820b505702a414e099045021810a0610108047f817e0bc05c02d816a0ae052027812803e01a7f83e01d80e607003081820b805a82a414408a043021010007c03401840b00550280083fc1820b505802640c2021008f0037c19e07f030017e980dd06601b00aa050026803000b7807c03541780b805a829013208003e81e40d005801be8033c1940c604701fc0c205f0277c03b81d20e006783341920c606102f01700b5054828813c09c049023811408003f81e40d006102c01540a004e01b8082f00f805e02e016a0b205202000f207603401600aa037ff06d833c19a0c9063023809d0007f83f41f40f807a83b01d20e606e835019e0cd064830816a0a9051027812408a03e7e83341780b50500274133fe0fd073039019a0c105a82a41440a0045021c0f9fe0fd07303341820b5054828814009c045021c0f9fa0e6072033417e0bc05c02d41480a204f027011408703e01e40ea055fe07803981ac0d0066831815c08e03881840bf4007c035016c0ae040015008203c0180082000fd07a03b01c00c105c02d415c0a904f027012408a04001f00c205802a814006e0300106ee0640308144092048022810806802c01540a004902100c0044020008802bd81840b8059029812c08a043021006df80f807803801820b505802801320800207c83041780b805a829013208a04302100a9e80f206082fc1700b5054829c128092f606c034818c09604302100adf00e006082d41600a004c82040f2071f8078032016a0a004c824811408804301a0051e40bf059829c124032f4079030416c0b5054828814009904b0250124088ff07e83d01d80c105a82a414009c04902280f9fc0ae03881bc0177107c02000f2074034016006f6c0a204e024811408401b0013e41d20d906082d41520a705002641240880430217d01820b5054828013209604a0220083d20a903881a7c016a0a804c80a3841b00d706a83101820bf05d02bc13c09c04a0248114054bc03e0100079034015c06e019e105a82a013208103c81c4051820bf05782a006c028,0x254124b623ea23a1233e22ce224421fb20ee207e20011f6a1f071e561db21d281c011b5d1b071a5519be190017e7178416c6162f151614b3146a13f9134712d7115610a410410f270ed10e2d0d890ca40c0d0b820a5b096608e9085f07d5075806f5067805e1059804f4045d042103bd035a02b60239020a01ce011000ac00490000) else (0x7c03d01e00ec07503981c20d406303081820bc05c02d41600ae054828814009c04c825812408e045022010007903881a00a805002480dc06002f0130063b81bc0d4068031811c0540277c03d01e00ec06a030416a0a9050027012408a04001d80e206802c01500a003801b80bfe41e00b504c822010e07102a0140051e00b504c822811007102a8140051fc0f805b024010007903a016007c02600c8058021f00b604001fc0f207402c00f806e02600c805bf01f00e405e02e016a0a9053826410a07902a809c033f00f007303601860bf05702a414e096043021010007f03e81e40e206802ad5407c03c01c20c905a826411408003c01c40d004d02080a0033c20c905a82a413209102080a0033c20c105e02e01600a004081e40e3fa0f407603a81c20c105e02e01600ae052028814009c048022810807cea05f82b81560a20457c83601820bf05a829c1480a004c8248110085020f3030416a0a9053828012408a04302100fc07cf906082fc16a0a705202641240850208067c81820bf059829c1320920208067fc1fa0e106e830417e09c049022a000fd07c83b01820b605a829014409904901f0082019cc045021c0aa049022f802d413208803881840a0028f506a82fc16a0b30538248065f00e407083501820bc05c02d41600a9050026410a07902000d3c01c00b504c81c40a0028fe06601e40ee04c01bff83c01cc0e406c035c19e0cd06483181840ae051025811c07102b013805ff00c805a82a413209604401840b2054fe07c03c01dc0e006c035c1aa0cf06603181880c105c02d415e0a9053827012809204502000fa07903601840a8050027013408003c0064d81fa0d505c02d816a0a904c81e40ec037013005ac0830814409e04e01080455fc1a80c20510278138054,0x1457126e120b10f2107510050f610eca0e190d270c590be90b790a940a4b09a709100886081607a606f406ab064805e5051a04c4047b0389030c015700b200590000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2464 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (7849+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7849 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7849 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7849 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7849 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7849 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7849 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7849 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7849 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7849 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7849 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7849 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7849 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7849 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7849 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7849 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7849 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7849 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7849 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7849 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7849 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7849 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7849 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7849 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7849 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7849 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7849 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7849 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7849 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7849 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7849 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7849 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7849 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7849 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<7849 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<7849 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<7849 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<7849 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<7849 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 32, refAt (2432+i.val)<7849 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2464) : refAt i<7849 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_19 : i<1216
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
    · by_cases he9_14 : i<896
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
          · by_cases he12_13 : i<832
            · have h := seedPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases he14_16 : i<1024
        · by_cases he14_15 : i<960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases he17_18 : i<1152
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases he19_29 : i<1856
    · by_cases he19_24 : i<1536
      · by_cases he19_21 : i<1344
        · by_cases he19_20 : i<1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases he21_22 : i<1408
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
          · by_cases he27_28 : i<1792
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases he29_34 : i<2176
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
      · by_cases he34_36 : i<2304
        · by_cases he34_35 : i<2240
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
        · by_cases he36_37 : i<2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7849, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2464) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7849, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2464
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf3d07b9823dc1cbe087901248094c1ac20a95092c40f7e14c211f701ba825f415ee03cb04b6817f407e200cd046581304062e031f018e80c6c063208f5046e82bac04a2025306c984104207e04a507e980f7c24960f3907d680f54079a045506e982534095b04cd029341296207e098304c282684133e037501e5825f407e20e6901e7849341f2a088702668118c14be04c9037d83c3208c70dd3027c810e61f5a040f807b81f8a07bf02c9047a847dc09820317018f80c6c06320fd3087a83eb408aa0db5064f8171407be0f95027e817a4220903df84cf817ac046a0e6501cfc15bc1ead018981ba825f415ee03cb04b6817f407e200cd08238232c09820317018f80c7406360fbb018c8254c071e11f705308266c134203df00c4808b4234205c303f880f1c11ea0f3908d2839a4073e03a107ca8441c04e6103f02d88493409f20a5f0204c354c152503df84b6825f4164a02fd09904062612a6037504be82bdc0796096d02fe80fc4019a08cb02608440c031206f100db842d40df207dd052f843bc1f3e08f503808237415d60fa5012880b2405d609e506c98362402260a6707f4803ec01f200e90562843fc1f2a03a3813180936053e0ee280c4c26841336095301ba825f415ee03cb04b6817f407e200cd0465813041c0e05c102e181fc40b3203c7047a8237415d60f3908d28094c059202eb073484104055e0f95026f8074404e60523087f816c200b7123b098780dd42512095904b680f2c12fa039101ca84a2c135a005b0491824841eb208c1097d82694119a0189039380cdc096e0e3f07938090c0e6605450994833b41f320dfb043c83c9404920e7b002c839741e5e0e39039a4090e06ea095904be8495415ed01898944848ec261e0375002d8256412da097d07ac84bec119a03cb01c88269411820905047f824841246131501ca826b42516018907938090c0e6605450994806ec097e0ced06fd809240496024d0550838e41a7e0735039c8428c1cea11cd079c801640e22038101ec800bc046a0347845480202049b073300dd83c9c119a006f005a83c941cea071f073881cd20487123b01ba8256412da097d07ac84bec1e4e07170482823fc0796039101ca826b412a60af1026082bdc0bfa0e87038d81a7c0d62006f033d806e4218e09bf0516828ec19c101898944848ec261e0375002d8256412da097d07ac84bec119a08c10493818f41246060f038b8241411fe0709049e82484262a065901e580e442516065d01ca826b412a6060d030e819140cc2062b0310818641c7e064b0121812fc15360ced070b8194c06ca0669039981844067213290309819cc1bf6024d012980a6c05d606ab031481c540696035f0252839a406fa0347031882a841c720671039c8187c0c2a03a301ef819b40e6a0a4701348188c0c5a0a41012c8428c0cca10ff03318275c1afe10bd032b8189c0c9a063900c48118c137e0525077a810e4086a0c79031f818cc15320bc7052b810240c860649031a8182a03130733038a81ce404d2073504d2823040e2e0709049c825240e3e054b00ef821e41bc6099d0278806240b6a052502448103c095906ab891d825f40796128904b680dd40e66132904ac83d6425f608cd01c884a2c072a0bdb073683f14078a0711039c81ca407e20e6f02fc81cd2094b037504b681c540696035f073480df4068e10b3039c4090e12b2096d04be83d64134a0375097d82304135a0953094580f2c0a8a04c1057b817f4153a03f101e280d2c1cd2037d039c80d7c068e02fd01af81c540e3608cd0482823fc0486024d012980b2405d610b30252843bc220104a5838d8241411fe08dd08208410c14be04a502e240d7e0e2a09050384824f413c2072881a5c1c54120a095308604016e25120959091d825b40796039504a980e442516130f01ba825f4266e035f035584bac097e0b0b002d81814164a132901f5820ac1092069f07214016e2476130f099b80d7c2512095904b680f2c072a095301c884a2c06ea06ab0975812fc16160fb701a58014c1f16053904d6825f400b60aa1071c834fc129e03c501a48017c12060df9034980e7c1f220acd041581d440f96082f0416820241ed60dff058c827b2159b03cf056680fe4250d07ef8606831620d27095301c581a440d2612ce835cc25c407c5005f84a9824341e0211a5073c82c1a00b7123b098784cdc06be128904ac825b40796039504a980e4425160375035584bac097e0b0b07db80d2c1f16053904d6825f40d3e06ad099581a540fde0ad101dd8463c0d7209cb034d80e2c25360e6901f8817e40b4a005f071a821f400b610ab08c683c8c00020adb803783c9200b700b50465823d411ba0aeb079782a1c0492024f01648016c15b602b7006e80b3c0eb9005f891d84a24261e095904b680f2c072a133701af81aac12fa095301c884a2c06ea12eb025f82c2c1f6e034b034f80eec15a209cb035c814e41f16069b094d80fc40bf205a504d681a54231e038b09958232c121a12d707d581d2400b6005f079243ede211a036d019a83c020fdf123b01e580dd42512095904b680e5412a60391094584bac097e0f8b03f783e5c1c46033506fc83bac265a08108585c0dd407960e3f062383c020d57095301ba8256412da03cb04be8458409820af702fe82404188e0459898f80fc206bf13370944848ec0796096d04ac80e44072a09ad04a984a2c261e037504be8241c11fa090b06758365c06fe0383048d8247c211a07b503e58231c2672082b099480d7c1c2e00af022c82a841c720d3f0061820b4105e0aeb0843809a4049a108e822cc4a24247603cb04b682564072205390987812fc12fa0375041584ca40f6a08c7098a84a2c0d5a132b03a8801bc1f6e0817022c82a640d5604010738820b411ba0aeb012784aba06bf097d01e5825b406ea108d041584ca40f9607b5094581fe40a8a0b2304ca82694134e1299019984cfc06be00af05d58421c2676082f0136809bc16160824899fc25f40796096d01ba842341056132903da8231c267d) (ReplayFast.packedGroup 2 0x4a503c7843bc13ea09ef03bd81b7c11ee0e5f00728496404a606dd0093412960e7e08cb02fe8130406ea03cb04be823d415d60251012980b241b261041081f812941b6a01d103bf8297c01ee078304ef813e4249a10f503b94129613ce095704be8327c077206e704f540f7e06ea097d057b8232c062e031f018e80c6c063211f7053080f7c21de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x317018f80c740636031904ac8039423ee0a6101ef816f4216a06f9037181f7414be03b9081f843bc12a2097105758253404a2046306c9403961196037501e5825f40e7e) (ReplayFast.packedGroup 0 0xe5857b8232c0982))))
def a0 : List (Nat × Nat) := [(45,0x3c016a09904401c40a0028), (47,0x3981c20d806082fc16c0a905382781280920450218108054), (114,0x8003e41e00e907303841820bf05e02e016a0b00548280132092045022410007103401540a0049), (196,0x3e41e00e106082d41520a704c824811408903881540a0049), (289,0x7c83841aa0c105a82a4132019), (294,0x1fc0fa07b03901980c8042011002800c004), (419,0x9702b80dc03e01800bc04c00d), (421,0xe605b02b814e08b), (431,0x6b02d812e08b), (463,0x3f81e00ea07303401860ae03700bc02200f), (465,0x3f81f40f607903b81980c8042011002800c004), (516,0x1fc0f0077037818608e04001fc0ec071036018407c030), (519,0xd6061813c092047), (540,0x35819c0c30430210092047), (556,0x4001f20c105e02e016a0b005382901400990490214082019), (561,0x70837c1b60c305d027012408a0430210092047), (598,0x8003841bc0db06c034019a0a0), (841,0x3f81cc0bf05e02e016c0b5057029c14809e04c825010c019), (860,0x3f817e0b605982b813c03e), (1015,0xdc06c035c1aa0c406082fc15e09c04a0248114054), (1382,0x7083601ae0d5064830417e0bc057828013c094049022810a054), (1389,0x1e009004001c40d004d0208064022008), (1413,0x1c20d806082d413208a04402180a8018)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96d04ac80e441b4e11b5057880e540fd2097d042f833ac1236032f096e836f406d6087d0495816fc0b76033908f9847b200b3128904ac848ec12da03cb04be84c3c06ea005b018c83bc40636031d018f80c5c00b2070b049381c5c1eb20705046082334028e036301ae80d4c03120733078d84ca4038a0ae5012480944053600fb0089804540e4e12db01ad81c7c1c720a85069f826fc09ae03fd039a81ce4092609d5058c83c1c1aba0513014281ca40b5e040d025440626028e0059098784a242476024300c481c9a028f1289002d80c6c00b207050466825642476096d04be83d6411820717049281c24127a0947049181c2c062e031f018e83eec1de20319098780dd407960253039983c6c26520ae5012580944053600fb039380cdc096e036900d882a841c720d3f039a81ce416320f0703948351c0e2a114b0063809a413ae01bf01f180a0c18da0ad104e581684076e009300a3826fc09ae0b2f06ae81c8c06f6023301c98366c07520fa7000d8278a028f070504668230415ca02eb087f81ce40e6a0727016480924206e0709077681c5c124e0939049181c2c2206071f02a5821e41e4a0b0504d9800cc111a0147026d8040c14d608e1087e82e02028f0525024d811fc0946044701198051c05a501b1825b81c14119a097d07ac8230407960375039984ca415ca02c9014d8093c049201b1039a817e4138a04d90189406c6066e097d01e580dd40e66132907ac82304163208dd0081806c40be60739078381ca41a8e071500568082604d20a8680d8c0f2c096e0375019b80da412fa0733099483d64118203f10066806c41a8e071500568452c150e00dd013481ce404120abc80d8c1ccc0e52035f00d880efc1e5903138382823340e3e0f250709843a422150103826c8136c055d00fb849381c241246112f06c9836240e3e00e507cd81ca401f6010307d68115405fb04fb02274094e00b20709049e8251c0e161289002d80c5c2476130f01ba8256412da03cb04be8130415ee05fd01f8806240e4e033702cb8394c06d20a7f037181a3c011603bf06e080d240b4e03b680c4c48ec0796128904b684c3c06ea005904ac825f41eb204c1057b80bf400b6031b038280c5c063e031d07dd83bc40632025300c440bf60bfa07170385825f4164a1329017e81cd40e72059306bb4094e2476037501e5825f42512096d02fe80fc415ee04c10382825641eb20717038584a2c045a11a101c9817040b8603c704d880d2c145a0e6904df8441c0e71018982fe825f415ee08cd04ac825b41eb208c1038482b9404a2025306c9803940e5201a900c481be4225e0d89038f83e6c1f3e00fb0865406a6118209bf04de841040e690189838b81c2c12b2018901c981704147205c280c4c1c5c0e16052f0670828b4020305a702e2403960e1201a9008082c3c1f35005989448016c062e031b077880c642476130f01ba8256412da03cb04be8062406ba00e5078283c6c265201c5018983cd406b60e39079e801640e760a270466802cc1e5d005989448016c062e0319091d84c3c06ea096d01e58062406ba00e5078283c6c12fa132907788071406260f3501ad838e41e7a08f501b180c7c06360959077c827dc23ee0a61046682b94160e0f2f01248135c00b203df86b583dca06b7095901e5825f41196069f005a8390c1e5e0f3c8189c062400b60ef10944803941e0a01c5091d825f40796096d098780dd426520f1b01a980d8c062e031b018c8256406260aa1071c834fc1e7a0f9501a881cec144e08cd0059839d206a30f1b078280c5c06320ef901c9827dc23ee0a6104668266c265e10a301bc83ce2062700e500c484a2412b2123b01e5825f40d3e0a2701a84039603121289002d80c5c0632123b098780dd412b203cb04be82bdc0486069f07808289c01c9018989448016c062e031b077880c642476130f01ba8256412da03cb04be806241e0a0f1b099480c4c1e6a0337025b83bec1df209f708fb82984119a097f04cf8265c162a0b0708578135c09960f3d053c823d415d6054b012980b2412d60f0305508316426490313891d825f40796128904b684c3c06ea005b00c483c1426520f1b018b83bc40632095900db80c4c1df60ef901c9827dc23ee0a61046682614130203510550838e41a7e0f3d07ca8428c1ea60f390133809ac078a12a081a8c016c1de21289018f83c142476097d01e5825b4261e0375099483c6c063a0ef904fb847dc216a0a6103ee8266c119a095901c9806dc062e031b018c83e7c165a045507d680d441e7a132102fc8271404660b3308568332c10fa0249014d800bc01ae027a81a8c4a2400b60317018c84c3c1de2031f0782848ec12fa03cb04b680dd426520f1b018e83be413ee11f7085a829840fba08cd07cf82cb408aa0fad04ac80e4c036e031b047a8428c1cea0f39006b83ebc07020379052740c4e00b61289078283bc4036e123b04be80f2c12da130f01ba84ca41e360317018c812c41fd2031304fb847dc119a0351071c834fc1e7a0f95013383d4a06a31289002d80c64062e0ef1018f83c142476097d01e5825b4261e0375099483c6c063a031304fb847dc216a0f730466812c41fd2035b025b806dc0636095907cf80d44022609e5007683eb41f4a0fb1022a8251412860935077981b7c13aa0a7f073a810940eda05f905528163c1cb2038f83728174206a3097d0149849b401ae10c48189c3c1412fa035b07ef80c64062e04b107f480d44096e03cb04b680dd42652031f018e80c6c12b2038f077c82c8c128a0943049a81d840e760a27053f842d4134e0f7302a282664135605a50954817e41c7206e7055281374015a06df03728399c0ba20b1707d6406262512005b018b80c642476130f01ba825640796097d026083bec254a00e5891d84a2412da130f002d80c640636031d018b80dd412fa0af7018983bc412b203cb00c4803940725031381ba80f2c12fa05fd01f880c4c164a02fd087783cf41f2a0e9f092c403960a5e128b01ba80f2c12fa096d02fe8039407e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x48305ee810cc07320bc280a3c01640e5e072d05bc81da40fd6078b079083b5c107612890530848ec12da11b504ac80f2c19d6032f096e821f4101e117b096f8211200b7128904ac848ec12da03cb03c581da40e5e07eb053080e540722005b078b84a3c188d005b83c581da42512072f03f5829841d7e123b01e5828bc0e5a0b79079083b5c1076) (ReplayFast.packedGroup 1 0x5b81e58256407220da7057880e541e420eeb039682de412fa0ed7091c8016c1c22011300998051c1e2e03350947830fc1252036d019780cb41a56))))
def a1 : List (Nat × Nat) := [(44,0x1e00b504c81c40a0028), (45,0x1f20f007003081820b505802a41440a004c824811408804001c00b00550280124050010), (114,0x52019008b04201a00ae055028012408e011), (125,0xa403c01c20c8045821810808003c81c40d00550280124022008), (128,0x8003e41e80f306c035c170078), (129,0x17c07083741aa08003e81d00d803c), (212,0x14c07683ac1160860420154092011), (216,0x3e01e00e106a83201820b5058029013209004581c40d00500248104030008), (260,0xf807802000fe07903a01c40d806802800e006e030), (382,0x70835c1a00cf065031811c04e), (424,0xf8078036017e0b805802a414809904b024811408904001fc0fa07102c01540a0028), (455,0x1fc0fb07903a81b40c105d02d4082035), (495,0x2200cc04802181080490180080022008)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x121009282294116a089501dc84b9c06360a85069f80fbc062208470063825c404d2114d004080f8c103a023f04a88112419ae032b053c40c6e118a083b0421847fc015a00b7003a803720373123b0944801640f160769039781fac14c203cb04b6825640722005b04218357c072a09ad02a28269c1236037f04ca84a6406720333019b826941646072d079083bac10be0ce300a3803ac0fa2091f06cb833ac107601b505bc825f41dae032f096e821f4101e01cf00dc82a141a7e03ef01888211c0c0e00c708f3809a40b6a01ed018e8002407720dbd018d8131a063b025f0054846fa06370971094d80f8c12820951027b8175c0ba206d702538092e0daa048880f6c073c1c6210630099844920373083b04b68256419d6072f039682de40ed207eb03c583c841dae12dd04078073c065e087d01c88210c1abe039504d681514134e09a504ca83bac10be0ce3007580dfc0fa20d9703dd8247c12360383047e806d412fa11ff0056802dc037211e708df836f4108a1297012f8131c108e03b90134816d404fa0299014780a5c144a009f00c8807ac03f206cb02534051e00b2128904ac848ec12da03cb03c581da40e5e07eb053080e5406fe07d106cb81eec0e5a0f2107758217c19c6091f048d80e0c19d6083b002d8210c036a039106af825f40ffe024b0462807b4150a0d3f01f780c44108e0607013484534103a031b00578001400e2027d014c80a24180a0147067a40c6e103a084303e88211c04d200c7041d806d41abe078b03b481cbc0fd60a6104ac8346c1b7a083302088104c063601d100ea8073c101e09d504e2810941dea058f02eb8172c13a209ff017684afa0637083b0423807ac108607d101348031c0f7601b5092380854047e029906c684afc05930951035c407b6118a072d039781da40fd6078b079083bac10be0ce3041d8210c036a0d5f01e5847fc015a00b7003a80b2403da0005067a8085c05120a01013e81acc226501ed8421802b423fe083b00da81da40f1207eb039781e2c1a36036b041980ccc20fa029901488280404160db1006e807b403a60313846a8474a0593083b003a8210c015a11ff06af80f2c0cf60d1b06de820cc0826107d070480a641e99024b802c81ffc25120959091d825b40796078b03b481cbc0fd60a6101ca80dfc0fa20d9703dd81cb41e420eeb042f8338c19d608fd041d8016c108601b505bc825f41dae0e25060180cbc101e081d04958073c195601b90542834fc062208470119c09a4194101b98421802bc101e083b08ff847c4016e007306028029e242a008b810f83a0a00b7128904ac848ec12da03cb002c81e2c0ed2072f03f582984072a097d002d80dd409820af702fe80fc426460f17048d8022c211a08288045c48ec00b6037504be84a2415ee04c1002c80f2c12da095903c581da40e5e07eb053080e441b4e11b5057880e541e420eeb03968217c11fa0ceb01bf8246c19c611f1054e803ac1c2201b900898047c0266008b081c819ec1a15008b82fe80dd412fa0af703c581da40e5e07eb053081cb416f20f2104ac825b41dae11890197828fc101e087d08bd84c641089005b802c84a24247603cb04b6825640f160769039781fac14c2039106d3846d415e2039504d6825f41076005b041480cdc0b2e0e53025d829fc04660f1706c78022c0bfe1201097f82764060606c5089d80be4077e084504238334c0715008b841480cdc0f160769039781fac14c20f1706c78203c0e5a0f21077582dec12da0959005380dcc0eae0d7b01bb812ec12fa0e53041d8022c1b02113b034f84bfc059205f504224022e12da095903c581da40e5e07eb05308029c06e60757041480cdc1e2e0d8f0407821e40e5a0f21077582dec1af6037701b7825f41ca603cb02cb829fc011604bb041d80f0c0fa20a5506b1801440692024b0164821140bea121d097f806fc205902c9843c80cdc1b1e095905848075c205a01bf097f817d420a2024f8093804cc025a0119881880462049706e3046484bf4014a0d608119c01640e5e072d094481e2c0ed207eb0530848ec12da11b5079083bac12b203cb01ca82bc407220da7002d8029c06e6075706bd80ddc105204bb04be8394c066e083b042f8365c12360ce303dd80d9c22760875044a800fc118a0cf500e081a7c1c320f0f010b84bfc1b4a080f0353841bc196d00a784be820a41ca603cb019b8165c14fe008b041d81da40fd6078b079083bac0e5a072f075f844f40382069f03488246c00a603c3069f80fbc1a6e0f1705bd81f44108e00c7042284144014e00a100918371200b70059041d84a24247603cb04b6825640f160769039781fac14c20391029b8369c236a0af101ca826b412fa01b3002d80dbc06e6037701b881d5c04660f17019a8093c049602f302ff8416404a7084704ec80f5c14e6025183e88358c0715024f83b481fac0e5e078b04be821140b2605f5053f82f2c14ee05db04b48271417d6048f0864408ce0eae076903f581e2c1e420eeb039681cbc10be0d97067181eec118a103a802dc4a2400b2078b03b481cbc0fd60a61091d825b4236a083b00d980f2c12b20391029b8369c15e2039504d683c841dd6072d04be8016c0bfe03eb01f880c2420ae0845075180f741b960da3072381f44118209c506b18203c2402038b05be8349425be11fa802dc016410761289091d80f2c12da095903c581da40e5e07eb053080e441b4e11b5057880e5412fa005b011983c5c066a128f01b284b6404960845054081a7c1889024b841d81da40fd6078b079083bac0e5a072f0838841dc101d0233802d8016410761289091d80f2c12da095903c581da40e5e07eb053080e441b4e11b5057880e541e420eeb0396825f410be0d97048d8338c0f760ddb01108047c031205f502df82114153a0071052140626118a072d039781da40fd6078b079083bac10be0ce3043a835ec1076096d01f5832fc1ac20d13051e82074028f0d6904074016e2512005903c581da40e5e07eb0530848ec12da11b5041d806cc00b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd3f01f780c44108e00c70134809f40532028f06dd8026c10660c13002a81b04140101b9802c81cb40e5e076903f581e2c1e420eeb042f8338c028e00eb0944825642476096d01e582984072a037f03e88365c0f76091f048d80e0c19d608fd041d8016c108601b501c88357c135a097d02a282654134e12990199806e41af6087506ed8231420c6) (ReplayFast.packedGroup 1 0x28f0383041d8016c108601b501c88357c135a097d00a3806e4082e0a9d005781ab4150a))))
def a2 : List (Nat × Nat) := [(45,0x1f20f005a82640a0028), (69,0xb082000da04101f00e0060020), (83,0x5841c00cc04001e40c2055028013408203e01c00c0040005), (140,0xa4044019009003401400920440100044010007), (163,0xf007003181820b805b02d41600a9053829014009904b022010e07002a814006e028), (196,0x58022010007803801820bc05c02a414009904382000e0055028012405e011), (246,0xaa80cc06402d413209504501a00c205802a814009a0490220030014008), (281,0xfe07003041780b8058028010007f03c81840b8058027813406e02f), (293,0x1f60f206d03501a60c205982480f6033), (295,0x33019009003601a00b805002681240880200088030010007), (296,0xf007302d815c0a9053828810c070), (297,0x2000f007303041780b805a82a414e0a204301f80e0040), (356,0x3f81be0bf05b02cc15c03e), (393,0xf0061028813809204501c00b404101e808803c01c), (397,0x2800f807803800e004101e00dc05e011), (398,0x7c035010007903401700b005502200dc06a014)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x590098820a4066e083b002d8210c2512123b01e5825b412b2078b03b481cbc0fd60a6101c880e54135a0f21077581cb404a60f1705bd8363c101e000101b780dcc06ee037103ab821e406a6012905ed81eec118a0f79010b80d74038601af073b820ca0253078b03b481cbc0fd60a61041483c5c135a072d079083bac16f60353055d80fe4190e04b9029c80cdc1b1e080f03ab821e41076084306af8256412da03cb04be81f441ac6038b01b3806fc038601af06c0820cc00a20129072181674238e0bcb06078125c18b209d3025183bd4153208eb023e815a40a92044101d381b1c118a0cd307bc8211c014a02690982404a60e5a072f03b481fac0f160f21077582dec0fa20a610414812e41e2e0d8100288358c07160abb01fc8321c066e0d8f040781d5c10f2083b04218256412da03cb04be82114161201d7084980dec077e0f79045782314055e02c701618083c025203fd06ae80c9c108e060700f882764103a03a1051884c1a064f08eb03ab81cb40e5e076903f581e2c1e420eeb05bd80f7400260d9102b3830f4074e042d019340ff607f20c6706b34004e00260015040e80f0e0ad603a681dfc20ec101e084500eb82c240ed2078903f581cbc0f160217009680aec041e01290157829ac1a3a08e704708235c11e20a4508fa8474c1aba084700f982844103a042d061e40dee10f208c907c183ac206cf0829042181da40e5e03cb04be80d740532114b06dc8424c1d0a0845066c83a8406c70269042340d761052083b01058340403b212d3042240d4e0eae0829019b81e2c0ed2072f03f5829841b1e080f041d8210c1abe03cb04be81ffc0a8a0b230798806fc0006102d04ca82694135209a700ec8075c092a084507508175c1326032b84bc80d6a000300590098820a4066e078b03b484a240e5e07eb05308094c1e2e0d8f040781cb41e420eeb05bd848ec0796096d04ac80e4400b6084306af80e5416f2129d00a3812e418de03f906b78000406560a85097884a9a0657083b00e1801c41192069f068283ee204a700590098820a4066e083b0944848ec0796096d04ac81e2c0ed2072f03f5829840722005b04218357c072a09ad079083bac0e5a097d042f8365c06fe091b067181eec0fa2019101b980ddc0eae08c50129812e406ce01c300578001419ea02170144808342296027d06dc844cc0d460ad08129c1d5c0fa20829042181da40fd6078b079083bac0e5e0a610396825640ffe13090685835ec05120f0f08a58203c21261153042240646066e03cb072281514132a09a7094c404c600b2083b002d8210c2512123b01e5825b412b2078b03b481cbc0fd60a6101c880e54135a097d0098806440622030f017c8094a03230059091d8064406e6075701bb80f2c12fa005b0421804c41e2e0bd5039681cbc0ed207eb03c583c841dd60b7b041d806d42512096d04ac8298407220d5f01ca826b40656114b03e882f6c0f7608c501898203c18ae092d097383cc206570757041d806d40ed207eb03c583c841dd6072d039780a64180a080f062b81ffc1af610ce80c8c01641076005b0421848ec2512096d01e5825f40322031100cdc0c3c07d50191891d84a2412da005903f581e2c1e420769039781cb416f20a6101e58256407220131078b8016c10860d5f094e8051c066a0df9040783bac16f6083b01ca826b412fa019105ed81eec118a019b018984b2c25a10313843c8301404ef021707bc4066e066a0c3f0208833440cf2118e80c8c0f2c12fa0843078b82f54066a072d039781da40fd6078b079083bac16f6083b00da81f44229602990602801c400ea036b068c80fbc129e11e480a3c4bb41dad0131802c820ec2512123b01e5825b412b2078b03b481cbc0fd60a6101c88016c10860d5f01ca826b41e420eeb0396825f410be08fd06758365c06fe0383048d8247c19c607bb03e88051c06de037301bb80dc40eae0875046280c4c026200eb07d0845941af60d0b029c81054082e032b0422802141b160311017c82e5c13b2084704528030c18ba0bfb00408020c23160da9000d8261c1b19013183dd81d5c118a072d039781da40fd6078b079083bac10be0ce3047e820ec108601b505308256412da097d03ff814e406560311018180be413b2084504238317417f6118b00ea8135409a6080f053c804c4042e02250921833d411820bbd06dc83a82026307ff042181f440f16083b0181821140fd6031108c58261c226604d504078262c09a601d5017c8211c0e5a072f03b483c841dd6085f0671806d40426013104608306412d60cb302f6816cc09660c1f065a811f4184a04468098c203c01e607d1006181d5c118a087506ca8049c1bca081d00988065c10c60bbd02238113c0322027702f48104c0136019b06b240cae0a720757043a81f440f76083b0421806d41abe076903f581cbc0f16095904b680f2c12fa0353019580d74108a05ef0423809a40182114d040e8114c2582023f02b781094089e01f904fd40d761076084300da80744212611708195c1eec0eae08c5041d8210c036a076903c481fac0e5e078b01e580cac2296029901448082c14020db100188074403aa01d304488474c108a118b044282714255a0bfb05e6828741392035b85348174206a707bb03ab8231410ea07d1041d8210c036a07e903f58355c10aa085305a882d3416d6072f039682de40ed20eed03c583c841dd6078904ac8203c14f2121500e783014118208ab045e823e4042e029904b58211419ea003108a582f4410c6001706dc83f7c04be05d705cd80ee4066e04f705c0832c401120dae8189c1eec06e60757046280dc406ee036f041d8210c036a076903c481fac0e5e078b01f4847fc015a00b700dc80cac04f60299014480a340522020b0500836c41a1200dd00e9822440625032b841d806d40ed2072f04ac80f2c12fa0db9084984b84108901b988ff820ec1086080f090a83014117a021f018d4051e00b2128904ac848ec12da03cb03c581da40e5e07eb053080e5406fe07d1048f8246c028d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d1048f8424425f2108d039683c841dd6085f0671833ac12fa10850407821ec23ce084502fc838e4219a0cc5094b80fc4015a097502e8809f4224606bb01498286408be11a28000c016400b6084303b481cbc2476128904b680f2c12fa083b0098820a400020311018780c0c05f20a8501f682114108e036f01b8806be0b3a012981e882ffa0003) (ReplayFast.packedGroup 1 0x4c612da095901c88016c10860d5f01ca826b40a8a0995048d8000406ea037f04d384a640672033304d282c8c0ffe))))
def a3 : List (Nat × Nat) := [(0,0x1e00e005a82640a0028), (9,0x3fc1e00be05802bc154070017004401e007), (148,0x8003fc1fa0f406a830417e09e04e024811407c), (152,0x3c01900c206082e016a0a90510264124091045022010e08003801540a0028), (163,0x2bf154c1d20c905a82c0140099049022010a010), (200,0x7c03c01d20e606a830416c0b5054828814009904b0248110068), (205,0x10006082f01700b005002040f2061), (215,0x8003fc1fa0d506082fc16a09e04e024811407c), (220,0xf8078038019807002a81400820370178080022005), (315,0xb082400a00300100044018007), (393,0x70024010007903081540a004d0180080022007), (405,0x3f81fa0fb07903a81b40b304f027012408a), (429,0x3f81fa0fb07903a81b40ba04f027012408a), (433,0x1fc0f003c81dc0e0037), (445,0x6a830416a099048021410007d03c81840a004d0208080022007), (481,0x7f833c17c0b005782a811c02e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x60d0310823f419d60d9701bf80e0c1236091f0314805fc00b6017d00af805dc0306083d079f820341036063903fe8313400f20301017b820fc02ce0840803cc1cac120a085f048381f941216078505b08367c1dd60ce30413814e41036083d046680dc406ee036f0945825b40796097d00c284af400f20c5b00b3817bc032203ec80c2c206c0f72084108aa809a40182042c803cc20f4104e083f012c823d410ea072b05bc83bb40c96053903238206c0f720b6103f281e14119a061701bb8186c06e6061101b880dbc2516095904b680f2c12fa12bd062d825340c5e088500c8818c418ba0f7702128109c1dea063b0476831e4154603b50335828141142018508a580d6405360289014b802fc048a022f0118801e408aa0037047082ef4170201cd06fe40616103607b900de806ac03090359840d8104c0cde083d041f809640cc60a41047a819b40ce60875032081ee40fca07850395819a4119a0637030f818940c1e065d032d819840c56065108a580a6c051a024508d78020c046e0231000b8197c19ae050d02848177c0caa064f04188199c17be0455046f8189c1c3a0339030980d640c320608822ac0b2c173e02af0678822641e25041382f08178c19ad0191841e80964103607b90056802dc11ba00dd01488452c20fa01bd00c2c4c2c1061017f8944825642476096d01e58000408a60395048f80e0c06fe0d9706758242c120a0907009880dcc1452037101bb80dbc072209ad04a984a2c194e070303a681d0c0e8a017100c28056c02fe0b79046381d2c0e9e0c4d076b82a6c0ea2075900c8841ec02ce0ef70196c455404d200c102094059e0bde016680c8c06d4118e08f5012c807442296029b014c8398c048a0211089a83bda02cf09c5029c8242c120a090704be82fec1d3212bb0750404c62512000102298059c25120001022980cb40262123b01e5825b412b2039101ca826b412a6128b0483833ac06fe091b00c88209c02fa005903a84114e06320ef1018b805c41e6d032d800080cb402cf01670220c05f4227e0f3680b3c4a2412b2123b04b6825f402ce12fb07ac4059e2512123b01e5825b412b203910945804c402de039504a98000425ea0167021981056082a073b071281d9208670749071281f72082b090d019a84bb407fb0df903a6405be2512123b01e5825b412b2039101ca826b412a6097d02a284bac134a0f588098c04c402dd032d819684a24247603cb04b6825640722039504d68254c2516000104be823f419d60d9701bf80e0c1236091f00b784bdc07fa08cd00b6805f402be0177040683cfc0f72081b03fe814e4082a0d3f01f78210422aa00c3022041056120e090500be81cac16f20eed00bb81ff402be081b03dc805b4101a08cd04b684bdc079612f90485825f4016e0415021981af4256e084108aa8110604d2042c8219c206c0f720905048380f2c1a36036b041880ccc04da0411042084554085b12c9083f4105602fa07b9005b802b416c207e503c2805b4101a08cd041f823d404b208dd08a580a34052202cb006e82ae419e200290031801a403ca0083080a82274209903fd84b684bdc120a0907094580f2c12fa0059051481d540e06074303a281d3402e2015b00bf82de4118e074b03a783b5c0a7203fd069f80fbc1dee115500618105207fb0747048581cf4120e0905038182de41dae0d9f042a81d3c0e8608c701e584be4015a00b708dc80ff400e600dd046e841ec256e0ef708aa8105604d2041380fc841fa07fb0743005b802b4120e0905038182de41dae074f04638242c07960d1b01b581d4c0666026d083e80b2c07fa0411077b84ac420fd0411854b81036257a0c5a81fec41ec069308f5057040cb625120959091d825b40796039504a980e442516000101a48248c19d60131041e81cc41f2e076b0975805f416f20e2300a3404c62512123b04b680f2c12b20ceb01ca80e4400020af1002d80d9c077e032d009840efe0ece017103b140d9e0fce017103ed40cb61246095304b680f2c12fa090d069584a3c12520c47019681abc0cea0e3301f740d260002123b0944825b402de083d00be801640eb1016f8000848ec2512096d05788016c00b2013183a5805c40ea9005b80be8456a00b30a19096e805fc02de080c8000c4a2412b2123b04b680f2c12fa005903c581cbc0e5a07eb079081da416f20a6101c880e54135a005b04218357c000203750129804c410520337025b838fc211a091b002983c5c253a0d8f00a3831bc101e087901b382a841a7e094f01e281a4c159a034881b3c1cbc0ed207eb03c583c841dd6072d06d980dd414c2096d01e5825f41cba0695034f82324005e118f005281f44071610b307348211a04a7076903f581cbc0f16097d03028395407d603f1042280bec108e03d101f0827c423160e9904d282fea0263123b000080dd400b2128901e5825b412b2078b03b481cbc0fd60a6101c88016c10860d5f01ca83c841dd6072d05bc825f402620f1705bd84a74066a0bd5025f814e41bf2014701b68311c101e08790029806ec04a6035d0550838e41a7e03c5099880d4c108e07d1035484cca06bb08c9005a801bc1fce0f7881a9c210c0376080f042283dac161211a88129c48ec06ea04bf062380f2c12da095901c8814e412fa0c6f0995819e426210131891d8000406ea0059094480f2c12da095903c581da40e5e07eb053080e4400b6084306af80e541e420eeb0396825f410be0ceb06cb80dfc0706091b048f8338c0f7607d1084684be421220131025f814e41c2e00af013e80a3c0512025303ab82314000a0cf5081c801541542032780618026a04a704bf047e81e2c0ed2072f03f58298408de1085050c8203c0cfa01c3850182a6202630059000084a2412b2123b04b680f2c0f160769039781fac14c20395048d80dfc0fa2005b04218247c21220375097c81cb41e420eeb042f8338c07220d5f04be81ffc02620757089182c3c015a0293071c8452c212608448098c48ec2512005903c581da40e5e07eb053080f2c0261) (ReplayFast.packedGroup 3 0xbfc25f4257a016702f78424c18ba114b0056802dc1cfd0131891d80dc406de0079041d84a240002115f0421805cc1ebe078b03b481cbc0fd60a6100c08256412da03cb01ca8247c02d2080f0626820a4036a015d040e80e440a82072d079083bac10be0ce3043a800e406fe07d10675823f412fa084508498074422960299014b80b2c0422125f053582f1c106601eb00f78383419ae12bd02b28316c129a04f5077a8173c199a0e8a803cc000425120959091d825b40796045301ca8254c026203730514801e408820ca703a481cec0e0a074d00b8824340e96033506fc401e60002123b009880dcc1452063f01b880dbc251203cb04b68256408a6039101ca826b412a6))
def a4 : List (Nat × Nat) := [(0,0xf005a82640a0028), (44,0xe0058028012208e04401c40a2010), (45,0x3e41c00a904c81c40a2011), (60,0x1e00e005a82640e2028), (152,0x1f80f007002d41420990438200050011), (179,0xff07e83e01d20e606a033c19a0c906082d41520a204f027010e07c), (183,0x1f00f006402d414009904402180d0028), (191,0x3fc1fa0f807803a41cc0d406783341920c606082e016a0b0054829014409e04e026412408e045021c10007903801a00b004e01b80c005e020), (194,0x1fc0f0073038019a0c906302b811c08003c81c40d006002700dc060026), (225,0xe406c03501a00cc06483181840a9042015409a048), (297,0x7803a41cc0e106082e016a0b005002040f2070), (403,0x13605f82d80ec03801b80bc04c016), (406,0x7f03c01cc0cf066832418c0ae04702000fe07903881a00c204e01b80c005e026), (420,0xbe03f00fa07903881840aa041), (425,0xfc07c03c01c80d406602f01700b5054826410a08003801a00aa019), (430,0xf804802000f207403401600a004100c8044018007), (435,0xe0064030c0e2051), (479,0xe0064024c0e2051), (510,0x3241840a905102501240900450214098010), (518,0x7f833c19a0c9063030417e09c049023811404e), (520,0x3fc1fa0cf066832418c0c105a82a414009c049023811404e), (521,0x8083fc19e0cd06302380fe04e), (522,0x1d20c906102d41600a9051028013208a0440218098010), (537,0x3241860b00500220098010), (553,0x38015209904481c40a2028), (554,0xbc83f010007d03a01c80d806a033015408403c01d00c005402200f0030014005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39104d680004097e0a9b0238815041c2e0d8b042180014015e02530848806ec04fa004905c880434017f00f5054c4012605960291014680a3c0fa200af03dd8231410ea07e903c481cb406ea03cb04be822e4114a08b5058e817cc0bf20847042282f8c21260a67004d802040546029d014f8012404760454803bc48ec00f20375000084a2412b2096d01e5825f4017e007708c3847dc0722039509458054c02de04c1057b817f41f1603f10991840d402c6017907b98461419f20b1a80a9c4a24247603cb04b68256400ee118708fb80e44072a09ad0945802fc00f203750000825f4097e0a9b023883e2c230a016d00c18240c066a12ed06238105406da075900298056c02c60153099484bbc0e8a074f073480df4015e075d0504809a40136015f014781d44250a03f905e381d4a03070f7304868058c1791016d867c8315c16350077805f848ec00f20375000084a2412b2096d01e5825f402ee0ef101c880e5425160077081a805bc0ec6033500a5c2bdc0bfa0459070f401de2512123b01e5825b412b2000100bb83bc40722039504d68254c2516016d005f801e406ea097d025f82a6c1f16014b038f83dcc10220ec7038e82174066a0c47099483bac19c6036d00298056c0f8e0077005780e2c1cd208150504809a402be009b040480a3c07f210af014182c641e45015f805783f7c03760bd680adc0dd40796036d04b6825f4231e03c5034f82a820297000100bb83bc400f204bf077f848ec0796037507c584a2412da0959054d80e44072a09ad04a984a2c0306015f00be805b4119a00bf04be8315c1ce2090d07d683e5c1f56073507ac84ca40e4e09bf00ab80de41cd211cd01be81ce404d20a0900a580d7c1662043505e34052e04b2092301ba8385c25f200af00b582f5c0ada004b00a54055e1246071101a5839b40e7202350737815bc02970af30394402fe2476007901ba800042512095904b680f2c12fa09090482823f4062e0aad06758365c072a128b04d680dfc1236091f0846802fc029601c303a581d0c0e8a016300bc8055c02e208c703a681d3c207e015b026082bdc0bfa1191005b847ec0a3e0a5d08cb813ec0a02075d017581d4c046a0c3880adc1514164609a504d38056a03870479050c4056e0e96074303a281d440eb208c709948056c264e075a80adc1d64036e025909498465a029700bf003c848ec07961289018b80dd412b2096d01ca8246c211a091f01bf82ab4135a128b06cb833ac121608fd04828241c0002097d025f82a6c08e20539070b828640e06074303a281d440eb20b79099484be4015e0ed700d58052c02b606b503a782a141a7e051508aa406ae1d8e016300e14052e118e0759073881d6c11ea025900b5842640296023708c983bda017f0079091d80f2c2512031701ba8256412da0395048d84234123e0aad04d684a2c1b2e0ceb047e824141212000104be8233402da017700c1802fc1f7a07af087881fd40ff21085081f806ac09820af70876843ec153a00b7046e840e4015608f500dec2b7401b901ab81ba815141646080104d28269c265212f900b584c9c1005016b847a8096425260244805fc00040306017700af805f402da08cd003c848ec07961289018b80dd412b2096d01ca8246c211a091f01c180dfc155a128b06cb833ac121608fd04828241c1212097d025f82a6c0a72036d054c80ccc067200bf040483e1c1ea900bf870b812fc06ea096d073880fdc017e0b25099482122017f00bf03de81f4c103e0b1304248426c09f60501047a813f4106a0245042580bac02cf00c1061c402fe017e081703e581ed4213604fb0280813f4104a01670417402fe25f200bf03d581f242396109b027d813f41f1a07cc805fc02fc0f7e0821084d813ec0a0204fd041b8213402cf026d0060841fa017f00af047a8096419ee114b08df80a3c052e04df00e68078c031a0adf029282394252a0b79077682e04017e0131841180316046a07b2805fc02bc1ba60b31027f82214190a0b43005f81dc40f820b7103db82e2c018a0d06805fc02bc21320b5503c8820e41ba20dbb042a802fc1bf90079800084a2412b2123b04b680f2c00f2078b039781fac0ed2083b053080e4402620f17067d81d5c06e612ed0494835d40ffd0131803c81e2c0ed21289039781fac14c2083b0000825642476096d01e5833ac0262075701b984b741432016b0407404c625120959091d825b40796007903c581da40e5e07eb053080e54123e091b01bf8365c19d6039104d6820ec0002097d08af8210c0262016700bfc0c4423fe03ea80b3c20ec22be084300b983d7c0f160769039781fac14c2018100b48203c189a082900da80574103a0541029c800e40fa207bb04ac825b40796097d00b384ae40822084700d5808bc04d2017f08a5809f4015a03ef09598254419ae044f011f83d2c0add017f83b481cbc101e081d02088211c018208430134820ec036a078903f581e2c12da097d014c80bb4052201bd010880b4c2112088300e38074c047e11d3066b8233c12a2031b01f74059e108603cb04be82114254e1093046e8452c0522031a8098c01e41076000100b983d7c0f160769094481cbc0fd60a6100c0825642476096d01e580e54123e016904078313402ba081d08af8210c072209ad01b780dc402620303017c8211402ce0e0c8098c48ec06e2036f003c820ec2512000108af8210c02e60f5f03c581da40e5e07eb05308060412b2096d01e580e54123e0169040783134105201b500ae8207407220541029c8365c0f7608c5001c80dfc0fa2091b0675826b412fa013104e2805fc108e026900d5808bc037a114b095f836e41fbe0bcb01ab8175c1bc20d3b021b825dc23d5022f842181f44108e026900f5807e42292083280dec0bb4053200c1013482714036a021101698422403aa023f053483ca4236e05d680d5c210c0fa208470134820ec036a109300e88452c23d202990419808440966019182858304a02ff037101b7820740a82084303b481cbc0f16095904b680f2c02fd) (ReplayFast.packedGroup 2 0x78903968424c229602ed014680a4c052e0b91008b8062c031a08a500cc803fc03c60083084580b5a02c705f301f882c5c02a704cd062d401261086087503e8802bc04fa004905c84043600ee072d039781da40fd6078b079083bac10be0ce3043a801e4247603cb09448298406ea095904b680e541236108d041480dfc0fa2091f01c18365c11fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8fd01c8826b4108611a701298424425f205450591823a4132a09a504d384a64067200490700820cc01fe13270422403fe10860847041481ffc01d607bb0462821d40fd2) (ReplayFast.packedGroup 0 0x1f085f067180e541236108d0414803ac001e037f03e88247c0706))))
def a5 : List (Nat × Nat) := [(7,0x15501fc0f807803841900c206082f01700b505802b81520a40510280138099049024011408804381c00a204901f00a002200a), (59,0xf005a82640e2028), (60,0xf007002d4132028), (95,0xd8068032418c0a902a812008a005), (98,0x19c0ae03f81c40de04e), (134,0x3c01920b504c821c050011), (152,0x1fc0ce05701c40de04e), (165,0x7c83841820bc05c02d41600a9053829014009904a0248110085), (169,0xff070837419a0c105f827012408a), (171,0x3e01e00ea07303841a00cf064830416a0b0057029c14008b04001f40f2071034015409c030), (173,0x3841b00c105b82d41520a704c8250110019), (175,0x7c02f016c0b5054826412808003c81d80aa03e01b8098032016), (177,0xff070833c19a0c105e02e01600a004e0248114060), (179,0x17e07f02000fe06e02f015c06e02f), (181,0x7c03c010007d03c81c40dc06802c015406e030), (191,0x7c03c01c00c105e02e01600a004081e40e0061), (193,0x6c03401980c9051024811408804302100e2051), (200,0x7f03e01cc0d806b833c18c0b604b01d80be056), (213,0xafe0e406c03501a00cc06483181840a904201c40aa051), (222,0x7802000e206e03601a008203e01e00e0060020), (225,0x38414009104702200a2010), (279,0x7f03e01e00e6064831816c09904b01c00c205f)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x457075a80fe4041a12c30402403fe120e0909007f402f6003608c5058c8452c053202890146808341b62020b065d800c41a1201f300ed82184017a0ee4820ac1ebc100207fd04be815c40afa05f702f88200c100a0b1901348452c229a029903fb83e04041904118400825bc12fa0f7100ae80604138607f7063b8201405f20269006080bdc05da03f902278113403f20561016940fe60a5a0959048582414120e090902128108c19ba0d5d04a680fde076a0a7e8118c1ebc118a080101ba81ff406e2037701b980dbc0a5a053504ac8242c11fa090504838242412de03cb04be808c406b20603018780c0c05f203ed04018201401860c5b04e08305c184e1271026a8261c131607f5053c81204088e096b000d82774078b08a101c8c02140105035983fe82004036a052d048582414120e090900248200c0bee09c10029408c60f5e08c5040080dd40ffa037701b7814b40a6a090b04828241c1212096f04be83dc402ba018104e181fdc18ee080501348030403de0fd902b0837bc0462035701ac8200c1ff60c1902e4834ea06b3080103fe8201405f201b5012c80744189611e900fc80c46182607fa8118c1ebc100a00c10400809a406ea07fd017c81fdc036a037101b782564120a090701e5825f41fbe114b062580a34059601f900408113c1156042304a680ed407760a7f02c783354100501ef840081ff405f207f700da815c40bee0cd70401807e404b201d1060d8452a00ef037101bb80dd406e6036f048f80dfc062e090701e5825f40b02057502bf815ec00ee0ca703a581d640e86074500df80c2c02e208c7004381d44066e0231075981d4c04da02f7014c80834180e01ef0180c11240e9d02f788a58336405d705a3056840436041a0c0700f784ba2010f075900df814b41216090504838242422ca005303ad401de0afe057501b880ddc06ea0373048f80dfc062e08fd04828241c121203cb04668003c00ee008707f283cfc252201bf01858342c1f420007010b81f2c1e1e020d019b808c423760eb303e683fac03de0f328043c01dc06ea000f0466815ec0afe057502c080dc406ee037301b78247c1236037f029680c5c1216085f04828241c121203cb00868021c0f7a082b059b820f40e62078d03f680cdc04620dd1098483acc10aa083506cf83bac19c60d7b067a83c3c042e011f04088045401ee081f066b807bc197202d188a982122010f037101ba82414120e096f01e5825f4010e1139018080c2c05ee03ed041f8209c050708410124c49a41771008781ba8003c119a037101bb80dcc06de091b04ac823f4120a090904b780f2c12fa017900df8021c14f2096b05e880714066e023f05dc8204c214e0245800383c3a047f01bf047e82414120e0b1908a580a6405120d01085d407161216085f04828241c12120809039284c041dd60ce306bd83c3a010f097d01e58246c06e6037501bb82334001e017900df80dc406de091f01c180dfc062e0907048480714066e0231063a83acc010e11530853820dc1a16000707f58085c1042020d00a2c07bc19ad008780df8233406fe095904838242412de097d047a82c642296029b014c80a241a4e020d06d88082c1a020d0b02728076c028a0a7f05688021c0dc206e9052a80fb425460971036d8273c07c602378168817b2028b090b04828241c12120d5d024683dbc13aa087d0214810940062094d043880514110a07df03be83b540f650231819b8256412de03cb04be81adc0d4a03ed063682b440d3a131280e2c06fc06ea000f046680dc406ee037301b78242c10be090504838242412de097d03da81c9426020eeb0671835ec1a160f0f01248085c051200df008f8082c2296011300788066411ea01dd015683fbc1a4e09d509578205c046a042300ddc3174105d01998416813ac031b059f02ea405e6062e095900718209c1a160007019b80a2402de0f0f08a5805b41019016f80e2812f418e9016d858c8168c02bf0dd9041f40436001e08cd00a583e84021a030b00714052e121608fd04828241c12120b37041e81cc40f1a07ed06e8806cc10aa12aa8086c003c119a057b02bf814b412160905048382424036e0fa100718459400a610a68071c242c11fa09050483824240e56078503f282d84209100778466815ec0afe057502c080dc406ee037501b980dbc123e091b01c180dfc0a5a031704ac8242c11fa09050484825bc0796097d03fe83ef4100207af0185801dc0ff21309019b8038c0fea0a79047b825ac1fde08a103fb8113413760d5d053e829fa01c7033704ac8241c121200e3007fc454c100500e383fe82004061607af00078233411ea0b1907f78452c0fee0cd7014d80a641a4e0cb9011a801e61eca0e02803bc1ff41002030b0007823340af6057f02968242c120a09070484806d4009208030029c4ab404c2058f08a58337405320a1d0105807542315004980da8096403a211708007c05f402ee07fc8000c48ec0796097d0944825b412b2007901ba801dc0f16072f03f581da414c20395000083c5c066a014b003b8003c0ffe00010944848ec0796096d04ac81e2c0ed2072f03f5829840722007901ba8469c02dd000f803b800041e2e03350944848ec0796096d04ac81e2c0ed2072f03f5829840722039504d6801e406ea097d025f82a6c0a82036d06238210c00a6015b012981f441ac600af01c5839a4108e0a0901348057c013610b1014782114212602828000c01dc0f160769094481cbc0fd60a61091d801e406ea000104ac825b407960ceb00078070c0ead000f803b84a2412b2123b04b680f2c0f160769039781fac14c2039501bf81f441b2e07bb048f8246c07060ceb01c8801e406ea000104be82314021a07ff07af8056402ca081d0407840fc02c6084705f18003c164204c1057b843ac10660a9d0037802ac1b3a00e306834003e24760077094480f2c0f160769039781fac14c2095906cb81eec12fa007901ba825b40002010d07af81ffc02b2081d00b28203c207e0163042382f8c1ad2072d079083bac001d) (ReplayFast.packedGroup 3 0x415842782d3c0a6a095904be815c40bee0449022682c9c25920425021180b4c21120cdd04a682d740476029d01da82d8c1cb60d45070e808c6112e0ba6807fc01dc06e20375048f8246c0706037f047e82414120e096f01e5825f40ffa0fbd0400808c40ff200ff030180c3c060602f901f68200c100a0c5b0208c2704186d00ff81e58247c06de0371003b80dd40ffa08fd07de81ebc06fe0383048d808c40ff20317098480cdc082208c5040080ddc06e6095904828241c12de097d020a803fc0fea042704018450c1d6d0427858c8458c1a0100ff81e581ff40f5e03370208820040fb20777038c8256410be096f04be803fc163200bd08a581fdc0532))
def a6 : List (Nat × Nat) := [(0,0x7802d4132028), (7,0xe006401c40a2011), (36,0x3e01c008003e81e40d006102a814006e020), (41,0x2000fd07c03c41d80e907303801840c105c02d415c0a9051027813809204502000f807903401840b005502800dc060020), (59,0x3e01e20e9064030416a0ae054829c142099047021c0e2068), (60,0xdf06781f80c205f), (67,0x10007c03c41d80e907003041700b505702a413c09c048021c10006803081540a004901b80c0040010), (94,0x1f00e005e02e016a0ae052025012008003e81e40d006102c014009e04201b80bc04c0220100044014006), (113,0x70021c0c0004), (127,0x7c03c41d20c806082d415c0a9053828413208e04381a0090011), (134,0x5801dc0e0066831812008e04001e40c205802b8140040010), (162,0xee067833418c08e030817c0ae04e), (165,0xf8070032012008703c01a00aa05002480c0040011), (175,0x8003d01c00d506682f00f8060), (182,0x8003801aa0cd05e02e016a0a404a01e40ea060), (183,0xd505a82a413209604401e40b2049), (188,0x4001f00e006402f01700b5054826412c09004382000f206803001500a004901b80c0040011), (198,0x8003f41d80dc05e02d40f8075), (204,0x2000ec06a03341780b503e01d40ba054), (221,0x10006d03501820bc058027013209204501f80a8040), (226,0x1a80cc064027813809004381a00b005402480c0040011), (247,0x10107c03c41d20e0066832018c0c104701fc0d0055027012006e020), (280,0xbc83900e806c0340194088035), (283,0x8003fc1f40f607703780de05f), (287,0xf807003301780b805a829012809004382000fa07903401840a004901b80c0040011), (290,0x190090034016009a0490180080022005), (292,0x8003fc1fa0ec06a830417e0bc04e024811407c), (321,0x2000fd07603801aa0c105f82f013809204501f80f8060), (360,0xf806a83341700b605a82a414409904901f00f0037), (373,0x6a82f01700b505482500ea034), (379,0x2f00f806a82f01700b5054825010007903b01a00b0037), (384,0x7703781a00c6048023809c010), (392,0x7f03e01cc0de06c032018c0b604b01d80ac048), (428,0xf807883a41c00c806082e016a0ae054827813808704001a00aa05002400dc060020), (456,0x8882b807c03001780a804c00e), (482,0x8882b815603e01800bc04c00e), (507,0x7a03cc1820bb05c02d4148094), (508,0x1e20e906a833c19a0cb06082e016a0a904f0270128087), (520,0x8003f41e20db06a82f016a07c), (522,0x1a1c2fc17c0bc84041fc0f107483801a00cf06683181840c105c02d41520a204f0270128092047022810007f03e81e40ec07403401800aa04e02200f806e02f), (531,0xf807002f01700b5052025010007d03c81a00c2058028013406e020)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd0b008f802f422a6084d075a83174104209e5007cc10b4106d00bd81b880dbc120a0907041681154105d001780df805cc06e2037701ba80dbc12b20905048380f2c12fa0017005e823140f6a07b1019b8109c0f7e05f70246402f6037e017301b880ddc06ea037301b782564120a090701e5825f4038a0337011f803e4017a10a70246c2704027f0c3705dc837c4238d00bd84828241c000e0d0b078780a24102602f705d984c32002f037101bb80dd406e6036f048382424079600170458823140f6a0337005e8454c0f7d00bd8485832b416960b4505b981dc40e1e07ad00df805cc12b208fd04828241c1212097d058c8109c22960299014480a4c041a0db101058077403b600bd0003800d402260115009f803c40f660425822b80fe413a9001784e1806fc02e6037101bb80dd406e6036f0485823f4120a0907048480f2c12fa0017007c80664214e1153024140666037e0173048382424000e0d0b010b80a24023e020b08a58044c033205a3007880cdc22a604e5024980bdc095e02ab8136820da01f3037701b980f2c12fa05f702f8820b4214e084d019b8342c04d20289017b4005e037e017301b880ddc06ea037301b78256412160cad05a582d1411fa09050483824240796097d000b81ed40f5a070f03b882dcc066e0b1908a580a6405120db101058342c03b600bd85be83bac19860b8305b882e341dfa0b42800bc1094037e017301bb80dd406e60959042f80f2c12fa02ab000b84544105e073703c881fcc066e00bc800bc2564084a02ab00df805cc06e2037701ba80dcc06de090b047e8217c120a0907048480f2c12fa048d0411803e4102e0b65039081f7c0efa0269006080cdc16d60b7d017b83bac0532047d0660836c40416001704428125603b60ee48246c270c037e017301b880ddc06ea037301b7814d412b2096f01e5825f408ae058502b0837bc091a0441013480304092a114b013e8336404ba00ad01dc80fb4076a03e2824ac110408ae037101bb80dd406e6036f042f80f2c053202ed085480834041602d9000b807e40546044f052480cdc07f1048d80df805cc120a090700038342c1e1e021701448047c0416114b00898077404b6025d0078827540772048982118451a055701bf00b980dc406ee037501b980dbc121608fd04828241c1212096f01e5825f41d6a00f901558006c055a047d08a582c64066e04838392811fe26020f4e823ec0a24051a0d088156c25bc016e0eac8155c0dc406ee036f0485823f4120a0907048480f2c12fa081705b281c840fbe077d019b82dac16fa0b1907758452c1982029104a583174015a0257846e80956016e00dc807cc06fc02e6085b042c8215c10ea000706858085c0512011f0106836c40416114b00898045403b602ad015582c6404aa0257043580cdc17420817044e8227c03e600f9077341096037e017301b880ddc06ea037301b780f2c12fa05f1023e81ed40f820337013480bdc0532020d00f8810940f65047d82be815c4037e017304ac8242c11fa090504838242408f20441013480304229a0425040b82d940e4207df03be80cdc16d60b7d017b83bac053202890146833041b62020b06848221403b60ed48212c09a40afa057104ac8242c120a0907048481124089a01f904c781094041a094d066e80a64076a114b066c839ca08f301bf00b98001c1a16021701448083422960b19019b820bc155601f9099e410de037e017301b880ddc06ea037301b7814b40a6a090b04828241c1212096f04be84594086e0603018780be408be1317023c822cc118a07bf03d881f04138201cf06b88305c24e20c5d06138088c0266048104c58141c0426011d00a08111a08f308fd0482829e4037e0173018b8256412160cad05a582d14120e090904b780f2c12fa103b085383d54088209c107f18073c182e1271062e83ab4184e0ea104b58120413160887028380984114204470569811bc0e1e077105b982df41dd6047186618430c16e1046f800d80e4413b9045f81b880ddc06e6036f04828241c12de09c3022c83e84118a07bf022a81f0208b3037101b782414120e10a702208115624e204d5062e4110611fa0905048383bdc0e6e0f4e821bc05cc06e2037701ba80dcc06de03cb021b8014c116608c503d88073c180a022305804014e02e6116500df840ec00a609c10853410de06ee037500b984594037e037101b980dbc0a5a053504ac8242c120a09070484825bc0796097d04e18014c119208c503df817dc1d7612b308a580a64041601d5074c817540bb2058f05e6810d6143a023b84ba80d6a00a7017308b2806fc0a5a090b04828241c1212103b0853817dc00a50179829a80c5c120e090901e5825f40f72083d007182314000e00370413805bc1e1e080d00bc808ec1a16011f021a8454c107d0435830182414120e096f017880c1410820c5d075a8206c13ca08310216c12bc0853048505ec408ee1386096f00ac805ec10360c77011d8105605e2084080bcc038c000e08c5018b820f4104e016f078782034066e095901e5825f4082a0d0b00bc80a240bee114b058c820fa082b09c3041e814d412b2096f04be8056402f6081b063b808ec07f20841058c8113c089a026900608452c2592056104fe400de01c6000703dc82314107a053504b7806dc1f4200eb07878056402f6080d040d83ad41082023b0178800da047709c3048582414120e090904b7825f4107e023982fb83fec0b0a0d3b06f7817241831003783dc825bc10360eb5042080304107a026904e18242c0fca078504848241c120a072b05bc83bb418860b3b059f82d1c16ce084f05a78038c10ea08c505b0823f40796025908a580bb4051202cb001b8005c08520c8d011c808ec0b0a04490226817dc082a12c9021182c9c0672108905ae82e44053a0b63044c833220853028d01768242c11fa0909016c80204054202a30452837f4213e0b90820ac0b2c05da025904208030404d2081b048581f940f0a09090483824140e560b7907768310c16760b3f05a38105416cd) (ReplayFast.packedGroup 3 0xbc0c5c1216085f04828241c121203cb04be805e402e6001703de82cdc0e62078d03f6823141ba2014b042a84c2410560d9f019b83bac19c60d7b068580914042e0085008f820440226011500788109405a202f3065c808fc109504258408825f4041a020b0272808fc109601f102128207a047f07bd0462825bc1d6a02ad040f8006c027b013d003e4005e06de037301ba80ddc06e2017900b982414120e097d00df810dc002e0603018780c0c05f2023f046281ed40f7e0bb303e0408fe06e2037701b980dbc120a090704be808fc038a042d01228429c176604408216c2414120e081305d982052047f037101bb80dcc120a09070484825bc0796097d04e181164000e))
def a7 : List (Nat × Nat) := [(11,0x1f00f107483801900c606082d816a0ae054828413c09c04c825812008e04381c00d004901b8098040011), (27,0xf807883a41c00c8063030416a0ae0548278138099048023810e07003401800aa04901b8098040011), (41,0x7c03c41d20e006403041700b505702a413c09c048021c10007903401840aa04901b80c0040011), (94,0x2000ec06a03341820bc058028413208703f01f00a8040), (124,0xff07e036c1aa0c604c82580f8056), (158,0x25c0ae02f813c08e03e01800bc04c00e), (159,0x2000fd07603541780b805a829013c09c04a024811407c), (204,0x2000f8076038019a0c805e02e016c0b5054826412008704001f00f206803081500920370180080022005), (284,0x3f41e20ec072034019e0cd06103041780b5058028813c092045021c0f8070), (285,0x3f81fa0fb07903a81b40bf04f027012408a), (287,0x9703fc1f00f106683041780b805701e00e005f02380dc04c011), (298,0x140040010407803801b80c005e020), (299,0x14004001f408203801b80c005e020), (341,0x1f80d603e01e40ee037), (342,0x7f83c41820bc05c00fc06e02f), (522,0x1fc0e004081f40f2060), (532,0x7f836c1b00d706a831812c056), (534,0x1e20d506602f013c09c04381f80f804c), (538,0x1fc0fd07d83c81b40bf04f027012408a), (544,0x7f021c0fc004), (556,0x10007603341820bc058028413208703f01f0080004), (559,0x4001e20cd06403041780ae050826410e07e03e01e40d00550280124080011), (567,0x2b812004f02680f806002f0150098040011), (568,0x1750afe0c2057028813c09c02d010805c022), (572,0x1fc0f807703801a00c605e02e016a0a404c824011c08003e81e40d006102a012406e0300178080022005), (574,0x5e415c09002800f806002f013008002200e), (575,0x3501840a204f027012408a0420150014004), (577,0x1a80c2051027813809204502100a8004), (580,0x1e60cf066832c16a0b304f027012408a), (586,0x1f40c205d02d010807402200f002800c004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b04828242412de03cb04be807bc006e0603072a80fac107e02fb04e082104256e0c270406816141d2e0f4102308006c10350037848381f9412160785048482d841b3e0eeb0071803ac000e087503dc823140e5601b70482825bc0796097d001b8203402ca11e706e1820fc0526012502fb8452c07d60fdf0056802dc1c561062801bc038c01d601b7018b80f2c12fa00370497832f406660b2b01b583f7c09da00410057846fa006f09c304be80f2c036e00e303dc8231403de052d04828242412de003701f5802b4016e013b041f84ad4108202690891809f402f6028d014880d62048f0247006e400de12fa03cb00db8038c0f7208c500f780c5c12de057102be817dc0be20e09041f821042076003705f1805640276081b066b8254407dd01ef84b7815fc001e03eb0343840ea0057091f048d80e0c06fe052d029a80c5c12b208fd04b780f2c12fa0fbd040081ebc005607fd00cd807bc0ff2033706d680db4015e04af03fd84a1404da004b01478026c17c600b707568201203df097d01e5820040ffa019b03d780c5c12de12f900f7800e41a860cbf09658200c0ae2057d04028096403a2115108a581fdc0532044900fdc07e4042901ef80fd80f2c062e0801097c825f40ffa019b00f781fd41ee201cf0024830141006029902fb827041fc6114b022ac3f7c04c20a3680f7c25f40796080103fe8066c0f5e01ef022a84ae41005019b84b78180c0335045584e181ff40f5e08c50400814b4120a090904b7825f403de0803095a817dc100a03eb013482f8c22a200ad013e81fdc051a0291022b80d6601ba05850123c229c1f8101ef83fe823141002096f0024805740fee0eb5040282f8c03de013b01f5407ee0ffa07af046282004062e096f01e5825f40b02057502bf8003c253e03eb01f8832fc0d6e036b019980d6407c20951040284544008f044903fb400ae120e0905038c82de41dda07af0462820040fb20777048f8246c11fa085f04b780f2c12fa0601084682a4407d607f90066802b425f2004701238036c2102006f00698018c00d204b101b581fec066603390136841f41702028f014680a5c0596009f00fd81fd4086e080304e08115412d60a79083c800ac0d0a007c822ac270412160905048482f441966118b0223c145c0b090437812c8077c11f202b9046883bba03f7060103d782004121607d905b681ddc120a09070484825bc138610a50233809640b0a042f0040822741ab20daf05b78316c169a0805062582d4403f60b5a8217c32341a05024781e58246c1002108d03fc84be412fa096f030080fac152200cd03d782314123e090b04828241c1212013b08528200c1382021300a0819ec08ea10790700833bc1ff60685061381fec0a2204cf040280bec1002026d04028200c138200ad0485824142106107d03fb80bb40a9e0def022780b641832068d0217405060fea08fd0482805041d35021384858242412760937027083a6407c5014183d782314120a09090450832cc08de0585022e81fda027700ad072a8096411ba0077873e8452a008f080101e5825f412de060101f5802b4152200cd03d782314121609050483824240b021329035b843c41c0207fb083e80a6c051a02910040801f4115608a70123800a401b9001784ac848ec0002096f01e580c5c072a091f048d80dfc155a052d029a83c7c1b2e0ceb07078241c1216090504848355411fa085f04be80dbc06e6037501bb80dc400ee00170653846b40e7a0747038181d64260601bf076c8338c008e060308fd80c0c05f203ed03ad81d7418b609c108de849c417660c170613813541c8e098b04c381d4402ea048103a684c5c088e00870109804ec02820425856482b1a010f0221011282ef4143d004781b981c0c120a085f048381d1c1216090901b780dc40e7a1303076c8338c0e860759065380ddc06ea0959047e825bc12fa004703a88021c0e9a0a79090781d6c0bee09c1061b82ee407f30e4b04b54021e066e075900df81d140a5a053504ac8241c121203cb04be8021c07f2029908a582c6425c903f983a281d64041a023903ae809a403d601f903a980ed6095e0c12811cc242c120a09070484825bc0be20eb507b181d3c180e01f103a9805e6095e0bd9025481214159e0c5b05094021e0eb201bf04b7825f402aa046b03a783ad407f2075d02278113404d200c100fc8158413fa02f68023c0dcc0e860ca701bb80dd40a5a053504ac8021c1186004703a68058425c50047865380dcc0eb201bf03a281d0c06e2037701ba80dbc121609050484825bc0796097d04e18011c22ca075b02fb83aec256600c308a580a64041601d5074c8176412ea03e28043c0dcc0e060905042f8241c0e8e090b048480dbc06e2073d098183b6419c6074503ac8329c06ee037501e5805e40e9a120f00b081d6c0bee09c10043405e606e6074503ac8329c06e2037701ba80dbc0a5a053504ac80f2c1386004700438459401ff05f703ad4011e1386037303818241410be090703a38242c1212036f01b881cf426060ed90671803ac194e075900df80ddc06ea096f01e5825f402aa046b03a783ad4008e023903ad4011e0eb2074503ae809a40e9e070304828217c120e07470485824240e7a1303076c8338c04b201d108a5847a40532029703a9808440a160c13066b8113c06ae04af06f78108c0316094d0023803be076a03ba800bc01dc06e2037701ba80dcc123e091b01c180dfc0a5a08fd04828241c121200ff000b83f941e7e0713094881eac1faa01bf00b98001c118a0eeb0787833d41f4211bb010b80a24023e07cb00898045401e200ef016880c0c19720db101058139402f102d184e1825f40faa01a182fb8318202f3090b03e180dbc06e2077504848241c120a071305bc83bb418860b3b05ba82d2416d20ae3042881f2c066e031704ac80f2c12fa0b190142809ec034208ef03e6812bc1d66049b024982bec016a048506ae80eec129a0b5f0475825c410aa09d90664817c404c607d6800bc0dc406ee037501b980dbc002d) (ReplayFast.packedGroup 3 0x29c11ac207610a7095c84adc00a604410441809a404fa0299014780a240522020d0105836c4216600dd00f58074c117608d500178002c1da20031043883ba208d70469070440d6602e6057d02fb8429c0f7e105f04628073c1f420e090409400de0a5a0535018b825bc0796097d0071800dc1e86035903018036c07d503598071803ac0f7201b70485823f41212096f01ac80fac015a00b700f78452c1606027d0130820fc04d211750420407be000e08750462807ba06b300eb0003821d40f7208c500db825bc0bee05f1041f8210404b20be308a5807be051a029305c883f2c1839003780718001c0f7208c500db814b40a6a))
def a8 : List (Nat × Nat) := [(11,0x16a0a9050826410e028), (21,0x7c03c41d20c806082d415c0a9053828013208e04381a0090011), (27,0x3e01e20e9070032018c0c105a82b81520a004c825811c08703c81a00c005502480dc04c011), (35,0x7703781a00c8063023809c048), (41,0xf807883a41cc0e407003341900c105e02e016c0b505702a41440a004c825811c08a044021c10007c03c81a00c205802a814009204101f00e006e0300130080022006), (59,0xf804001e40e806802c010407c03c01c00dc060020), (67,0x16106a03200e806803081700b00550280134092005), (119,0x7982f01760b805a8290128034), (127,0x2020f106082400f8010), (157,0x7c03041780b805802800fa07903401600aa04101f00dc060020), (160,0x8003c41d80e1066032017e0bc05802b814809c048021c0e004801f0098040011), (188,0x4001fe0f107203781ae0d506303081820a204f027013209604902280fc056), (205,0x7883041780b805002040f2061), (208,0xfd07883b01aa0cd06082f016a07c), (247,0x5e41900ae04201a00b004902200f805e0260108050022005), (253,0x160070037c10007f03081700b0050), (265,0x2000fd07603981c20bf05e02d816a0ae04e821c0f803e), (284,0x5801fe0f107203801aa0cd063030413c09c04c825812008704001e40e006102f8140040010), (291,0x28012e07883bc15c08003f810407c03801800bc04c020), (360,0x78835419a0c105b02d40f8036), (428,0x8083c41d20e0064030415c0a0047022010e08003e01e40d006102a8124040011), (474,0x7f03e01cc0de06b835418c0b604c82580ec056), (508,0x3ec1d80da05e02c014809e04e024811808a), (530,0x33019006802e01600a004d025012408c044), (535,0x7883bc15c06f), (539,0x5f02a80d404001f40f205802b815409a04201e00cc04401e00e0050014006), (547,0x10007883b81d80e106e8364160070), (554,0x4001fa0ec07003501980bc05a82a413207c03c81d40b8055), (565,0x3c419a0c1050024411c088)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38301bf814b40a6a00e1042482704042604550240820441096016506e1809141c32012103438013c20f100e1891d8000412de0e0f001681cc4120a085f048381fb41216078d048482cdc1ba2085506cf83bac19c6001701e5825f412b20d550556833ac062e0d9701ca83c7c006e060101f5823241236108d046e810fc207e00e0821fc4394102100e1891d80f2c062e09590000825bc072a091b000b8383c005a073104828217c120e07ed048581e3412120b3706e8821541b3e0eeb067183d0c1aaa0aad06758365c1e3e002b0075821d41af6037f03e981ef412fa0037030080fac11920a910066823f4211a0e2d048f80e0c210a09c30233840ec1e1e04bd00bb8056410960585040f832cc12d600e1006e802ac19de014d0288810c60886043e80a6c3efc0862044e8070c0384009e0b928016c48ec002e03cb04be8000412de090704858241412b2090906aa8383c155a0ceb018b8365c072a0f1f001b8180407d60a910066800ac1236038301bf814b40a6a08fd00db800b40f56014d00378036c01ae0e0101b581f34066603390948803ac03de027b0581809f404c207d5013380a6e22ea07d680a6c00b42476000104838242c0796090504ac824241aaa096f070782ab419d6031706cb80e541e3e00170015806dc12fa0037030080fac1192091b01bf814b411fa029b094881234029a049b80b98382c2075048d84be825bc0c0203eb05488395405f607d503eb827040901029b846480f2c207e033308dd80dac0016067b074b40536005a123b00008241c121603cb04828256412120d5504b78383c155a0ceb018b8365c072a0f1f000b800ac036e097d001b8180407d608c90548803341236038301bf814b40a6a08fd043a8001c01d60f4300a681f5413820213022a846ec02ca0dc301228386402420687083c822941f85014d891d80004120e090b01e58241412b2090906aa825bc1c1e0aad067580c5c1b2e0395078f8005c005600070016806dc11fa025900a683f3c2375014d891d80f2c062e09590000825bc072a091b000b83d0c120e090b0482824241aaa0e0f0556833ac1b2e0f1f0015803ac000e087501bf800b40f5601b704be800dc0c0203eb046482a44070608fd08428270c207e046707d0812f402ee07d702c28053404f60d7f005a838040f99014d814682e44009f08a507e0400b62476000104838242c0796090504ac824241aaa096f070782ab419d6031706cb80e541e3e00170015806dc12fa0037030080fac1522091b08468247c0706037f0296814d411fa00ad00e98013c00ea006f081c8380406d610bf019980ce4053602ed014780a3405260297024680534214e09c1022a83d541fc20e6b05e8800b41d35014d84b78180407d600690031801d4015a01b705488033411fa085f04828241c1d120f5504e18119c093604bd0220809a4013e0893026581eb40e1e07b7087b80b6405ae042f00a680804089207b28265c01a400c608c9026481614085e0fc1003e80b6410e60fcb0471843da099308f50747412f6120a090701e881296156a0c5b0251c13341f7d049b82338270c12de060101f5801a400c60075046482a44019a085f04828241c02ee0159001481614085e007d03d681c3c0ee207b703d9809b402c60441087b80b62091b02930147825bc0c0203eb003a802b4036e0a910066823f4120a09070003803ac1b120dc300f78045c02ee015903db81ec40f66026d04e1842e402c6009b021781f0403460a0c8027c06dc0796097d04b78180407d608c90548803341236038301bf8242c120a09070484804ec009e0173037b8382c0d6a0fa1067781216214e0295828c8146c1ff501d3800b848ec0796097d0000825bc0c0203eb04838242c120a09590484835541c1e0aad067580c5c1b2e0395078f800ac265210d7086d4013e12fa03cb04b78180407d60a91006682324036e013b005680c5c121608fd042f82414120e090900e98429c13820213022a84c5c1eaa016502408110404d2027d014780a3405220293014a842cc013e00dd00898224c117a08a7046d82354001610b707008223c009e008303db412061216090504838242412fa131b074c41156121609050483824241f9a0aa50164c2544185501d384be80f2c12de060101f582a44019a08c900db804ec015a031708468242c11fa090504838242410ea0007007583d0c0902047700bb8059403a610bf0862809f4096203330134827a418b610d880e9c0a441c560b90801bc00ac123e091b01c180dfc0a6a0317047e82414120e090904b780f2c03a601b7001b83cfc02e602c906a1801c42396036b06d68096403a20333019c84a4401d60d8901acc0654031502c981bf81eac118a097d01e5823f41e7e019b00b9806dc1236031704828241c121202c9094880ccc06d60fdf000580d64262e11bb008980884236103598199824ec062e095904828241c1212096f04be8270c125e0cbd095c825ac1566099d02d284a6205930f3f00b9840ec20be046b00e7846ea03a7090b042f82414120e090904b780f2c12fa07bd059b820f40e62078d03f6823141ba2017300d9821541b3e0eeb0671835ec10ea00eb07a182c3c1c320221008f804cc1172005302358052c00660d43065f84b2c0036084902b8815f40c06084b040f83e0414c9005386b882042006f031704ac823f412de03cb04be806dc006e019b00298350c00e20075065f84b2c00ca006b01b5836b407de057102be80ce403a610a703df8213401d600c308a8809a403de0821095f80b24089101d380b9806dc10be025900e88452c05320293014b80b2c042a0ddb0576829ac088201f900f8811240e42077d087b4014e12fa03cb00cd805cc062e08fd04828241c12de116501ac80fac07e200ad00668014c262e01d304e083f8c09020f5500e781154185104818464806dc10ea000707a1836241c32012507154074e214e081300e78417a00a703cb04be825bc062e019b00b98459406b203eb01f880334015a08c900db814b40a6a085f04828242400a5) (ReplayFast.packedGroup 2 0x535024d8038409860811021f8438a0987060104b7840fc08ce10e7025e8123605ea084a8227c130c21e500e1891d80f2c062e09590000825bc072a091b000b8383c005a073104828217c120e07ed048581e3412120b3706e8821541b3e0eeb067183d0c1aaa0aad06758365c1e3e002b0075821d41af607bd04be800dc0c0203eb046482a44019a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x90b0482824241aaa0e0f0556833ac1b2e0f1f0015800dc089e002d03988217c0fda078d059b8374410aa0d9f07758338c06fe07d304be8180407d608c90548842340a5a) (ReplayFast.packedGroup 0 0x1c3))))
def a9 : List (Nat × Nat) := [(22,0x5a82a413208703c8154050011), (27,0xf807883a41c00c806082d415c0a9053828013208e04381a00aa011), (39,0x25c0f107782b80fe04101800bc04c025), (41,0x14c07c03300f006c0308154092011), (112,0x1e20c105c02d41600a9053829014009904b024811008702a80a0040011), (166,0x8003841bc0d0067833418c09904702340c004e), (233,0x1c20b5054826410e08103c80dc050011), (330,0x10007e83c41c80e106c83081780b005101f00e0061), (333,0x7e83d01e20e607203081780b605101f80f8036), (356,0x3f41f60e6072037c1840bf051027012408a), (428,0xa483500e805c02c0154088014), (536,0xef076037c1b80d0067833418804c), (543,0x3e01c20d4066032016a09904b02200fa07803400c0022005), (551,0xe105a828013209604401640aa049), (554,0x2000fd07883981c80e106682fc1780a004e021c0f8060), (576,0x8003fc1fa0ec07303841820bf05a827010e07c), (578,0x2000f107203841b20c205e02c014408703e01c00c2004), (582,0x1fc0f804081f40f0041), (589,0x4001c20c806082e016a06803081600aa0490180080022005), (593,0x8003841bc0db0680334132060), (594,0x10007f83841a00cd06082fc17409c04c8248114060), (606,0x4001fe0e106803341820bf04e026410e060), (609,0x3e01e20e6072038419a0c105f82d413208704081e00c0041), (612,0x17004001fc0fa071034014006002f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23d06724002e12de074b07de81ebc0ffa032f096e828fc1432019b049581fd40b02047b02be832a407d600af003981ac4118600b7009d830a41006026108e44001e002e0959091d8000412de03cb018b80e541236038301bf83c7c1b2e0ceb05568383c120e090b0482824241aaa085f0015800b4000e07bd03e982cdc0e62078d03f6820ac1ba203370846836b410aa036d041e8367c095e0eeb041a8338c00960875000582a140c06009a8005c002c118a03cb04be802dc0156067b034f8358418da00a5034d802820137087503e98012c107a0173003880704118a03cb04be834fc07de084b0061807ac04e2020d010b808741a16104f004c819dc18d900078016848ec00020907048580f2c120a095904848355412de0e0f0556833ac062e0d9701ca83c7c002e002b048d80e0c06fe052d029a825f4018e0601084680fac0f9611ab04648074c000e06f7065f81ad4024a0cef014a820b2000f03cb048d84234024207e1048582d5c169a0b6b04be825bc0c0203eb03e5802b42356072503c082a4411fa090504838242401c2006f081c801a41c02036b084a842fc0666026d017680a3c051a0293004d8001c16fa0eeb098082e0c1282093f05c3800a6167a0b4105a482ddc16d2088107624001e015a08c903da8180412de000708868202413860467025e820bc0052011500d182f14085e007d811a81612005307b500bb8056400520585040b82a9c00f900e181e58246c211a012104be825bc0c0203eb03e5802b4119211ab039281ed41522091f0485823f4120a090704848038416fa0eeb00928429c13820213024084c04105e09510134809f4051a0291006e8229c1f820083059a8006c04b7045d0224404960796091b08468048412fa096f030080fac015a0a91048f8242c120a090704848237401ba0291085f8452c04fa0dd702588380404b6025d0137812ac077209d3098e404861216090905d5842f201c303cb04be825bc0c0203eb03e5802b423560a910070820b413820213024081154105e08090134829ec1b8500e18056823240c0203cb04be8237401ba029100928452c04fa0dc3058c809a41012033304178119c097900c780158247c1236038301bf80c5c1216090504838242412de03cb04be8038402e601bf00cd804841a860071003a832fc25960065003580dac19de0dad01f7815c40afa082f01998131c0f0207e103da81c940f96082d01348031c22a20b79040b83bb408920b8100fc825440a0603e304428356416d20ae305ac82d6c039202a105f64066605d202d68090c00ac01c201bf00b98247c1236038301bf814b40a6a0317047e82414120e090901e5825f4024201990464810fc0f96129106d6836fc0016067b034f846ec1a0a11b2821fc232412fa03cb00cd80c5c12b2085f04b7802b4087e03f10066811e408820269013e80a64051e02910106836c4013e00dd06ce807dc112608d9046d82354214e0e4303f081c941dc9047981e5825f412de019b0464810fc07e2090b048480f4408f210a704e0845d422e60e98823cc0f2c12fa096f00cd82324087e03f10066802b411fa085f04828241c11ba00dd010f80a44041a020b06d8834042296027d0604838f403b60f55058c8097405520269023580cdc0772115903da410fe015a05f702f88429c0882114506ce4066612fa03cb00cd823f4120a09070484825bc150a0d3f01f7815c40afa05f70220806640f56129105f1824ec126e03e280ccc1104062e095900b6809a4018e115100cc80cdc1b5a02f701b6802bc0532028f0257808341b760f81040c40666121608fd04828241c12120725040b82df408920eeb04a884c04127603e28090c25f40796002b00708066c037e0173048f8246c0706037f018b823f4087e08c9009081f2c066e0dad0946802d40cf605a307f38342a024308c904be80f2c033601bf029680c5c12b2096f00568048407e200cd00cc811e409a6080902658370c105e029304fc4134e1192000701e580cdc1b5a128d033d81674099b0f0f04094132e02e6090b048482024105a0dc304e083a6404420ea4823cc02b4037e08dd090780374101202910962406660796097d04b780fc4019a00ad04648066c02e6031704e1811ac03320d0b046e809fe01be00dc8090c232412fa03cb00cd825640ae2057d02fb817c402420c150235819ec04fe0dad0416410fe12fa03cb00cd806fc02e6095904b782a141a7e03ef02b8815f40bee043f03e581f5c2396033701b682c64095e07cd00f583abc1e0d043f84be80f2c033601bf04ac805b4118a00c30090811ac04fe084d04168204c04d2033706e180a4c05ed027f80df8483c10120815019b836b404d2036d058c802bc095e0bd700258202a02db07b503df81f04066e0dad01348031c06da0b190057812bc17ae004b03db40486037e017304ac8342c051201210426820b404d20337017b40486037e0173068580a2422960b19023c80cdc0f6900e1848d80e0c06fe031704ac823f40796097d079f81ee401c60827019b836b402de036d0057812bc1062026d001b836ec0246028f06e180bdc04fe080d0301805b2006f096f05f1802dc1d5a08408016c48ec00020907048580f2c120a095904848355412de0e0f0556833ac062e0d9701ca83c7c002e002b048f8246c0706037f0296814d410be097d001b81804211a0a9101f5803341192002d03de81f4c166e073103c681fb41ba2085506cf83bac19c60d7b043a803ac1e86044f0070801d400de0e0101b5820d4066604cb0408810fc02ca0dc3042483864024209c10240822e4114a084b004084384046a10df040f4132e01b6007503988241410be090703f68242c0f1a0909059b8374410aa0d9f07758338c01d6087506bd81ef4119200cd0300825bc13860467025e8212c09960b0f070c80484114a0fc1004082c4c0b0904cb82338270c00ea07bd0464824141212017700ac800a40b0a081f0659810bc12d6007d00a680b7c213900e1818b825642476000104b780f2c072a091b000b8241c01c1) (ReplayFast.packedGroup 2 0x90904b7825f40eaa07b9007180cbc25ba0a3f050c83d0c10fa09650495815cc0afa03eb01f8800ac1caa02fb041f8210422ea0e9905fd8316c0b1e098b060883372005700ad04848242c120a0907018b81d542422081b050c815f408f6080d0071803ac147e052d08f3820fc1fc611c901308163c229611bf066e80bb403c205d9074c817341082))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcef076880ce4098e019f00c740296189202110050c3e040e9d009b807583d0c0315002d819b836b406da00af06dd84bca005703cb018b84be40a5a0535048582414120e) (ReplayFast.packedGroup 0 0x31e120e0909002a8222c06d6))))
def a10 : List (Nat × Nat) := [(3,0x16a0a904c821c050011), (5,0x1f00f107483801900c105e02e015c0a9053828013208e04402100f206802c0154090010), (20,0x330174c1b40d406102e80a8042), (21,0x7c03c41d20e006082d415c0a9050026412c08e04381e40d006002a812406e010), (22,0x4d81aa0b805b02d414009904b024011007901f00dc04c010), (27,0x1e20e006082f01700a003000fc06e02f), (62,0x10007883b81d80d005801fc0de02f), (77,0x2a80d405c02d414009904b02200e805c02c0154092005), (80,0x1dc0d0063024011c07f030817c09c010), (82,0x2c00ee070034018c09004702000fe06102e0160040010), (99,0x55022c0f807003501900c205c02d414e0a004c825811408804381d00b805802a808402e006), (144,0x7c03841a80b805a828013208804381e40b2049), (146,0x1f00f107303901c20c105a829c1480a004c822010e08003e81e40d004901f00dc060020), (182,0xfe07e03e017e0bc05c02d816a0ae052028013209604402000f205802a00dc05c026), (204,0xb083f810007f03d01d80bc03e), (301,0x7883b81c20de067831811c04e), (319,0x88820008203e01e00e0060020), (614,0xfc066032012007c03401600920300100044010005)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5503a682c34224e005701b5401560796097d04b78180407d608dd048481cf4120e09050381823f416fa0ed9059c82e1c167a0b4103a382a441216103f023380a84260604bd044482504127e095103ae843e41f9a02b48016c0f2c12360317097c80dfc0e8a074304be825bc0c0203eb054880334211a03830296814d412b208fd048483d0c005a075b08cd82704042611988016c0f2c12360f43007584be412fa096f030080fac0e8a00ad03a18230c0e060a9100668423404b201250581846fc1112028f00e68077c03ca074d081f8119c097a052103ae82544216603e3002a8222c0057088507644002e000e001704ac848ec0002096f01e580c5c072a091b01c180dfc1e3e0d97067582ab41c1e090704858241412120d55047e825f40016002b001683cfc0f56074503e5806fc033611d5019784b741432121106d6821f4125611bb02be81f24252203eb01f88039c1186069f00668030c2365002d891d8000411fa0907048580f2c120a095904848355412de0e0f018b82ab419d60d9701ca83c7c1236001700038002c0056038301bf825f4013201bf00cd8029c025e033706d684a340d3e05a302c8831b42296069b014784a6c07e2057d02f882864182a002c8097c48ec0002096f070780c5c12b203cb0556833ac1b2e0f1f01ca80dfc0706091b000b8001c001608fd04838242c120a090906aa800ac013201bf04be8066c014e075103da81c94235611d5019784b74143212110461821f41256080902be8205c07e2012f00eb8030c22de0eeb098080f840466082e8097c242412160905048381d4424220817050c815f40ae6096f0197824ac12ca0a3f096e814b40a6a097d0416847bc0b1e059f066e8452c05da00e104178048e04d2026e8070c23ac1216090504838242412fa0e9905fd8316c018f098b02a44030e03ae0c710111804bc0266021508ed80472014f095904b780f2c12fa0a85069f80fbc0afa05f7050c805b40ea2075d006180cdc04d2002d014780bda01330317048582414120e090904b780f2c12fa072b03c281f940eaa07b9007182d84104e0037096e828642422047b06cf80cdc1b5a016f04068206c1dd6036d005780024095e0d1104188048c1b75002b84ac825bc0796097d03a583ef40f5e07fd03fc84b741432047b00cd84c24066e07f502be80fac118611df02138450a00170007000b825642476000104b780f2c062e0395048d80dfc1e3e0d97067582ab41c1e090704858241412120d55047e825f425f2000b001583cfc0e8a019b019784b74147e0a190495846ec0afa129101f583d0c01a2006703ea8475c016a11ce8033c23f4120a090708ec8035c241d002b891d825f407960001047e8241c1216090504ac824241aaa096f070780c5c155a0ceb06cb80e541e3e001700038246c25f2000b01c180dfc10be002b00cd80264015a00d100538019c018e10a704e08038400e6006d01b580ccc067202a1096e8475c1ea902a18485823f4120a0907048481cf40e8e070305be809c61db20235898180816170a0d2f00d1c2f9c171100e18853825f412de085f070782564155a0ceb06cb8019c07e200cd00568066c072a038301bf814b40a6a08fd04828241c01c211d5019784b7412560f5508f78058604c20c288070c429c015a085f039e81d1c0e060743076d8230c01c2075d0134809f4051e028d0148842cc01ba08a7004180204111e11c28070c2414121211bd095b81d3402c20c288063c48ec00020907048580f2c120a095904848355412de0e0f018b82ab419d60d9701ca83c7c06fe0383000b8001c12fa08fd048d84be40016002b004c8217c01a200a7003380fc4019a00ad00cd8096403a20c65057780a3c052e00e1003980dac0666033908ec8325c0e7a070305be83b741db200c70981842cc07c2075c8070c066c12de013b00248230c23aa07428033c02b40336057d02fb817c401c201d3050c81d7400da00d300338096403a20c65057781cf40e0610f7016580ad201a306b106d64029e120e0905042b82de41dda03cb018b8246c1e86097d047e84be4001600eb042c8216c06fe0383001580264015a019b048f814b40a6a095904858242412de019f0053801cc00da0067006880dac19de0333026382e0403a603f100d184b74147e1211011a847bc23ae026102c78452c237e0cdd0176807541f6a020502e683a6421120814811ac067c1216097d05a981efc1026082106e88073c10aa11bf018e813bc10a6026105a880ee4169a0b6b011a808cc1099023584b88242c120a090704848316c110e0daf02828022414aa03b704ce8274c186101a380688019c00da007300568067c10be090904be81d0c0eb601a303ae809a404fa02ed01478027c046a017508e081d3408ae074f0137c07c417d102358056809a404fa029701768270401a2019f04b7825f4046a018b018e80984077205dd036781b440b0a042f0672408d61216090900ea80814232a0ffa80e9c15f40bee0a1903ad4029e12fa019b0056803ac033e096f007080fc4019a00a703a181efc065e12dd051f824ac23ae07b08053c02b401d6019f048582414120e09090461807040af2057300ba8029c03a6032f096e84844125611ef08eb80984100e114b08df80a6403aa020d074c8087603e2081480e9c068c0eba0269013e80a64041a0c0500fc807c425d2074c8053c1d6c25ba08130053828f2038308c300568067c1432075b04e08068c0eba0269013e80a34052200dd045383f0400fa008080d1c067c0eb609c10485824242389019f812c8063e03a211be8070c25bc0afa05f702f8828640eb60c1503a18230c0275009984be80f2c0336091b097c8247c121608fd042f82414120e090904b782a141a7e03ef02b8815f40bee0a1903ad81cf40e8e070303a181d7404b201d10061809a422960299014780a5c05960a6b015180a74005a009b05be83b741dbe0ed9059c82e1c167a0b4100528031c266a0bd7004c80dac01520333076584c0c12e20941087c4031e1236090b042f82414018d) (ReplayFast.packedGroup 2 0x261001e80a8400da08db006e400f625f211fd03a18423401d6009b010380702005b03cb048d80c5c25f2097d04b78180407d60743046180dfc0e8a0a910066842340a5a053504ac823f41212002d002a8429c233609c1010984664233a02a1001e80daa00ab03cb048d84be412fa096f030080fac015a0a9100668423404b20125058180a5c0596))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8c30548803341236108d01c1814b40a6a0959048582414120e0909097c800b40d6a06df070080dac19de10bf03a980ccc0672051b014780a44052e026d004f81b340772) (ReplayFast.packedGroup 0 0x16c02b40e86))))
def a11 : List (Nat × Nat) := [(5,0x38016a0a904c821c0f2028), (21,0x1760a0030016804201e00e006002000a), (22,0x8003e01e20e907083041780b805b02d41600ae054829c140099048023811008704001e40d0055024810406e010), (51,0xf807003501980c104382000fa07903401840aa04d0248104028005), (97,0x3801980c805702000fa06803081600a004f026812408803e01800bc04c00c), (99,0x7d03b81d80eb06e836c15406a), (104,0xd506082e014009904b02200aa041), (112,0x4001fe0fd07703b01d60e6072030417e0b5055027010e07c), (145,0x2fc0fe04001fc0f2061027810406e02f), (176,0x7c03d41c008003c81a00c20550280134070020), (199,0xf806a02000fa07903a01a00c205802a8110070014), (207,0x7c035010007d03c81a00c205802a8110070014), (209,0x31c16ac144022), (233,0x10107883a41820a004702200f8010), (258,0x2c0830814409f04e010804401c), (270,0x1fc0cc030817c09e04c), (282,0x16041840a204e010804401c), (311,0x17e07f02000fe076030813c08202f), (312,0xaaa0c205102701240900210088038010), (336,0x1380900438070020004)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3e9000082424120e090504858001c06de037101ba81e8c02da037701b981c3410be0d3507758338c10ea096f053a81e840132079d02028116c1512058301a781bb4190502b58003848ec06ea07a300da80ddc06e6070d04828217c120e0d3507758338c04b201d1080781bc400da004903ca40a8e02fa016900c08160c1386079a80b6c25bc0c06030b018180be40f4e07a904e083a84014f0c3302c4400f60016000703c9823142476037503d1806d406ee037303868241410be0907069a83bac19c608750485824240002003d053a81e840132079d02028116c1b0e0a8901a78320c083e017306858085c04160c05052181e6c248a03f50053400f6000e07930462848ec06ea07a300da80ddc06e6070d04828217c120e0d3507758338c0002096f01e5825f40382003d02fd8131420c203ed01e3805b2007b00070000848ec0796097d04b78328c0f52037503d180dc406ee037301b781c34120a085f0483834d41dd60ce3043a80a8c07da03c701e682534007a0099002a81e740f4e045b04e0833140b16059b02c7837ba054708c50003848ec06ea07a300da80ddc06e6070d04828217c120e0d3507758338c000205f7002b81e9c0f42025900e8812cc040e020b08078085c226e0c728103c05cc03020c4e80e0c001c0f261221048f823142476037503d1806d406ee037303868241410be0907069a83bac19c60909000080f2c0f2a038d0545826c4019a05fb02628418402db104b02e3816640b26100f0097c07440f4d00cd8003848ec06ea07a301bb81c34120a085f0483834d41dd60ce30000825bc016e00cd002481e9c1382012582c48162c08ca10168066c05f403020a34805bc48ec06ea07a301bb800040bee005703d381e84009204b300b9806040831000b800381e4c118a123b01ba81e8c036a037101bb80dcc06de070d04828217c120e0d3507758338c10ea090b04848000412de097d029d810840a66052b0005829d40f4200570070802640f3a0d8703ca809b4019a00b70056809f4052200dd046e81e9c13820bd305dc830640bba118b06f7809841c8e0fd9080740336001609090483824141216000703868217c1a6a0eeb0671821d42476037301ba80ddc0f460793053a81e840002096f01b780dc4084200e1004c81e741b0e0533029d82314019a00a706bd805cc0f36002f010b828f201c3030b018180be40f4e0c1703d440336000e0795091d8000406ea0377029d8002c14ea07a1002b814cc0842079303d180dcc0e1a0905042f8241c1a6a0eeb0671821d4121608fd0484825bc12fa009903ce810141512034f020e803d4014e079b080b845e402d2048f002483fec0f4d00a7800381e74080a123b0000825bc12fa03cb01ba80ddc0f42005701f68347c0f46037101b78270c013e07a901f18015403d6094b04ba81e9c0a1e0c1908044027e080a0905048384af418b90099846283d2200af07a302fb817c40f4e005503d44002e0002052b029981084000e07930462848ec06ea07a300da80ddc06e6070d04828217c120e0d3507758338c10ea090b0484825bc12fa091b091080e34001603e90187801b400ae0d7b00b981bb41eba002f03cd8085c13860a43010581614177e07a68036c12e40d620c72802bc001c2476037503d180c3c07d20001029581084036a037101bb80dcc06de070d04828217c120e0d3507758338c1216090904be8015c0f4e09c105e9817742316026107238403c02fa015d00b481e742032079a802bc001c2476037503d180c3c07ce03e90000814cc0842053b00da80ddc06e6070d04828217c120e0d3507758338c12de03cb012c80744201e017d00ae805a40f3a079b075a8270c0f520fd9002a837bc0f4203b102d6812cc178e03c906c5803d4015a019e8005c247c12360001029d8001c2476037503d180ddc06e6070d04828217c120e0d3507758338c12de03cb04be8328c0f5202f9002b817dc0f4e01d1002a81e8409660d8b0005805cc248210268005c001c2476037501bb81e8c0002053b02fb81e9c00aa07a102598074404b20571017c81084036a037303868241410be0907069a83bac19c60875047e80f2c083a00f500058226c00da033707bf83acc0416000505c7401b60f46100f00c580574044a079d01088142c0891000b800081084000e123b01ba80ddc0f46053b02fb81e9c00aa07a10259810740796097d000580cdc1d66049103508373a00af0007091d80dd40f46000101e5825f412de0ca303d480be40a56053b00da80dc406ee036f048582414120e090901f680f1c079a094d001e801540f4e09c105e983314231602610723847a200ab02f900da8096403a211e8801ec247c123607a102598308c002f098d02554002e000e123b01ba81e8c05f200010210814ec036a037701b981c34120a085f0483834d41dd60ce3043a823f40796097d02b8817dc0f4e025900e8847a4201e07a100ae805a40966079d03cd837840892125f00fc8089404210007848582414120e0909091d8000412de03cb04be825641aaa0e0f018b82ab419d60d9701ca83c7c06fe0383048d8005c000e000b03ac81ef40fa60a1902be80fac07e200b7001e820ac066e0dad094681a7c0b22131d0636400f6120a073103ac8200412de0317096e82044120e07ed048581e3412120b3706e8821541b3e0eeb08b781ef40796097d050c815f407d608c301f8847f4107a05730197824ac12ca0a3f0296814d401a2003d018480bfc109211c904258163c01c20cdc801ec1d6423fa083d0400806cc12de12dd04088073c0e620905042f8241c0fda090b03c682424166e0dd1042a8367c1dd60ce309088207c1432057d02b980cbc12560965043e811ec147e07bd0296814d412fa00c30424847240b1e059f066e8021c01c20a250016c07c41095000b80038005c12b2123b0000825bc0796031701ca8246c1e3e0d97067582ab41c1e090704858241412120d5504be8002c0c02108d01f5847f40e9611f903a880f2c12fa096f030080fac06fe031708fe800b40e89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16d001e80fa4054602b503d3827040616091f00e080e2400da032f822d811940f3a079b081080c5e042e09dc8036c48ec00da0001000381e9c1382096f01ba81e8c07d202a304848241c120a090b01b780dc402da01b501bb80dcc0e1a085f069a83bac19c603cb04be8160c0b1606ed080b81064204a035705dd8391c1a761209080740c2e2476) (ReplayFast.packedGroup 1 0xb800581e6402e60fa08005c001c0f2608c5091d80dd40f4601b501b880ddc06e6036f048582414120e09090000825bc0016))))
def a12 : List (Nat × Nat) := [(3,0xb5054826410e028), (5,0x16a0ae0540284132090047022010e07903401840aa0300140080022005), (11,0x7b037c1b60d806b831812c056), (22,0x1fc0f803c01840be04f), (42,0x1f00e003f81f40f2068030815c0aa020), (43,0x8083e01e20e006082a00f206802b8154050020), (54,0x1d00e6068032418c0b705a828413208804381f00f205502080c0050011), (76,0x38012008003c81840ae04f017808002200c), (79,0x2000ff06783341920c105e02c0138099047021c09c040), (83,0x10007f83f41ea0f107603a01840b505802880f8070), (91,0x10107c03a01920c605a82a014209904402000f206802a80dc050011), (102,0xf807703a01920c605a828413208804382000f206802a80dc050011), (112,0x3c41a00c205a82c01500a204f027012408a04081e40c2028), (146,0x8003c41dc0ec07403801920b005402000f20550140080022005), (151,0x1f80a803081740aa028), (182,0x3c41d00c206082d41500a204f027012408a04081e40c2028), (259,0xe806b832413208804381840a2011), (337,0x10007883a01600a80308144050011), (389,0x3b01d00c905a8298142099047022010e07902080bc050011), (395,0x58412004f02680bc040011), (407,0xf107003441920b7054026412008704001e40b005001780a0040011)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21709108083403ea0c230810826c4071903b183868241410be0907069a83bac19c60405022d8320c083e03f3081340a9e000e079304628002c0f3e04b90000848ec06ea07a3003680f2c066e116701bb80dcc0e1a0905042f8241c1a6a0eeb06718242c12120421029580a9c18e60005067a83414042e079b01058408407e601dd03ce8124c1e1609d48153c00040a560421029d8001c0f2608c5091d80dd40f46000b03cf801b40796033708b380dc406ee037301b781c34120a085f0483834d41dd60ce3043a825f40f2a0241053a81e840132026d03ce810140706038903d48030403d6020d010b80a6405d20d0b014280b5c189a02a70154849dc0f35038984828241c12de055b022483d940a0e020d062e80a64015a027c81c1c1e740f46057102f881124089a121303d4409060f2609090919401b602e60f7e8005c001c2476037503d180dc406ee037301b781c34120a085f0483834d41dd60ce30485824240002096f01e5825f4036a000b0696805b400da07990116835ec02e600eb006681e4c048207a702fb8270415520aaf02c4811440f52056303ce807c4041a022101748046c06fe00fd05f281e5204830007091d825f400020907048280dbc06e6037501bb80dc41212090b03d1805b4019a079300b9834d41dd6070d06bd8217c19c6087504b780f2c04b201d101978290c008a1241010b80b1c115e08b30464800d4057202af066982aa40f520457088e800640f3900cd83d1805cc1a6a0eeb0386835ec036a096f0462833d4042e020b06028290c03aa079b03d38270c15521271022b81ea41556079c8036c48ec000209090483824141216000701b780dc406ea07a30005834b402da01b501bb81c3410be0d3507758338c12de03cb04be801b40482011103d3817dc138200cd0092815740abe056302ab81ea40f3a01f1010680ba406fe0795019e80e1407a60a75071483e8c1ef9037f813482f14145602d28088c00042476096f000380dd40f46024104848241c120a090b01b780dc41a5a016d00da80ddc06e6070d042f834d41dd60ce3043a80f2c04b201d101058085c044a02c701978270c08ca037f0554830b415620a6b03d481e74008a111d000c832ec02220005093782ef2008b0045064c40dfe000e070d04828217c120e0d3507758338c2476037501bb800041212090b01b780dc40f460d2d00b680cbc03a2025900da80dcc119a1275080740cbe0f46079b0185c23e42429024186968090402ba016903ce81e6c13860ab08036c48ec000209090483824141216000701b780dc406ea07a30005834b402da01b501bb80dcc0e1a085f069a83bac19c6096f01e5825f40f2608c5003d81e9c0bee09c1006680a8c024a037f048f826bc0616032f02c1840340836006d080b80fd407da0ebd05dd40dfe2476000104848241c120a090b000380dbc06e2037503d1834b402da037701b981c3410be0d3507758338c10ea096f053a81e840132079d02028116c1512100d01a781062061707930484848841515007b800381e4c2476000104848241c120a090b01b780dc406ea07a30696805b4036a037701b981c3410be0d3507758338c12de025900e8800f40482017300ae805a403020f7f010380a8c0f3a079b055481e840be2040504e181ea40836058709398099c01ea042f010880894058e02e900c5829ac05a60045006484472007b08c503d181c34120a085f0483834d41dd60ce3043a8082c201e0217025c800c41a16001b07f84002e000e123b01ba81e8c036a037101bb80dcc06de070d04828217c120e0d3507758338c0002096f01e5825f40016003d03cc835ec02e600eb0089840ec052608c9003d81e9c0bee09c1075d8334c1be60c5901e981ea4198a0795017c802de04c2114a803dc001c0f32123b01ba81e8c06ee070d04828217c120e0d3507758338c060610710813400f600160007091d80dd40f46037101b78000412de03cb001e801ec0f4e09c10066802dc0f2a033d01c280f4c17c20a750657838a41d760fa302db80c2c191100cd84e0817dc12de097d06f98164c0dfa06f1068b8331415aa0eaa805bc00042476096f000380dd40f46000b001e801ec0f4e05f70151827041212090704828242c06de037100b6806d406ee03cb04be802dc14ea07a1006681e74180e029908a5841f404c200ad0662837dc07d900cd891d800041212090704828242c000e036f01b880dd40f46016d02028157c019900b7891d800041212090704828242c000e036f01b880dd40f46016d00da825bc123e00cd02ae8157c0ac603a103d481e741d760269005c807c4015a0a0c803dc48ec000209090483824141216000701b780dc406ea07a30005800f402da01b501bb80dcc0e1a085f069a83bac19c6087501e58096400f60795019e8395c070a03d305f081e7414ea0caf071480574204207a1064983e8c0532009901428286c098a107502dc8402c1441007b8003848ec06ea07a300e880964000209090483824141216036f01b88002c007a016d00da80ddc06e6070d042f834d41dd60ce303cb81dbc12de03cb04be802dc0546004901058085c044a029901bf829d40f42026d0143802bc015a0a2b06a881ea4248e0563003d82bd40249007b83648231400f60f5081bfc13141236091f06c580db4031606c3061d40db601d60dcc805bc48ec000209090483824141216000701b780dc406ea07a300b680ddc0bf60057005b80d5e080e07a0801ec001c2476037503d1806d406e2037701b980dbc0e1a0905042f8241c1a6a0eeb06718242c1212000104b7825f40a7604210299814ac01c202b5001e81e9c0bee09c105e982ee4183205dd08c58288404c20e4702c283f64119a100e815ac001c12160909091d8000412de03cb03ca80cf4070a03d306578314c144201c184af80eb2007b07a300e880964036a096f00248452c02fa015d00b480a640f3a079b0108810140abe0eb5082e8112200170007091d80dd40f46037701b981c34120a085f0483834d41dd60ce303c9823140015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3cb019b8459c06e2037701b980dbc0e1a0905042f8241c1a6a0eeb0671825f407620c83020f81e9c1a1603f305d981674042e079b091681ea2054f0007000581e7c2476037101b78242c120a090704848000412fa02a701e3c1e9c0bee09c1071b40e360f2608c503d181c34120a085f0483834d41dd60ce3043a824240132001b03d0800c414ea) (ReplayFast.packedGroup 1 0x153c0dd40f46000b03cf801b40796033708b380ddc06e6038d03ce80fa41a5a02a681f4c000408b60405000381e7c0972123b01ba81e8c00da))))
def a13 : List (Nat × Nat) := [(5,0x16a0a104c823811008703c8154050011), (30,0x3c41d00e006482a0132090044021c10007402e01600aa05001780a0040011), (34,0x16104e01f40b80550100074018005), (54,0x1e20d505402641100870308144050011), (61,0xc905a82b8142099044021c0fa0790348154050011), (91,0x17807c03d410007903401600aa037), (102,0x7883a01c00c105e02a013c09c049024011408003c81c00aa04901780a0040011), (136,0xc905a82bc142099044021c0fa0790348154050011), (224,0x3b81d60be05802bc14c08e), (288,0x39816c0ae054029c10e028), (339,0x7883241820b505702a0142099047022010e08003c80c0050011), (346,0xe907202d415e099047021c06c028), (389,0x38019808003e81e40c20550280134040005), (407,0x3801980a804001f40f205502800a0040005), (427,0x1920c7054021c0ac028), (438,0x7403601920c6044015408a005), (447,0x17e08003f81820bc05c02bc10007f03c81b80bc037), (449,0x10107883a41c00d606803181820a804f023809c028), (452,0x8003fc1f00f1070034019e0c606082f0138099047021c10007903b01a00c2058028013806e020), (454,0xe006482b8150099048023811008704001e40b005002780a0040011), (472,0x3c41d00e006c035419e0c9054022010e07d03c80a0040011), (483,0x3c41d20d506483081820bc054028813c09c04902280f8028)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5014480c8c064a079d065d8085c08f10289819b8001c00020d2d029d848ec06ea07a301bb80dcc06de090503c983e24003a08c5065d83414042e028903cd8082c07e604e5015340b6e001609190003848ec06ea07a301bb80dcc0e1a0905042f8241c1a6a0eeb0671821d40002096f00da8012404b201d103ca8082c042e02c70803822bc116608c90462834c41d76027d81e981e4a007f000102108001c1a5a053b00058245c2476037503d180ddc0e1a0905042f8241c1a6a0eeb0671825bc0796017d00b98057402d2006d03ce81e6c0f3e0eb500da8096403a207a9002a81e8409660bc706c5803d403160225014b8084422960285028581e541f460c228005c001c2476037503d180dc406e6036f04828241c0002096f01e5825f40016079f019b8459c00da003f020e809f408f602db03d3817dc13820aa906308379a05b7000b091d80f2c000e037503d181e7c066e11670000801b4007e047b04be8241c120a036f01b88107404fa0d35077581c340f320d7b01bb80dcc10be0ce3043a825bc204e09c3021f81e4c091e079d024881ea403e2020d010b80b1c05d20d0b065d822bc116608c9000c80b6c074e057702b180fb406fe128081d3c1e4c092207a904b7825f40b1203e502fb80e9c12c60b190265c0abc056e01db088e40b6e2476037504be80004120e0905000380dbc06e207a303cf810740796033708b380ddc12de048f03ce8270c092207a900f8808340e1a085f069a83bac19c6090b04848161c1552056302a88155c1aba02db03d083acc0956121b001d82e6a0957079f00e48139403b61228816dc0ba4044207a900f881e6401ee0267008d80b6c10d2111d00ed82e6a0923096f063f4123e1386055f0519411ee2476097d00008241c120a000701b780dc406ea07a303cf810740f3208cd011680e1a087f0001000381c34120a085f0483834d41dd60ce3091d80ddc007e079901ba8409c1386097d01b780dc40f46000b03cf8107404fa0d7b003680f2c066e116701b9821d41216090904b7823141a16038709208085c045a01c902728076c041a041f03ce80264155601f303d081ea41a7205f1044281624129a055302a6835742431041f80008270c000e079f019b848ec06ea07a301b880dbc1216090504838242412de0457063d8161c0f52054f02aa807ac03ee0d5d091541076060602f903d38106e176607a8813ec001c00020d2d001f81e642476037503d18002c0f3e006d01e580cdc22ce037101bb80dbc0e1a0905042f8241c1a6a0eeb0671825f4070e08b304668231404fa03ad03cd8409c1a4a03fb83d3813a40bee038584e08317a04fb0007091d825f40002000b01e580dd40f46079f019b8459c00da003f069680e1c119208c503c980ebc0f5209050483834d41dd6070d03cc835ec06ee037307f581e84067e0eb300f880834042e0221014c80ba41976011500a1803f41512038503ca802bc04d2037f02a3809f2075f05f106a840eb61386079304828241c12de079d02af8115c0b0a03e501d38296c12ba044905fe80e0a070f090504838001c1a6a0eeb038681e641af6079f091d80dd40f46037701b98217c19c6000104be8342c048a021701448047c0f36020d0105836c40226011504e18139401e20cb701c3806840f4d0387800381e6c09ca09050483834d41dd6070d03cc835ec066e123b01ba81e8c06e2037701b78076c054e079d07f5807d403e600fd03d0834e4067e04af044284014129902a780008001c0f3609c3091d80dc406de0905048380f2c12fa045705268275412ce0423058c825342296028503ca83e8c067a025d81d780f340791003f80038002c0f3e123b01ba81e8c06e2036f048582414120e09090000825bc12fa03e9015380974007e07a702fb827040b3a0c37071382ee41bee094d050e825ec0b920a2104d18043e070e03ac801fc09742476000104848241c120a090b000380dbc06e2037503d180fa40016079f025c801b40796033708b380ddc06e6070d042f834d41dd60ce3043a80ec40f3a003f023281e6c11f20d0100eb845dc24ee02170111830bc115e03fb0434821941eda0b9b065d8124c092e001904c48482a007f00070000848ec06ea0377000581e7c0972025d01d881e741212090704828242c06de037103d180fa4054e006d019b80dcc0e1a085f069a83bac19c60875047e825bc0796097d021f811e4042e0223014c8106c13860c5101f980ad4045a0d7b00878342c083e058302c3822b4123a091f020580f940aa20b8f06d580eac1aba003f06054106e0f46070d04828217c120e0d3507758338c10ea079b0813831c4078f03fb057c40ad62476000104848241c120a090b000380dbc06e2037503d180fa40972006d019b80ddc06e6070d042f834d41dd60ce304b780f2c13860c5101f98342c083e08cd048e8102c080e05830616836ac0f4203e502fd81ea404ce128507be81e5204bb0007000581e7c2476037101b78242c120a090704848000412fa03c700038002c0f3e0337091d80f2c06ea07a308b38000400da04b904848241c120a090b01b780dc407d202a702108106c0a6602b50696814ec06ee037303868217c1a6a0eeb0671821d4087e0479011180a642296125d012e831a412c6047b03cd8409c18e203fb02498125c083a09d304c48247c1442048186fb8286a08f7090b0484825bc07e60493024b8134413a60df70817411e62476000104848241c120a090b000380dbc06e2037503d180fa4097203cb019b8459c06ee096f04be808341a020c0700f881e6c0f4207a901f98101c1d6605f101ee810740d5a03ec821fc1e8c22ce070d04828217c120e0d3507758338c10ea08c5004c8006c0f420031020383acc042e06970680831340f35041b8003848ec06ea07a301b880ddc06e6036f03868241410be0907069a83bac19c6000104b781e74080a055f022481134131e0df704a682574075a03a7048d823141b560699000284154041903e984b7803840842016c8153c001c0f2608c5000080a9c2475) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x907069a83bac19c6090b04848000412de097d001f81e9c0bee09c105e982ee4183205dd02ec81e7c179e02610723806d40512100f0466823141a9602a782a881e4a0513015d07ec8153c0f39003f800081084000e0d2d029d8002c122e123b01ba81e8c06ee037303868241410be0907069a83bac19c603cb001f80b6c0f3e0337025c8459c1b56) (ReplayFast.packedGroup 1 0x15e0546006d03ce81e6c0f42079f0247801ec00ad003f8003848ec06ea07a301b880ddc06e6036f03868241410be))))
def a14 : List (Nat × Nat) := [(5,0xb5050826411c08804381e4050011), (31,0x3a41920b5050826411008704001e4050011), (43,0x7c03c41d00e006b03241820b505802a0142099044021c0fa07903801840a204e02600a0040011), (135,0x77039c17c0b005782a811c087), (302,0x7b03041760b805b82d412c036), (318,0x1820bf05b82a005c028), (339,0x1e20ef07582a005c028), (346,0x17808803a01aa0d0066832416a0af050826411008703c81a0050011), (450,0x8003f41e20dc06a82f016a07c), (451,0x1900b5050826410e08003c81a00b005402800c0050011), (470,0x3c41d20e006683041500a104f027011c087038013805c028), (471,0x3fc1e20c105e02bc132040), (483,0x7403601aa0d0064821c090045), (500,0x3c41920c206082d41500a204f027012408a04081e40c2028), (509,0xf106a83041780b505401f00ba028), (525,0x7e83c41aa0bc054027813809204501f80f8028), (526,0x7883541780a804f027012408a04081e40c2028), (527,0x1d00dc067833416a0a104c821c0e005f02d015005001c), (572,0x5801aa0d006482d415e0a104c822010e07d03c814009e028), (573,0x6402d414209904381e40e205802a0140050011), (576,0xee06d030415e0a604e023810e02e), (583,0x3c41d00cf06682c015e070), (584,0x3fc1e20ec074030415e070), (597,0x7a035c19a0a804f027013209404902280fa06102e815005001e), (613,0xbe03f015008003f81f40e806c03080f005001e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ef0278400e612de03eb00568237401ba0039015f800ec157206ff0554400ee118208f502c1400e612de053b0696804ea003f0905048380f2c067a03cd08ab82532000b000b000382414120e123b0000825bc0796097d000281e9c0bee09c101f88007c0f3e0e4505dc81674186e033b04ba8282c0ba9001f8003848ec001603cb04be8000412de000503d3817dc07e20d1f01f582324138207a306a6800ec0072070d04828217c120e0d3507758338c10ea01b50092802bc042e021f00c081e6c202e121505fb8160c117a0031022d803740f3a00ad000f84a0407190181801c800ec000a000703d180004247603cb03d3835340016097d04b7817dc07d603f103868241410be0907069a83bac19c609c10092802bc05d2021700da8242c12120465095c82aa40d0e126500ea8175424d6059b02c782884030100af800381e8c036a000103d382704247605f704b7825f4041a020b0602807540f3605d902328179c155207a90376849ca000b003b001c8001c0f46000b03868241410be0907069a83bac19c608750000848ec079602b103cf80cdc1c8a0d6f025c8459c0682033f019e801c4000a03b103d081e540f3a026d00578301c03d2021901118089c034a0061007b821a4157e0c7103cd40ac60072000703d18002c2476000104b780f2c03a20259015884b2c00ca006b06a1801c40f52111d068d80ad614d607a10163807ac1a9102b1812c8001c0f4601d100da800ec0072000b03868241410be0907069a83bac19c60001091d80f2c12fa032f01058270c08ca02c70036817dc016e101d06b781afc18a100b78457822cc1a61006d84b780fac0b0606ff0808400ee0072000703d18002c12160909091d8000412de03cb04be814ec1a5a04210299814ac007607a706a6817dc138203eb003681e7c24c20e4506b782ee40f36033f005a82fec0f420c2103d4401b6247603cb04be8000412de000703d3817dc07e203eb03d1835341216090900da801b4042e02990174802dc0f52018101e981e54048300ad04fc40606000e123b01e5825f40002096f02fb80fc41a3e03eb0464827041a9a070d04828217c120e0d3507758338c0f26017d03d08346c000a067b067a405f60f2607a900f58099c05a60d2102178352a016f07a704b7825f41d521175005b81e5200db123b01e5825f40002096f000381e9c0bee03eb04e081e8c1216090901068082c03aa0ffb074c81adc0f520d1b08b5400ee000204210003834b40a76003903d18002c0e1a0905042f8241c1a6a0eeb0671848ec0796097d003681e7c066e0e4506b78459c123a091701a080cfc067a033b0038800140f4207950942802bc04da0299014580184041a020b06808301c007601eb00ee81e6c0f3a038303d4840540711006d8003800041a5a053b03d18002c2476096f01e58074404b2006d09658019400d60d43003881ea4223a0d1b0784829aa00db0259000381e8c03a201b50000810841a5a053b001c8002c0e1a0905042f8241c1a6a0eeb0671848ec0796097d0197801240f2a033d072284074119208c505d781e4a0073000703d18002c2476000104b780f2c12fa017d00b98057402d20181001c801b40f3a079b03cf8270c1d6a01b503d480904040e0aa902c38123c24e607a103d3832340f26026700e882f8c052f02d30108c0ba40421024180008001c0f46016903cd8270c02ba079d02028060402fa000b048582414120e0909091d825bc0796097d0696814ac052e07a702fb84064257203f106a5817740abe0bd301ea8090421b902978003848ec0002096f03d1805f402ba079d00b481e6c1d6a07a9003681e7c036a017308b4800e40302000b03868241410be0907069a83bac19c60875047e80f2c03a20259002a81e8409660d1b019f82f1c1b160005007a8067c1b6e018b005a80894052e02c505ca82a1404220285045c817dc059a02b08005c001c0e1a0905042f8241c1a6a0eeb06718242c1212123b0000825bc0796097d01b780dcc06ea037701b881e8c00160603018780be401c2016d01f48107407da07a900c0834b40f32079f01ee83e84003b08c503c94002e00160007091d80dd40f46037101bb80dcc06de070d04828217c120e0d3507758338c10ea090b04848000412fa001d03cc835ec02e601bf002b800bc00f602170696808b4041a020b06d880a240f3e03fb0003848ec06ea07a301bb80dcc06de070d04828217c120e0d3507758338c0002102700ee8076c1386041f03ce83e2403e202a3824881ea2051307a304b7825f403a200cd00ea81e9c0f2605f704e0816240baa05570088c166c1775007b8003848ec06ea07a303cc806fc02e6037701b981c34120a085f0483834d41dd60ce3081d80e1a00af000703d181c34120a085f0483834d41dd60ce3043a800042476097d0464823140f260323019280ebc0f3a003503d4800fe03e20a58800ec002c122e0007091d80dd40f46037101bb80dcc06de070d04828217c120e0d3507758338c10ea000104b780f2c12fa003f002b81e9c0bee09c10151800740f3e1261019b812e417660bb902ce830dc0f36116706d581ea4129a122d0002825d4042e03ed0464800ba003b096f03d181e9c0bee02a304e081c34120a085f0483834d41dd60ce3043a8242c121201b50092800740646032502ae80e940f3a07a901f6807c411920e6101064007612de07a702fb82704024a07a300da80a8c10ea079307c480074118a045b02aa8111400620aa9010b8405c04160c0502758275407ea0bba802bc00fc001609170003848ec06ea07a301bb80dcc06de070d04828217c120e0d3507758338c10ea000101e58015c00f6079f019b812e422ce0dab01d8800140f3a0f89000f800d4042e0d01023c811940f35007b801f8015c00160007091d80dd40f46037701b981c34120a085f0483834d41dd60ce30000806d404b201d10197800f40416046503c98085c044a0299019280444197602b505de4015e000e123b01ba81e8c06ee000104b7805f402ba016908308081c00ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x60101f582324000e0a91068f811b41216090504838242424fe00af035a832fc03a20e05001c81e52015f00070002849fc0016123b01e5825f40002096f030080fac11920a91068f811b4097e0907069a83bac0e1a090b047e824141212051f04f48147412a201e5000f81e540072006f072e840e41c7e0e01019981e8418b6026d089081e6c2302) (ReplayFast.packedGroup 1 0x2be123a033f019e83a1c0d5a00b5058e82ed40f4207950148834b41b0900398005848ec0796097d0000825bc000a))))
def a15 : List (Nat × Nat) := [(2,0x1c00c905a826411008704001e4050011), (5,0x5a828413208804381e4050011), (14,0xae05400c4050011), (15,0x3741b40d806082fc16e0b504f0264110087), (28,0x32416a099044021c10007d03c8154050011), (29,0x4001e20e806802c00fa06d), (31,0x11107002000fe06102c014009e020), (43,0x1c00b504c824011e08704001600a00310140080022008), (54,0x4001e20ec07403801a00c105e02e014007d03c81840aa011), (61,0x32016a0a104c821c10007903400c0050011), (87,0x8003c41c20d506803241820bc05c02d41600a8050026412e08804382000f204101e00a0032011), (91,0xbe03f015008003a0170062028), (136,0x8003f41ea0ef07603981b80c205e02d414407c), (190,0x5f82000fe07883b01920b005702a0100079030815c07c028), (264,0xbf838010006102f01700b0020), (288,0x17807c02000fe0790340160082037), (324,0x1e20e807003081820b5054028813c09c049024011408003c81c00ba05502480a0040011), (331,0x7f038010007f03b01b80c205e02e016007c020), (337,0xf107603a01820af05401f80e0028), (346,0x3f01c00d605402000fe07d03d01e40e806102e01540a0028)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6900318035c15220d1f03868217c1a6a0eeb06718270c207e04bd03d48099c223a11110260840341afa11230176805dc05b20c8d02c2401b60016123b01e5825f40002096f001c8180407d608dd04648001c15220d1f000281e640e1a0905042f8241c1a6a0eeb0671801b408ea0467023b83fd41a16079f006f8012c01b9006d8005848ec0796097d0000825bc0072060101f5823741192090504838001c1a6a0eeb0386800140f320d7b003681e7c096e0e3f0025814740cf60b1d026b8037c1ad6079a8036c002c247603cb04be8000412de0039030080fac11920007000281e640e1a0905042f8241c1a6a0eeb0671821d401d6006d07fa81a2c2005006d8003800140f32070d04828217c120e0d3507758338c01d60039093f8002c247603cb04be8000412de060101f58232415220d1f06bd821d411fa09c300368079409ae04dd07ce80ce400820f43070f80cf4201a013b03ca401b6000e123b001c800040c02096f000580f2c12fa0a91081f812f40f5209c3000281e640e1a0905042f8241c1a6a0eeb0671803ac24fe025901f5823241a3e0d7b04f9814740a42100d0258804ec0f420795013383c1c040203cd01498312c1ba60d89008b804d40f39003984828241c000e0d35077581c34000a079906bd8002c10be0ce3043a848ec0002096f01e5825f40f46019b00df800e40f4e05f704e080fac0522079f0075801b40f3601cf07ae81a242045006d891d8000411fa090b000381c34120a085f0483834d41dd60ce30005800140f320d7b04be80f2c0f46019b001c81e9c1a9a096f02fb80fac037e029103cf801b4119203f100b98242425720469022b8342c1f42079d010b834b4045a0c49010680a2403e203e103d440a46247603cb04be8000412de000703d3817dc07d608c901f881e8c1a9a09c100b982414120e0d35077581c341af6085f0671821d4066e0c6105dc81674186e079b04ba81754245e04e7010582534042e033b06b0819ec06d5006d846481e9c0f46079904b7801b40f36101700e783d7415520683082f401b60f4e09c102fb81e640f4601bf00b9825bc12fa0c6100368417c203a02790806401b60f4e09c102fb825f418c2079903d1806fc12de01d5092281754201a059b053183f5a0073123b04be80f2c0002000b000381e8c033609050483834d41dd6070d000281e641af6085f0671821d412de006d03cf800e407d603f1065f8232411ba0d1f08138012c01ba00df070d83584044f002702354012e016a00ad063e81e5200730007091d80f2c0016006d03cf80cdc024a07a1000281e640f4601bf00b9825f40002019b04b7817c40f52026700f5800e4009600750032801ac00e203ef088e836b41a3e0341016b80ba405ce021500d28075c01ee0f848025c00e4000e07a30000848ec0be207a901e58002c00da079f019b804940f4201eb0133800140f3201bf00b9825f40336070d04828217c120e0d3507758338c204e020d02348115c042e0227068581e74119208c5007b81e4c034a0baf01a081e540096036a801cc001c0f460001091d817c40f5203cb0005801b40f3e0337009281e8403d60267000281e64037e017304be8066c120a090704b7800e400ea00650035801c407de111d06d6831f41a3e091d048b80d04067602d7017480b9c042a01a500e48075c03ba00f7069c81e6c202a079d04428253407c602198211806060abe044c801cc001c0f460001091d817c40f5203cb0005801b40f3e0337009281e8403d6026702fd800140f3201bf00b9825f4033609050483834d41dd6070d06bd8217c19c6087504b78409c041a09c3010b80a6405d20181010c80a441a3e03ef0464800e20523000104e18001c0f5207a300b9848ec12de02d307bd832340f3a05870699823342481021983d4806fc0336096f00e48076c04320ff309334086605a602d7064680aa40b0e022d0142406062476097d01e5800040016000703d18066c000a079900b9806fc0be207a9003681e7c066e012503d0807ac041a0299010b81c34120a085f0483834d41dd60ce30813817ec1af6087504b7834b40ae20f0707f5849740f3a096704b18256c1a660e1502a18015c118a09ad061a40496067e0eb88036c001c000a079903d1805cc2476097d01e5800040016019b03868241410be0907069a83bac19c6096f00e88007c1a5a012501f5832fc1192032f09208270c08d2006c8092c001c0f4601d1012c800140f3201bf00b9848ec12fa03cb00008002c0336070d04828217c120e0d3507758338c0bee018101978082c024a02c70234802dc24810181800380004247605f103d4817dc0f4601d1012c800140f3201bf00b9825f40796000b00cd81c34120a085f0483834d41dd60ce30032801ac00e2111d053580b1c058a0d4900f581e84067e0d41004d40496000e07a300e880964000a079900df805cc2476097d01e5800040016019b04828241c1a6a0eeb0386835ec10be0ce3043a825bc065e020b010b80b1c016e0039880d84902003f000703d18074404b2079900b981c34120a085f0483834d41dd60ce3091d8000412de03cb082f836242596006500358350c058212788002c002c000e090b0484848ec0002096f01e5825f4000a0603072a8066c07d607a703d180c3405f609c1023682aa419ce0d4b074a81ea2000b000b0003848ec0002096f01e5825f4000a0601025f811b407d6003903d382704003e0583037681adc0832091d070b4007e000e0001089581e7c0f4e123b01e5825f412de060101f5811b4097e0907069a83bac0e1a090b047e8241412120533000f81bdc0d6a06eb086a8385c2302079a800fc001c00020d2d029d848ec0796070d04828217c120e0d3507758338c097e112b03cf802bc24fe07a704e0825f412de060101f5811b41522090b04848147c13d2051d055b8254409c604e103cd8007c17a600f303ca81774015a026108df402be0672004101b2400e60016123b01e5825f40002096f00028180407d6046d0003823740072079f0846802bc1add) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x45d0233811dc0f3a079b007b82b5c22f501358003800140f32070d04828217c120e0d3507758338c0072000b091d80f2c12fa000104b78180407d6006d0037838fc0f3e00eb0464821d4026a1003088b81c042025013580038241c001609050485848ec079600390484825f40002096f030080fac00da006f070081e841c7e079f000281e64217a) (ReplayFast.packedGroup 0 0x6d84858242400da006f071f83804217a079f03d0803ac026a))))
def a16 : List (Nat × Nat) := [(2,0x6482d413208804381e4050011), (15,0x70032016a09904382000fa0790340154050011), (28,0x7002d413208804381e4050011), (37,0x3541820a8050026411008703c8104072028), (54,0x3c41c20c805c02d41500a004c824811408804382000fa07903001240820280088030010005), (87,0xd805c02d4140099044015402a005), (146,0x6b83541700a004c8250110087), (192,0x78834019e0ca06302bc11c04e), (268,0xf106d834019e0cd06302bc11c04e), (275,0x7883341820a0048822002200f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x79305d780ea40f2a08a104b182e8c163200950140401b6000a0ef1000680c54000e070d04828217c120e0d3507758338c10ea0173091d8000412de12cb018181ea404ce00650035844741a3e01eb016b80b74006602ed017280b8c12fa0cbd019b8270c037e090b04848283c0796006d0696808b40b0e0c8d004681e7401ee001b008d805240f2600f106fb8024e085609d48046c235c110a02ed016f8123c0a9e055503c983574113a008105d18024c0f2a03b306348285c011a02808049c024c01120c690140401b6000e123b0000825bc259607a90181800141de201bf04828242c120e0909050781c3410be0d3507758338c1f960f0700788497412ce0f108012c001c247603cb04be8000412de003903d18002c00ea03ef068f84b2c0f5200650035844741a860303000283bc4037e0173048982454121e000d04828242c120e0909050780c540e1a085f069a83bac19c6087503cb81dbc04b200eb000f807441a5a022d0114829ac058e02ef015e80b0405760d49008d800cc03ce01eb00f8807e4020a0d3903ce8335c0212010b02b08123c004a02d9044e809a4208a00808005c00e4000e07a30181800141de201bf00b982444122a090f018a81c34120a085f0483834d41dd60ce3091d8000412de03cb04be8002c0f3e00d901f580fc4119208dd068f8342c01be006d006e83aa4193500d9891d825f4000e03cb000081c34120a085f0483834d41dd60ce3000283bc4062a0039000581e7c197a033703d180c0c037e017304888244c122a090f00068242c12120a0f04b7817dc0be207a900368342c197608af045982324118a03ef03c98347c07a60df703ca809a401b20577022b80ea40f3a096300f8800641632020d01638132a01b307a904e181e8c01b201f101068088405d202d307bd8050c022900d9810c81e7200db07a903d180c0c2476000104b780f2c12fa0217016e80834041601eb00f8807e403ee01db03d081e74223a04af022b811240abe0561025481e4c04d6004585f180b62001707a30181805cc12de0a4300058085c0bee0d0b046480faa0073000104e18001c0f460303000283bc4037e0173048882454001a090504858241c12120a0f018a81c3410be0d3507758338c2476096f01e5825f406de037701b880d840072004503cf811ec00da045703ce80364042e022101748342c197608c9046280fb40f260d1f01e980ebc0f2a07a90134807c405a60c8d00a181624022b0d2d008a403660f46030301068082c1b620c0700fa807cc03b610050905401b6000a0ef1000381e8c02e601bf04828242c120e09090507811ec0f3e0355091d80dc406ee036f00008270c121e000d04b780f2c12fa030d02c18339c0b0a007b04648231407da079301d6837dc0aa20feb02688357424c50045801c848ec06e2037701b7800041386000703d180c0c000a0ef100b980034120a090b048382424141e031503868217c1a6a0eeb0671821d412de097d012c8007c03a20a430696808b4061a0217016380114019a04570685832ec0f26079d0457822cc00320491089880ae20073000501b080d542476037101bb80dbc000e07a3018183bc4037e017304898243c001a090504858241c12120a0f018a81c3410be0d3507758338c0002096f01f2817dc0be207a9000581e7c007208c503c98286c0756055102ab8157c12ba0d5d03ce8253403e204d10106848640926022103d0803c41bd10039800283bc4000e07a300b9806fc120a090b048382424141e070d042f834d41dd60ce3018a848ec06ee000102fb8002c08f605f103d480c0c070e0d0b06968085c041a020b06d8807c403ba01db020f81e72001707a30181805cc04b201d105218085c058e00b7068540016000e08fd04828241c2476000104b780f2c12fa000b000281e6400720601054880fac1192006d072a8066c250600db006c80bec0f4e112b0162808040f52079f023a83aa407c203d1088c81e5413e2117e8036c002c247603cb04be8000412de0039030080fac15220007003681e9c052202cd016dc01d4058902cd80038241c001609050485848ec079600390484825f40002096f030080fac0522006f070081e8401ae000503cc81c3410be0d3507758338c00da112b03cf803ac24fe07a704e08232415220d7b043a81e6c02ca02cd023a811740f3a00f7008d80a4c023e0033000d81e4c1cd203db01e781ea413e2026706ee8318c0ba902cd8003800140f32079b00b28241c001609050485848ec079600390484825f40002096f030080fac0522006f070081e8401ae006d089581e7c0f4e09c1054881c3410be0d3507758338c059a04e302708133c18b607a9013380c3422460689016d40c361a5a0afe816dc0594120a085f06718241c224610d1019d8371a059b0001089581e7c24fe07a704e0848ec0c02079904b7825f41bba05d508068098424f902c584828241c207e02bf87e682a94056309510154c264417e502918003800140f32070d04828217c120e0d3507758338c000200390036844ac0f3e00eb093f8002c247603cb04be825bc0c0203eb046482a441a3e0d7b043a8242c11fa0909009a81e6c02ca0201023a811741ad6079d006f8047c023600f703d0812c41c0200af005a838ac172d020180008001c0072112b000281e640e1a0905042f8241c1a6a0eeb067181e7c01d6090b047e8002c247603cb04be825bc0c0203eb0464804d40806079b093f81e9c13820d7b043a82424040204e307fe83ffc05220687034482aa419ce100d02a140a460f3607990386825bc1b320245047b834b41551020184e0823240c02096f04be837740baa100d02cd83a5c0d0e0ffa809ac001c0f3208fd00008443c22f9006d8005848ec0796097d0000825bc0072060101f582324000e000503cc81c34120a085f0483834d41dd60ce3003681bdc0d6a01bf0705832fc1c7e079f024d83fd41a5a09da8036c002c247603cb04be8000412de0039030080fac120a09070003834d41dd6070d000281e641af6085f0671821d400d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x123b01e5825f40002096f001c81e8c0016007501f78347c259607a90032801ac223a0ac30038832fc060600050778806fc02e6091104898243c001a031503868241410be0907069a83bac19c60875001281e7c066e0d4103d08099c03d602d7017480b7405ce02ed010a800cc039201d700ee834e4110a08d70036815dc08ae079d007b8006c034a) (ReplayFast.packedGroup 0 0x7e1216090704848283c003e01d106968486c00db048f03ce40096000e))))
def a17 : List (Nat × Nat) := [(2,0x2d413208804381e4050011), (5,0x1c00cd05a826410e07d03c80a0040011), (15,0x3f01e20e006682d41600af054026411408904382000fe07d03c81c00d806102c01540a003c0140078038011), (18,0x1c00cd05a826410e07d03c80c0050011), (28,0x1c00cd05a828413208703e81e4050011), (34,0x17e07f03041780b8058028010007f03d01d80dc02f), (54,0xf107403341600af05401c009c028), (73,0x3701b60d0066831009804b), (154,0x38419a0c805a826410e07c01800a0040011), (340,0x3ec1be0bf04f027012408a), (344,0x1f60df05f827012408a), (351,0x10007e83c41c20cd05f82f014009c04902280f8060), (354,0x10007e83c41c20cd05f82f016a0a004c821c0f8060), (365,0x4001fa0f1070833417e0bc05a828013208703e0104042011), (390,0x2000f107603401600a803c81a4092028)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x87b04b7831c404b2022300cb8352414a201f103d081ea4067e0d3f07a18034403150005800381c34120a085f0483834d41dd60ce30485823f41212123b0000825bc0796097d043a800141de203150507800341222000b03d3817dc1382001f01ba844ac1c72079f0464801940f360165003d80224011a030d022e81e7400d6051702708133c225a124d019c81e4c20020e908035c001c003e0001091d825bc000a0ef1000581e9c0bee09c1004680c3408ba079d0116834b40b1203cb089581e7c24fe090504858241c12120a0f03868217c1a6a0eeb0671821d401d608fd0006802241ffa0065020183ffc06ea0e39003d8035c01b6007503cd8059412fa0a91068f837740baa006b05dd848340f42055702ac81ea403fe00f707f681e4a011b0089091d8007c06ea0007000581e9c0002096f01e5838e400f600d7006d801bc000a0ef104828242c120e09090507801940f36016503868217c1a6a0eeb0671844ac0f3e00eb093f82444001a08750692822e420c6112d056c812c4224607a10133809b40f520ea903ca402262476001f01ba8001c001607a70000825bc07960e39003d801a400c600d7006d801d4000a0ef104828242c120e09090507801940f36016503868217c1a6a0eeb0671844ac0f3e00eb093f825f415220d1f04e0817dc001a01cb00f0834e41bba05d502ec809840b36058f06ea834b4045a030d02c48117400d60c33051081e740f4207a900ff80a941e39007b800283bc4000e090504858241c12120a0f00058007c00ca079b00b281c3410be0d3507758338c0002112b03cf803ac24fe123b01ba81e9c12de03cb071c8232412fa0a91068f827040bee000d018a821d411fa0d0b012280214023e012d0696808b4061a011b02c4811740f3a00f703d0812c400f605d50035809840d6a01cf088d8434a00f7079b027181384099e12c700958493411560139009b801c600fe07928035c12c406ea096f01e5838e412fa0a9104e0817dc121609050483824240baa052302ec82af40b36058f04a8813e412ea09b502e882884129a06bb01f180ccc1f650065891d80dd4000e07a70000825bc07960e390464825f4152205f7016d804d2003f000100038002c0f4e09c1091d817dc000a0ef10006824141216090704848283c062a070d042f834d41dd60ce304b780f2c12fa07a300b9806fc197e001f03cd8039c008201130122804cc11660c2f06b883dd4245d00418696808b41bce030c800fc48ec0796000100038002c0f4e05f704be825bc0f460cbf000283bc4037e017304e080034120a090b048382424141e031503868217c1a6a0eeb0671821d418c2079f000f8066c07d612b9046483584207602170186808340416045700ea81e7424d6101e800fc001c0002000b03d382704247605f704be831840f3e0005077881e8c02e6090504858241c12120a0f01b780dc4003e016d018780be41a5a07a906a88117a003f123b01b78001c0002000b03d3827040bee097d063081e7c0796096f03d1832fc000a0ef100b980c54008208c9000f8491424790041800280d842476037101b78001c0002000b03d3827040bee097d063081e7c0796096f03d1832fc12220915077880034120a090b048382424141e03ed06f98007c119a08c503c980f3c1bee0d3b0662817640b36058f04c883fec179a0a21022b816240f3a0d2d04d583fac246d001f891d80dc406de03cb00008001c001607a702fb825f412de07a3065f800141de201bf00b9824141216090704848283c062a070d042f834d41dd60ce3003d8342c1fee0d2d010b80a240415000b800282444000e123b0000825bc0796097d00058180406ea03eb00208007c0f3e0337025b844b2003f123b000580dd40796097d0000825bc0c0203eb0020801a400c6000507788001c003e079b00b281c34120a085f0483834d41dd60ce30073823e411ba08c9072a8003410ea08fd012c849fc200601df08bd81bcc032e02c308698425c05720867069c8234c1595004180038007c0f36123b000580dd40796097d0000825bc0c0203eb046e8232415220d1f072a800141de2000d018a83fd41ad6079f006f80cdc096e00dd005a837d2003f123b000580dd40796097d0000825bc0c0203eb04648241412160907048480014141e0ef1000381c3410be0d3507758338c1386046701868007c0dee06df00df832fc0df2049b04ed8339c0a86079f04ad835ca003f0001091d825bc000e000507788002c0c0209c3023380c34207e037501e5825f415220d1f072a80fac001a090504858241c12120a0f03868217c1a6a0eeb0671821d4097a07a9001281e7c04b2127f000f801bc01ae006300348447400820065037f83f340e0206f502c2809ec191a02ed016a4019601d6025901ba823f414d60f9d016580ce415b20b028020c03ac04b2037500e6807941a7209f302908221404f60dd3014981e741b12003980838045a004b04b706454007e2476000b01ba80f2c12fa000104b78180407d6000504888007c066e04b7035880da2003f0007000283bc40002123b04b78002c0c0209c3023380c34062a090504858241c12120a0f03868217c1a6a0eeb067180dd40796097d01f5823241f42015903ce805dc19ce09db0006849fc1d2e00eb05488347c10ea08fd071683fe403ca04dd07ce83ff406720041056c804ec0a86079504ad8269c1b9d000b800283bc4000e070d04828217c120e0d3507758338c10ea123b0000825bc079607a300b9806fc0606000b03cd8409c11f201d700738049c2596006500358350c044602c303d484474042a02b300f3849420017000703d180c0c000a0911091d8000412de03cb04be800e40016007509658019400d60d43003880fbc0f52111d068f80094114608af0459823140f260baf01e781e54003e079f019b832f41a820df703d08221c13fe0d39017782e8c056e008906344007e000e0025046281e4c119a08b30457848ec0002096f03d18002c259607a901e58350c00d600650181800141de201bf00b982414003d) (ReplayFast.packedGroup 2 0x3612160907050a8325c0f3601cf090881e7402a2019b03868217c1a6a0eeb067181e6415ce04730495828641a520321048b80344242e0c1f047b81e84182e0a510174805f20017000703d180004000a090904828242c120e0741050a848ec06e60c9703cd8073c0e1a085f069a83bac19c600f300da848440f3a015104be80f2c0336))
def a18 : List (Nat × Nat) := [(2,0x16a09904381e4050011), (5,0x7002d413208703e81e40aa028), (6,0x2000fd07883b01c00c105e02e016a0b00540288140099048822810e07c03c81840aa04802080f8050010), (18,0x8003841aa0d00668280132060), (28,0x14806401a00b00510278124088008), (32,0x2000f107603801980c805802a01200790348140092028), (56,0x12e05702a00dc03e01800a805000e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x123b01b98325c0f46079b090881e7402a2000503d280034244e08b900e7806cc041603cb04be82bf40bf600650079821ec11fa008d05c781e84067e0f428013c0004000e000503d28002c2476074101b9800340f46090904828242c120e0a15064b81e6c039e070d042f834d41dd60ce3043d848440f3a015104be82bf40796117b01848088c15d20cdb091a400361212090504858241c0e820a1503cc811cc0a7604c505fc4002e000e07a30000848ec000a07a502fd825bc0796097d065f8003415fa03f1005a81e6c001600d903d38270414ee0027007ec0bfc0f52111502f28414a004f0007000281e940f46123b01e5825f40002096f02fd832fc001a0afd005a81e6c001600d903d38164c138201b304828241c1a6a0eeb0386835ec02d201cf042f8338c01e608c9043a8242c1212020b07ae8085c04420223050a81a040cfe0e1b009582edc02360027009c824ac01ef079d006ec1184066100d98184841da00170007005a81e6c000a07a50000848ec12fa000d057e8241c1a6a0eeb03868242c11fa0905048481e641de2000b0239813140cf6068108c083452016b0001091d8001c000a07a502fd80f2c12fa096f000680fc415fa07a3065f81c34120a085f0483834d41dd60ce3048582424138600b506bd805cc036600d7010b837ac0f4e1245053b84ae404161269004d4035e02e608c9043a8342c1c360a150113402d6000e000503d2800042476097d000682bf40bf60799000581a1c19e5000d891d80f2c000e07a304be8000412de000503d2817ec197e0907069a83bac0e1a090501b780dcc06e2000b06bd800340f36007b03d3827040b260df305d883d74013702ff03d4401ee0f3607a30000848ec12fa0e8d083b82324118a02f303c980ebc0f51000d800381e8c247603730005805cc06e2036f01e5825f40002096f000281e940bf60cbf04828241c1386000d03d3829dc248a0df30503823240f5202ff091e400362476037300068001c0f46000b00d9805cc0796097d0000825bc000a07a502fd832fc0e1a0905042f8241c1a6a0eeb0671807440136105f0105801ec1a5a0217016380d841a160e0702e0822bc11661252804dc001c0e1a0905042f8241c1a6a0eeb0671803ac03660173091d80f2c12fa000104b7800140f4a05fb065f80c24060e02f303d4835441d6a079303ce82314205200f7081d81e841a5a0095825a8492200f7000703d180744247603730006800041386070d04828217c120e0d3507758338c001600eb00d9805cc1af603cb04be825bc000a07a502fd832fc20be12410105834b4115e08b3046682324118a0057011080b1c0b06058901f681e4c02360c9f022b80e840b82079d01a7800f601fa0a888006c00041386000703d18002c03660173091d80f2c12fa096f000281e940bf60cbf048582414120e09090507814ec098a0ec102328294c1c0e059502c68166420ce07a703c980744060e003c8005c48ec0796000703d1825f40002096f000281e940bf60cbf03868241410be0907069a83bac19c608750485823f40f320ef108b4814ec098a0ec107268381c0b860c8303d381e7403a2000b03cd8393c01e60407063881e8404460a4a8005c001c0f46000503d2848ec0f3204c50000814ec1c0e07a700e8817ec1d8205990726845a40796097d04b7832fc0e1a0905042f8241c1a6a0eeb06718242c121209c302328294c1a7a08cd018381e84034e100e8002c001c0e1a0905042f8241c1a6a0eeb06718242c11fa0909091d8000412de03cb04be800140e820373050a84844192e079d03cd8002c0c020a9108fe82a0c08ea03eb01908245c12d2092b084681e7c2406127f07a18053c00ca030d0903806541d1207a706e383f8412ea126904f8825340f520991017d83efc0dee12048005c001c0e1a0905042f8241c1a6a0eeb067180004000a0909048581d04142a123b01b98325c0f36087b090881e7412de03cb04be81e8c03360151000581e7c066e1167009281e8403d2000d03cc8039c009607a702fb8270417720c3702ce80fac07e205d509178139c042a1269092680ba4180207928025c054418e201d70635400361212090504858241c142a047307228245c1431000b800381e8c1212090504858241c000a0741050a848ec06e6000104b780f2c12fa000b03d3817dc138203eb0025801cc001a0c8102ce801ae091605d48006c48ec000e000503a080dcc0796097d0000825bc001607a702fb80fac009600d703d1801cc001a006504e082424120a090b048382854192e079b00e781c3410be0d3507758338c01e601b5090881e7402a2019b0035808b400f6009505de8089414a20a2503d0807c417de0a2f03d480ccc241a0bb6804ac001c0f4600010484824141216090703a08285424760373064b81e6c039e070d042f834d41dd60ce30079848440f3a0151043d823f40796008d03d080cfc1e86009b00cb844941729008d85288022601ee0dec803dc167c04f20bb701998331a00d7123b0003800140e82037301e5825f40002096f000581e9c0bee03eb00258035c0f4600730006801941382090904828242c120e0a15064b81e6c039e070d042f834d41dd60ce30079806d40336121103ce801ac10c6007503d082fbc145e033308df8167c176d007580e78054414a20221067f401ae000e07a3000082424120a090b048381d04142a123b01b98325c0f3601cf03868217c1a6a0eeb0671803cc2422079d00a8821ec079601ed071882fbc04420a5103d04012e001a0007091d800140e82037301e5825f40002096f000581e9c0bee03f1068f80fac0f46090904828242c120e0a15064b81e6c039e01b5090881e7402a2019b03868217c1a6a0eeb0671828f4242a021f0112822cc117a00dd00568012c0f2a033d075480f4c013607a903c9809d41941006584848241412160907050a80dcc12de0473035681bb4191e001f820b82fd2001b0007091d800140e82037301e5825f40002096f000581e9c0bee03f1068f80fac138207a30484824140019) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7a30000848ec000a07a502fd81c34120a085f0483834d41dd60ce304858242412de03cb04be8002c0e820373050a8325c15fa03f103cd8073c001a002703d38270414ee00f300398002401fa00b48079c164c1212090504858241c142a0ebf05db80ccc12560c94805ac001c0e1a0905042f8241c1a6a0eeb06718000400160909048581d04142a) (ReplayFast.packedGroup 1 0x5c03c402260221008f832e41a160cbb044882334118a0057025581e4c075a03af05e040026000e))))
def a19 : List (Nat × Nat) := [(2,0xb504c821c0f2028), (4,0x1c00b504c821c0aa028), (5,0x3d01e20e907003341900c506082f016a0a8050827813809904a024812008a04382000fa06803081740b005402801240800280100044010005), (15,0x2000f106c832414009104401c0092010), (30,0x53025811c088043813c092047), (37,0x38019808003e81840bc058027813408800c), (50,0x4001e20c906082e01320910438124082010), (53,0x10007e83d01d80d906a82f00f8055), (58,0x1c00c804001a00c205702a813c09a049), (61,0xe006602d415009904801f40aa0490140080022008), (68,0x16106401600ae0500278124088008), (70,0xe006402000c205c02c015c0aa0500278124088008), (74,0x7f83e41d00d706082e0132078), (77,0x1fc0a80408184082028), (107,0x11007883341840c1051028013209204501840920410100044010005), (108,0x1c00cc03e81840aa04d0248104040011), (110,0x78833c1600a00488238118088), (123,0x1e20b0054028012208e046022009c028)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x114b0588802a4000f008f014780272000b123b0000825bc0796097d04848241c000e000503d2817ec0012037505488130415fa000b03cf80cdc1b820057056c4002e000e007303cd8002c000a07a50000848ec12fa000901ba82bf4098205fb03868241410be0907069a83bac19c6090b047e8242412de03cb001981ad424ae0df5019c800d41c820740801ac0f2c12fa0d7b04648382c197e100106d0400ce000e007303cd8002c000a07a50000848ec12fa000901ba82bf4098205fb048582414120e0909001981d04142a0a83023a83a4c1d3a092b04f481ac40d6e125b02788489424450033800381c34120a085f0483834d41dd60ce3003981e6c10f6000b000281e940002123b04be8002406ea0afd0260825bc07960a9102fd823f412120d7b046480594006a00db0031801a400de00d306fa80ccc0672008503d3827040b260d1702718371c2002093f01ed80cec20b60793081c81e74003603150019402160f3600e7043d81e940bf6097d08bd823e403be013301618348c17320c9f044d817040b8a03b9029d834b412e203c104e780edc14de06d303d080acc0b521130801ac001c00e6079b000580594000a07a50000848ec12fa000901ba82bf4119209050483834d41dd6070d06bd8217c19c6087b0260825bc07960a9102fd8025c0f4e09c102c98345c09c60e07053b8331409c2111504ba849341b8e07a9082d81e4c12a203d503ce8147c0f2a001b023a800d41b320085005ac22ac163d00978003800140f4a0001091d825f400120375057e8232400e6079b0005813040bf6090b04828241c121203cb07fa8077c142a067b034081a2c08ea0e9d01b2827a4066604f08039c001c000a07a50000848ec12fa000901ba82bf40bf60467003981e7c066e0025035a82b6200e70007000281e940002123b04be8002406ea0afd093d82324001605fb03868241410be0907069a83bac19c6096f01e5801cc0dee06eb065f806cc13b60d2d024d401ce0016000703868241410be0907069a83bac19c600eb091d8002424f60d7b043a800140f4a000104be80dd415fa110f046e8119c207e09c30260825bc07960a9102fd823f4097a0fdd052f8147413d207a904a880794249a094d017a81e4c110a03cd03ca801cc00c600690037834e4223a0df500fe80ce422520b29003ec323400f900738003848ec0002096f000480dd40796097d054882414000a07a502fd8130414be09510483840fc08ce09e904a680f340f2a0971092681e4c221e051d00f2812f40f520025000581c3410be0d3507758338c01d6127b005582bf411920d7b043a8242c11fa090900398025c005d00ab81ba8242c120a0907048482854249d0097817a8237411fa00df015d8367419d200ab06fa80ce4172e08b9044d841a200e7110f03d480bd414be08c9046e8119c1386016500bb8056413b60ad502c28339c0f3a0e2d02b08153c230605010221828b40f42043d06488259c05c20ce901dc4002e000e000503d2800042476097d000480dd415fa05fb03868241410be0907069a83bac19c6090b047e8242412de03cb03cc83bc408da053b06ef8343417520ec1048e8102c0f3e059502c68385c01ea0401064981adc14a500098000848ec000e000503d2817ec120e090904b780f2c12fa000903cf80cdc09760dc1000582bf407e20df5002bc1a7c1ca20f1504b881a6c1c5d000b8003800140f4a0001091d817ec0012079f0726814ec0f3204bb06e0814a40a620597019b81e8c0e1a0905042f8241c1a6a0eeb06718242c11fa090904b780f2c12fa036f01b980ddc06e20741043a8002c0f36111300738124c092e01d904c48273409e6094d06498487c20da08c9046280fb418b207928005c001c000a07a50000848ec0bf6000903cf839340a76079903d180dcc0e82017304828241c1a6a0eeb0386835ec06ee04bb06e08165c12de03cb04be8003400160309018380bcc0f520d51075a848c40b52079303ce81e84118a0cf500f480066042e0cb88006c3b0c0f4d000b8003800140f4a0001091d817ec0012079f0726814ec0f3207a301b981d0402e60377025d8165c0e1a0905042f8241c1a6a0eeb067180f2c001608c906858085c001a123f01058083c121e09150488806b4246207a106e481ea403e200728006c001c0e1a0905042f8241c1a6a0eeb0671800140f4a0001091d817ec0012079f0726814ec0f3207a301b981d0402e603770005823241a16011f006f80b7407ce0d7b01b880dbc09760dc10294814c41a5a0597019b8242c121203cb00ee832dc093200f104e68044c14de107308b6848c4040607a103ca8243c122a07a90255816ac01720d9d003980064173a0be9004b8288c0f25000b8003800140f4a0001091d817ec0012079f0726814ec0f3207a301b981d0402e6037101bb812ec1b820d2d02cb80cdc1216090904b780f2c12fa03ed068f80034121e0915048982444001600570839806b42462079503d0837240f5202730620801cc03e2020f017480b4c17e20c8d071d81e4a00e7079d022b841aa00af079903d181d0402e609050483834d41dd6070d06bd81e7c10be0ce301058085c04420d0b00898231401e207930013c124c09a20df68005c0034122a090f0003848ec0002096f04be800140f4a05fb01e580fb41a3e000903cf839340a76079903d180dcc0e82017304828241c1a6a0eeb0386835ec06e20377025d837040b2e033700ee8002c0932107300d6848c40406079503d081ea404e612190250831640f2608c5067a80b7417e202d303ce8323419ad000d891d8000412de097d0003800140f4a05fb01e580fb40012079f0726814ec0f3207a301b981d0402e609050483834d41dd6070d06bd80dc406ee0d2d025d8165c066e085f0671845b40016123f010582314044207930089837dc01e204d102494002e000e000503d280004247605fb000481e7c1c9a053b03cc81e8c06e6074100b982414120e0d35077581c341af6037101bb80dbc1a5a0597019b8217c19c6097d00ee8002c196d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd5b04ae825dc19ba07af053f8271c00df08c5003440056206a092d042e81d2c0ef207db03ec82db40eee071903b183304129a0eeb07b48338c002a03990194401a611420779040081d8c0fb6103507c980e74006a114b05888018e0182005781468020a006b03c908e8400ce0166000b80218067a001307fb040083604151a034303e2809a4063a) (ReplayFast.packedGroup 0 0x1ce12b210350496825ac0a5a074b03bc81f6c1eb2015d03fb8005412f6))))
def a20 : List (Nat × Nat) := [(2,0x5a826410e028), (3,0x2f20b605a81d807003701a809802c015), (4,0x1f00d806a032016a0a9053826411008504001fc0e806802e01600ac055024011006a018), (5,0xf806a02000fa07903401840b005502200e006a019), (6,0x8003e41aa0cd05e02a00f8028), (10,0x7703b01a00cd06402e81560a704f027012008a04301840a2048), (12,0x8883800fa06102f01600a0020), (19,0x7a03601aa0cd062030417e0af04e025010e054), (25,0x7c035010007d03c81a00c205802a811006a019), (26,0xf6073030817c0b805902b81520a70510278138096049022810c036), (43,0xbc82b807c03001780a804c00e), (49,0x17905701fc06e03001780a804c00e), (52,0x7c03d81cc0c805f02e01640ab054829c13c09c04b022810c08003f81d00d005802400c005e011), (55,0x3e01ec0e606402f81700b205582a414e09e04e025811408604001fc0e806802c012005e011), (57,0x1f00f107703b01d20d006683201820be05e02e016a0b0054829c13c09c04b025012008604001fc0e806803081600a2048), (62,0x8003c41d80d005801fc0de02f), (85,0xf907083341820b504c824410e011), (90,0x12e05701fc0da04f01b80c005e00e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ad041e8096400fe0305017880fb41082039701eb803c61fa207b8803fc48ec0002096f04e1825f412b20005079b824b412d608a1039583d6410ba0767071083bac19c6078703f382984207a083d078f80f2c072a0335065380024000e0f4700788003c02f601590075816141036084102b0832cc136e039b04ec829f40f7208c9005d80eec0022007f0079c02c4051a10c48078c00240002078703b3825642476096f04be8270c1eb207e70530840f4107a01b7065381cac000a0f37071083bac1af6085d067183c7c06ee037307a384574219e011f08a5832ec0f9e001105ed81ee201d7096f0007805641d6a081a8004c001c12b2123b0000825bc12fa09c307ac80dc406de0f47000280f2c1de2103503ed81d8c193a07790496825ac00120803006f834ec01cf097b04b08306419b900df8296817542316058f006ac287419b900c984ac825bc12fa09c307ac849c41d420d3b02c78013612c20cdc8004c00041e8e0005081a83bc4066a0959049682fac07fe07fd0753840f410020f45091d825bc1386097d04b583f7c07960c9d029a83c7c072a037303a58001c06e2037701b780c0c00120805002682f6c073607c507ec80122009b07fd00e8820040606074b03ec81ddc0e3207af046283e4c009a020b00248085c04360299016381f140062028501c0822fc116e08bb043b809941a120ba5015c8023e01920ed28026c1ebc118a08010181822840ef2095904b7825f41eb2015d07ec81fdc0ac20cb304db8276414fa00bb01dd801fc0162028d06324002600020f4703fe807441de2103d040080c0c000a1035075383d141e3e0959091d825bc0796039501b981d2c000e09c301b880ddc06de097d07ed8082c00920217010d80a640f8a0c6505ed80e04194600cf006a81ebc1f260d088003c25642476000104b7825f413860f5901b880ddc06e6036f07a3800140796060301f2817dc0be205fb00048001c0366004d03b6821240fe2078f085583cf40eb6084d05308000c066a092d00b980e54153e0f1f0867840b41fbe096b04d6815f41afe028508a580754039e08a1041b809ac0faa043b05ed80d0c13760a7d001a401360012000700d980004247605fb02f8817dc07ca060304ac825bc12fa09c307ac80dc406ee037301b783d1c000a03cb00e880134230e11f703ac81d240e76073d03a381c0c0eba119f01ca82a7c2606090d002a814d40ae2057d076c82174066a0ea7049681d4c1ed60ce305f5825ac199e11e300aa81d3c011e00d384ae80e64012f00c104a64023e0e9e08a1046f81c0c0e92073b0486821740e7a0747098183b6419c611f7075380cd4135a0759012c82f440e8612ef066f80d0c004600c104a68025c04d2008f04598343a018304230051c140c08950023801180ca2011f0269018e8452c015200c100318023c051e086d005140136000e00090000848ec0bf6060304ac825bc12fa09c307ac80ddc1e8e0005002683c641f2e0731071181dac1e3e0eeb0838401362476037700008180c000e000900b98290c058e029901108085c03a205fb02f8817dc06e60f4700028096414d6004d018c83eec063e110307ca832ec053a029f04388034c0452022b006d800bc1a161108806dc22bc116602ae8069c05cc0366105f01428044c205a026507e3401360002123b02fb80ddc0c0600070004805cc148602c700e88096414d6029901128086c042e01b302fd817c407ca095904b7825f413860f5901b98001407960395054f83c7c0ae2057d08b283194050a004d019a83a9c125a102b05f580244013b03ff00c54013612a60f9508e683ce4059e026b07e980e041eb608c507ab83422000f00090000848ec0bf605f102fb80f940c06095904b7825f413860f5901b880ddc06e6036f07a38001407960787039581d9c0fce0ca7079b820f4107e0841053082174066a0e210753824b4036e025901ca82a7c1e3e0eeb05f5825ac2056057102be8338c1af603ff002180134000e0d8102638034c17b6037d03e7809a4063a114b00548023c051e029300418027201a708a1039583cdc10ba0767071083bac19c609ad041e81f9c0f0e0bd103dc823141ec20cdf0008805640716081b00318025c129a04230059c140c14d9009784e1825641ab60977083283374010b09c701e44018e00c6114a8028c1274093e04488003c1cac000a0f37042e81d9c1c420eeb0671848ec0002096f03c381f9c14c20a9f04ac80f2c072a09ad078f820f4036e0f47002b82f6c06fa07cf013480c74229600a900288001a00af072b03b383cdc1c420eeb06bd8217419c6078703dc8337c0022038b01a180d141f9208308026c25642476000104b7825f413860f5900048329c0e560767000283cdc1c420eeb06bd8217419c6078703f382984153e057d01e580e54135a092d04b583c7c16f20eed02fd820f40bee083f012c806dc066a05f1042080f940c06037101bb80dcc06de0f4700e68078c03be01e505c0810ec13760cdd00268015c17b6095d03e7825342296042308678018602b2081a802bc22840e560f37042e81d9c1c420eeb067182d84107a07e703f281e140f0e095903dc829f4156608c5066f8004414fe088501c58271c1bfa03c900648015c2295004380db802cc15f60043014580a4c00c2008384378045a009b123b0000825bc1386097d04ac800141e6e092d04b5826ec0f0e076707ac81f9c14c2033505f580ffc194e072b071083bac1af6085d067182a7c0796039504d683c7c06e2036f07a380084129a0ab3021182f6c06fa081b03e78014421410021839583cdc10ba0767071083bac19c60b6103f381f940f0a07870442825741bfa07b900108013419be0fc901c5801ce068608308004c0004247605fb02f8817dc07ca060301b880ddc06e6036f07a382564000a096f01e5825f41de21035040081ff4193a0803040280e541e3e03350753824b41e8a01d1029a815c40afa0259002a82fac1ed603ff001980024069e00730105808940532018b0048809ea00e7096f04e1825f400e5) (ReplayFast.packedGroup 2 0x29f06a7404161fd20fd3046283ce41eb2090d04a68267c130a0981007e8129c12d60503043e8447c1f5900fd8450829f4264a03c88067c3f4c118a0f3904b78328c07ae00cf07ad8342400360fad022b8156c1ead00f58003825642476000104b7825f413860f59000280f2c0f0e072b03b381f9c1e6e0a610710824b4072a0a9f081e83bac12d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x110308e683ce41fa6038107d182314019e0f95002a8098c04ca0fe901a180974020a0935038381d7c144e03c9057d8024407b20e7700c58342401d200110771823cc020f) (ReplayFast.packedGroup 0 0x426000a))))
def a21 : List (Nat × Nat) := [(3,0x101070033416a0a905082640aa028), (4,0xe006682d41520a104c8154090028), (16,0x169c1cc0e006402ec1560a9053826412e08a04301a00c005a02c0124088008), (17,0x57027812008f045021805e007), (33,0x1f00c804001f40f206802a81240880350100064010007), (38,0x7903c41d20c205d82ac1520a2), (40,0x7703641ae0d006782380ae04e), (43,0x7303801900ae054829c13209704502180d006002c0124088011), (48,0x1c00ce0300144092011), (49,0x1f00ae04001fc0f2074034016006e03001780a804c00e), (57,0x1c00b704c825c0c0056), (63,0x38019a0b5054828413208003a01800aa028), (65,0x14806401a00b0049022005c010007), (66,0x7a83cc17c0b805b82c812c036), (71,0x1fc0fa07b033019008403f017808803800a), (75,0x77035c1a00cf06682e813c09c049023811404e), (78,0x2a80d4066831410a07402e01600aa014), (81,0x77036c1ae0d0067832811c04e), (89,0xee06d835c1a00cf06502b813c090045013805e011), (96,0x77036c1ae0d0067833411c04e), (100,0x3fc1fa0f107483341840c105a82ac1520a204f027012407c), (103,0x12e08803fc1ec0f106683041780b8057028812008a04302100a003901b0098040011), (105,0xee06b834019e0cd05782ac14e09e04e024811404e), (106,0x7e83ec1e40f107483081520a204f027012408a), (109,0x5f01f808003e81d00b8031), (111,0x8003f41e20ec07483701840bc05a82a414409e04e024811407c), (115,0x8003f41e20ec07483081760b505582a414407c), (117,0x1fe0f107003341900c10300144092011), (120,0x2aa03981c00b605702a414e0a204502180c000a), (121,0x25e0f805e02d415209904a02000f206802a8124082035), (122,0x1c00cd05a82a414209903e81800aa028), (126,0x1ec0ea05c02dc15c0ab0510258114036), (130,0x2200f607602f01740b805802b81480a204f027012c092048021810805602800d8040011), (131,0x17c04001fc0fa07903601ac0b8035), (132,0xbe05e02a812e08803e01e20ec07003341820bc05c02d41600a9053829014409e04e026412008a044021010007d03c81dc0e806803081700b005502801240720360140080022004)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x305554032e1fa60953067e83ce20193095304ac825bc12fa09c307ac80ddc06e6090d08d280e04003600c8805dc02ec019603ec8064c0dc406ee037301b780f2c12fa020b08f48085c05320fe901428452c06860fa3012e8041200370fd304628270c03aa01cf059983cec10fa045707d68006c047a0f8e8054c3cf412a6095904b7825f413860f59096681d84234a127101c08075404160217010d80a64050a027b08a583e8c019d007f80188001c12b2123b0000825bc12fa09c307ac80dc406de000501e581e1c0ece07e7079b820fc14c2092d079583154153e007f00648037c10820d3b017d825cc07d9003180048001c000209c3091d80ddc06e6000504b780f2c12fa00f5001880c64063e035501b0802b401520f19029e82eb41c0e05c102e1800bc06120307017980fb40b1205e907ca400be02e601d105218085c058e00db0017822fc194900ad88c3847da015300f50181809640062034d01aa80c7c063201d10004806cc000e000104e1848ec06ee037307a382564000a096f01e5825f402e60a43010b8087c044202990163832ec0172011307188020401da0ac1029e8017407260fd301bc83ce401e60f95013480a1c015a00a901f68289c077603cf01d0829c40db205888079c12440dfa0d50805cc256412de053f01168162407260583022883eb400360fd301bc80e8409220f3904ec83e54015a00b90464835b20103030300b98290c058e029901108085c04b201d100d98256412de097d08b28044c1c620285079c803b41f46005d07e980f4c1c91005d865d8270c1eb208c5000d800bc1f5a087d045f822ec08ae0a4d04b580abc151e095502e9840ca00630009007a806cc000e0959091d8000412de097d04e183d6406ee037307a38001407960395078f840f400620f9703988388c0eb2076b042e80cd4125a0eeb00b982fac12d60ce306bd841c407fe011301848047c07da0cbb01cb845020063123b0000825bc153e095901e580e54135a0953081e83c7c01ea00090003825f413860f5901b880ddc06e6036f07a3800140606003103a481cec0e7a07470381824342606085d019a824b41db20beb04b58338c199e08a108f1805c402aa017503a78161418ee055f02b0832cc136e075d03a184bbc13b20ab3005d8230c19be0d83007980202006300f50181809640002123b04b782a7c0a6a095901e580e5412a6103d078f80744001201b30003825f413860f5901b880ddc06e6036f07a38001402e6105f052184594042e0221011280a6418ca0285008482404120603350753824b415da0beb01ff8478c0226011d00c58064c23c2005d00ce8024411f60bdb06bc80eec1b060f6b026380ef4129a11dd04ec8221c090e0457046483b3c1f5201870766821fc10ee0ee100188006c0ee10109800083c7c01ea0303012c800240366103d091d80ddc02e60a43014c80a1418ca02c701128086c042e116507a38074420be095904b780f2c072a095304be8270c1eb2037101b980dbc0211) (ReplayFast.packedGroup 3 0x9310662817741be203b88008c0004138600310003848ec12fa0005079e831840012007f00b9825bc153e053504ac80f2c072a09ad04a9840f41e3e01b707ac80ddc1e8e001108e68452c05320a3d05008082c25aa01d507ca817540bb201f102c783eb408ae0b2d053183a02002309c304be83cf418c2110300b9826b412a601b704ac825bc1eb2037101bb80dcc06de03cb07e9823141f4200a907ca802ec0192094504a1824c412660935038381d7c0ec20a2708a7829fc0b1e0cdd04758032c070200cf01058085c04360225014c83424050a027b00088099404c600910771803a4031500cf846283cf42206017304e18071c03aa01cf05ad8176416a209b905a68275416d60457066083eb416fe))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdd48026c270c17a20091006f83064009a0d3a8048c1efc118a0f668008c00c4000e0959091d8000412de097d04e183d6406e2036f000280f2c1e7a001107ef8097c0b3e) (ReplayFast.packedGroup 0 0x16303970054c257413b20003069d8037a0007102b0855802c40006))))
def a22 : List (Nat × Nat) := [(1,0x1f80f807483501900bc05c02d413208604282000f807903a01a00b00500248110082011), (8,0xe006682d41520a104c822010808003c8154050011), (13,0x78835019a0c806182b8144092048021810807f03081740aa05001f0098040011), (23,0x3f01f20f507002d412008003e81d00c20550248080022008), (24,0xe006682d41520a104c81f40aa028), (38,0x2000f107483341900c205e02d415c0ab054828813c09c049024011408603e01a00b00500248110040011), (46,0x5f02200f106683101780b805a82c0148090043021010007d03a01700a004c0178080022008), (63,0x1c00cd05a82a414209903c81800aa028), (64,0x1f00f107003341900c105c02d4152096048021810807d03c81a00c20550248080022008), (72,0xfc064030815c0a2049024011408603e01a00b00500248110040011), (84,0x4001f00f107603a41a80cd06403081820be05e02e016a0af05582a414409e04e026412408a043021410007c03c81d00d00580280124088011), (86,0x1700a904c8224050010), (88,0x4001f00f107603a41a80cd06403081820bc05c02d415e0ab054829c14409e04e026412408a043021410007c03c81d00d00580280124088011), (92,0x5002000f107603041700b5054821810808003e81e40d2049014008002200f), (93,0x8003041780b805801fc07e02f), (101,0x1cc0b6057029c10c084), (103,0x4001e20eb070036819a0c406102f01740a204f027012008a043021010007f03e01840ba05802a812405e0220100044014004), (121,0x4001fe0f907883b01d00c105e02bc132079)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2464 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2464 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2464 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2464 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2464 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 6, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2464 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<326) : outRef i%2≠0 ∧ outRef i/2<2464 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<326 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<326 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<326 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<326 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<326 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<326 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<326 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<326 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<326 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<326 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<326 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<326 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<326 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<326 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<326 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<326 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<326 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<326 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<326 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<326 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<326 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<326 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<326 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<326 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<326 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<326 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<326 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<326 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<326 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<326 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<326 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<326 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<326 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<326 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<326 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<326 → wantedMask (newAt (2240+i.val))=get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<326 → wantedMask (newAt (2304+i.val))=get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<326 → wantedMask (newAt (2368+i.val))=get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 32, newAt (2432+i.val)<326 → wantedMask (newAt (2432+i.val))=get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2464) : newAt i<326 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_19 : i<1216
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
    · by_cases he9_14 : i<896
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
          · by_cases he12_13 : i<832
            · have h := newPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases he14_16 : i<1024
        · by_cases he14_15 : i<960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases he17_18 : i<1152
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases he19_29 : i<1856
    · by_cases he19_24 : i<1536
      · by_cases he19_21 : i<1344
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
          · by_cases he27_28 : i<1792
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
            · have h := newPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
    · by_cases he29_34 : i<2176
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
      · by_cases he34_36 : i<2304
        · by_cases he34_35 : i<2240
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
