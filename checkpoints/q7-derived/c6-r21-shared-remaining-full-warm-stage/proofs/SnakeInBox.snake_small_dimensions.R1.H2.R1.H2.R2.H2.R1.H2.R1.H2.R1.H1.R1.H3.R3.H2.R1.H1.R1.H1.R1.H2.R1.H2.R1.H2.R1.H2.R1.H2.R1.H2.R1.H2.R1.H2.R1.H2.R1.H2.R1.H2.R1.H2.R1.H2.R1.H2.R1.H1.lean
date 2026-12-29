import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x21d813e10f86400f783dd1b843fc0fec62f18b83d71c203fe0ff46315bf8641070c6790804200190863f07fc54e16401fe16345a316445a404e813802dc0b402cc15c058026105ac1f80c6832603600d90cc03200c783170c581220484120047c00300b81fc07d408101fc07e044c112 else 0x52c1490520d815bd4d5501240d10338d5c355c0cb3558d520324d51354074f1fb87e51f9c7e93140c7d270cbac26d09b326f89b026fc9b219e065d2be06722e5c6712b946592b917012e6056c218856d15c4b382be85211568afb2970a5f29796ff21542ef0be42f40ce033303a4141) else (if page < 3 then 0x1a94fdc387c6aa38a86a94100e293f60e1e3f5c58015ecd9716b0d915d48fdb351853514d853b1584560359cf8b3e1cf8614104e73860ed813e0ed538204ff3b383090d18d8e0d2ce650d28d8a5d157305c1029c0a782b50a9cd5e5d08e6108f570334fc1ce07481dd0760d5908100ea else 0x5d957605d517485cf57325c797105c1d11d1f10f591f587cd1f207f41fd87f71fd50b03d110473ce8f3942b87181c4cf3f1c550433ce10703ced0415bf10961b54ee61bbcedd1ba8edc42386f13b946eb3b8cfec1bb8fe83b6ceda3f8105b1a5905e1aac69538b8fdf1a986923880fdd)) else (if page < 6 then (if page < 5 then 0x3008bfe2fe906145891612f3d04c2ef4bce2ef12272f2d04a450d2005bf4a8f4008b1e3fccfff2c74ff24854b353fecff93fe176b5d997615d697555d2573e5ccd71f5c20f5e28c8a2428b0a265d3918925949e43d349d246289e33d2c9dc45049df45d8e41457ce3f38e913438f1140 else 0x33cd1f0340d111341511247b0d0744511ee47c57745dc576e5d6174c5c8970b4284c6b31a4c6831990b432010b232050b342d57705db57635d5d72c5c8570a30f8c48310cc56424cc55425121742497173070c3130b0c2e41d8c2d4a190775dbd76c5d5974a5cfd7345c817094150c04) else (if page < 7 then 0x248941021b8894224c8974f6889655a53d955a07fb539948f536d4df4fcc601189c603184860b50246be1ae140652f1405501d4ba50114b9160c5b553285b24f413cf531d3ce52fc56552f938b52ec3ae0ecc51951e030f0c443580d4c3524f293c54f0c2be082d40b500d37a4eed115 else (if page < 8 then 0x394160e366d3e34f893e1588d6165828d4b35c0d6f35d139935b939735c960c582d51f3308cd53314d185494c703240c8a5438c8b567150932355d0542d598577159a57394ed2dc957153414cf56d14d255bcac62b74acb2cf94c229315b125fc98026209eb55b947f51f956c2480937 else 0x53d94f340e9026409d02e40a54d63efcfca3f00fc23f1d4c33e08f8359e16773db0f6b3da8f693de54993df549c525d631527949858cd49b59316303ca4f153c5cf1f3c64f503d514885184ec53ac8ead586146e593d6155848e5939cd63f58f8deb37b0ded37ccdef39556353945610)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x55f563955e957f54810fc441910143f9123449512059b512759c1696429d0a254490b95985663597d0bb5991660430168b42250844221085426d50142755034261653428150542696565a1d652427d6555a196515a7565441a1056419906253c906553e14f1418d4f553bd4f453dd4f0 else 0x57f53354cb16ae57c55e44bd52f34bc92ef4bc53084c2d6ab5b716aa5bb128d4a3d6a25a8d6d95ba526d49b126749a926949dd27c5a656975a6d6d15b4922348852305b2d6905b9d21a48715c6572121b57155c757315c457295c9461519246655a0464d59e59a517b454116845ad579) else (if page < 12 then 0x19205a8168059d166059513bc4ca12b44a612903f30fa83e30f8433d0ca53475bcd2fd5bc16ee48396e045496b342a56a4415d6885a0d6763db4f2c3b2d63d58bd622581ccd931d15da5734ae356b899624fc873548462d531454c523147307a97784d1934b4d355f557d95fb57dd5fc else 0x3edc2533a8825137f024f5158d3c097cb6a092c97b092492f091d45120f944e09743c80910d0e33eccf833d8cef33b0ce3336cb3a2c9cb0e2c30b0b2c20b0429b8a6929986b01abc6a71a706991a4468d1a3068a1a246861a1068219f866f19b866919a0662197c65e1958652193064a)) else (if page < 15 then (if page < 14 then 0x258c9602570908241890424008ee23a88e423748d5232493922ec8ac227c83b493c83a441c83620d0831210082b24d08294c6d2b748f90d93ae0dfd52b0b6c263c93152a43940e4438f0e203870e103830e083800f3c3760dc036c0da43640f3531a09692b5096523d09610d4095901e else 0x43210c74315014404d0124030fac3ea8fa83e80f9c3c20f053c10efe3be0ef63a4ce913a40e8a3a10e8039dcdc33708dbf36e0db536c4dac36952f934e126f34dd10934d10393f48d323c98ec13800d2b2d78b5d2d60b522d3cb4d2d30b4a2d24b7f25c497025bc96c25ac96a25a0964) else (if page < 16 then 0xb4cc570b408502138a3e0b3ca38212c9580b34849256494d253082c20a88271c443310c9c7090cbc2c7154d07a30c87191bc8c281c5c70f1bc06e51b802d4023c0000b0808e09202430508129049412304580b902d8083020808001f415003500c5030004f5e997a55e8529848e1235 else (if page < 17 then 0x52994a551993874e15464518d3830971457515144d51313df4f493d14f2d3c94f193bd4ee937c4de13574f813d84f353c14e553894e0536329e8f9547fcee845f113645d0e6f39b9177366920445e913920dd13341c4e6b3e48e6a34c46e72c00c512bf8c24254ca62128ca3a26ad180 else 0x5aed54958196055b61604580d6c2592567f59196a059f969e591d67d5a71602580560057fd5bf56355b656295dd562d5b55255577565145f51bd56651a15ad51a956251a558956315884e4955f555d555543d47d51f14cd541d42c577d45851554ae52ad5155435450541144f52b54aa))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x15d85fc072153c4168abf05b131538182b250c8aac261426954f83ba1ed12e92b4540015a143350086224d7cbf3196cbab2bb54353b78a2a1f04b9e3ca0c642e4c935437544343ecbbf33382bd2bbcec456dd5ba5a095b95a0568059696c159616d556415735b196c45885620587d6bd else 0x2224f12330c5a62754cb33320585268d4b4252935c06512db33401d6510907c2871289287880930e8e1548d8e264fb456650050f343bc9781e1816326885890b44a514fb0f573f38f2e3ab0eb01ef11f42ac916f1ea478754c40730b583ab0eecabe1ea07891f24a9507685670ae053c) else (if page < 21 then 0x1eca033380fbc3834e0c137c4db4ca86670e9cdf82e410e332f4987249ca1628a067d4d8049e5e744d343f4c4024e05f74c887c7285535d2b315474e3c2924b683654bd14e44dc83ca33a8c38135143b5124912062d434334d47024a945a24746102484dff545d51e05b83b13af551d else 0x1bec6fa20908231b7c6de1b7402300f80e1090512944ed1323084c20265499324f893d24f0d1c3474d27349903d443906b41b4fd43f553374bf17a95e917a25e7979a5e657985e597955e517935e4178e5e3178a49c0a1b0ef8ea84368ec251700da47cd1510f9436a48409e222100ad)) else (if page < 24 then (if page < 23 then 0x4b84ba64044fc42074dd11ec43aa4aa86c55528dca552d54350c5437182839e3b9141a4d90ad3187c9c23b7c91c40a12f015c03c45128bf455214170df8854378cde74e4cf4002112eb32f900041a4e40495046f0118813204480b2500a4725149440a502830a100fe017c0590178062 else 0x3f3500125255fe0e245ff312ca9b0e7c2c1206c24045ccdd82ebc361509cfab1bf1376259c9890dc461c3f145ea0e812132a748df184d36d2b709720a893593f192d432a143c50d93745074dcb3184ffa17785dd2ad081f4db06154ac111a1ed538818012d64d9c5e428f101a2d84fc1) else (if page < 25 then 0x32d093b4ec52de22cc3a80ea45fe04748a122d4ccc0e40b2623d05f818912f7043c10e12013a01eec15b37640980b552331ec87b31ba4e6237803c13ae4ec728cc15430f53d5188c1574fa49111cb002454bc2382c8c7eb3c6cb182884ccf1780ebe3d8912817592ed208481e111c17c else (if page < 26 then 0x4e012454b2137d067081c1ba019a1d24218243c035076d41b4db958655452d955400bb02bc6703f644d608641ed4b1c98c2f00dad0ab44dd186c75c4dc13c03ec92ce37dc17354e55de1be15453d150f7316ca04282ca301b2862918acf5d173c5d032c915332bcdfa5100cb6216c6c8 else 0x6bc3b80a253d40e985f64c40ca12738f614acce0305982a60a94dce4b712402740a4d18342ab4f4d2e005942a455700ae4b947ae39f4dd204cca182e1c151283543a0ded7a843b43a3490d2bd37c126e4094ad04aa014649654fb546c2f137501eb4b607c31bdd3ef18446044b912f8)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x28b4b2d44f0f634edc8612b5cd654b049f8108924118e90904fec78449a06072b6061a16183c7293cdc90ee49a6331c8724da41a20790cc114481e84b4c9da28692570efca1d48e90cb03bc60f3abc6163c1816907b85114fc10e72c6525b2ad85ef17d10ab123c5fb13f06f428bd37f else 0x4001900503cc0f2c00100cc2240394d1e200537537d8ec80a606f51b88b2f491c3990e6061e1794ce236147cf3590cd254692b24ae81930f7caca29390e11ad8aa11d6d12d4eac62128090e2269d5181c70750538478c42904a1495543d05f8cc91c0cbff32e8bfc12804400ae50e9) else (if page < 30 then 0xf44341098f8140cd05d4df8ffe2d4529c079cb6243281bd3ec0e6d451ca072850ffc02a818823000e707d89a506b946009c40e423e523c0b6c23f0f590154084d6b00fd23b3ebd146189914907ec08d3d913364dcce7a276152d060840b30288c837a06fe528d4a408a82270898006 else (if page < 31 then 0x143c41f56144363c3cf1610a0e821e2078a3c249d92844350079862a2268f0a17a08d204d01711138e7548a00974ab802c36912394c388204da84fa0b6843a4fc46cc2384daf046cf1839ecb3c3a5878d41702121254ec63c9caa803b8e10111840136c90b1514c321069004c287ca20 else 0x14e04373ea4d62387523f12e47d9106403b108529b096ce9713ad4dd312409611043da3ed901734ecd964d6c3fa37153581194ab8241410b041815923f08fd23ec0901b7009e23ac079170006c3c3809c1b5040006b50182d5d0063ff46d92df897308e421718650e02d2083d2848402))) else (if page < 34 then (if page < 33 then 0x61b991164ed8e264857f964cd87764a98625ef58e954d0f5c38384fb10113b44a8c9c90430fb53930bec1ff85cb2a7c03622a057309ccfbb2730af426dc0f001349f9041c9693e6d3fc1244b9f2e309af23c84d5243885e2e352cb1b2428011e81873cf806f02c07b84348d11345528a else 0x68c5a6769359bd6919a4a65f196a6aa9a89665da866831aa26759a656a919bb65d99d3659d964658195367e9a7f6a857c05f3d7d6629992d639585164299035f318eb64a18f462ed87061c98b75fcd7dd63bd7c261c589e60657cd63b98c261058a261a18b864699015ed581261d586d) else (if page < 35 then 0x6e2db8a6d55b886c11bbd6f85b9c6e15ae56ba1b2f6cb9b7a6f19b526e51acd6b75bda6ed9b736c81aba6bd5b6f6c45bcf6bb5b82668da9666d19a7655d991670d95269a9a2567dd9f667d59c2689d980653197966e5a2069319bc65c99566a05a8069f19b667499c76a81a0969eda30 else (if page < 36 then 0x72d9cf77295cf87279bef702dca67285c2e7059c8c7335c116fedc3070bdcb37141c706fd5c9970c9c2c73adc157201cce7359c647261cbb7215cca6fddc8d71cdc90714dcbe6fe9c91723dc3470d5c4a7105c4270edc7c7009c1070a5c447319cfa73d1ba56b49b896af1ab46e6dad1 else 0x1cff724dc4b73edcef7179c9c70e5c9d))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x33c0b0066417502d0092066c15e047010501181a9043c02a005c144048007503d40b305c416506a41a906a006604040a6000017d04fc1960374005021411b03c817203f80730044072021803402400b7060810804c0048026c17604380e900c807b03b00ed019017b00040eb00780fb else 0xf00ba008409804240d004601a9040006500dc1a904a802006a41a902901a906a4133043418700381a900101a906a410c03f00fd01d0139017c0a001e808f06a41a9054405e049413603c01a9067009406a401f022408e035c0b205e010305840dc024404a01b009a054c0240114093) else (if page < 3 then 0x6101a9067802301600d306a409c06a406f04b809504f8110025c122057003f003406e06a407104dc03e044c0f400f418903680de04d005c00b00420568047038c0f601f00e205dc174029411d0530041018805202a01a906a4067014403304e817f018c15f01001a906a40af0068129 else 0x3e812c00c0190063807003840f800581a906a41a902a80cb06a40ae02080b101ac068066016e02ac1a905c01a906a41a903fc01502fc1a9037c1a902b012806680e506a405306a41a903481a906a41a906a416304641a906a416006141a906a41a906a41a906a40c506a41a90278107)) else (if page < 6 then (if page < 5 then 0x6a41a906a41a90274138015012d05b41a906a41a906a41a9009407706a41a906a40e401641a9065005a00b80d806a40d105881a902881a906a41a906a41a906a41a906a402604ac1a905741a906a41a906a41a906a41a906a41a906a41a906a402806a40c201f413c06a40e600d80f9 else 0x6a41a905ac1a906a41a906a41a906a41a906a4031047c0c6056c01906a401200081a905041a902e01a9022014e06a419d002c1a906a418b06a41a9063018005f81a906a413501e414001e01a90410006021c02704c417a00ec0e006a41a906a41a906a403a02ec1a9023011e03101a9) else (if page < 7 then 0x6a41a906a414f06a405606a41a901401a906a41a906a41a906a41a906a41a901a41a906a41a906a409605b01a1064c0cd01240ee04981a906a41a906a41a906480be06a412f065c1a906a41a906a41a9027c0b501541a906a419f02a4076052c00c054012406a41a906a41a906a41a9 else (if page < 8 then 0xa41a906a402b044819101801a900bc1a9000c1a901a806d03dc1a9029c0c006a41a906a41a906a41a906a40a3060c18606a41a906a41a902e412706a41a006a410606a41a904541a906a41a902101a9006c1a906a4008056414d06a40c306a40c106a41a906a41a9031c1a906a41a9 else 0x2f01a906a41a906a41a906a41a902641a906a41a906a405b06a410a06a411106a41a904081a903bc1a9062817c001c18d06a41a906a41a9012c1a9046800a06a41a906a41a905581a9036c1a9048401402281a906a41a906a41a906a41a9050c19500601a9045c11406a41a90284061)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x6a40e806a41a9004c1a906a41a901381a906a41a906a41a906a41a903501a906a41a906a414a06a404306a408b00401a900e0123003c0e706a41a9059004d06a418f02b41a906a41a606a414206a41a906a41a906a40f106a417906a41a906041a906a41a906a41a906a40f306a41a9 else 0x6a41a906a40d606881a9032415405cc0ca033805d015c02d05141a906a408d06a416605bc009035416806a41a9051c14602f413206a416a01fc1a902001a906a41a901101a903301a906a41a901f81a906a414906a41a906a41a906a41a902041a906a41a906a41a906a416903a81a9) else (if page < 12 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9054801c0320157020c10b05601a906a41a9055413b04f401d0364188052016706a41a906a41a906a41a906a41a9 else 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a404f06a41a9013003506a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9)) else (if page < 15 then (if page < 14 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9 else 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9) else (if page < 16 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9 else (if page < 17 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a904581a906a41a906a41a906a41a906a41a906a41a906a41a9 else 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9 else 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a900e41a906a41a906a41a906a41a906a41a906a41a906a41a9) else (if page < 21 then 0x6a41a906a41a906a41a906a41a906a41a906a41a706a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a402206a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9 else 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9)) else (if page < 24 then (if page < 23 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9 else 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9) else (if page < 25 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9 else (if page < 26 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9 else 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9 else 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9) else (if page < 30 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9 else (if page < 31 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9 else 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9))) else (if page < 34 then (if page < 33 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9 else 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9) else (if page < 35 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9 else (if page < 36 then 0x6a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a906a41a9 else 0x6901a306a40b606941a906a41a906a41a906a41a9))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xa701b80bc04fb80bc04e007c2041010804708104042019c202100c804608084032011c204101080770808403a0118202100e80470808403a0198202100e8066100e80640238408202100fe1010807c0230404201f008e1010807c03319088e102c80840331802c00e004001900b00500113205901c8066640b2019004cc80e40320099902c808403332039010806664042019004cc80840320159902c806402f3201900b80266404201900bf702b80dc02f3209700c805e5c0ae03700bcb80dc02e007ae03700b801ea80d402a005aa01d00a8016a806402a00588014006002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a0030010004401800891010804401322021008803e4411e011007c3811c04e00f004001e00a00343811c04e017007801e00a0034f017807c01f1e02f008803e780bc02200f9e01f008803ef00f804401f1e011007801e7804401e007bc02200f003fc02200f003c2011004801400600120060024201100480140060020009002448124022009920190088026480640120059201100480172011004801648044012007c8044012007,0xd580d290cfc0cce0ca00c720c440c160be80bba0b8c0b5e0b310b030ad50aa70a790a630a3509d109a209730944091508e608b708880859082a07fb07cd079e076f0740071206e406b60688062405c0055c04f804c9049a046b040703a303750346031802ea02bd028e02600233020701a3013f011000e200b40086005a002c0000) else (0x18e049023801eb812408e0079e049023801f3813c092047a28426c8154092045a203100c80540240114084004c502a811400b5409a045002e502a813408b8a0550248116a812408a005ca05502481171409a049022cd024811400b9409a049022d5026812408b40040010407c03c01c00c004182081020808704082039010e0810407a021c102080fc0438204101f80f70417e04101fdf81fc07e02fbf03f80fc06f7e03f01b80bff80fc06e02ffe03f01d80bff01d80dc05ffc08203f017c101f80dc05fe408203900cf901c80d4033e408203901af901c80dc033e408203901bc101c80dc033e407203701af203701a8066080e406e0359b8447c81dc0720379b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016f505a81d406be40ea03901acd00e803c01c00d406402400a5a81d406a015b503a80e406b6a0b301a80cecc076037019f301d80dc0672f088cb815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260076f01f80bc01fbc05e027007c9814c06601b00a004e0220035380dc04e007,0xdd10da20d740d460d180d020cd40c700c410c130be50bb60b880b5a0b2b0afd0acf0aa10a3d0a0e09df09b009810952092308f408c508960868083a080d07df07b107830755072706f906cb069d066f0642061405fe05d0056c050804a40440041103e3037f0350032102f202c30295027f021b01b7015300ef00c10093002f0000)) else (if page < 3 then (0x3081640aa019f206102c8157081640aa049f205902b8067c81640ae049c205902b8067c81840b2057c205902b8127c81640ae055b205702a8127081640ae055ab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016ee05f02b811ef815c0a6017be057029811eaa14dc205d02c8156a80d403a01700b00550290112a80d402e01600aa0520220052a80d403a01600aa0520220052a80d403a01700b00550220053540ba05500af502e815402bd40ba055022f502e81540a7cc0ae055029db02b81540a7c40c2051008f10288124023c40c2051024e881c40a204de20510268047881840a204de205102681278814409e011e205102781369c0ce03701780a004f023003b7813c08e00fde05f027811f7813c09600fcf02f813c0977c09e04b007df027812c08f4d0a4d3426f4d088d300d805c028013409404400653019806c028013409404400653019806c02e014009a04a00653019806c02e014009a04400666817409a045a585173419604d025d2819406a02d01380960420055242234806401a00b005002481180894806401600a004902301100114806401a00a004902301100114806401a00b005002481180114806401a00b00500248110011920690248116c812408a009a303180cc04e024011c084006,0xec20e940e660e380e0a0ddc0dae0d800d520d240cf60cc80c640c000bd20ba40b760b600b320ace0a6a0a0609a209730945091708e908bb088d085f0831080307d407a60778074a071c06ee068a065c062e060005d105a30575055f0549053304cf046b040703a30374035e032f02cb02b5025101ed0189012500c1009200640000) else (0xb0855ec2155b08536c2149b08506c2137b084bec2119b08446020e10408186c008003081780b80580280082c00e004001840bc05c02c0142c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083840c2059010f081840ba021e1030817c043840be05d010f0837c0c205fdf03f817c09fbe07f02f815f7c0be057027ff02f815c09fbe07f030817ff81840be01fc205f027807ff81840be04fc205f02b807ff81840be057c205f02b813ff81840be05bc205f02d813f0817c0b6057ae843ff41ba07d02ed701b807c02e81680a804c00e6e81f40ba04dfa05d02a8077740ba055026dd02a813403bf40ba055026ee81f40c205dfa06102e8077740c205d026e102e813403bf40c205d026ee81840ba055c205d02a8077e81840ba055c205d02a8136e816c0aa04dc205d02d8156040f206102cf902c8124033b20790308167c81840b2019c20590248067c81840b2049d903c81640abe40b205500cd902a8124033e40b2055024ec81840b2055,0xbe80bd20bbc0ba60b900b7a0b640b4e0b380b220af20a8e0a2a09c6096208fe08cf08a008710843081407e507b607870759072a06fc06ce06a006720644061605e805ba058c0576054704e304b404860457042903fb03cc039e036f0341031302e402b60288025a022c01fe01cf01a101720144011600e800b9008b005d002f0000))) else (if page < 6 then (if page < 5 then (0x5e01f008003c81d80e805801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7c82040f2059f903c81d40d3e40ee075034fb81fc0ee037f703f81dc0affc0ee05701bfb81e40ee037f207702b80dfdc0fe07903bff03c81dc06ffc0f207702bff03c81dc0cffc0f2077039dd421f7407a01f00ea0720320150069ea07d03a8157e81d40aa035fa0750328157d40f207502af903a815406be40ea06502afa81f40f2075fa07903a80d7e81e40ea055fa0750398157c81d40e6055b88586e2157b88556e214fb88536e2149b88506e2137b884bee2111b803c010007103701b00d0050b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103601a00a0030b7852e040fe071037db81dc07e03781a80cc04e0177781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f03380bff81c40de067e206f03580bff81c40de06be903881a4093d207903881a7c81c40d2049e20690328127c81c40d2065e20690338127c81c40d2067,0xc8b0c270bc30b5f0b300b010ad30aa40a750a470a1809ea09bb098d095f0931090308ed0889085a082c07fe07cf07a107730744071606e806ba068c06760660064a0634061e060805f205dc05c605b0054c04e80484042003bc03a60377031302e402b502870258022a01fc01ce01a001720144011500e600b8008a005c002e0000) else (0x10207103081060208103c81c6040f2071020c081e40e20618103e81c40830207d0388186040fa079038c081fc0e20418103f81c40c30207f03c81c6040fe07d038dfc2fb7f0b8dfc2c37f0a6dfc2937f097dfc2237e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfe07f037817ff81dc0be03ffe077037817ff81ec0be03ffe07b037817ff81ec0ee05fbe85c6fa161be8556fa14dbe84d6fa12fbe8446f808003e81e80e806c02e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3f40fa05d01efe81f40ea05dfa07502e80f7f40fa07b02efe81f40f6075fa07b03a8176f6127bd03e80f807b03901a80b403afb03f81ec077fc0f606b01dff03d81cc077fc0f607302dfd03d81cc077f607f03e81eff81f40f605bbc85c6f2161bc8536f2149bc8506f2137bc84bef2111bc03e010007903b01d00d0058bc03e010007903b01d00d0038,0xbbd0b8e0b5e0b2f0b000ad10aa20a730a440a1509e609b709a1098b0975095f09490933091d08b9085507f1078d072906fa06cc069e06700642061405fe05e805d205bc05a60590057a051604b2044e041f03f003c2039303640336032002bc028d025f0231020301d501a601780162014c01360120010a00f400de00c800640000)) else (if page < 7 then (0x7402e01600a90520220051d20a905382279816c0ae053828810c026af053821c04f520a7043809edc1520a7013db82a414e087af054829c04fce0af054829ebc1520a7043db82bc1520a7c10508264043c20c1050826704142099048e0828413a099c1050827c133b00b8050026412c0940445c028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031b20a104c82276413209500ccc8254112019d904c8254113b20a104c825684132095044d0826412e089d904c825c12b3209704a82268413209704aeb02d813c097049021802dae09904b805f5c16e09904bcc825c10e017d704c825c10f6e09904b821f5c13e09904bcf826412e087d906a826412b6a09904a80575416a09904ada826412a085b504e826412b600a004882381180880086802c014009104602200214209104780474419e091047d7027812008f045021801d9c0ae04f023c1140860076782bc11e00fcf047821c01f5e08f043803f3c15e08f043e7824411e0879f048823c10f9809c0480234114084006548264112009c90548264113520990488226a4132089042d482641120878082040e2061,0xde30d8d0d5e0d080cd90caa0c7b0c4c0c1d0bee0bbf0b900b610b320b030ad40aa50a4f09f909a3094d08f708a108720843081407e507b607870758072906fa06cb06750646061705e805b9058a055b052c04fd04ce049f0470044103eb03950366033702e1028b025c022d01fe01cf01a00171011b00ec00bd008e005f00300000) else (if page < 8 then (0x1a20c90628127a41a20c9062e7831c10e047e7064831c10fae0c9063821f3c1920c7043eb833c1920c7dd06a833418ba20cd0648317901a80cc0628308108044d5062821408b9a0c504281175419a0c5022ea833418a085c9062821408baa0c90628217341920c5022f283341920c5d5066832418b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f01700b00500102020c10508106020c105f8287f817e0ba05b02b813c03eff06082fc07f820bf04f80fffc1820bf04fe082fc15e03fff06082fc15f820bf057827f0417e0b701fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc1760afc105f82ec16f820b905a8267d81700b7059029812c036f705f82dc14f7e0b7053825edc1660a704bfb82fc16e0b3bf05b82cc12f7e0b7059829ef01700b50590290128034f405e02e016a0b205200d3d01780b805a8290128034f505a825406bea0b50598257c81740b60598288124032f305d82d41677c0b005782a814c08e0177702c015e0aa053023805ddc0be05802bc15408e0175f82bc14e02fef05f82bc14f7e0af053823ebc1560a7047df82bc1560a7b805802a414c0a404400a3a01700b00548298148028,0xe350e060dd70da80d790d4a0d1b0cec0cbd0c8e0c380c090bda0bab0b7c0b4d0b1e0aef0ac00a910a3a09e4098d0936090608d608800851082207f307c4079507660737070806d906aa067b064c061d05ee05980569053a050b04dc04ad047e042803d2037c034d031e02c80299024301ed019701680139010a00db00ac00560000) else (0x1c20d906b8267641ae0d504cfb03781b00d706903180adbc0d806b834818c09602b7b03601ae0d206302580adec0de06c035c18c09602b7b03781ae0d206302580adbe0d7063825f701b00d50690310128054f406e03601aa0d204a0153d01b00d50690310128054f406e03541a40c404a0153d01b80d806a8310128054dd06c835412be40da06a034c1840920297903681ac0d306102480a5e60d706a834f6c1ae0d5069f803801a20ce06603200a1e00e006883381980900287803801a20ce06402400a1e00e00688330190090028708344122051e10688324123c20d10668147841a20cd048e88334192091e10688334193c20d106782474419e0c9048f0834419e0c9d10678334123c20d106783374419e0cd064f703781a00cf065031809dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c18c08e02777037819e0ca063023809da20cf047813f7c1a20cf027e8833c19608fec06e034019a0ca0620233b01b80d0066832818804cec06e034019a0ca0460133b01b80d0066831011804ced06e833418bba0d10668237b41ba0d1066f6834419a0c5dd066832c18bd40da066032c18408a0256d833c19604beb0678334197b60cf066832f601a00c90630310110048e8068032418c0c40440123a01b00c90630310110048e806c03401920c60440123a01b00d00648310110048e90688324093d20d90688327641920c5024f483641920c5,0x1079104a101b0fc50f6f0f190ec30e6d0e3e0de80d920d3c0ce60c900c610c0b0bb50b860b570b010aab0a5509ff09d009a109720943091408e508b608870858082907fa07cb0775071f06c90673061d05ee05bf0590053a04e4048e0438040903da03ab037c034d02f702c80299026a021401be0168011200bc008d005e002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x1f20e907282a7e41d20e5064f4839c1920a9f9074839c1530007083781b80d80680283841bc0dc06c03401400608003841bc0dc06c02800c10007083781b00d00500182000e106e03601a00a00304041c20d1030c041c20d9030f083641a20618083841b20d18083841be0618083841be0d18083841be0d9fe070037c1b40d604f017bf81be0da06b033813c05eff06f833c13fbe0d7067817ffc1be0d7067ff837c1b60cfdf06d835c19fc20df067817ffc1c20df067f0837c1ae0cfe106f836c0bfc20df06d835ff01c00dd06d035019805ce006e83681a80cc04e0173f01c00dd06d035013805cfc06e83681a80cc04e0173f41ba0cd02efe837419a09dfd06e83540bbfa0dd06a8277741aa0cd02efe83741aa0cdfd07083740bbfa0e106e8277841ba0cd02efe83841ba0cdfd07083741abc20dd06a8337f41ba0db02efe83741b60cdfd06e836c1abba0db06a8337f41c20dd06df083741b60cdfa06f03701b60d2065016be01c00d906b0350190058f906c82640b3b20c904c8167e41b20c904cf08364132059f90708364133c20d90648267641aa09902cfc83641aa099d906a8324133c20d906a8267e41b20d704cec835c192099,0xdc50d960d670d380d090cb20c5c0c050bae0b570b270af70ac80a980a680a380a0809b2095c092d08fe08cf08a008710842081307e407b50786073006da0684062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e030f02e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x4041fe0fd060c001fe0fa07b03b81bc07eff07d03d81dc0de05f01fbfc1ee0ef06fff83ec1ee0bf8003f41f40f407603701790007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e4041fa0dd03ec041fa0f503ec041fa0f506ec041fa0f5076fe83ec1ea0dd8083f41f60f5ff07d82ec0f7fa0fb06d81eff41f60f306dff83f41f60dbff07e83ec1d7fe0fd07d83ce000f907b03d01d00b803c4001f20f607a0360170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f40740360170078f907483640f30107c83a40f30107c83a41b3f20f50748366020f907a8366020f907a83a6020f907b83a7f81f00f7079039816c076fe07b83c81cc0d605b01dbe41ee0d703bff83e41ee0e7f907b83cc1affe0f907b83cfd41aa0b503afe83d416a075fd07a835416bfa0f507282d7e41ea0b503afc83d41aa0b5f907a839416bfa0f907a82d7d41e60d505afe83d41e60b5f907a83cc16bfc0f007783a81cc0ae03777833c15e06fff077833c0dffe0ef06782bfbc1d60af037f783ac19e0afff07783ac19ff80f007683a81c80cc0367c03c01d20e607203200d1f20e905481a7e41d20c9034f483941920a9,0xe930e630e0c0db60d870d580d010caa0c530bfc0ba60b4f0b1f0aef0abf0a8f0a600a300a0109d209a309740945091608bf0868081207bb07640735070506d506a606760646061605c0056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a90253022401f501c601970168013900e3008d005e002f0000)) else (if page < 12 then (0x16a0a704c80d404e019e1060825c0c204100bfc82d412e07901a805f0416a09702080d402f7e0a704b80fc04e017b5053825c06a02700bf0832412206102480475418209102a8104023820b5048810406a011cb0598244096033008e082cc1220410198047841320910308064023820990488104032011b504c824406a019008d9826412203300c80470416a08f02080d401f82099047810403200f804101ff07f7f40f9fb07d7e41f1f503a7c41e1e90347841c1df02f7741b9d902c75c1add506a74c1a5d102873c09dcd02672c195c906471c18dc5062704081bf01f6e4171b705b6d4069b30596bc05da901469c04da10506640319704b6540299104863c11d890044001fe0fe07e83f01f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44041fc0fc07c03c01c00808083841820818083e41820818083e41c20c18083f41c20c18083f41f20c18083fc1c20c18083fc1f20c1,0xbbd0b740b2b0ae20a990a500a0709be0975092c08e3089a0851080807bf0776072d06e406cd06b706a1068b0675065f06490633061d060705f105db05c505af05990583056d05570541052b051504ff04e904d304bd04a70491047b0465044f04390423040d03f703e103cb03b5039f01a70150012000f000c00090006000300000) else (0x6a022c0a9a8054005e6022c0999804c005e4022c09190048005e1822e2c0878600bb604580dad806c00bae04580bab805c00ba804580a2a005000ba3045c5808e4c1172600b9004580424002000bfd07c83040fa079020fe838418207d0308107e41c20c103c8184083ee0e106081dc0c2041e106b83040c2057020f0835418206102a81078419a0c10308134083c20c90608184092041fd07c82d40fa07901afc837416a07902e80d7f41820b503e810406bf20c105a81e4082035f706082d40ee04101af0830416a06102080d7541820b502a810406ba60cb059814c096033fd06082cc0fa041019f0830416606102080cfe41c209903c8184033ee0e104c81dc0c2019e106a82640c205500cfb83241320770248067841920990308124033a60c904c814c092019e106282640c204500cfe830413207d0208067e418209903c8104033ee0c104c81dc082019e106082640c204100cee830413205d02080675418209902a8104033920c104c81240820198082d413208101a8067f416a09903e80d4033c20b504c818406a019df05a82640be03500ce482d413204901a80670416a09902080d40337e0b504c80fc06a019e105982640c203300ce082cc13204101980675414e09902a809c033820a704c810404e019,0xeb30e910e6f0e4d0e2b0e090de70dd20dbd0da80d860d640d420d200cfe0cdc0cc70cb20c9d0c880c660c440bfb0bb20b690b200ad70a8e0a4509fc09b3096a092108d8088f084607fd07b4076b072206d90690064705fe05b5056c052304da0491044803ff03b6036d032402da0291024801ff01b6016d012400db009200490000))) else (if page < 15 then (if page < 14 then (0x6402b809002eae02180bad815c0360177f02a00fc028fc05401f0051f00a803c00a3c01500700147002a00c0028d60540158051a80a802a00a33815004e0146602a0098028c80540120051860a801454010c0516c0a801b00a2b815002e0147e01f0047f00a303c7c01e0047c00a3030700180047a8054011e4012004786023ae017008ea0146028a8014008ff812607efc04981f3e0126078e004981833012604cc804981230c1276c09301b57024c05d5009301451824ff812007e0087e02400f8010f804801e0021c00900300043581200560086a02400a8010ce048013802198090026004320120048008618240021200430085b024006c010ae04800b802150090014004240046010930480043f811607efe03f002ff011607cfc03e002fe0116078f803c002f80116060e0030002f58116056,0x9ab097c095a092b08fc08cd089e086f0840081107e207b3078407550733071106e206b30691066f064d062b060905e705c505b0058e056c054a0528050604e404c204a0047e046904470425040303ee03bf039003610332030302d402a5027602470225020301d401a5017601540132011000ee00cc00aa00880066004400220000) else (0x3f81c007e0307e03800f8060f807001e00c1fc0d603f015bf01ac07c02b7c03580f0056e006b01800adfc0d403f0153f01a807c02a7c03500f0054e006a01800a9ac0d402b0153f819c07e0277e03380f804ef806701e009dc00ce030013b5819c0560276a03380a804efe06601f8099f80cc03e0133e01980780267003300c004cd60660158099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123801900600246b03200ac048d406401500919c0c802701233019004c0247e030c0f9f807c021fc030c0f1f0078021f0030c0c1c0060021eb030c0ada80c302a6a01500879c0c302766030c099900c3024640120087fc0b603f00dbf016c07c01b7c02d80f0036e005b018006dac0b602b00db5016c05401b6702d809c036cc05b013006d900b602400db0c16c036fe05701f805df80ae03e00bbe015c0780177002b80c002ed6057015805da80ae02a00bb3815c04e0176602b809802e,0xb0a0adb0aac0a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07eb07bc078d075e072f070006d106a206730644061505e605b705880559052a04fb04d904b7049504730451042f040d03eb03c903a7038503630341031202e302b402850256022701f801c9019a01780149011a00eb00bc008d005e002f0000)) else (if page < 16 then (0x1b401bb407be803768097d012ed018e200df406388097680aeb006d6025ab015eb01780afb01780af3011d6023940477c07e01fbe01f007fc02e00fbe02100fc201f007c201d006c201d00aed816eec0773e01f9d00edb01ddb00ff601fb601dec03bf00ec680366803400b3402200de804401b10068016b005f802e3809c00f1c01e0079c01e007b803c00f3802400f1402a0059402a0058a009002ca009002d4012005d00480161c00f0a005860058c00bc00bc08ddfbb8db7b10d63fc0fc03f01f3f81f007e03c7e03e00f8078,0x671065d064906360622060f05fb05e805d505c205ae059b0588057305520532051f050c04f904d804b704980477045704370417040203ed03d803c303af039b038803740361034f033a031902f802d902ba02a70296027502540234021501f501d401b401930173015401360121010c00f800e500d500bd00a5008d005e002f0000) else (if page < 17 then (0x97049ca824f3413a08dcd04682167411a085cd04882367412208d9104682162c0179608bab045c7822e341178e0a7043e3825c10f4e097043e3823c10f4e08f043cb823c10f8e089043cb822410f8a089042c6822410b840a2049022810c084c3043d1821e4c10f16087c3042c982162c10b0e085ee073019f7039814fd81d40e7c40da04dfa071036f10368197881b40d7ec0d604bde06b025fb03781afb819c08fe6073eb035f281972808f38197d817c0b77c0b604bbe05b029dd02d812e9810fe80f403bf407a035fa04101ec101e80d7e80f4077ec07602bf4076033e2031008f102080c7880c405fda06d,0x76c07570742072006fe06dc06ba069806760661064c06370622060d05eb05c905a7058505630541051f04fd04db04b90470045b04460431041c040703f203dd03c803a70386036503440323030202e102c0029f027e025d02480233021e020a01f601d501b401930172015e013d011c00fb00da00b9009800780057003600150000) else (0x1da0e9072f903a81cc0e4061028bcc187d60c3f3075f3830f94187e60e5fb06d832fec1b60d3db069832fec1be0dbdf06d834fec1ba0dbdd06d832f741b60d3df06e836f4c187960c3c7061e2830f0417a0b5fb05d82afec1760b3bb05982afec17e0bbbf05d82aefc1760b3c10588247041620a9c105882bfb01780b00550290119da08ded052d28237b41636208db1052d58236c4157d60bb055f582bc1576a0a5042da82a414b660a3a7051ef82fc13fbe09f047df827c11f7e09f04bdf828413fb40ba04f027012408adb05ded822eec117b6093bb049ed827eec13f3e08bdb04ece822f4c12766093,0x755073306ea06d506c006ab06960681066c064a0628060605e405c205a0057e055c053a0525051004fb04e604c404a20480045e043c041a03f803d603b4039203490334031f030a02f502e002cb02b602a1027f025d023b0219020401ef01cd01ab01890167014500fc00e700d200bd00a80093007e00690054003f002a00150000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x79035816c0b3051025c124086019005be41ae0c205c02d41440a004c824811408800c78032010007103601a00b00500248110060008f907a83a81cc0c205a828be01b209903c01840b3780b805a8290126034b082400a003001000440180088003fc1d60de06782f813c09c04902280fd6007002000c205e02a814009a049a603300d805c02a814009a0490067e83ec1d609e04e02481150007e83dc1e80f305c02d40f8034ee05f02bc14c08e01744012005001f80c003e0110067f83e41ee0f5075030816a0a2d0050024411c0880085801c007d03881840bc0500268082000fd07a03b01c20cd05e01f3d01700b50590250069840a204c824812208a044ec03581700b605a828013a099049006002dfe0fb07582781380920456483081440990490228113b00d706102e016a0a2050026412409104500635c1840a204c825c12408a0425e01f008003c81d80d005501c5e01f008003c81a00aa03801a8067041780b805802bc14007f01f80def00f803f81e40e806803080dc06bfe0fd07d82781380920457203501980c506102100aa04db803c010007f03881ac0a0030b0038010006102f01540a0020bf03f810007f03d01840ae03e01bf7037819e0cd065032418c04eb883f810007f03b01b80bc03ebc03e010007f03c81a00b003801bf402e01600a30144001f20e106e03401820990307e83841ba0ba04f024811500070836c1b00d005001835816c09e04b824810c05701bc001820be05a82a4081f80ea07203841a20c905e02c01540a404e02401140840360032f00f804001fc0f207403400dc06bb80d0066832818804cf306982cfec1e60b3fb079834fdc1e60b3f7079834fd41e60d3fd0768337f41da0e5ed0758337f41da0ebef07582afa41ce0a7f7074839fbc1d20e7f50728317b41ca0c5e90728317d41d20e5,0x14eb146e13d7134012ea12a1125811f4116910f8108710310fc00f770f130eb00e670df60d920d490cf30c690c130bbd0b260ac30a5f09ee097e090d08b7085407f0078c071b06b8065405e305a7054304ed0496043303e9031e02ad02640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x30c1520a701b809fb81bc0c3047013b0c17c0bc05c02c014004097045021006e017ce057025c11e08a043013c05f0006082d41600a004c8103f41f20c105c02c0140040ff07c83dc13c097049021802de00e004001fc0e206c03081700b005702800c005fe80c105c02d41640a404a7502cc15c0ab05102280559809c0480234114084c804801a00c205502681240600200088022000fd07d03e41d80bc05a81f2000ff06082f01700af02052019006802b81400920440047083741aa0ba04f02481157c07e02000fa07a03a0173f81fa0f4078038019a0bc04f027012408a03f81f00ec07103401840b005002780c3f41f609e04e024811407bf007002000fa07103701840bc05802a81400610f03901a80cc064021008af80fc04001f40f406c02a80f2c00e004001f40c205e02a81400930007f83e41ec0d806b833c1840be05c02d414407e03c7203501900c506102100aa049cf06682bc1400910460223581700b605a828013c099049022010c08500c005b081520a204c82481140898003841bc0d806682800c10007f83841b00cf06682800c1dc0c705f02bc10e02ef007002000fe07103601840b005002780c00417104801400600110070030011e00e004001c40d806102e01600ae05002780c005fa60c705b027812e09200b5f01f808003e81d00d805c006fd82d81660a204900cb4019e0b0057828012208c0445c41c008003f81840b805802b8143e41b80d806a83341920b504c8152c00e004001840b805702a814009fd80dc067833418808c02676037019a0ca06482300996007002000fa06102b81540a0020f781fc0e3e80bc05c02d413208501a7d03c81dc0ec073039019e0cd06102a814406ab0038010007d03081540a004901078038010007f03881b00c205c02780c0041f20f5077833c1840b5057828a2009002800c00400110040016e20ae04801b80a0030017809804001100768033c1840b005102801240910450220021da0a00488238110010f405c02d412808d01a5801c008003081540a004d0248083c01c008003881b00d006102e01600a00300105c41c008003081700b00500104001fa0f407603801a80cc05e02e016a0a404c81f00b8034b883200d00580280124088008d8067832418e0c205c02d816a0a204f026412408a00c005a980c906282140d805c02a814009a00cb883500e805c02c0154088014,0x1b161ada1a9e1a481a0c19a9195218fc189917f5179f174917001676161215bb1557150114aa139e134812b1125a11f6118510d31070101a0f760f200ec90e650e1c0d850d210c7d0c270bc30b7a0b170aa60a3609c5096f091908a80885082f07980727069d063a05d6054b04c10478042f03be032702c3020401a000e200640000)) else (if page < 21 then (0xa403200d005802a8140092008002fc03c010007903a01c40d806802c0140070030be03f00fa079036015409a041dc06c035418609402a7483301900c5061021009a049e4066032018a0c204201340934c06601f40d805502681240234c06601b00b805502681240230007f83e81f20ee06b82f80fd7807c02000fa079034016006a019cf06102c01440a0049024411808a0440043e41d00cf06683241840a204c8248114048bc03e010007903a01600ae03801bfc83841b80d00648304140060f907083041780a90500103b81da0af053023805df20c905a82c015208801478033010007d0340184086030b803c010007d03881a00a0030b0038010006102e014009204100ce3830814409704902281097007802000e206c0340124060011d60689a603300d80500218047fc1c20dc06c0340140060a683f010007d03a01b00b803ce805c02dc15e0a905200a3e41c20c1050026412808700c4001fe0fa07b03b81820af03f5341c008003081700b005001078032010007103601a00b005002180c308144097049023c114084f405e02e016a0a904a00d3fc1ee0ea072035c1840a2e106a82f014009d042d340d803c01800a804800cff07e83e81f20ec05e02d40f9520a704800dc04e010fd07d03d01d80e105e01f3fc1f20c105f02f01600a004cea83241560990440217241560a004882380217c07e01f40f206c02e01540837c07e02000fa07903601700aa03ca603300d805c0268124088011ff070837c17409c049022ba81740ae0558288115d00b805802a414808701470024010007f03081600a004f01800bc0400110047f83ec1e609e04e0248115c20c105f02f01700b00206f02f814009f04b023bb41ce0b80548220051c20dc05e02741320940467402d41600a904c8220051b00b5050026412c08800c7c832416a0b00548290110028d8068032418c0c40548123fc1fa0c105f02d41520a0ff07e830417c0bc05c02c01411007083441920300100044018008c3058028011c08c0440043401860ab0267e83e41820be05e02e01600a0,0x17841713167c161815cf156c150914a5144113dd136c12e2125811e71184112e10e5108f102c0fc80f570f010e900e780e2e0dd80d740d1e0cbb0c570bf30b760b200aca0a740a2b09d40971092808d2086f082607dd0779070806a4064e060505af050b04b5045f041603cd0377032102cb0268021201bc015900e8009200630000) else (0xba85a9051027804401eba45a7051027804401eba05a7051008ae71694144022b5458104e0072d415fc13801cb4c57d04e0072bf022810c08400500180095501140840050012aa022810c00a003552045002b8183a81cc0e403501980c9d08e2e0ea07301a80cdc58dda0e403266231c82e8075980c6e0ba01d6122ea82b805d838ba20ae0176102e982a0051838ba20a801460c2e782a0051a28cbe0c806101200859841900c2024010b451984184042d1065f061010b5983580adbbc1c0060ddc6c506d016b6d83680b5b68d620d402a6b306a0153b583f80fddac1f807ced4743dd86c5db46b3d6468bcc463bcc0639cbc637c74613c70611c6c60fc6860dc205d5c1c5d3b50581b4857ded60f803c7803800fe07103601840b8058028013c0619e0c9057828012208800876037019a0c30460133841b80d706783341400990306e034018604cdc05a828013a09904643819e0af037813803c00f005001b041780b8058028010207d038fc03c01d60e906401a28010006082f01700b0050020007803800c80470417e09001b00b8021780b805a829012807d03c81d7e01c20cd06302380f007103780bf201520a702400dc04f4806401a00b00550280124022005,0xe100dc40d780d460d140ce20cb00c7e0c250be60ba70b820b290add0aab0a790a470a1509e309b1097f094d090108c20890085e0839081407e207bd078b07660741071c070406ec06d406bc06a4068c0674065c0644062c061405fc05e405cc05b4058f050504af0466040303d4038b031a02b7026e01d6018d012a00ba00710000))) else (if page < 24 then (if page < 23 then (0x10007e83e81e60ec05a81f3f815c04101f80dff81f00e606f03601ae0c605b02580ec056fd06d83601ae0d506202500a9750b520a204f016c045d00d8068033c1920880438122c00e004001e40c205502801340419e0c906102c01440a004902441140880084001fe0fd07a035417409e04e024811407cba457d051027813802200f0073fc1fa0fb07303901840a2e806c0324188097044021c091fe0f907b83a81c80c20517c83c81d40e90648308145f60da05f82781380920457d83681820bf057827012408ad705c028013209404400635816c09e04b824010c010fd07a03601aa0c404a01840ba04dfd07d83cc1cc0e4061028813c09c049022b10148094046022010be80ed05e02e016a09401a6b83241700b70500264110018c105e02e01600a003f80fc05fea0d4066031418408402a8136dc1600af05482901320880147f83601ae0d206302580adfe0fd07a03b01b80bc03e7c02d810007903b01d00b003e01c00dc04c016ed06802801220880087d82b81560a20455e01f008003f81e40d006102b80e3f41f60e6072036c1840a2fd07d83981c80c2059828813c09c049022a641120480087f02b810007f03b01b80bc03e01800bc054026e806b834019e0c904c8220091b00d0064830c110048ec06282f01600aa042ff03580c205f027d501a807402e01600aa009002c001fa0fa076035417807cc105e02dc16a0af0500103e41780b505482500fa07502ae8b06d016be01500710348126000f907403841aa0b805a81e2980d406602a00fa06c02480a00234807203501980c804201a00a004a02200254c0e406a0330190084022a381c80d406603201080451703901a80cc064021008bc817407a03b01d00e605201f00f00760320155fc1e407a03b01d00e60520195e417407a01f00f00760320155c417407a01f00f00760320155c40d803c01800a804800cb082700b803c010007402800cb882700b803c010007402800cb8821808c02600b0038010007a6821008802400a003001000588821008802400a0030010005a4821008802400a0030010005b8821008802400a0030010005,0x182917d21796170c16a9165d15fa158914ff1474140e13b8135512ff12a9125311f0119a114410d4104a10010fab0f480ee50e820e1f0dc90d730cdc0c930c570be60b900b060ad70a4009dd0994094b090f08ab085407fe079b0776073a06d6066505db0584052d04d6043f03db0377031302bc025801f40190012c00c800640000) else (0x7c83701aa0c405a82640a9f20b805a82c412807d03a8156d81660ae055828812408a01900ab31830b041420990300042e014009904982200317c07c83d416a08003e81b00b803cfc07c03901a80bc05c02d413208503a00d3dc19c0c704b824010c010b5409c048021009a010006dab061028813c04201155404502100aa04d022802be81dc0ec075832817606ae806a833c1920a204c824812208a0440122fc0fe04001fc0dc05e02b810406fb00d006102e01600a205002641240910450060021ba0d506682e813c09c049022a020fd06c035418809403e81531c16a414409e011007bb41aa0c904c822010bdc0d006783181820b00578278138092045021c09c02eee05f02ec1600af04700baf00f806b024010007903401840700370086c03541820b50500264110018f407983601ae0d506202500a9aa0c105b82801320880438062c014009704882301100870086a82f01700b505202640fa07903afe03e01c80d405e02e016a0a404a01d0069ac0a8030817c09e028d806a82d415209904b0220031aa0c905a8244110085d505e02e016a0b205200d30815c08a043021005d4c06601b00b804f0268110019840b30450218109e80dd06d83601aa0c404a0152000fd076035419a0bc05a81f2000ff06d03041780b004e026412408a0207f83681820bf04e0248115b40c105f82bc13809204566832416a0990440217fc1d80eb067833415409e04e0248115d00d706803241320880438123f81f008003f81e40ec07403701a00bc05801f7e83e81d80dc05e01f00f207502afc836016a0a004c822010a018d806082d41400990440214031fa0f905a826410a034ba057d0510278138022c405a8264122088042fc83601aa0b504c8258110018ff07e83e41e80ec05e027813809204501f2000fd07a03b01c00dd06a033017809c03e0186c00e004001fc0f206102b8134041d80bc05a82c0154091042ec02e01320930440063fc1fa0ec06e03541780b503e6a8324148099046022010bae0c905c02641280880438062980cc02e014009a044018fb03781ae0c904c821c0ad840b604502181080368083f41b00d50690310128054,0x188f183917d61766174e171216c9165815ce1578151f14d3147a1424139a13291285122211be11721129107810220f970f340ed10e6e0e0b0d9b0d110cc80c650c1c0bc60b7d0b190add0a7a0a16098b093508df0896081907b6071f06af064c05e905a00554050b04a8041e0386031502bf0276021301bd015a010300ad00640000)) else (if page < 25 then (0x1fa0f906082c014009902057f05400a33c19a0b005002441100878003f41d80e106a82d40f97c07e02a01000740360170078028cf06102c01440a0049024411e08a0440043401840af05102801240910450220021f20e1060826412c091044006220090028012406002f008803000f7e07f02a0100076038817807c02f0146082fc15003f0144001820be05c02800810007e83d01b80a0048823811007c0085f01f808003e81e40d805c01af4832415007103480a35c1920b805a828013208700c6b83241840b805a82881400990490228031fa0f907a03b01b80c103e520190068030815c0a0049004001e900c803401600ae050024802000f2e05701c409e03e01800bc054011d0057828012208c044021ec008003f81840b805702a81400415502900c804501a00b0050027813409200a0047403841920c404c82441100488802400a0049018008002200597044015c09002800f806002f013008002200e8003f41f20f406e03601840bc05c02a414407c03c5801c007d03c81840b00500268082c00e004001f40c205802801340418e418404200eedb067832c09a04be106a83341920c604c8220091c20cd058028012208800857f06602700995fc1b60cc0265e41e008003881b80d8068018554088024011405001800bc0400110050022f80fc04001f40e806c02d80f37817c0a7050027c10fb00c205c029c1440a004c825812408a00c554088024011405002780c00400110050023841920b0050024411c08c0445c02c01520a4047821c05140040010407803701a80c005e020aa808a0050018009f20f207503a41840a9051554054829c11402f013802af00f804001e40ec06802c00d6000f906082ac132040010f7037819e0cd063023809d7c07e02000fa06c030815406b7007801f40e20680308140061fe0fd06082f01700af0206c03141700a004c8214031b80cf066831015604cb803c010007103701a00a1c0c0e406a0330193e01c00d406402e014009904a02200b00188003f41e80ec06d82f00f9748afe0a204f0270045980afe0ba05102781380228003041780b805802640c2021008c40120050010004401c008,0x188d1837181217bc176516f4166a15ed158a1519149b145f14151397133312ea128711fd11a7113610c510540ffe0f8d0ef30e900e2c0d940cef0c7e0c0d0bdb0b9c0b390ae30ab10a7f0a1b098e092a08e1085707ca0767071106a00661060b05b2054e04f704a1043d03d90383032d02e4028d024e01c4016d012100c800570000) else (if page < 26 then (0x6683241840b5051026412408a042c001fa0f907b035417009903c4001fe0fd07c83981b80c205e02880f9880c2054828813209404902301140858802400c204d0180080022008ddc57f0610288084022ddc635061027c08401d88024009e04d0180080022008a001fc0fa04101c00dc060020aa80cc04802280d805c02a81340920300100044015700af054829011008701455404500bc02200f0050012900c803401540a00490230023fc1f60f507303901840a204f027012408ad506682a4128088042ff83e81d80eb06d833c155fa0f207683981840a2fd07d03941c20bc05a81f3f41ea0f207683981840a2d805c026412c08802a805400b4806401e40d00550280124022005bc03e0100079034015c07003700cde01f008003f81e40e806802b8156980f006601f40c204d0220046aa044012008a0278124060020008802aaa02280920110050026000fd07d03e41cc0dc06102f014407cee07682f815e08e0176b02d812e092047815c06fe00e807003601ae0d506603241880c2051026412409004502200a0048a603c019807d030814009a04400653019806c030815409a049008ea83241820b50500264110018a002000fa04101f00e0060020d506482c4128088042e783341840a90510280124091045021fd01b80d806a832416a08502a7e83e81e80dc05281f35c1a00cf06483101840a204c82481140488802400c204902080c002200c0047a83a81cc0d506102d4145f40ee07603ac19e0cd05de5e2d3828807402200f7903b41cc0cd061028ae00f004001fc0e2068030813e000e106e036019e0a00305f81fc08003f81d80e206102780fbe01e008003c81d80e206c03401600a00380187f03c010007f03b01c40d806102780f8061c0c2e00f004001fc0f2072038814006198015003a0140078039ae0d505c02dc14009904a00635c1aa0b805a828013209600c7030b803c010007f03c81c80e206a0320143d01b80d806a83081700a205002641280920450150031f20dc06a83081700b505102801320920450150031fe0c105a82c014009902070303c81c80e206a034e082f016e0b00578280132040e806b834019a0c906102881320920450123f41ba0cd05d027812408a8003fc1820b705002640812e05701fc0e203b01800bc04d5005a01d00a003c01c,0x1a4719d7197318f51878181417c8177c171816b4160d15b7155e14fa1470142713d11388133212dc127912081197112610c210420ff60f780f2f0ed90df40d830d1f0cbc0c580c0f0b920b2f0ae60a5c09eb0995093f08f308aa084607ef077e06e7065d05dd0591052e04cb043e038d02e90293024701e4015a010400ad00490000) else (0x4401200710268080022008e1064830412208c04400435019807d03c81c40b005502801340880140066d030417e0af04e021f8419a0b0050024410e010d805c02801320940438063f81f20a104381fbf41f20ec06082d416009e04e021c0f8040fe07803981bc0d0067833418c0ae04701c409c02fb083c010007103701a00a1fa0fa07a03b019a0bc05d027812408a03e7603a41b80cd0648230098049cc04801b00b8050026811006002000880300111106601b00b805002681100194c06601f40e2055028013408800cd806783341920c4044021c091fa0f906e03341820b503e4001f20e8070835416a09903c5c01e008003881b00a004f017fb82e816c0b30510248065f20d705b826412808800c53019807102e014009a0440067e83ec1f20e90548278138087fd07c83b01c20dc05a81f2b80e205002780f806002f013008002200c00453019807103081540a004d0220033b01a20cd06282f01600aa05252019006803081540a00490088016000fd07a035419a0bc03e5801e00e006a83341900c4052824010006102c0140098020f007603801b80cd064031012008c0280133a01c20d8067832411008702444012004d02480c005e011003dc01e007103701a00a004d0185e01f008003c81a00ae04901c00deaa044012008a02780c004001100600280117007801e40e204d0248104061c20df06782e81380920457403841b00d506483081440a004902441140880240043b51c0ff41f20e106c033c19a0a0030578280132091046021c0210007c83d01b00d705b82640f1fe0fd07c83b01cc0e406102d414407cd806a833c19a0c90630220091f20f607a03a01b00c103c7f83e41b00d7067831812c056f405e02e016a0b104a00d2000fd07c83b017e0bc05a827813809204501f2900c803401600a0049022001e000f907b03601aa0c105a81e35419a0bc05a828013b0007f830416e0b505802825c0ae03f81b806e030017809801dd00e106b83401920880438122aa02280320110050027f41f20ec07083701780b503e5801c0080030816c0b00500106602d3836c14403a011007b8419a0b0050024411c088d505c028013209604400636018209904b0250110018fd07d03d01aa0cd05e01f3fc1fa0fa07a03b018207c,0x19bf19681912187b183217dc1786174a16c0161c15c5153b14d8144113dd136c130912b3124f11eb1195113f10db107810220f8b0f1a0eb70e460def0d300ca60c430bdf0b7b0b0a0a7d0a1909c3091208fa0897084107dd076006fd06a7064405ee055604f2048e044503ee037d031a02ce026b020701ae0158010200ac00560000))))) else (if page < 32 then (if page < 29 then (if page < 28 then (0x17d07802000e206e0360140061c0c0f2075035019806bc0c0e4071036819af20f004001c40dc06802867832416e0af04c822010fe00ae04001c40dc05001f00f405e026f906a82f016a0a404c80d3e41b80d506682d4132054022ff83f41f20f707303901840b505101f3f81e008003f81c40dc06c02f015c0a004101b80c3c0120071034014009e04d01780800230007c83a01aa0b504c81e3c01c007d03881a00c205502800c0040019fd06e81840bbaa0c905c02d414009904b0223c01c008003881a00c205802a8134060020ff07c83d01d00d805c01e2fc1700b705382801320940440063f41aa0b50548264069c20d505c02d414009904400635817e0a704b824810c016e106683081600a205002641240910450043dc17e0b60598288124032d80680324188097044021c091c20c9050024411c0880085c01e008003f81c40d805001800bff41c20c105c02c0140040c705b02b814e0a20136a8324152099046022010b7008803c012008003881a00a003001000440114806401a00c205502681240110007c830416a0b00500103e41c20c105a82440c2011a4035419a0c806281a00b00500248022000fd07a037016207cb803c010007f03881a00a002fb803c0100071034018409a0308003fc1f20d806b83541820b503c6683241600a004882200217007801fc0e206c030813c0615fc1f008503c57f07002140c11a085026001be41c20c104c8250110018fd070834019a0c40460133841920c105c026412c08800c7f03c01cc0de068033c19a0c605702380fc04e8803401600a004602200a00300100044018008aa808a02480640140098003841820b805a82440c2011d006683041400910470223f41f20e10668324140060be03f00fa071030815406bfa0f907403601820b503c7c83541780b805a8214069aa0c905b82d41320880438063841920c206082dc144099049022810e018fe06f833c0fc06102fdc01e008003881a009e02f008f0835c1840b805a82881400990490228110018b803a41920a904001c409a011ddc5a706102880b404201d008803d70074832415208003881b00a0030cd06483081520a204a0248114085,0x18b1184d180117c2176b17151698164215df156214be144113ea1360133112ce124411ee117e113510d2107c0ff20f9c0f390ee30e720e1c0dd30d7d0ce50c810c2a0bd40b560b0c0aa80a4409d3097d091908e708b50886083007da077706e0064805fc0598054204ec0495043f03e9038602fc02b3024f01b8015400e100700000) else (0xe406a0330190084022005001800933021008801400600243c0840220050018009600aaa0920480042bf154c12409000844012008402801100600140090030012d010807402f011007002200f0050013f81f40f6066032010804401e00e002a2c09601b00780300170035481a407202d01580a60429902c80e403a01a00cc045aa0cd05a8264110085e8070836019a0c906102d414409904b8248114048afe0cc0265f02980fc06602000fa06c02d814009a03c0065a82bf83501840a204e015007402200f53019806c028013408802100ef0303f81f40ea07103780d6000f907a03a01920c104c81e2c0140091047022010a010bc05a82c01540a004882381100850087c835416a0a004c8220031ae0d505c02641280880438062f80d506082d413208504001f40f206102681078181c80d406402b812408f7907002000c205e02c0140041e80dc06c035419a09402a0117fc1fa0c105e02e016e0b00207f83f41820b705a82c0141fe0fd07a03b018209e04e024811407c8003fc1fa0ec07303701840bc05a82880f99009003401600aa04d02480c00400110044001f20e106082d416002100c8046fc1780bb05c02d414809401a7902fc16c0b305102480650007f83dc1c20dc06c02fc140060f9070830416a0b004c81e4033aa0bc05c02d410a07501a50010006d02080f807003001070303f81c80e206f0326c02e014009904a023c110087d706a82e016e0b504c8220031f00f004001f40f207103401600aa05001c00c3f41c20d806683241820a00307c03c010007f03e81e40e206802b815406002fff070830416e0b50580282e20f005702000e206e028010407c03801800bc04c020b8820008203e01e00e0060020ff070830416a0b00578280133f80e004001f40e206102a81400920350107f03ec1be0d606702780bd7007802000e206e02680c0023fa0f907403841b00b805a81e3fc1c20df06082fc1380920455c415c090037014007c030017804401c008ff070830416e0b505001037819e0be050027c12c08700f5e01f00f506a82d41000790340160071fe0e106082dc1320408883e010007903b01a00b0038b803c01000710340134060011d805c026412808802080840234c06603140fa07102a814009a00c8003fc1c20d80678324140060,0x1a1419a5195b191118d218931816179a171e16c71670161915d0152c1507146f13ef138b133212ce127811fb11a5114210aa10510fed0f8a0f270ed10e540dc90d3f0cce0c6b0c150ba40b410aeb0a870a3b09d8097508de087b07e4078e06dc06780615058b053504d1046e040b0380032a02c702490200019c013800d500640000)) else (if page < 30 then (0xafc0920450210014004e006602000f2071030815409a0440100047c01c008003c81c40d006102b813c05e020008f903501a60cb06102480a5fe0f606c035c19e0c904b015b501900790308167341880c20548288132094049022810b700b505902500f207502af002a414e08403000dbf010c08403e5201900a404a023011008503401600aa0500248022d810c08401b700218108060f006402000e206802c015409a04900880235010c08402a7d03b81d80eb06782a80d404bf807803a41cc0c805c02d41640a904c82140d1f00f005e02e016a0a404a02000fa07903881a00b005001c00c3e01e00bc05c02d41640a404a02000f207103601a00b005002080c3f41780b805a826410a07903a8156e20c8034016009a0490088017c01c20c905a82a013208804282000d00300140080022008d806a83341920a8044021c09c0480145301c80d4066032010806c028013808800d160190088026e010107c03c01c208003c01a00a0030017f8024010007103401340400110047602f01760b00578290119e009004001c40d804f01800bc0400110064b01c80d4066032010806c02200f006002e006f807802a413208903480a3e015209904481e2200900388134060020008803abf052019009204502180d0058028012408800af005b02d413209004282000d004801b00c005002000c0047781b00c304b022810c08402b6f03601ae0c304b015b34148094046022010a045d405701680a804201d007002200f0027c02a413208a04481e3501140860420153e01e00e9073033416a0a404c82501100850346c02e01400990498063e01e00e9054826412408a04481a3f812408a03f0124022009a603300fa07102a814009a00c002dfc1e008003881b80d0050afe0fe03f6202d41620990440217f81f00f006b03501980ae04001e40e80710340140099f00f004001fc0f207403881a00ae05502800bfc81d40e906483081520a2f006c03201700b5054028013208a04202000f206802480c00500180088023c01bc0cd054024011408904202000fe06802480c0050020008fc02f01700b5052024c082039990448120051c20d8066830c110048a802d010407a02800f57c2a9824abf15541253302d00e803c01c00543c0b403a00f00700150902d00e803c01c0055a02100e804401e00e002800c004,0x1a841a3819ae191718c1185e182217a5174f170616d71632160315d4154a151b14b814211356127e120e11aa10ec106f0fe50fb60f2b0ebb0e650ddb0d440cee0cb20c4e0bb40af60a930a4a09f40977092e08f2085b081207a2074c06db0684065f0616056504ce0478038602bb0258022901e001970172014d010300b9006f0000) else (if page < 31 then (0x3841b00b805a826412208804281840231006a027812008503881500a004d02100bc040011ff07d03b01d60cf06682abf01e00cc049024011408403881a00c204c0248080023fe0d0067832818c0c3047013bfc1be0d0067832818c08e0277803b01c00c8062024812008c04502100f206803081740aa0500260124060020008e6832411606102e8154099e00e0068033418608c04001c40d006102c01540a00300107803b41c008003881a00c205c02c0140060020d1066832410c0840274441e008003f81c40d0050017f803841940c9046021810807903881a00c20550280130082030cf06482dc14c099049022810e00fb883200f206802b814009e04900470835c1700b70500264128018f807802e016e0a9052026412408a04480b80519c086042013b601700a7050026411008700c7083541920b805482901240880430210098028f006402401000710340160092044017804400fe009004001c40d005002780c005e0110060022e00f004001c40d00490180094023c20dc06a0320144092045021810804e0267b82dc0f2077c804801e40d005502801240600200088016000ff07e83b01b80bc04f027012408a03e49022c1080060027083601860880260123e010c08403c7f021810807edb66602d415fc14409e04e008b841920a904c824411c088042d301920c504281c40b80550268047a41920a904802000e204d018008002200ef006702b812008a04302101000710280134040011d805c02801320930445401ec0b403f01400780396a0a804c82540a8028f007403801b00cc064831012008802801222009002800c0040011006001e020ff068033c1940c6047013bc01d80e006e033419009004482140a004cfb05b02d41660a204900d73010c0840267c038010007f03c81a00c205802b813406a020d806a82e016e0b504c822811008403c81840b35501e009004502000e2068026808003201100557028412008f045021805e011ff07d03ac1b80cf0668324099dc0e906f033c19a0ca064831409df80f807203501780b805a82a413208503c80d3f010a07c021001b901a80cc064031418404d024fc03801a80c805c02641280880308160042011f00570240100071034014009e02f0130080023c80d4066032018a0c202a8123fc1be06102ff602f01600a4045f7034018602f008803ec20f004802000e206802800c00400110046602481140840260013e01e008003e81e40ec07103401600aa0500187c03c010007d03c81d80e807103401600a0030,0x1c9e1c211b7c1b261a751a1219af18a3184d178f16f816af164b15801510149f143c13a513761313127c11e5114e10dd105310240f9a0f0f0ed30e8a0e5b0e2c0dc60d630cf20c680bc40b7b0b250adc0a5209ee098a090008aa087b07e4074d06b3065005ed057d04e604aa044703b0031902b60287024b02020177012e00970000) else (0x15406a01d00e605802b8154088014e006602000e206102a8134092020008fe83e81e80e606e03601aa0c205e02cc14409403e0153f01f20e006a82d414809904402140fa06102a0117e41a80b704c825011006102c8150093f20e806a82f01700b705a829c14809904a01e2900e106c03201700b504c82441100850340140092039008d801fa0f907a03a41c00d906682f013208003e01840a0020880240116084028012406002f010004777030814409204502100840220050013f81e00e0061028812409004502000e2068030012405e020008fc83d416a08604201f2a4132092044802ff41da0860420132980cc04302100fa06c02a8124023c20cd05a82741334d07c83d416a08003e81b00b803cc804801a00b005502801240600200088017841b00b504c82581100410108047c013209004001c40d004d01c8080032011f907083541880ba05a82781320920450153d81bc0d8069031810c08402b450218108043f607083601ae0cf05b82640ac047aa408604278032015c092048022810c08404001b80d806802d01600aa04901f00e806001e00e00472010c0840247a03081780b805a829014408a0430213e01e00e006a82d415009904281f40920410140047f41aa0b805a82140690007603841aa0b505401f005148088032012006802c0140092020008802000f4806401a00b0050024803c010007aa80f0076038019a0c8048021410007103401840b0055024810402200a00470837c1740a804e01c40de028fe06702a00e206f0146702a00fe07103780a3801a808003a01840b805802a8140060020008803800bb80cd05e02d414009d04c8073801a809004001d00c205c02c01540a0030010004400bfc0a803c81dc0ae028bc05201f00dc06c03541900b504a02000f207603401600a8050024802000bc20b805b82a014009904a0158050018d404201e40b805802a811006a00c0040017b81a00cf06302fc13e08e0277c032015009003c81c40aa0490180080022005a803f816808203f0140072b812008003881b00d004f01800bc04c020008f0032010007903401840ae04f0248080022008d604302100adf00a905382100f00368003f41d80d505a82a41320960440156f016a0a904c82500f207502ad7f06a02e814409c04281500395fc16c0a204e00dab810c08401755407302d815c0a90538288114086017802aaa032012008a04301a00b004d0248110060020008802b841ae0b705a828013208800c4001c20de06e0340132060c8054829c10804801b548264112023fc078021810807903401840aa05002080c3c015c09004001c40a004f0178098040011,0x1df51d841d071c561bb21b351a9e19df192018a218221757170e16d21696162515e9157814ee147e13f4136a130712d812681243112a10fb107e0fda0f910f2d0e950e240d2f0ccc0c830c3a0b890b260a750a2c093908bc083207cf073806e2064b05b40585053c04be045b03f503b6038702fa024601e3018c01430114008a0000)))) else (if page < 34 then (if page < 33 then (0x3f41f20b504c82140fa0198003fc1fa0f707a03841b80d805e02800f8060f907503981c80c205e02ec1700b50520288129f20f007083341900b50408120083fe0f907403601700b503c01d7c015c09004001c40d805002780dc05e0110047f83f41f20f7073039016a08703e5a9067027810e04e00f4001fe0f907a03a81c80d806102e01440789b02d816607601f00ec06e02600b7c838416a09204381f0098004f9070832016a07c0260123f41da0e606102ec16a0b30514001e00e106e03601a20cc06402801200600287203501980c805a829013208c044021409a049fc078035019008704001f00f207103401340230007c03a41c20cc06482e016c0b5054829c12808603f01f00f006c028013406002601000473c18c0a604f82641100878003fc1fa0ec07082e816a0a004f026412408c04501f3b01cc0e106c832018c0bc05a823810e07c03881bc09002fbc832012006802c0140092020008802000fc20db06c035c1aa0c405d02781280920450153901a80cc0640314184049bc03e01780b5054826412808003c81a00aa04901c6382d482b814402e0117083081700b5051028013208803c8164092018f807203501780b805a82a413208503c81d40695501140470078028009f00f006402f01700b505802a413208804301a00680289b02d80fe07902080dc04c0168803541920b5054826411008603e01400680300100044019fa0e106c03541880b504a0153f8198071037813005ff60b6059828812403701afc03c010007f03c81d00e206802c014006e02ffc04301f000df808703e0013e01e008003e81e40e206802c01540a00370186402180d0055027812404c016008802000f9a0b505702a411008602a00bb841b209902b0153841aa0b805a82801320960445c01e008003881b009e02f008df81fc08003f81e80f205e01f00dfe01e008003f81e40e206802c014009e03801bfc03c010007f03c81c40d005802800e006e02ff807803201700a905182200d0028a403f81a80c804902280fc0790340140092044008f083341700a9052026412208804380a3f81e00ae04001fc0f207603881a00bc03e01800bc04d7807c02000f206802b8154070037afe0fc06102880f95007b02f80e805001e00e5c413807d02a80f004001d00a0033a01b00a8044021c0e20510140047f41e00e0064031015009004602000d004901800a00400110045f81fc08003f81e80ec07102f013fc019008003881a00c205502480c00280110040017c019008003881b80d006102a8124022005f007002000fe07103401840aa0500278082000e106c034019e0ba050027012408a0307e03c01c008103e0107f81e00e00408107fc1d80eb067833415407b,0x1ece1e781de01d491cd91c761bdf1b6f1b231a981a2719c4196e190b187317dc1745161e15c81516145813cd133612e0123b11ef115810c110750fc40f600ea10e3e0df50d9f0d080cd90caa0c130b890b260aea0a870a2309b2091b08840814076f06f2064105d00591053b04ca045a038f031e027a01f0016600db009200560000) else (0x1fc0f0073037819e0cd064831815c08e038813805ff20f0074038019a0c9063030814409904902401140880280123f41aa0cd05c02d816a0a9051026412407c01bff02b810007f03b018409e03701780980237807e83e01700b504c821410007903401840aa037bc03e010007903a01a00b0037aa80f807803801a80c805c02d4132090045022010808003c81c40d006102a812402200aaa80f0064022810808003881a00c205502480c00280110050023fc1fa0f807a83981a80cf066830816a0aa0517f83a81c80d806b833c1920c205102580ade00e005702000e206102e01600ae055028013c06e030017803bf81f00e606f035c1920c605b026412c07602b7f03c015c08003f81d80e205e02800f806002f0137603a81780b305802b81480a2046022b541920b805a828013208800c7403781ba0cf066832418c08e0440138091d40e906d03241840b505982a414409e04e0248115fa0f8076032016a0b005502140f006803081540920300100046900d5064029013208c04402140d00500248118011b00c805a82a413209604401e40c205900c7302d815c0a7051021806e007f006a83241700b5054826410a08003881840a004d01800a0040011003dc4120050018008002200c003c001fe0fd07c83a41c00b805a82a413208703e01e00c0055028004400b6007c83a41c00b805a82c01480a204c821810808003f81f00aa0500248083f81f20b805a826412c08804381f80a9f20d505c02d414009904b0223c015c08404001c40dc05002200f806002f0130050018008002fc83c01d20e006402e016a0a9050026410e08003e01e00e206002480c005e0180088017fc1f20f007483981c00c805c02d415209904382000f8078038818009203000880177819a0c605702380fe071037813805df20d806a82f016a0a904c8258110079f807002040e2041b804b81e00ae04001c409e03e01800bc023fa0d5066832416a09902a7f83b81ae0cf066831811c04ea603300d805c02a814009a00c002f803a01c00d806883341920c604802200a00488003e41e80c905a82a41320788003e41e80d805c01e00e2069024fc83b81c20d706783341840b5051026412e092047022810a04e02600d2f80fe07e02a010007d036017007802800f0073f815007d03d80a003c01cfe07802000fe07a03881b80d805e02800f8061f20f007083601900b805a82a010007c038815409204401800a002200c0046301c80d4066032015809c047021008800d5405a826412a07d03a01600aa04d024e602100b8050026811007a014006002000b5007f03e81ec05001e00e7c838419a0c905a82a013205401478033010007103601a00b805002681100600110065c419806c02e01540a004d0060017a01c20d506683241320880245241f008003c81a00ae05501c00df841980c805c02d415009904401f40d005501800a0023f20e106682d415007c0147083081700b5054028814009904902281100560140063f81e008003f81e80ec07103701b00a003e0185f02a815208e04302100fe071037f703781a00a905102641240890277f03e81ec0d4066032010804401c008803c014004fe07d03d8154092047022808803c01c0055a7061028812408604201fc0fa07b021008803de40da06b034c1840b504c824806a019,0x256d24c923fe236722dd223821d420b81fea1f531ec91dfe1d671cc31c461be31b591ab519ea194518bb18581773170f1629153614b91456138b1272116610e9106c10300fa50f4f0eec0e7b0de40d800d0f0c2a0b920b3c0aa509b3092908ab082107cb075b06b7064605e3057204c1046b03ba032302b3024301a00117007d0000)) else (if page < 35 then (0x1e40ba05b02cc14409201d80df981840b605702a414e0a204f027012408a04300dae016a0af05482201080360147e02a414e08403e00da000fd07a03b01c00d406602f014009c048823811007c02a8134021f40dc06d835c1a40cf065016bf41aa0b805a82c8148094f906402dc13209404401840b20550246602a414e08402600dad5053019809c04802100d805c02a8140038010fe07802b812008003881840ae05001b80c004c010fd06682d414009d04c8073f419a0bc05a828013a09900e58419805c0280134088031f807482a40e20699702b80e206b01f00c005e026d405b02b80a804101fdc41f20ec07083301900b504381f00e206802a814009a04900c8032e20ae03700f806002f013003b981860b605702a414e0a20435e01f00bc05c02d41640a404001e40ec07503401600ab7007803381980ae04001c40d00500187a03c01d80e106883381980c806102f01700b50510280132096049022811008003e01c40d005502480c00314806402200d005802a814009204602100a0044018008002800d0007c03b01c20cc05a82c015c0a4051026412a09004202000f806802a812406e010f005a826412a07d03c81c40aa04d0248104061f20e106682d412007c0084001fa0fa07303841840ba05a828813c09204501f3841920b8054829013209102400a0021b00bc05b82d41520a7050026412808801a7e03841700a905202640f80480140042000fd07d03981b80c205a82880f9c20cd05482801220880085c028c1320280085540450134092045005001a980cc03e81540a004d0248033c01900a804001e40aa04d02480a00237106601b00b80500268030012005f807803981b00d0064831815008803c81c4091fa0f407603701780a803f01f0051fa0f807a83801ba0b504001e40d006102c014006e020fd07c03d41c00b504001e40d006102e01600a00370107c038010007903a01a00c205c02c014006e020d8054022010e07903881a40a20480140047fc1c20d8068033416a0a804c81f005155016a099048822811004d0248114015550114057024811c014004aa811005a826411408802a814009a045018008002200ab003a01c00d506682d415009904001e40900280100047541700a804c825011008703c81840b2028bc03e01780b805a829012808003e81e40d005801bf803801aa0cc054826411008503e81c40d00610268124040011aa05201a80c802f81700b005702a814009204400a0023c01d20e0066032415209004401f40f207103081340900420140088040011005001be41780b805a82901440990450218108054f406c03541780b805a82901440940450218108054a4038019a0b5054826411008503401800b00550285201f20e005c02d41520a004c822010806803000a0030011e006483081700b5051028013209204501800ac018b803c010007d03881a00c2030008ee83601700b504e826412c088fe07802b810007f03881840ae05001b80c005e026f007002000fe07103401840b8058028013ff81e00e606783341920c605702380fe071030817c09c02f,0x22fd229a21f62193214a2071200e1fb81f3b1ef21e581db41d5e1cfb1ca41c681c041bbb1ae21a7e1a1b196918eb179116c515b8152114cb142613a9131f12a2123111db119f114610e210650ff40f5d0eed0e3c0d8b0cf40c6a0bed0b6d0b140a6009ae0924087f07b4070205f6056c04c80423036402c0024f01ec014800be0000) else (if page < 36 then (0x7f038010007f03701840b805802b814007c037fd07d83e41820b605a82901440990490217e41e00b50540284132028fb06982cc13c09c049022be419a0c105a82a00f806102e80a2c20cc04801b00b805002680c0040011002f8038019809004001c40c205c02801340920300100044018008c005a8264051f20f407403601700a803f01e0051500a004c824411808701700a002155016a09904882281100550248114015920c5054013408a0288003f41e80ec05e01840ba04daa8091047822809e00f0056a033019007d038817c0b805802b81540a004d02480f006002a002f8038019c0cc06402a014008804001840b805802b81400600280087803801980c8054028011008003f81840b805802b81400880300140043f41ac0b605a827812e09204301f406bb00c205c02d41500a2050026412408a0440158050018b003f41e80e0054027813809904a02000fe06102c01500a004d01400838019808003601840aa0500268124040005b803c015c0a804001fc0e206802800a3f41f20b5054026410007c03001240820280087c83801980c905a82a014009904001b00c205002080a00420108003fc1fa0f907a03981c80d805c02d410e07c03c55407c83c01b00cf066032412208a044021c100071030817009a048018002aa014e08701780a004f0007e83e81e80bc030817409be80dc06d835c1aa09904a0152a00b404101f80bc05001ccd05782a0140091046022009c028a683e01c00d404001e40e806102e015c0aa05002200e2e00f005502a014c09104702000e206c028013c060028fd076034019e0cd05d02781380920460228099c00cc04001e40d806102a814009a020002f403401920a804c822010e05602400a3c01c008003c81c40dc06102a8134060020d5068033418c0a804c8220090028d805a828013e099044021c031fa0f4076037017807f03e01ec0774807083201700b5054028013208803c81a00aa0500278134092028002d201c20c805c02d4150099048823c108079034014009a0490147083501a00cc054026411e0880438120051f00f007082d415209904202040f80410140042d415209904802101020410140042a41440990448043c01c00d106603201840b0051028012409104782281100500087803801980c805802bc14009104602200a0010fd07c833416a0a904c824812208804281f0050010f906a82d41320910440184082021b0055029814807003581a80cc064024811408804202000fa06803081600aa050024810805001800a0040018006a4032011006802c014009204402100a00440180080034014009f907803a41c00d406602e01520a4050026412208804382000f806102480c00500180084001fa0f407003501980bc050027012208e04401f00c2010f907803801a80ce06682d41600a70520288132092047823011408604202000d00610280124083fa0cd05a82c01540a40467503381560a7051023c1140860427c82d415209904b022010a05902a8127e019808003e81e40d005802a814009a04901b8033581840b60510278138097049022810c036c205b028813c09c049022810c0360037d03c81dc0ea06a02100dc04400a00300133012408a0420154098049022fc03c01a80cc04001e00d0061028012406000c,0x251f248823fe23a8235222e22257218c215d20ed207d1ffd1fb41f501ef71e1f1d471c621be51b341a4e19c4194618af17e4173f164a1601159d153a14e4147413c21310127911ef117210e8107810150fa50ebf0df30d690cd20c620c260b5b0ac40a2009b00848077c066305a40471041b03ab032e028a0200018300fa00970000) else (0x3c01d20e0066832418c0a804f027012408e04502000fa07103081700b005702a814006002800f0073e41e00e006682d415009904001840b80490147c83c01c00b5054026412008003e818409202f0140080023d60cd05e02c015e0a40467f83e41d00d806b8304170078f007002d41600a8050026410007d03081700ae05502801240800300140078039f20f006682d415009904882000c205c0147c83c019a0b5054026410006102e00a0021f20f006682d415009904001f00b8028,0x5de049e0407034902f3029001910107007d0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2313 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (7424+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7424 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7424 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7424 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7424 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7424 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7424 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7424 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7424 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7424 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7424 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7424 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7424 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7424 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7424 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7424 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7424 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7424 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7424 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7424 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7424 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7424 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7424 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7424 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7424 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7424 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7424 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7424 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7424 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7424 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7424 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7424 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7424 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7424 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<7424 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<7424 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<7424 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 9, refAt (2304+i.val)<7424 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2313) : refAt i<7424 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7424, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2313) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7424, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2313
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc81055682034156602b5056880ba4057e0ab7049e8289c14e60b2105668039406560523022e811aa0a67013f0403820e409a20dcc8138c01ec0de611fb000c8018c0dd2013f0403820e40d6a0c7d07448198c0cca11f101d88235418060c1d0634822e4116e08c3036f8134414aa02710104808341b2a06f68268c1ed40466023d0637844ec144d02718379847ec003200630374804fc100e0839035a819940dca06cb08f880ec42212022b06ad80824041a02190375837a41b2a054b02a481be40a66057704bc80f1c076e0ce10137c2264098e0a928031c1ba4027e0839035a831f41d1206630332847c4076208d502418122409260497037781bb40dce0a71066683ff401be01fb00af8049c00f6010d00f480584038a111700ad81be4065a009b029283484191d001988fd81ad40cca06e50365847c4003206f10031808be0d2e00c384638375200c700190378847ec091e11f102c4827141fc206f30900820dc0d6a0665037281b2c076208d504038192c0dce0e9106cc8427419fe04490428824bc03ae06df0031804e4202606eb06318270c099a0d35026881be40dde0219011780b1405ce006f063482044145600c305f98153c04e20c6c8037c31ac0766026f03704018e23e211fb000c81bc40c960e910372819940d9606b50373833fc10a2055d046a80ec40b120fe1024781124125e01d7036f8198c18fa0e89057781bcc240208370031801ba0abb058904638342413ea085b0211c179c18e101d7846182ebc07b1006f83d881bcc100e06f104e281ad40cca06e50365812740f4a0ec70173800140dd60d8f04e181b840df200c901374018e23e20019037881624091e11fb032581b9c0892092f0372819940d9606b5067f8214414ca0d9903798201c138a0fe10900820dc0762079b036f81274058a02e700318370418d208c700eb4018e0dca0665036581ad40dce0cff042881124213a0e9107f0847c40b12048f01d88204400c6006f051583f6c17e602b502a78152410c60331084f813f408220899037c8106c0aba0b6702bc8108c14d3082705f34075e0dbe06f3035a8199423e203b106358228c113203b301db81b840df2026f0375841d403ae004f06308137204df06f90266813440dde026f06364192e0de60807000c81bc423f6048f08f881624138a0fe10900820dc0d6a0c7d07448198c0cca06e5036580ec411aa0ccd00a28192c101609f501ec8132c0dbe049d03d2808cc12b2087502268179c17460a2586d08266e0f620aee8265c1bcc0d6a066508f88387c175e03b501dc81be4099604c907dd81b841bda06ee840dc0b9c17c507a583798201c0d6a0c7d07448198c0cca07a48405c1bcc100e06b5063e83a240cc6066504618231c0dbe07a5861a808cc0939064b837980514003206f108fd8123c23e2058904e283f84240206b5033281b940d96079b03258231c12b20d0904fa838fc17460a4107ed41e6e0de60807041b81ad40cca11f101d88235411860e1f04fa80f640df200d50031801bc175e03b501dc8427c09920fbb0370842340ca7026f03774192e0de6014503328198c0d6a0c7d074483334100e00190378847ec091e11f102c48271424020837036f80964102200d50031801bc093a02c5032481bac1a5e09c3085641926100e001f010e8384a093b06f10379808ac1ab6021903758270c0df10259836f81bcc028a0665033181ad418fa0e8906668201c1fc211f101d8831a418d6049d037c8086404560e1301738007c0dd604cd069a813440dde03b30636809bc0dc10019837984804106e11fb035a831f41d120663033281b940d9611f101d88480c100e01470902843f4091e058907f0800640dce0e91084e833fc08920851057781ec404b2064904fa820440ca6061d0325831841b520a11037780cb41cce086300b58318c08220c1701ef808cc04820245016282c2c02b2002f00f580ad41036079b00e3832040ca3080b05874192604b2120303328198c0d6a0c7d074481b940d9600190373833fc15de07b10428843f4213a0e9107f0847c40b12048f090281bcc028e08070900820dc23f603b1045c822c4118606df076381bac14d20d61027e8318c07b60c17011980904048a0c35000283184142206ef0198805ac18a60b2f037c8096c049602b985d5841ba04b30665033181ad418fa0e89037281b2c003206e7067f82bbc10a210fd084e83a4423e205890247848140de6120300a38201c240211fb01d88235400f600650038801dc03c20c030512831a4197e0c6105088363c116a079d03cc81bbc1cce06e106318305c04820b2f00ac8096c04b2024b00a48153c073e0c81004a8374a003311f1087e81624091e120503798480c028e08070900847ec0d6a0c7d07448198c0cca06e5036580ec411aa0ccd05128382c13ea03d9031d820440ca20649030e80ae4189a0ccf0600830d4184a0aef037581e94003206df03ca80ca4134603c101dc80d6c133610af019f40ae6100e0837011980ae422120bf308584382e0cca0663035a831f41d120ccd02c481bcc028e0807041b81b940d9608b904588230c0dbe0c35011980ae42212022b06ad80824041a021903758385c0a960549037c814cc0a4a0979080082772144b0fe103798051c100e083708f880ec411aa007b0032801c403ba0c0306348230c18d606df024e81be40432109f0854412760dbe06f3035a819941c1603c701db81b8411320a25083a812740dd6120f821f813da21fb120503798480c028e08070900820dc23f606b5063e83a240cc60665037281b2c23e208d5090781b9c19fe0aef03d8843f4242606eb0763826740dbe06f9090bc230c242b03c305184484e0dca0665036581ad40dce0cff04288124c1d2211fb0379847c407620a6901fa8349c18c606ed060b8379c048a097d0908c269c0ddd10fd8372819940d9606b5090781b9c19fe0851024983a44240a06f309018051c100e120108fd847c4076200650038801dc1caa097d050880d540dda06ef042d8218c0662032700b58484421f9) (ReplayFast.packedGroup 2 0x3b1046a809c40b020585037c81bdc213e0533036f8230c165603d70370831ac078203b501748221c064e0d7501aa80d6c10a20aed042a800fc1156085304ab82a4c098e052306c9827b410260097015a80e5c057e045f0539811aa05d30071003281bdc0df2109f037481ad40cca0663057583a2c0dc606c9037281b2c15e60899057e81f3415b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x650038801dc04e208c704ac8254418fe0e55037781bdc240e06ec8138c01dc00e20065003d81bcc23f60019003181ba4107206b5063e83a240cc60665037281b2c23e2) (ReplayFast.packedGroup 0 0x4e3))))
def a0 : List (Nat × Nat) := [(12,0xf9078033416a0a804c82000b8028), (49,0x1f20e006c833016a0a805002641000710308170050011), (55,0x17e07f03841be0cf06082fc1760a804001c405e028), (97,0x38419a0c206082881400990490244114010), (235,0x2000da06082f01700af050027012408a), (279,0x7083341840c105402881400990490228050010), (300,0x2000f0070837c1b00cd05a82b81500a004c824010006c0248100050011), (311,0x1f80e006d03501980ba05a828013c099049023011405c), (312,0x7c83c01c00d806103041700b50540288140099049022810006102e014009204001800a0042011), (348,0x2000ff07c83d01d80e406c033c19a0c205c02a814409e04e0248114078), (529,0xf907083041320960488220082011), (590,0x2e0100078036019a0a805002000d806002800c005e028), (613,0xf0070837c17e0b505802bc1500a004e026410006c0280104060028), (616,0xaa8171066024011406c02e014009a04901800bc02200a), (665,0xaa80f0066024011408003f81c40b804d02480bc02200a), (686,0x3e41c20cd06082d4140099048822010e011), (804,0x2e20ae04801c40a004f01f00bc022008), (808,0xb881ec0d803c01d80c004800c), (809,0x1ac0a803f81dc06e028), (1029,0x8003c01b00cd06082c41500a004001b00c00500140080022008), (1037,0x17107f02000fe06e02f015c082037), (1229,0xaa808a042004401a00a), (1298,0x15502200d0058028011808a04402100a00300100044014008), (1332,0x1f40ee07603ac1940bb), (2311,0x8003841bc0dc06c033c19a0a0), (2312,0x5801c00d605402000fa06102a8140050020), (2314,0x7f83e41820bc05802bc140099), (2315,0x3fc1f20c105e02bc140099)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66308928019c01ae07f1040282e1c191e0c7f00fd80afc0df206f7015a801bc00c2006d084f40396160e0aee8037c1bc40d960665037281ad412b211f101d88254417a206ef003781bb201af006703328198c00c60697000c81ba40d6a0c7d074481b2c0dca0959089281bcc0de2013d08f88231c107211fb01d88235401ae0c8f063f80f5c0df206f70072808f4058a011b072f81fec0f6e02b505778427c00c20ba08072c47c418d606f3037481bc4027a06cb033281b940d6a069704ac8231c107203b10115836c40432021b037581b7c16e20c7501dc846840dc207b90459821c4023603910428807ec024a03790430830bc00a2005d00238028c059a01e8806bc019c0cca0663003181a5c003206e9035a831f41d1206cb037282564224a06f30378804f4107211fb08f880ec4233a11d1003c81bb412a2035505d1805ec0dde032d05778477c0f6e06f9008d808f402be0229069b80554041a10768033c19940cc60063034b800640dd206b5063e83a240d9606e504ac844940de606f1009e847c4118e11fb0241812240dde06ed003382014170e0c8f00fd81be400df01c504b74019e091206ed024181bbc092e049303328198c00c60697000c81ba40d6a0c7d074481b2c0dca0959089281bcc0de2013d08f88231c107211fb046a8477c23c206f9063a81604191e0a3104c980c9401ae0073003380f0c078e03b703dc821c410e606df008d82bbc113201fb03e6825bc190207e308f18347c0ded00638379800640dd2083908fd81ad40cca11f101d882354100e07b5009f8018c0de2048f02c4803940dce0e9100378231c08a209f504978179c1b52041101938046c03ae023d013881b7a00df006f000c81ba40de6013f03da8201c107206b5063e83a240cc6066502bc808cc047a0d7f079780f8c02350579807283a440dce006f08f88018c0de205890247800640dd206f3009f8201c107211fb035a831f41d120663033281b940d96022b0114809c40a0606df00008230c1c3e0fb8827ec085c0df100e58037847c400c606f102c48123c003206e90379804fc0f6a083908fd81ad418fa0e890331819940dca06cb01d88333401ca08c704ac8449413ea0a2702f3808f41b520ba3027e80cb421420aee8072c19940cc606b5063e83a24199a06f3040381ba410720ced076581bb40412020d0591401be23e20063037881624091e0019037481bcc027e07b50403820e423f600e5037383a440af206df0138801bc047a08c7008d838fc08210579807283a440dce11f1003181bc40b12048f000c81ba40de6013f03da8201c107211fb035a81994076208d50461838fc07b20e1f06d481044076a03c1037c80c9c02360899011e824bc0456044307db401be01ca0e910373847c400c606f102c48123c003206e90379804fc0f6a0807041c847ec07620271011e8046c23d20411071f801d400de0c688208c123c0d6a0c7d07448198c0cca11f101d88376417460be90376401be23e208c3045a822dc05ce0e91037381bc40d6a0c7d07448198c0cca06e50365831ac0af206eb07008110c125e04f102088228c00de03f5044c82144064e0b5682bcc08d4100e001f010e819240112079d03d18309204e306f10379808ac1ab602190375838040df100e588f88018c0de20589024781bcc003206e9041c847ec0d6a0c7d07448198c0cca06e5036580ec401ca06df01388231c12b2112504fa8289c01ae023d027e4039623e20063037881624091e06f3000c81ba4107211fb035a81994076208d50461827d407b200d701da80f0409fa023d0513829c401ca0fd70376413f60b1206f3040381ba410720a55069b808341b2a0b2302a481bdc1fbe0b208138c19940cc606b5063e83a24199a0589037481bcc027e07b50403820e409a20533052a81be40412020d09048377c1b2a0b230377814940dee06ed0590805b401be015f009180afc02b60155001982fcc029207cf03e980786101a0c808031c00640dd207b503798201c107211fb035a819940dca06cb08f880ec411aa006302c4836fc03c202710373813f40dd60ec7036f8230c1c3e09f501ec81be40c3a00d101dc8317c193e06530370413f604e20e9103738078423e2006306df8123c003206e90379804fc100e083908fd81ad418fa0e890331819940dca06cb01d88110c000204fd063183b2c1a220dd905d1828440dda085104a183742098f013f03da8201c182e0233011e83cbc198603e383ce830920003044303da8350408120851057680f8c1742000106b3409c603c211f10031836fc0b1206f30403800640dd20839035a831f41d12066303328333419da0ecb037680824041a0d5c80f0c47c400c605890247800640dd206f3009f81ed4100e083908fd81ad418fa0e890331819940762007700f0809c40dce0e91065f836a4174606ed019682bbc01de011b011e8057c0452015502818149404ee05488138c47c4076208d5003181624180608c3036f8078400ee0dbf0247800640dd206f3009f81ed4100e083908fd81ad418fa0e8903318199409a20533052a81be40412020d06ef8365416460525037b81bb41642015f00918428c18de0a4905764018e003206e90379804fc0f6a0807041c847ec0d6a0c7d07448198c0cca06e50365847c400c60271037383a44098e00770688815e4118e05e7064781be4133a06eb08e68111410a2087105cd8368407c60d6482bcc1b9c0dd206f3009f81ed4100e083907658359c0a0611e907984131e04e20e91037381bcc23f60019003181ba4027e07b50403820e40d6a0c7d07448198c0cca06e50365847c407620bd101aa82e8c18be06ed019682bbc0dde00ef00b58046c047a01fb00af808a403d201550281809dc038a052508f7409c60de611fb000c8018c0dd2013f041c81ad418fa0e890331819940dca06cb08f880ec4199a027107fe81bb4065602e904ac8449406aa0a2700c68291205d3013f03da8201c23e502718379847ec003200630374804fc100e06b5033281b940d9611f101d8801ec04e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef043981bb4175e032b029180b8e176e0bfe813bc1bdc0df206f3011e80b8c057e00d786538328c18ee0bf30281809dc00df027306924019e0de206cb033281b940d6a09590379847c407620db1054e8091400ba095105e881bbc135a06ec8030c1bcc003206e90378804f40d960665037281ad400c6069704ac847c4118e083908fd831f41d12) (ReplayFast.packedGroup 1 0x6783738124c16e211d103758323c18fe03d7037c831ac00ce07f1040181b7c077206e1013b82e1c23d20b9b042882bbc1a5a))))
def a1 : List (Nat × Nat) := [(0,0xaa80e8070836019e0cc06483081820b50510280132092048022811006c02e014009a048018008002200a), (48,0x3e41e00e005a82a013208002e0124050021), (49,0xf907802d41500990400170050011), (51,0x15501f20f007003301840c105e02e016a0b00540288140099049024411408804001c40d806102e014009a048014008402000a), (55,0xf907a03a01b00c103f81e00ee037), (107,0xbf05f02e00fe07e03e41e00d8064830416a0a804001fc0fa07103601840b804f01f00f006e028), (114,0xaa814d045021008802400a0030014008), (240,0x2a00fa05a01e80a003c01c), (312,0x2e010007803601920a805002000d806002800c005e028), (369,0x1f20f406d83601aa0c405a8264128054), (372,0xf0070033012008003881840b804d0248080022008), (520,0x3e41c20b505402801320880268114050018), (611,0xaa80f0066024011407d03881a00c204d0100044014009), (638,0x1fc0a803881bc09e028)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b5063e83a240cc60665046a8134419da00db06348347c078e06f90176808941c2e020d0116401f623e208c30379847ec0032006303788123c0b1606b5033280ec405e602f70175831a40df203c701db812cc00fa09df071c8346a00fb0665033181bcc0d6a0c7d0744847ec003203e3037481a5c0dbe11f102c580bac0df2006303788123c1c0206eb000f80874020a02f7064281b8407620c69063580bcc0f6a08070376810441a22003300488048c01120ea5003e83092082306ed033281b940d6a06cb04a981bcc23f6001901f181ba40f6a0807041c8018c0de2048f08f88162c07620ba306d28104410a20863008d808f4045a0503020682d3c1cb5010583da8201c107204d10666808b40066010506b2412ce23e211fb01d8800640b1606f3017b831a405d606f901db80f1c05e608c3036f80f8c0dd2069703da8201c1072006303788123c0d6a0c7d07448198c0cca06e701bc83334126209df037682c8401be015f00938048c00660d3f000f82bb4184a06eb025981304064e0d7505fe806140997003700aa412ce099e06e703748037c0cca0663035a831f41d120ccd0458822e4100e048f037281b2c23e203b104708239419c2049301068424c13c20859042b8127608f206ee8249c152412c6054a81f1c018c0de2048f08f88162c0d6a066501d88271421220fe100a0c0bdc05d60c69070a81be200c711f102c581ad40cca06cb01d88235405ea02ff017781bdc1b820c69037c8147c117208b5064280f1c146e0b97037080c9c13da103d01ce4006623f606f308f88006400c606e9012c81bc40b1201b5049980f8c0282049281f1c47ec003200630374809640de211f102c4806d4126608c70228827d40dce049d0259806b407c504b38373847c40b1208c704fa81b2c0cca06e5035a825640dd203b1046a81bb417fe0c91071b8182c164600d7053b412760cca0663003181ba40d6a0c7d074481b2c0dca095908fd8006404b206f108f881624036a0933022881b9c224a06f30463827d4100a048f01d881ed40bce0ccd06ec81bb4035a10a68249c47ec003200630374809640de2048f08f881624036a04f3049981ad40cca03b1046a80de4092603d9045181274035a06f7028f815ac0ae208bf0466823a415260898824ec47c40b1206b5033281b940d9603b1037682ffc192203fd071b8357209270665037281ad40d9611f108fd8018c003206e9012c81bc4036a037904a981a5c0f6a06f304038123c0b120ca50375820e4076208d5045c8230c0dbe0ec701ff8013c1bb206ed00d68114e1a1e06f681ffc201c1ab6001f04de406d6096601b5037b40de60b12048f0832824ca04b306b5033281b940d9611f101d8823540346019b00d381bdc0dda051f02c2815ac19220dbb045e827d403cf060b06f94018e003206f308f88018c03ce06f102c4812bc089e093280f3c47c423ee019d00a1806ac0dda06e70086c1224135d0063800c847ec0de611f100318123c0b1210910257820dc021a0933065281124089a06eb0373803560d2e09c507f081ad418fa0e8903798198c0cca11f101d882354100e0ccd006a827d407b204cb00688079c0dbd00d583328198c0d6a0c7d0744833340de6080704e2847c41186080b036f8096401aa01e7832481272021b11f102c481ad40cca06e5036580ec411aa019d0376832440c3a061106e08019e116a0df28031c006423f606b5033281b940d9611f101d881bc423ee019d00d581bb40656048905ff80f9410a20063034b8231c12b2087505e580d7a00c706f1035a8199423f611f101d881b2c003211f700ce81b94035606ed064881224135e06e700c682ffc07ca08510379820dc100e007700318231c12b205e7063d8323c0dd609bf037c4018e0cca0663035a831f41d1206f1000c847c423ee01ab00ce81bb417fe03e5057781ec423f603b1036581b941922007703798201c091209af0373806341b3e085101f38148c106e002f0906808cc03de0111036f82954045601e5008680824041a013106ef81bac0df2031301fd8145400c301cf060d4006623f606f3035a819940dca06cb08f8800640dd20063034b8231c12b2006100338114c026e099503754019e23e20063034b8231c23f6006102c4827d400320067030e8182c06f201e7040880f8e23a606f681bcc1b2c0cca06e5035a81a5c12b211f1046a81b9c1afa0451045d821c412c20df308d58214203cf11f1003181a5c118e11fb00308162413ea00670305838dc0de60805024781b2c0cca06e5035a82564003206e9041c831f41d12066301d882354224a0617006b82bbc0f6e011b011e80afc0452020d06ca81524037f0525063b4035e173609a306c9814841e2900678379847c400c606970463847ec00c2058904fa82014091e06cb033281b940d6a0959000c81ba410720c7d07448198c07620be1063882e8c08220447042882bbc0dd6085b043081edc064a011b0459808f4237d00618365819940dca06b5003181a5c12b211f1046381bcc003206e9041c847ec076208d50378804f400c2006701bc81b9c16e206eb00df81fc4100a08030647831fc07ae06df037c81bdc18d603b900e481b8403ce0245016180b9401ad01bf88fd8018c0d2e06b50372819940d96095908f88231c00320061003380de40dce0b71037581bcc0dd206f1009e820e4076208d504ce81be40b020d170647828c4078606e1006881b7c1ab6023901228079c038601cb00df81bbc1d1a097d005a8037206f306f3037481bc4027a06cb033281b940d6a069704ac847c4118e0839063e83a240cc603b10892809dc023601fb00f1805c4031a09510377409de12b207b903db80c9406460aef063a82e6c07fe045a8033c1bcc0dd206f1009e81b2c0cca06e5035a81a5c12b20839063e83a240cc6048302448124c092e06ef037681b9c03c600df08eb807ec15de0b870438829ac23c100618379800640dd206f1009e81b2c0cca06e5035a8018c0d2e095908f88231c107211fb063e83a240cc603b1046a8018400cd) (ReplayFast.packedGroup 2 0x11f102c581ad418fa0e890331819940dca06cb01d882354117208c3036f801f40dee0fc3028f8354413ca04b1008281b9c096606f9017880bb4044a0c69070b8104418d60d1f0631834441146022d027881924098304430375412ce0b16055504a28154c078e0b65063480bec1cb50105837b835440962058b07e181bb40de60697040381ba41072))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x48f08f88162c0d6a066501d88235413ea03d9054780bec05e206f7037c8147c078e03b702a7824c420f9007d837981a5c100e11fb000c80f8c0dd20839003181bc4091e) (ReplayFast.packedGroup 0 0xa0c1ad40cca01408082c018c0de2))))
def a2 : List (Nat × Nat) := [(12,0x3e41e00b50540264100028), (48,0xee067833418c08e03f81840be04e), (49,0xf905a82a014009904081c40c2028), (51,0x3e41aa0bc05a82c4132034), (62,0x1f20f005a82c415009904801700a0028), (106,0x10007803841b00cd05a82a014009904802000d8060028013c092028), (107,0x1f20cc06403081780b805a82641220880428134092034), (130,0xf905a82c01500a004c82040e2028), (134,0x7c83701aa0cd06482d4132054), (160,0x8003841be0c105c02a014009c04081f40e2028), (218,0x1c20dd054017409a028), (223,0x5f01f80f907a82d41500800360170078028), (243,0xf906a83041780b50520264082019), (300,0xf905a82a0140099030817409a028), (315,0x15501e00e0066030816a0b0051028013209204882280a004d024804001a00a), (444,0x7c83c01c20dc06603201820a004c82400c0050), (497,0xf906682d41500a004c82040e2028), (511,0x3c012008003881b00a004f0178044018008), (553,0xf907603841b80bc05a82a00f8028), (585,0x4001fe0f907503a01b00c205c02d4144078), (590,0x6f03601a40c605402580ac028), (608,0x1c20d106482a009c028), (613,0x15406a01d00b805802a8110032005)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57f037c80aec0dce0cff057781ec410a20795074881b7c0de60219045a8201c003206f5037880be40dc606c901d882354053601e30122807bc03fa01ff01728250404560c0f061a800c4106a0c630100834440f3a0799000f8006c18be10e300aa81bac0dde0253012a8091c04ea043d01fa80714073a0b19058d8102c05a6010101a280324084b0e6f00b340a6e0f2a06f3037c80864100e0019037a81bc405f206b5037181b240cca06e50365847c4076200650038801dc18be06ef04f78071404ca0833041a807a4048a01ff01728303c05a602db010080324018e06e1064080cd40292029b0762805a2057706df0379808640d2e0807000c81bd40de202f9035a831f41d120663033281b940d9611f101d883334164a018b008a8303c00ca0071003b808d40476024500f480714038206ef06408317c190600c7008481eac05760aed037680cdc192d040f803181bdc23e208c3036f822d4117206f3034b8201c003206f5037880be40d6a0c7d07448198c0cca06e5036580ec411aa0bb50376805f4081e06e70748833fc10a20aef03d8810940df2021902298078c1f62024500f7807f404a60251012a8091c12820c950115830d40062039f02b981e2c0ffa0d1103ce81e64003e001b04688317c02b206eb03778052407ea0dbb00f981b7c0d6a0665033182bac1d1606e3036481b940d9604bd05868321c15e6105d06c28472c19050453837c81bc405f206b5033281b940d9611f101d8801ec00ee0c69062f831ac0dde01c50132807a4085702e50636410960cca0663035a831f41d1206e50365833fc15de06f1045c81bdc23e208d505da81bb402fa08c3036f822dc0d2e03b1021282a4c0ade0dbb02ab814ac17620fb1003d831a2084b069703328198c0d6a0c7d074481b940d960cff057781ec410a206f1037b847c411aa0bb50376805f4076204a5025e82ec418d2007b00f183ec403de0255001883404003e094503758136c1862041181fa84172081f06f1000c81bd400c608b9037b847c411aa0bb50376805f411860697037980be40d6a0c7d07448198c0cca03b1066682c94022a007b0038831a418d602bb08b481be405830bb102528155c0add02bb834b81bc40de60019037a80be402fa0665033181ad418fa0e89066682c94022a0077036f8201c0dca06cb08f880ec404320c0f0709808ec048a001500f483094038a0d49062f81bba022b080707838078a00c711f1046181b7c116a08b7045c81bcc0d2e0807000c81bd40de202f9035a831f41d120663033281b940d9603b1046a820dc07c60063020880aec0dce0e91067f8214415de07b102298019400e20077062f8438c0dde06ed00b7827bc137606f90375815fc087a03f5016080b1c081e042502158318c01de0115060b80486047a01208163c2cbc07ba03df00aa83ea4065a0bc68160c1bc403fa02c100f4831dc037a01e0815dc1bcc106e0697040381bd40de202f9035a831f41d120663033283334164a018b015d829540afe0233012280a4c058a06f9061a807a4050601c101638019400e201048213c2034056d04118379820dc0d2e0807000c81bd40de202f9035a831f41d120663033281b940d9611f101d8815a40b1e02bb037383a4419fe085105778114c00ca0071003b8317c21c606ef0376805bc137606eb021e80fd4084e04c3019380d7410b60335079681b840836026b02088103a084f06eb0379820dc0f9a08df0471832040876080d0289837fc056502bb8379820dc0d2e0807037a81bc405f206b5063e83a240cc60665066682c9403160a55011980914058a0c3500f4831dc13ba0065003882034202d0063800c81bd4116a03e30379820dc23e208c3036f822dc11720697040381bc405f206b5063e83a240cc60665037281b2c07620063054980aec0dce0e91067f8214415de0453003d8019400e2007706348317c21c60c6b037781bb402de09ef04dd81be40dd603c701db810f407ea089903e68135408260c81021d8109c087207e3028980c5c1c320465811a8022a057706f3041b81a5c100e06f5037880be40d6a0c7d07448198c0cca0ccd05928062c14aa0233012280a4c058a0c3500f4843d400f60065003881b84190a06f9084f80704020b01e1015b4018e003206f5045a80f8c0de6083708f88230c0dbe0697040381bc405f206b5063e83a240cc60665037281b2c07620063008281b9c1d220cff042882bbc08a6007b003b831a418be0bd1015d81bbc0dda06f900b7827ba08a7069703d883a440dce06f3040381bc405f20ec70375810f407ea11b50376805f41f6102bb835a8199423e208d501e380edc057606ed068c82f7a0577069703328198c0d6a0c7d074481b940d9606e7067f82bbc0f620851074881bcc106e06df0403800640dea06f1017c805f405760ec7076983ec2057706f1000c81bd402fa11f101de81b840cca03c7035a80edc190e0c6b037281b2c0dce0cff042883a440de60837036f8201c05f203b10032801c400ee0355062f80c9c0dde089904dd809ac05760411863183c0a020b06f500c58041207c711f101d882354150e024b07994018e0de6083708f88230c0dbe08b5034b8201c003206f5037880be40d6a0c7d07448198c0cca06e5036580ec411aa01910031804140dce0e91067f81204090e0851057781bbc0dda09bb04f783ec40dd606f9003d8019400e20077021e80fd4190a0c690370831ac078e03b701358321c1e060c6302078106c057604c3019380d74198e0f75087040aee0dce06eb021e80fd4081e041b036f81f3409aa0c810870810ec0fc6080d018b8144c05660141815d8022a020b06f3041b81a5c100e06f5017c81ad418fa0e89033181994199a0b25052a808cc052602c5061a843d400f60065003881b8418d203bd01d980eec0df20c87003ec427c13b9006385438092c08ca06ec800cc1bcc23e211fb000c8018c0de203e3037480414118e069700a0804fc036a007c80a0c0414116e08b9003181bc4091e11f102c580ec411aa04f305498050408a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7fd01648024c162504b3817c8071403d20245014883274048e0cd28207c1be4003206f5013381bcc05f20c1707818159c213e02e70376824f40656034588e381bba00c706f1000c81bd423e208c3003181bdc081e057f037c80aec0dce045300be80d1208a710bb037640d160d2e0665033181ad418fa0e89037281b2c23e208c3003181bdc081e) (ReplayFast.packedGroup 1 0x12ce0dca06cb08f880ec4096606ef062f843dc048e0aef064e8130e04760d488164c062c100e02f9014980a4414aa0c0f064e807a40fda))))
def a3 : List (Nat × Nat) := [(12,0x1f20f005a82a0132028), (49,0x78038019a0b505882a014009904801700a0028), (62,0x5f01f80a804001fc0fa07402e00a003c01c), (130,0xbe02a010007d03d01d00d805c02d00a003c01c), (138,0xf0070024010007103401840b80580280080022008), (144,0xb881b00b8050026812808800c), (160,0xbe82b80dc03e01800bc05400e), (333,0xfe07803801920b5054028013208702e01600aa05001780a0042011), (349,0xf007002d415c0a8050026412007f02e0140092028), (352,0x8003fc1fa0ec066830417e0bc04e024811407c), (355,0xaa03f01f00d4066832418a0bc05c02d414809904201e40e805c02c0154018005), (356,0x7030bc83c01c00ba03f81e40e206803081700a004901f00ec06e011), (418,0x1e80dc06d835415009904a01580a8028), (497,0x5a82a014809903e81e40ea028), (519,0x8083f81fa0f006e036c16a0a804c81f40d006102c014007c03701800a003c01c), (520,0x33c1920a604f8264110087), (530,0x15608b035812c07602f01600ae04601b0078030006), (531,0xbe02000fa07a03a01b00b803b), (533,0x2c20fe05402000ec07102f00f805e028), (553,0x7e83341920b505402640a8028), (562,0xb882b80dc03e01800bc05400e), (601,0x1c0caa817807e83e01e00e005a82a0140099049022810007f03c81d40e206803081700b0055028012406e030014006002200a), (609,0x17106401a00c20550280124022005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55583d08016a057707b5041c8201c164a1125084d40ade005206ed019581b2c0cca06e5035a8018c12b211f1046380ec41cd20851063d81bac056e044b0243838bc1b3502b7801481bb4065606cb033281b940d6a006304ac847c4118e0019037a81bcc0de202f9063e83a240cc603b1037383334164a1103037c8323c0537007b02f383e7c02c70b5f0377400a60de608070365819940dca06b500318256423e208c7000c81bd40de202f9063e83a240cc603b1046a800a40dd2083903da8049400f60077064780f5c0df2002d062f8058a005b11370373400a60de608070365819940dca06b500318256423e208c7000c81bd40de202f901d88235410ea002d00f18091403e601f900a4833fc08960851063d831540dd606df085e800a405330c6b01eb400a60de608070031821d40d960665037281ad412b20019037a81bc405f2002d00f1807e40292044b067f8214418aa06df0122847c4118e0c7b03758356c0fda01f306cd800a4043a008d0419821740f2a0663063e83a2415de06e3036480ec40bce05f1062f81bbc1f6a0efb087580944048e02010768405260d960665037281ad412b20c7d07448198c0dce0ccd05928021623d601068016c018c10ea06cb033281b940d6a095908f88231c003206f5037981bc405f20c7d07448198c076208d5003d800b418060c8f02c781be4053606e70592847ac220601070375808ec139611d48031c1bc4003206f5035a819940dca06cb08f880ec402920e910069805241d2206e7034b8018c0dd207b503798201c003206f5037880be40d6a0c7d07448198c0cca11f1004281bb4197e007706888084612e601e28042c021402920e91037381a5c00c606e903da81bcc10720807000c81bd40de202f9035a831f41d120663033281b940d9611f101d882354024a007b003b8323c07ae0c5f037c8058e0dde01c504f7807a40dbe01fb059580f04023606e10077800f2010b0149074881b9c0de600630374820e40d2e0807000c81bd40de202f9035a831f41d120663033281b940d9611f101d88230c0dbe0163037680494010a0077037c8317c13de06ee80b1c0cac19760cbf0577801dc02b711f500f14021602920e9103738018c0dd206970378800640dea06b5063e83a240de606630332847c40ca6012502bf80212024b0807017c83bf403c601ef0890402160de60019037a81a5c00c60149037383a440ca611f1046181b7c116a08b9037481ed4107206f1017c81ad418fa0e890331819940dca06cb01d88235400f600770642831a418be10e30370831ac078e06ef0108800f401de011b00fd807a40aaa00850129809541311003d861282bbc0f2a003d04e44021604d607b5041c8201c05f200ef008d84704047a012500af8048c0166022b05978056c02aa003300b180cb4010a106d01d040846003206f50372805240dce06cb035a8199423e203b1034b81bc400ee0c5f0377809ac1d2210e3046181b7c116a0063037481ed40de60839040380be418fa0e89037181b240cc6024b015d83c0c047a01fb014780afc040a02010115807a404fe021102aa802cc0fc6080d051c80adc05320b1f007781e7c1af50653837481ed4107206f1017c81ad418fa0e890331819940dee024b015d807ec057e01e9063b8203403c60555835a819940dca06cb08f880ec400ca0071003b8317c0dde04b380de8320205770ea5070183a7c15dd0149834b8018c0dd207b50379820e4100e0019037a81bc405f206b5063e83a240cc6066508f880ec411aa0ccd05928062c05d20e07003d808f4052604d105388046c0dbe06ed00718230c16560aef06018323c0dc2058f037c8099c183e0fc48031c1bc4003206f5035a819940dca06cb08f880ec405760e9100318034e0322018f00b98476a00c706e5033281b2c0d6a02bb0373833fc10a20e91003181bcc0d2e0807000c81bd40de202f9025981be401a606ed02298121c07b606f706b0820dc153a06ea8069c00640dea06f3037880be40d2e0807003180aec0dce0e91025981be40cca0663035a831f41d1206e50365833fc15de07b1042881b8c0d9211f101d8823540a06058f014d8078c048a01ef00fe807fc05ca09410017800c41a22079d03cc8317c21c6015500ac81bbc04960251012a8091c029201c501328154c0dbe031502aa80f5c0af200d307d18192e0f8e0b0c82bcc0c54038a079501698328c0426021b04ea82c6c138200250080815a60fae016682acc1b2c0d9206b503328198c15d60e8b055082be415ae0aa9037181b94094a04bd056481e1c14a60acf055882aac15b20afb05ce833cc15e50555837c81bc40dde01c5048b81ad40cca0c6b01da80f0405a602d706518321c043606eb02b6810f407ea055b026f810d20aa706f905a8831b2053706f90372819940d9606b5067f82144003206f5037981bc405f211f101d88235400f60071003b80a6c07ae1169062f81b7c18d60d79037780ee40dc211ff010b8086c0dd6054b821e8152607ea03130290c104c086d0503837880be40d2e0807025981be40cca0663035a831f41d1206e50365833fc15de07b108f880ec411aa09f501ec8300c01a201e300f7807f405ca002f068881e740f320c5f0871805540dde024b012a8071404ca06f706368245c0dbe056b01da80f04190d04b3834b819940cc606b5063e83a240dca06cb067f82bbc0f6206f108f880ec411aa0c8f003d8078c03de002f06888438c0dda0fb10125809540dee091702bf82d2407b20c090164c12f4176102bb803181bcc0d2e0807000c81bd40de202f9035a819940cc60aeb0745831f41d1206e3036481b940d9611f101d882354199a0b2500c58045400f600650038801dc18060c8f01eb81be40b1e0c6b015d8245c22d203b501dc80f04175e0af3037082bf4190e07cd013382b6c19020aad055982b44156e0ab903c481e2c081e02c901418307c0966052b0376815b40656055908bf8256a09670019037a81bcc0de202f9013382c9403160283040381ad418fa0e890331819940965) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaec80f8c1bcc23e20c8f0402800640dea02f9035a81994076208d50039803641c5606f7048b815fc22d202c101ec400a60d960665037281ad400c60959000c81bd40de606f1017c831f41d12066308f880ec4005206ed019580adc0dd2083903da80aec0dce10e3024382f0400ee0d1101af8214415de01e3002180cd403e201fb03708046c0172) (ReplayFast.packedGroup 1 0xfcc21d4064a0c750375800640dea06f3037880be41b6606e705928440c0df20c7d07448198c23d601f100f18091403f20c0f068e8087423da))))
def a4 : List (Nat × Nat) := [(20,0x3c01c00b5054028013205c02c0140050011), (22,0xf006402a010007902a8134050011), (30,0x2aa03581700b605a828013c099049022811005701b8060014004), (49,0x1e00e005a82a014009904801700a0028), (66,0x15502900c805a826412208a04401a00b00550280124014008), (105,0x1840b805a82a01440a004c824811408803c81840b2028), (146,0xaa80e006602d413208a04401e40e206102e01600aa050026808002200a), (164,0x14807c032016a0a804c82440e205802a8140050011), (173,0x1c00cc04802000d806102e01600a004d0180080022005), (177,0xb805402801320940440158050018), (248,0x3fc1e00cd05a82c01500a004c81a00c205802a8140050021), (252,0x78038019a0c205a82c01500a2050026412409104502200b805802a8140050010), (264,0x70024010006102e01600a00300100044018008), (332,0xc105e02e01600a8050010007e028), (333,0x7003201820b805402801320940488220100079034018409e04902080a0022008), (356,0xff07e83741b40cd06082fc12408a), (601,0x5401840be05701d00a003c01c), (641,0x2000e0066832416a0b0054028013209004401e40e205c02c01540a0028), (656,0x77036c1a00cf066831811c04e), (676,0xee06d834019e0cd06482bc10e04e), (677,0x77036c19e0cd06482bc10e04e), (681,0x2fc0fe06082f01700b00540280100076038817805e028), (682,0x11802c011407002000c8058010005), (684,0x1bb81fa0dd06682a00b4028), (692,0x15606b01d80bc05802b811803e00f), (700,0xbf05581fc0d605f02bc10e08003f81d80e407103501900c205802b812008403e017008801e00a), (805,0x5840b803c010007402800c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d707d1815e4048e0ffe8150c1be418d60d7901698328c043606eb021e80fd40a41029f8378800a40d2e00630372819940d9606b5067f82144012211f1046a8067c03420fb3033182bac1d160af300ce81bdc122e03b1016080a740df20197063e83a2415de07b103798201c003206f5017c80864054206ef062f83444005e0a1f011981bac181e043d01048318c1751029d837c806740dee019700cf806840de60807000c81bd405f206b5037181b240cca06e50365847c4076208d5003d8019400ee01db01eb8320418be0c6b03778099405ba06df059580f040dc20afd056d82ab415660ad1055b82ae40f12078b004983274052602e7014e843d405ae052b08d840a7604020c8d06fd8083c053e108c8049c09941052024700a580a7401260b15016b40b7e04ca07cb0114832740fda07fd04148091c0296029d004982c5a05bb0019037a81be404ca07cb08f880ec411aa03d7063581bcc100e06e3036481b940d9607e302a980b9c05be02dd059580f040dc20afd056d82ab415660ad1055b82ae40f12078b064e820a4048e014b014e8024c162902dd837c81bcc04320807035a8199421ce008b085e8472c0dd60f6501fa84174079902c182bf80f640577056f00dbc155c17610091834b819940cc606b5063e83a240dca06cb0031833fc15de07b103798201c00520019037a81bc405f211f101d8822e4116e08c3036f802440dda0453025b8438c07b606f7003b820dc03460ec70098c26ac0dd5009188f88230c0dbe069703328198c0d6a0c7d074481b940d960063067f82bbc0f62085103798201c00520019037a81bc405f20aeb074580ec411aa019d00d08066c033e0197037b83ecc15e60131001081be404320091015081bbc18be0d110017806dc04660c63060740a860df2069703788071404ca093f00f780b94006202d3000d806ee018e0c8080dbc1a5c0de2002f050f807bc0dd601e5021e807142371009188f88230c0dbe06f3037c80864116e08b90372819940d9606b5067f82144100e0019037a80be407620065003b8076c19020c5f03e58031c0fc606ef0132831b4167202e7016f8472c217a06eb021e80fd420ba11bc8010c1bdc23e208c3036f822e40d2e0665033181ad418fa0e89057781ec40dca06cb042881bcc100e0019037a81bc405f203b1046a815fc0ade055704a282ec406620c69003d847140122003100108007c143204db0375402460f9206df03798201c0de2023300f78024403ca10bd07868383c0dd50131845b822e4135206f708f88230c0dbe069703328198c0d6a0c7d074481b940d960cff057781ec410a206f30403800640dea02f9037181b24199a0b2507aa81bac13560413020182b1c15720ab7056882acc155a0adb009881be404320c0f0119830d400ca007708d982bf2026303b1046a815fc1762056f0634825140c2e11b28031c1bcc0d2e08070014800640dea06f1017c81ad418fa0e890331819940dce0ccd0592804c400c606ed0195812dc1cd20aef03d88054c0df201b7062683c1c04660285008880794181e01c5016681bbc08fa0fac80dbc1bc40dce002900988018c0dda04b7034b819940cc606b5063e83a241cd20aef03d88054c0df206f3000c81bd405f20b25006981b940d96085103ca847c411aa0d1906668201c15d60e8b05fc81b240762007b0032801c400ee01db060180f5c15e60d0705e68163c18d60331042d81b840a520afd013382b6c155a01f9036f835e4076a07cd020782b8c036e09db0681806ec054200250814808c605ba003280fcc1be40de602190751831b202a70019037982c940cca0663035a831f41d12069706668201c0dea02f908f882354191e0cb10119808a42212080105c681bda00c700290098800640de606e70592819940cc606b5063e83a240d2e0ccd037a81bc405f211f101d882354033a06f7048b807c40df20063036f8054c21e601f903c983ef4184a0b2b082b843dc0dc1015386668201c02a60e690878407e605f210f3019483c4a00c702f900318086410f2100b0577407c60de2002900ce81bdc122e0019037981b9c164a0665033181ad418fa0e89034b83334100e06f5017c847c4191e01f107de83e9415dd0131800c81bcc0dce0b2503328198c0d6a0c7d074481a5c199a0807037a81bc405f211f101d882354117208b7046181b7c00c606ed025b839a415de00d306a180f9c020e023b060784424043206f70294844c201a70807076b8381a00c70ccd040380be40342019b06a1803ac1eae0aed061282104201a01530879400a60de20019037a81ad40cca06e50365847c40762006304ac8034c0d960665037281ad400c6095908f88231c003206f5037981bc405f203b1046a800a403f206e9041c804c416e206eb015d8323c04620805037680cac21c6048705e080d7c00f2085104308078c10b602450516846fa057706f3037880be40df20a9d00e482014100601e901eb81b7c05ca0c6b01dc8328c04ef02670370408c600c606b50372819940d9609590014847c4118e013105b881bac0de601f90374820e4003206f5037880be418fa0e89033180ec411aa0c8f0402808c40dde0c5f003c818640c1611bb08db82bbc043a0b9b04d181b7c120e025501e18282417e10231837982014107206f1017c826b4137602c3036f80f0c07b2057f053d81bda026306f300fc81ba4107200290365819940dca06b500318256423e208c7000c81bd40de202f9063e83a240cc603b1046a81b9c164a1125013b8046c047a01fb01478049c1b6e023100f483474021e08050401804c415da03d3064780f5c0dbe06eb018881be40b1e11a101da80f040a2a03fb04c980b34039e08bb043982264086602830471823bc07c602b78295815b203f300290365819940dca06b500318256423e208c7000c81bd40de606f1017c80ec410ea0db3019281b9c18ea0b2503758440c0df20c8f00fc81bb406560e690428834b410b606df01ae808741ada0a5880fcc1ad423e200630463819940d9606e504ac800a403f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10b505d440b760de60019037a808140412029f036f81bc400520697003181b940cca06cb035a833fc10a2009108f882354033e01a107d98198c15d60e8b0579806740dee091701d880b04053a06f900cb831f41d120aef03d88201c05f206e303648071404ca093f0122807bc03fa01ff017282504005e0031068881e740f320315065f8317c0542) (ReplayFast.packedGroup 1 0x150c0b94168202a1005b80f5a05bb06e5033281b2c0d6a0063067f82144003206f503798082418c602dd03778120407ee))))
def a5 : List (Nat × Nat) := [(16,0x1fe0f0070037016a0b1054028013809904802100f805a02c014005001c), (20,0xf007002d41500a004c81700a0028), (49,0xf007003341900b5054028013209004401600a0028), (72,0xf0070033416a0b1054028013209004401600a0028), (73,0x3f810007f03c81cc0bc05702a80f8076037), (105,0x1e00c804001c40d00580268124022005), (152,0xec06e03341880a80460138098028), (169,0x3fc1e00dc06a82d41600a80500264120061028012405000c), (219,0x7f83f41f60c105f827012408a), (221,0x5401fc0b403f01780a003c01c), (248,0x3fc1e00e0066832016a0b0054028013209002c01540a0028), (252,0x3f81e00a804001d80d005e02800f805e028), (280,0xbf82400a00300088038018008), (315,0x16c0a803f81e40ee028), (334,0x2d383f81e00ec06482d41600a8050026411008703081740b005502800a0042011), (335,0x1e00e006682d41500a004c824011005802a814005e028), (336,0x5e02c20fe07c03341920c105e02e01600af054028013808e04382000fe07903b01c40d006102f015c06e028), (347,0x7e83e81d80dc05e02d40f8075), (349,0x8003fc1fa0ec06e030417e0bc04e024811407c), (352,0xff07e83b01b80c105e02e01600a004e024811407c), (366,0x1e00e006682d41500a004c824011006902c01540a0028), (367,0x1c0c2e00f004001fc0f2071034015c0aa05001f00ec06e030)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb310807404f60dc606e503c482ae4156e0ad1035a81994190e055903e581efc0f860c9a807cc0cac090e03db05b480d6200b706f10379847c400420365034b8051c100e036301b480d84003206f5017c81ad418fa0e89033181994076208d5037382c9403160ccd008c804541e0e06e900148041c0212005b037680cac096e03e706a2803e4182e0233016e403e60dda06b5033281bdc0a52117306818026e23f20468802dc1bc40dce018b037981a5c028e0665033181ad418fa0e89066680be400520107008a8201c033a0f4d007581bdc15de08790808400a6100e023b008883712004306f10379847c40042013d00a38050c0dd20697059d81b9c118e0db28010c1bc4003206f508f8800a40042018b00ae8063c0dce0e91065f81bb200430029037881ad40cca06e50365847c4076208d500108231c12b2005b03748068c033601a7037b81bb406560529004d82f0421c60487042880d7c08da0335019b8216c01f209930192815b41322091f04768420201f305e501ce8256c196a05e304da4026e0de20029002d81ba4034606f700cd81bb40a52032b00d381b2c0cca06e5035a8008412b211f10463800640dea06f3017c831f41d12066301d8823540dce0b2508928020c011606f9004d836dc194e0805040181bac0dbe0c7508d082cac132608bb04c8815b41e521172804dc1b9c065606cb033281b940d6a095908f88231c0dea0c7d07448198c0762023b01498041c1a3a0d9f05768341c179a0b5f042d81b840dde0325087a82d04013e09908045c231c0afe0b4906338468c16890083840383334130e0e06802dc1b2c0cca06e5035a8008412b211f101d88016c19fe044b04288366c10b6008306f181bb20107002108f88231c0d960665037281ad412b2005b067f8214418f606eb043a8112c18aa06df0379836cc100e0029000c81bd40de202f9033182bac1d1603b1046a806740342019f037b83ecc15e60917016080a740df209bf00e482d440fda093f00f98315a00b70021043a81b2c0cca06e5035a8256423e208c70014800640dea06f3037880be418fa0e89033180ec40dce0b25002d80c9418ea06eb004181bb406560e690428834b410b606df068380d7c043a0d9f023e8303c1ec606ee8041c19940cc606b5063e83a240d9606e504ac847c4118e08750192831d40dd611e5000c81bcc0dce0b25037a80be40d9203b1046a806740342019f00cb847ac0dee0fb3048b80b040df20ca7010b80724046a023b011f80b9c026a0d1d007c82bb41a5a030f042e81b7c10060b5102a980224011602d5013380984010607e303f28276400bf02a501514016e003206f3037382c940d960665037281ad40042095908f88231c005206f5037880be418fa0e89033180ec411aa0ccd002d81bb406560e690428831ec0dd6005f064780f4c07ae06f902c7831ac194e021700e4814a4048a02e7016a80794055601f906814017e0cca0663035a831f41d1206e7066681b2c0dca09590378847c40762029a802dc00640de606e70592821d40d960665037281ad412b211f1046381bd405f203b1046a806740342019f00a481bdc1f66023b048b8303c058206f9010c8329c238606de8010c00a4003206f5037981bc405f206b5063e83a240cc60665037281b2c23e203b1046a81a5c100e002103748068c033601a7037b81bb40a52032b008c8254c21c60487003b8344406be0cb7067b8010c10a201ef002f80a14066a0337037081bbc0172026b05c9809fc00b606f9004d82d5416910119834b81ed40de60807035a831f41d120663033281b9c199a0b2507038034c0466023b06128018e1f7e00328010c1bcc0d2e08070014800640dea06f1017c81ad40cca06e50365847c411aa006304a983a44001a0b25001081bb4096e011900a981be4054206f7048b814a41a0601f9076583c1c03ca0f2b00e783a5203f306ed029481be423e208d5068c812dc06560019037982c940dea02f9035a819940dca06cb01d8801ec00ee01db01eb8324c18d6047d03778099403f206df059582ebc0dc208ed02ad824f408d202e106de40a8600c600210376800a4096e11f1000c81bd40de606f1017c819940dca06b503658254c1d220697000682c94023201530403831f41d120663060b808cc047602e700838042407ce02a1016ec313420920c008150c1bc4035206f9037680cac003206f5037980be423e203b1046a801ec00ca01db060180f5c213e058f063582f7405ae047d00f8c09940ddd0153800c81bcc1d220b25034b800340cca06e5035a81b2c12a60807037a81bc405f20c7d07448198c23e20c8f00a9801ec0f7207b10577821541f8e1011037b40466096e06f3034b8201c0de208d5045c822dc118606df00f881bdc176a057f037c80864181e023b008380464053f03e706a1407c6116e08b9025b8068c182e0d43011d836f20043001903798018c1d220b25034b800340cca06e5035a81b2c12a60807001481bd40de202f9063e83a240cc611f1046a806740342019b037b8245c004201f1037c83cac15de0f4d080580a7c00f6021903708322c0dbd029f840380be41502100d01468054421e900218378800a4033a06f7048b847c411aa019f00d083ecc032e019b000c81bcc00c60e910592819940dca06b503658254c0d2e06f5017c831f41d120663045b8230c1a8606df042a82bbc0042100b0048c08640df10063837981a5c100e0029000c81bd40de202f9035a831f41d120663033281b940d9611f101d88018c19fe0851057781ec4012206ed022980cac096e10e3024380f6c0dee035f003b8344408ce024f019a80cdc005e06e1037780a1401720a668048c02440d2e0665033181ad418fa0e89037281b2c00c60cff057781ec410a206f30403800a4003206f5037880be415d60e8b08f880ec411aa019d00d08067c0dee0fb305798245c058206f9014e80a7c0dbe02dd080481bac1bee031303708099c054206ef062f8344401720e09001740a860df206f5013381bc405f201c5049f80a440541) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x24504288254c15d60e8b036480d8406c60b9d056c82aac0dc603b1046a8318c01f20fb1012580954048e0275037b8245c1c8a06f9064e81e2c0f120ab9055b82b4415660aad056d804f40ada014301a583bc411a20ae103de81f0416d90143835a8199413b2096b037281b2c028603dd01f78102c07f20b59047e4050e0df20d61020681bac07ee) (ReplayFast.packedGroup 1 0x293036903798201c00b606e50365833fc15de07b103788051c003206f5017c8078c03de002f06888313405ca))))
def a6 : List (Nat × Nat) := [(16,0x3c01c00b50540280132028), (20,0x2920f004802000e20680280080022008), (45,0x3c01c00c805a82a0132028), (47,0x9383e80f807b03901a80b403a), (49,0x148088032012006802c01400920300088030010007), (65,0xaa80f0064022810007103401600a004d024811002200a), (69,0x7f83f41e80f007003701980c806103041780a2050024812208a04401f00a0010), (72,0x1fc0a803881bc05e028), (77,0x7d83d01b80d506202cc13c09c04a0248114054), (124,0x3a01aa0cd06482e016a099044021c090018), (140,0x1f00f006402a012008002c014009a028), (158,0x1bb81fa0dd06682a013c028), (161,0x5f81fc0fd07d83a01b00cd06482a013c09c044021c1000760388184090028), (164,0x15501e00e0066830416a0a8050826412409004501a40b805802a80a002200a), (248,0x1ac0a803f81e40ee028), (335,0x7803b01c00dc06a83341900900460140098045), (366,0x2aa044012008a028012408e0300100044014008)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e5036580ec403b20021037680cac090a01ff00ef8254c19fe0dd90816821440c5202018431830fa03ff06f700fcc161c122e0c7880efc19940cc606b5063e83a240dce0ccd037982c940dda04a9040381bd405f211090119808ec052602c500838042407ce04670820814b421ea06e1016e801ec00ca007100ef8384403bb10ab04ee4076606ce03b10463825641b3a05e90684813ac06ae0f7f0520400860de60807000c81bd405f2001d07f0847c406ce06b5063e83a240cc60665037281b2c076208d500108123412a60449067f82bbc0f6201dd00fc81bdc224e0587048b812b40df2056f02b5813dc04aa08e900eb81b7c043201d9074d8303c0dde023306c483444005d01d980ec81b940cca06cb035a833fc10a2044904a98123423e2036701d88082418c60e670644835041b4a04dd030e807f611460c6880fcc008403ba0665033181ad418fa0e89037281b2c19fe0aef03d8821440de60807000c81bd405f2001d08f8807e41e0611090715808cc0156002f0370834441b1d01f98125806740cca0663035a831f41d1206e50365833fc15de085102248254c091a02f908f880ec404120c630204809d41a260e67084b80f7c0dd606ef066c80554038601fd00f5407760dca0665036581ad419fe0851000e8112412a6048d03798201c003206f5017c83f8423e2036701d88235400f6007700ee8317c06ae0d8f037780cc410c606e101358016c1e0606f708938161c122e04ad0634815bc09ee08cd069a8386a00b7020906318102a004306f30403800640dea02f9000e81ad418fa0e890331819940dce011905928333400420fa500148309415de01070084803ec0f520879007581bac1802043f01198369c182e06f68010c19940cc606b5063e83a240dce0ccd000c81bcc164a0807037a80be4003a0fe108f880d9c076208d5003d801dc004206f702c38245c095a0dcb0634815bc11860c6b036f806dc0df2021908058303c19d20e128010c19940cc606b5063e83a240dce0ccd000c81bcc164a0807037a80be423e2001d01b380ec422120f030715808ec01560a8103708309415de0c5b019483eaa003b0019037a81ad418fa0e8903798198c0cca06e50365847c4076206f1017c8008406ca0369034b8201c028e005b04a9800740dd2083903da807e40322018b00b9805f40dde06ed01958447410a20aed01f083cbc0466022906318331203f311f1001080d940d2e001d037481ed40de60839033281b940d6a06cb002d8254c0de20147040380d8c06d20361000c81bd405f20c7d07448198c076208d5009e81bb40656048700a881bdc0a52014b025d832dc10a20167037c826fc23b206eb0122807bc0456002f00188086404360d11018b81b7c06b2086104b382984079e11e680b3c15fc128a11c880a5c1ed4029601e280a8c1ed403460c4700a5c47d403de0f2f0612404f6028e019b0092400760cca06e5035a81b2c00b609530378800640dea11f101d8833fc10a2001d00c7805cc02fa06ef037680cac1711001d88f88008406ca069703328198c0d6a0c7d07448016c0dca06cb067f82bbc0f62085104a981bc40de60147040380da4003206f5017c80ec4003a06ed022980cac090e03db037b8009422120233012283134005e01e506b0834440dd60b8905e24009607b604870372819940d9606b5067f8214412a606f1034b8051c100e02f9063e83a240cc611f101d88082418c60d61088f803e40dd601ef0688830b2003b06e5033281b2c0d6a005b067f8214412a606f10379847c400420365034b8051c06c6036901b0800640dea02f9063e83a240cc608d5009e80674034206f7048b805240df2001d080481bac087a03f5001280404181e024500f280714039e01f3037782e14121601438240844ca020306eb035a819940432021b036f8230c17ad00c785d782f52004b0aef03d88051c100e02f906668313401d20f07011980a1403ca0229060781fe4059a0b0500a880a0a003b11f1046a819940d6a002101b080d8c0de2013d00ce806840dee091700a481be4032e019f01b281a5c0cc60c7d07448016c0dca06cb067f82bbc0f62085104a981b8c15d60e8b036482e7415b20aab055882b3c14a6078703798051c100e0369000c81bd405f203b101048318c03e601e50122807bc03fa01ff017282504005e0031068881e740f32001d007c8055c02860ba4800ec1be404120c6300f980804040a0795033281b940d6a06cb04a980be40dc606c90331807e4003a06eb021e80fd4062e0b3703778052c13aa0b1b00808059c0fae0c8100128031c18d9001d837c8085c003a0ca3079a80b6a04eb043d05ba4050e0df202090631807cc0402020503ca81a5c028e0807017c81ad40dc606c903318199413b2014300ab8091c04ea09d5016b80b6c12ca0087010b81b7c152206ea80a1c1ad40cca09d9037c8082418c601f30100808140f2a06e503658254c0dc60663057583a2c0d920b9d056c82aac15620acf052981e1c0d2e0147040380be403f20143016b80b6c0902096500438085c0dde06df037582a44029609d480fcc0804040a06e30364820f404ca0269064682c740dde0b8503c5839b411ce0ac880f9c19940dca06b503658254c038a01c9037781bac02a7043d05d4405260afe0f4a809ec47c400420365034b819940cc606b5063e83a2400b606e50365833fc15de07b104288254c0de206f300a38201c06c6036901b0800640dea02f9046a8078c048a01ef0148800bc00620d1100a48442404520801009e8054c1f6210f506c881b8202a706f3037880be4045208350419820040dee0c0f03ca81b940dc606b503328198c15d60e8b036481b2c173a0ad9055582ac4159e0a5303c380954048e0e4502b681be422060213064e80864043606eb04ea81e2c0dbe043d01fa80c5c1522043703e1823bc1591013d837b81bcc0de202f9034b8051c03c60245040381ad40cca04b5009e83ec40f1602550123832741c8a06f880a4c198c0cca11f1001080d940d2e06b5063e83a240291) (ReplayFast.packedGroup 2 0x1df0146804241502112280efc1bd421ea027b066981b8401b20c85037c4051e0cca0663035a831f41d1206e7066681bcc164a0807037a80bcc1e060e2b052d802ac047606e1008482a041e9e0c25007e803ec0dde06eb023f83f42004311f1000e807640de6014700104076606ce06b5033281b940d96022e8010c47c4003a0367000c81ad40cca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc7d0744847c4003a01d90666800640de60b25040383f8406ce03b1046a811fc152e09c50375823a401aa01d703ff83d540dbd01df83328198c0d6a0c7d074481b9c199a) (ReplayFast.packedGroup 0 0x40b))))
def a7 : List (Nat × Nat) := [(14,0x1e00e005a82a0132028), (16,0x78033416a0a804c81840b0028), (18,0xe006a83341920b5054026412007903881a4050020), (45,0x1b00d0064831815008803c81c40d2028), (99,0x3b81b40c105d82c015e09c049023811402e), (128,0x6803181820a804f027010e07f03881bc09c028), (158,0x2aa03801980b504c822811007903881840b0055026808002200a), (161,0xf807803981ae0d0064831815009904401e40e2048), (163,0x7c03c01c20c805402640fa05802a8140050011), (164,0x3fc1fa0ec06e030417809e04e024811407c), (165,0x2aa038019809004502000d806102e01600a004d018008002200a), (168,0x2aa038019809004501f40f206c03081600a004d018008002200a), (169,0xe806b833c19a0c904c822010e048), (179,0x7f83f41e80c105e027813809204501840ba04d), (236,0x38419a0c10540264050010), (238,0x5f01fc0fc05402000fa07402e00a003c01c), (239,0x10007c03201820a8050026410007403401600ae05502800a0042011), (249,0x3a019a0c9054026410e07f030817c090028), (252,0x3f41c20d5066830416a07c), (254,0x4001be0c105c028013e040), (255,0x70835419a0c105a82a00f8028), (256,0xe106a833419209904b822010e048), (258,0x2000fb07803701ae0cd05a82a01320920480228100060028012405000a), (314,0x74036019e0cd064822010e048)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11f1000e819940cc606f3035a831f41d120019037a80d9c004206e90016812340dca06cb04a980004040a06f702c3820e4100e0229016a80a4c0486023d03da80ec410a20aef00778046c036a0ca5027981bac03a60d11076583d5400ea06df0138c230c1b9501d3833281b940d6a06cb04a9847c406ce06f501d8836941b120d8f019c81bbc0dc201d30135843d402d3014d00b440816107208070114808f4046607b5071583a941ac60aef08908014417410001833281b940d6a06cb00168254c003a048d08f880d9c003206f5037980ec404120c63010281bdc000208c702288372c00b605e706d282e8414ad000188f8800740dee0587001081ba40f6a06f30403819940dca06b503658254c091a0367063e83a240cc602710119808f4000206eb016e81e4c17420c25068880b86002e0032816ec1bcc003a002108f881bdc0b0e0271011e800040dd60239011981ba40f6a0807033281b940d6a06cb04a9820e406ce0c7d07448198c076208d5042882bbc01de0bbb00da80b74006e0d1101ff82c040dbe07f70461833c400a20a8a816ec161c091a036701d8823541bb20da5043181034169e09430482815aa05ab023d011981ed40336011b0890803bc00ee02a585d082bba00030807033281b940d6a06cb04a9812340dd2083908f880d9c18fa0e8903318110c1a82000102048214409de02a380da83cf204e311f1000e8161c0de608070246800840dd2083901b381ad418fa0e890331819940dca06cb01d882354040206eb022180004125e04ef0138812c403ae06de8000c0d9c12a6048d06a0821441742019b003b80002040b002d03798318c003206f50104800840dd207b50403819940dca06b503658254c003a048d08f880d9c18fa0e89033180814118e04510627847a41c06023d0091808040dd60be506a0835ec10a2087105d0834440543004d06d040816004206e903da81bcc100e0665037281ad40d96002d04a980074091a11f101b3800640dea0c7d07448198c040a06eb0100808cc047a0ea5061282bbc002e0ba10688800ca040306f30403800840dd208390100808aa040b06e900d68318c041207b50403819940dca06b503658254c091a083908f880d9c18fa0e8903318000408860d4102048214423d20ba101f0801341af502018379800840dd2083908f88007406ce102b010b81b7c0df208c3070f400b6004206e908f88007406ce0019037a81bcc076208d5037382c94005a069704638081404760201014ec0bf4047f02fb01e9408060de606e7059281ba410720201011481bdc100a0dca8102c1b2c0cca06e5035a81a5c12b206e7006f847c406ce0c7d07448198c07620d1d057683094108211af08d681bac088e09608100c1bcc0dce0b25037481ad418fa0e8903318199402720a5b059281ba40dea07f304028200c231603d700a3c1b7c028b03b90370404e601be023b011e8041c1a3a113903cb83092005b00210374847c4003a0367000c81bd40de606b5033280ec4005a0147017e80bb405f60135837b81be413ea0101863480f1c117208b7006ac0edc20b5002188f88007406ce0019037a81bcc0d6a0665037281b2c076201d90010802ac0dda010103738051401a9010184a9833fc1bb2102d04288064c040100d58379847c4003a0019037a80084015606ed00ff820dc05e604a901958124403b2080707f080d9c0d6a0c7d07448198c0cca06e5036580ec40dce0b2500c58064c199a0177052d82f441926035b074b835d40dde0233011f80b1412b20529029680ccc07ca0aed054b811bc0dd6045d006a8333c01f60017044c8160c006607cb037c81fec0fa202170619804d40faa0c808055c47c406ce06b5033281b940d9603b100c18061c02de0e910847400860de611f1000e80764100e0fe101b3800640dea06b5033281b940d96002100558113c02720145037581b9c1d22048d067f838a410a206f70809844a407ea0d610179820dc187e1133037682424121a024b082e8040408360437021d80c4c099e04cd036f81be41c4e06ee8080c1bac0de601d9040380d9c0dea0a4f054b81be40dde0101061b8334a0157002108f88007406ce06b5033281b940d9603b1005581bb4065604a902428081412a60449067f80f6c1bb2102d027a8214408de0467019b8218c11ce0919061f8189c08c102058379847c4003a00ab0376807fc106e0019037a80bcc090a04a9019580764100e0367035a831f41d120663033281b940d9603b1037382c94199a0a5b0119808ec05260107008480f9c08ce052d053e843d4050606e1010280a6c118e0959043a811341fe60a24814dc333405b9020588f880d9c07620051006c83d841c220faf0377402ae004206f308f88007403b2080701b3800640dea06b5063e83a240cc60665037281b2c076200ab04638256410ea044d06848081405e601470246833fc10a20aef062a831ec10b6085f03d881b7c0dd60da5002d8362c1a220e2b0119801441b4102058365819940dca06b504ac847c406ce08c70684811341fc203b1046a81bdc0b0e09170256815bc1f1203d904748228416c500ab8010847c4003a0367000c81bd40de602050246838a40dee02f308f88007403b20665033181ad418fa0e89037281b2c040a0cff057781ec410a206f30403800640dea0837012580a6c1e060e2b052d802ac046606e106c78344400a2002e814dc47c4003a01d903328198c0d6a0c7d074481b940d960cff057781ec410a2044904a9812340de6080701b3800640dea03b101048318c1a820e67064481bac1b4a06ef068880ffc0dbe08c3070f81be404ca02170115808cc05260d390028809fa040b11f1000e807641fc20367000c81bd40de606b5033280ec411aa0147037b8161c122e04ad02b78081405da02fb037c808be036e0c688102c00640dea11f1046a8007403b20147037b812b4122e058702b5809540ade0665033181ad418fa0e890373833340de60b2500108201c06ce020503778077c1f4a0029062c83092040b0665033181ad40409) (ReplayFast.packedGroup 2 0x83908f880d9c003206f5063e83a240cc603b10000808a4047a02d5010281bdc0b0e01d30463811441b9604ef02f3806d417420be9008d4074e23e20665033181bcc0d6a0c7d0744800640dea001d01b3800840dd2002d024681b940d9609530000808140dee08390403808a4046607b501d88235403a6079305d083b64184a0a7d002883cba03a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x102d06bd846ac0dee01d3830b8372a026b11f101b381ad40cca03b1017e80bb405f602f3009a40006004206e903da81bcc100e0665037281ad40d96002d04a980074091a) (ReplayFast.packedGroup 0 0x6f0aef001b8216c01de))))
def a8 : List (Nat × Nat) := [(0,0x1e00b5054026410005802a8140050011), (16,0x1e00cd05a82a0132028), (22,0xf006402d415009902c01540a0028), (27,0x15501c20d006603241820b805a82c01500a004c823c11408804382100f207102c01540a004d014006401800a), (85,0x7082d415009903c81640aa028), (106,0x4001fe0fd07603841820bf05a828013c099049023011407c), (128,0x2000ff07e83841820b805a82c414009904902280f8040), (154,0x7082d415009904081e40e2028), (156,0x5540b8833019008a03e81a00b0055028013409200a), (162,0x1820bf05782a006c028), (163,0x1820bf05400d805c028), (180,0x2ac0d603b01d40bc05d02c015c0aa016), (233,0x1fa0e106483041700b00500264092019), (256,0x2e00f005a82a0132080028013c050011), (279,0x4001fe0fd07d83041700a004e0248114040), (287,0x10006082f01700b005002040f2071), (312,0x3f41c20c105c02bc140040), (333,0x15502200900450140092047018008002200a), (334,0x6082f01700b005002040f2071), (336,0x2200d0058028013208c044014006001900a8044018008), (337,0xa603841ba0c906282a010a07102a8134050011), (338,0x15501b00c105a828013208a0440060014004), (368,0x110048014009e0300088030010007)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76f017282ec419f60d29025383db205cb110508664070e0662032703968213c15860ab70568819f40da6076b03ca8201c115203b1046a8296c10220233011c80914184e01e300f280e7c034601c500e1823240ea210cd03ae80f1c19720c05016ec313405b501798000822a423e208c501d880e0c10c2084f04208229402ee080700bc80d7c06ae032d000580b740d0606d5039982b2c19ea0e89057781ec4150200e9011d83d4c160502dd800583b94109e0841040382314076208d5003b80c441bce103707828147c0b0a09f306248179c097e011480bcc0004115211f1046280ec40706086506148218406da084101bf813fc121a08a500bb8201c11aa054302a08370407b20179017280cc406a2032d016e837840622030f0782840dc10ea091708c882d0c13c902dd842781e54100e02dc8187c0cb41082080706f080c3c062b0f050188c001c2019030f819681504062a031101228001c061d033181d88235406ba03178305828fa062b0807052a82004181e054102a18213c064e032d01888001c206e0d2902b58347c097e08a3075380c4e22060219086140c460a820807078384034061f0ff1081b40b96109e07950403801ec00ea02dd834181b540e66070905658431c19ea02db87448309202f311f10000823141b8203b1046a80f6401a208a901c18201c14b60811011c808ec048a017904cf803741dde00b50886405e623e203b1003d801d4221901778000822a423e208c501d88006414420a1301c0824d41d220207010180824060a0ee7000680c1c115208c501d8823541d621113016a805dc10fa088104f68147c0d8a0179003b8300c0a7e0eaa816ac162c05fe0dc080bbc0c141fce001d07448271c11aa08a901d883ac422260fd3077380034060e0f85040382314025e0d95039e820dc033a02d5003d805dc191e0f27022a833041d42023d00fd82a741c32096f010d80b5e039e1088816ac0674106e080704cf8091403de02c30115800bc18020c4d03fd81ecc056a0bf304168377c210e0ea080bbc0c141dce0eb106ca81cf4033a083707e983e14100e08c501d88235400f600650038827ec191e0ea1054e839c402ee09d701158073c038a02c50153c3ae413ba03430594405de1eba0ee706ca81cf4033a08d9010c8086c1f22036b01c480f140e220c1b00e782744058602e504ee824f405ae052507ce814d41a49012f818283b9c001a030701d88120c069a012f00bc805dc04170ffd0793405e6100e0837009f405de11f608f504548231411aa0eed028f81614122e09e504f982804147e055104f6815dc0c7a03a7029b404fe118a08d500ce82ca4133e01ef0161800bc0ff602b305f9827cc0c820a3e8097c23ec115208c501d88235400f60c0304fd814fc147e09ed004b80086119203a301cb4007615da078d0577400660a0a11628000c47c4076206cb0372819940d6a06f3000c81bd4003a0367001081ba4026e0001005581bb4025e069704ac83764205a019300bc81b9c0dde0bc104a7404be003206f5000e847c40de60367001081ba4026e0001005581bb4026a06b5033281b940d9603b10403804fc12a60dd908168014c00ae0179037780cdc10a20bc1009783b52027f0021037481ed40de60807000c81bd4003a11f101b3804dc000200ab037680cac09220135041c81ad418fa0e890331819940dca06cb01d8823540dce0b2500c9805dc199a0a5506ec83a5c06b60d750377808cc046e0959042a828ec067a0aed07b080ccc00660d3f03d381b840dbe08c3070f81be4208a03d701da804ee20aa0bae809bc1ad40cca06e50365804fc02760137034b81b9c1d2206eb0016c231c16e10001801081ba423e2001d01b3800640dea06f3035a819940dca06cb01d8800040dda0485001681a5c12b20dd90816804640416023b01538114417820a4104b040a9e0d960665037281ad412b20c7d07448198c0dce0d9f013fc4494020d020b8365819940dca06b5034b8256423e208c70379800640dea001d009a800840dd2083901b3808a4181e080504018323c0dbe06f906398085c040b04470375404660d2e06b5033281b940d9602090105834cc0dcd002d800081bb40de60019037a80074026a00210374820e423e20367035a831f41d120663033281b940d9603b10403800b412a60dd9081683444023202290149808141daa0851019b80cd404ef06ef03708090e01720cd48102c1bcc003206f5000e804d4004206e9041c8201c023202290149847c407620001037680d9c0cca06e5035a81b2c005a095308168376400a20075013d83284040a06f702c3831e411720dca8102c1bd40d6a0665037281b2c23e203b1046a829b407c60e35045a82144191e03350100c09dc0df10119800e847c407620001037680d9c0cca06e5035a81b2c005a0953081681214003206f503798046408a20bc1052b8016a0233002d03798318c003206f501048198c0cca06b5063e83a24000206ed000e847c406ce03b1037281b2c12a60dd90688800840dd207b5024280cac026a0839046a804bc1a820119037581bdc07fe0587063c812ac0a5206df02b8822fc142a046d04768075a025f06f30631800640dea02090331819940d6a0c7d07448007423e2036701d881b940d96095306ec83444004206e903da8201c090a0135042882bb407c20409022181bac0402001704de40466005a06f30631800640dea02090331819940d6a0c7d0744800040dda001d08f880d9c076206e503658254c1bb20d110816800840dd207b5040381214026a083906a08218c066e03350375810340dde06e1010080ffc23d2026b005c808cc047a0293017381b7c04fe003305dd8047c11860e1f0153804bc02560037816d81be2005b06f3000c81bd4003a0135001081ba40d6a0c7d07448198c0cca06e5036581b9c02320b2504ac84494010500018379800640dea001d009a800840dd211f101b381ad418fa0e890331819940dca06cb01d8800b40002048d04a981a5c1afa08c7022881ee410e2096105f0800dc10a1) (ReplayFast.packedGroup 3 0x33586f3837840e96073f028f8161413e60917030580cce13ca039f0302826d205cb06ff03a38201c076208d502418150c0e8a0c0306f081cfc0386074b048b834a4220a074c80e1c296c048a09a680bcc0004115211f1046280ec407060865043080ddc06e6036d042780dfc121a08a500bb8201c11aa017900e180d7c06ae032b000581dac0e320077017281dbc0a3e058504f9831240bce061b008a40b960762035f019581c140ed60357052d808e4048a01e5017280304016a0cbc8172c0ec406be032b038283704191e053b086680b94039e030f823a81da20387084f027f8201c118a03b1046a8120c0912054302a081dac0ed20705038c8370407b20c03019880c9c0386))
def a9 : List (Nat × Nat) := [(0,0xf005a82a0132028), (12,0x7482a40e2069), (14,0x554045021810800a), (16,0x3c817e0b30538288124032), (22,0x33c1920c206082881400920488228110010), (27,0x17e07f02a010007a03b01b80bc028), (140,0x3841b00d5054028011007903881a4050010), (151,0x1f20e807003641860c105a82a414e0a2050026412408904302000f007102a8140092011), (155,0x6082a0140099038814409a028), (157,0x3841b00d706a83101820bf05d02bc13c09c04a0248114054), (159,0x7c83801820b805a82a414009404802000fa06c03081540a00490180080022008), (187,0xf0070032016a0a004c82280e206902c0140050011), (188,0x3e41e00e006402d4140099049022811008704001e00e20580280124050011), (225,0x78038010007d03881a00c205702a8140060020), (256,0x1fc0b605401e40ee028), (258,0x1c20d1054024409c028), (261,0x38019808604202000e206102a8124040011), (289,0xbc03e0100079034015c06e019), (315,0x2f00f806b02d815008003c81a0050019), (319,0x15502900c805a826412208a04401a00b00500268124014008), (339,0xbe03f01f20de06c030c1780b50548264114089043021010007d03d01700ac055), (362,0x7c830416a0b005002040e2061), (363,0x3b81a00a9051026412408903f81840be04e), (365,0xafc092045002800c004), (366,0x2bf044012409004501400920300100044014006), (370,0xf907803a41cc0e407003641900c206082d41600ae051026410007103401600aa05002400dc04c011), (391,0x7b03781b00d406302580ac054), (392,0x78032010007103401840aa0490180050022005), (393,0x7803801bc0cd06302b811c08003f81c40de06803081700b0050), (394,0x780330190092045021010007103401840aa04c02480c0028011), (395,0x1e80c105e02e016a0a904c8250082019), (408,0x1e80c105a82a414009904b0250110041), (409,0x2000fd07c83d01d80c105e02e016c0b5052028813209203e0104068019), (410,0x1f20f007003201820bc05c02d816a0b0052028814009904902000e206803081600aa05002400c0040019)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf850403822a4118a03b1046a80b5422260ee5009780a9c0c7e0f83028f816140caa0a01019c828fa054f0ee7016a8201c18fe0c8f039e83d0c04960a5b00ce80cd4047602c50032801c402f3010700848421413b9012f846a822a4114a030501d880c0c222608c5077380b54138e037d07f3800341f0a08070097836540e7a0a5b00ce80cd4047602450162807a400f6006500388041c02120c8f07a180714039e108501534025602ee00010454847c4118a03b1046a80dfc070608a50486805e405f60507047982404012a0fc9042281212012b11f100008231402f2017701d8822a406fe0383017d8126410960094824cc42fc05fa09f48242c000423e203b10462822a406fe038304868141c120208f304788229411aa1047042880ca41dbe0097023080f5c066205f9030580ea416be097e8230c22940041045d81d8818e40c160c0a804ac000423e203b10462822a406fe017701c18243402f202fb02838240411fe08f3047882094151a08a504038210406da03730430830a4065e032b0193802540ed60683036a81ccc0e8e0acb077781c2419ea1035074481df415de044f066b81dfc04760db8804ac229406e60861019780c9c0656086501bb80db410820807045482314076208d50230802541f0e06ff081a81d2c089e074d013380864204a11050064814e421f210e7028b802dc0166074503a08073c08ba03d68230c201c115208c5038281c6408c2115f003d802dc204a07710231811fe14b6081107104118e089e076e8230c1c640e0a080701d88235407ae0c8f006581dc404ce0219081284074220a0539087c8145c016601cf03b481d7408bb039f0239810d41836043304648115411d6041902f680e5a012b032f0193821040f2a080701d8823540076009501ce80d5c206a000b003b840dc089e044d011d809140526010700f18102e029e10f48197c22a4118a03b1046a8102a012b08d501d8800ec108207950403822a4118a032f019381264073a1035004a802dc206e007b0227811340476024501498078c21ea027d00a78099c2041044f850581126036e0d00804ac0e74100e03b1046a80f5c191e04490226808ec048a029300f28078c21ea019f00a780254039a10208226c201c1bc20f05052a8303c1066043f057783a241d4210090133808640426021b037e81b340e060e7f060d8091c039e0e4d01414112617f20ab505578201c00ca0071004a8381c08960f04804ac0e7417f202350149843d404a6039f046480e5c0fc20095057182ab4154e008d057783a2415ea0ea1022482bfc01920267080e84414111a08a3029c8070408e60e81040b8118a011b07ad03d78199c087e008c8225c303c087e0aef074482bd41d42021906538086c0d9a0adf03818306c11460afe8224c2324072e07e1004a82b8c209d043f8347808640ccd043b8149843d2073b0f93033583bfa05f708c501d88151c0a8a0f3706e080bec0c420f5b01ce405e6000208a908f88231407620383045280dfc11aa017904228212c0d7606c3079b815041f9101798000847c4076208c5045480dfc0706090d00bb805e40ef6050704788240c1202043b085f80c0413e9043b834381d240e6e0739036c82294153e0d3103c5833d41d120ccd0403810341e8a0aed0194833e4173607b9043c81d5c1c0e040f8119808ec00c5040d839b81ce40db208a5054f834c40f160cf5074481d240d0e08a9046280ec411aa079501b982184184a003b03b680cac08170331051f827b407ae0409804b838ea00770807018880cb400760a3e80bcc0004115211f1046280ec40706037f00bb8235402f2039d02c582a3c05aa0dc1080283b9c173e03f501fbc182c1745039d84528201c115208c501d882354073a1113019480fd41746035f002180fdc0e8e074301d38338c0a460df3039f827b4012e060b02ff817941c0e03a901eb83b2c046e0713030480154015103f7846a822a4114a03b101ce8444c07ea0ba3019480d7c0086080704628002c07ee076b06718148c1be6075504f68025c0c1605ff02f28381c075203d70765808dc0e3a06090028802a207ef08d50454822940762039d088980fd41746000b019482434100e08c501d380fdc07f60585029e81dbc13460ce302f28100e1d96075881fdc23141b8203e501fcc179c1d9503f781948296c20fe023b01228041c03c60ff900d181d4410f20eb481fac0ca4118a03b1046a8120c0a86054106e080f641346033102fc8375a073b08a50403822a4118a03b1046a80e740e8e0fcb019480e9c1bc2073f043c80f740e96051f04f982804173e11910198827b40756009703f380e1417f503dd852d80674131503a78601801dc0a86035481cec13fc121a08a50403822a4118a03b1046a80e740d0606d5039981cd415960ee7067a80ca41d120ccd077281d54221e0879011d8295414b6080103be834a41182051f04f982804119603850198803440756089d01e640e76121a08a5040382314076208d501ce80e9c07ba0de101f2816140a7a073b039e83bb41e2e07590194821e419f20ba304d18000c01d605e501f7c00a4020d03e58452822a4118a03b1046a8370407b2033901aa80d7c0c1603ab051f80e840a3203df846481814072d0339819483fa4067103dd803d801dc18fe0ba1077640e9e100e03b1046a8296c033a03350122807a400f60c03003b8323c0a760ba107a182144038a01cf046e823641fa9039d84868201c115208c501d8823540906054302a08370407b20c0306f080cd406720a3f04f680cc40bf2035181d282274067d0339845282354064e0329042883c9c1dda091704f28347c18120b61019bc0eec22b10335852d80b96048a099e80bcc0004115211f1046280ec4070608a501bf823540f2a084f04308432c02f2058b054780b541b821005034181b540e660acb03b58400c19ea10d1016d405e623e203b10000822a4118a038304308432c06ee037301b68213c1082037f027f82434114a017700bc83e1c0e860747040380ec411aa02e501ab801dc0669) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b702e3817340b7e08a902e8847c4076205ad02d180cac064e032d01a680d0c069e05c302cc8166c0b3a04a9012a8159c0aca039b01cc8157c0ba605d9054a816a40b4e0457025583d7c075a03388255c175c0b9208db02dc823640b6a08dd02e08235c0b6608f50452816ac22b2037101c680e24078a0baf02d0816940b2a05af03e68126c039e04d302178172c0b8a05bd02c8412a60686034d019380004060a030307a182294138e0739046c82374115211f101d882354054e0f5f01d180eb4073e0253019cc3a6c05f7047707ce40a9e122e0f43039c823d4114a0ee708ac83ba4071203c101da80e2c175e103501338321c13b6056d0474827f2025f08a504e3823d41fce0303018283b9c001a) (ReplayFast.packedGroup 0 0x33982ea8236411ba030702cb83b9c0b9e))))
def a10 : List (Nat × Nat) := [(29,0x7a03c01900bc05c02d415209904001c40d006102a8124022005), (70,0x4b81fc0ae03880c004c00b), (74,0xf0070032016a0a004c822811007102c0140050011), (151,0x3e41e00e0064030416a0a9053828013209204502240e206802c0140092011), (188,0x5f02900fc06402000fe07d03a01a00b805802a814009202200f0070014008), (339,0x1fc0fd07c03d01e00e0066830c1820bf05e02d81520a704e024811408604202000e206802c01540a0030), (370,0x17107002000fa06102a8140092020), (381,0x7b03601a40c604b0218108056), (407,0xf4079030416c0b5054828814009904b0250124088), (410,0x78038010007d03881a00c20550280124060020), (411,0x1cc0c306082fc15c0a9053828813e086), (412,0x4001fe0f707303801a00c404041fc0fd07c03c01c00cd064030c17e0b5054829c132095049022811208604202000fe07903881a00b00550280130060028), (424,0x35817e0b304b824810c016), (462,0x5b0288138092045021006c004), (467,0xf907483041780b805802801320940440184042011), (494,0x78038010007d03881a00c205802a8140060020), (495,0x1e40c105f82d81660a204c8248082019), (498,0x8003e41cc0d806082d41520a7050026412408a04402180f804c), (503,0xf0064024010007103401600a00490220080022008), (506,0xf907483641820b5054829c140099049022010c085), (507,0x1f20d806082d41400990440214082035), (508,0x78030413208003881a009a0410100064022008), (509,0x4001f20f007303601820b5054829c140099049022811008604001f00e20680100064022008), (513,0x3f01e00cc04802000f80710340080022008), (516,0x7902fc16c0b50598288124035), (517,0x2f00f804001e40d005d02c015408a037), (518,0xf807a03c81e00c806082d41520a7050026412408a044021c10007803881a00c2011), (519,0xb8832012006802c01400920300088030010007), (541,0xb883e010007903a01a00b0037), (543,0xfe05701c40de00b), (548,0x1fe0fd07a03b01820bf04e024811407c), (549,0xc2417007f03c019a0c605f82b814409c049023811408404001c40d00610280078038004), (550,0x2e00fe07c03c01c00c6057024811c08a04202000f207103401900c205802a8140092037010004400c004), (551,0x7f83f41e80ec06082d41520a004e024811407c), (558,0xf807003201820b5050026412808802c0154082035), (560,0x1e40bf059829c124032), (561,0xff07a03b01a80c105a82a414009c04902280f8054), (575,0x3c010007d03881a00a004101f00e0060020), (578,0x7c03c01900b5050026412408a04402180d0028), (588,0x1f00e006082d41600a004c82040f2071)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12f88f880ec4000208a90403802540142036901ee812d40076036301b280d84118a037f01c1813e409fe08a50097412d610fa088103628147c13d9012f840380f741152012f0393812c40e95012f84038378407ba08a9046280ec411aa012f028f816140962084703948245c13ca0d1f062e8391407aa0de5064383d0c03c6024500f78303c11a208d3052a8422c073e07ff02f0800c209630585028f80ec411aa08510194827b4167a03bf0665820041bca098c8097c3bb42072075901948000c10f200290775403ae01d60106801dc0254014211f101b180da406ca03610000822a4118a03b1046a8212c06060a210614833ac070608610432800ec0b16012f022a81dac09120df305cc843040956060b01ea411560b160865027c8213c1096084d01b180da406ca0361046a80be405ea02ff0177824ac1ae60bb1025581dbc0e0a051f06a98340419f6091704718237c08aa075106f5810e40eb904ab845480ec40656052302448346c077309ed048e80d32025f084f04208212c109a0807009781a0c0daa073303a382b2c051b0fdd07f6404be0b1604f904278212c109a08d5017a80bfc05de092b06b980edc1762012f037f81d2c01760deb028f8354c1a020cfb03a08245c11c608df022a810e2025f04ff027c8213c1096084d0403823541fba103700978354c20e60cfb041c81ed4033600df046f815f402660c87008d404ce10720807011e8049c0246022d008783afc04420513009981c0a00770865043080ddc06e6030304278212c109a08a901d8823540076028d03a381c241fd6076b02c080cac0a46048906f982e6421820d1b04f68182c123a034d049540a36007604f901818213c1096084d0403822a4118a03b1046a80a340e8606ff01958148c09120df305cc843041f0209ed03058025c136a04ab03a58161419fa03b90256c247419bd04ab83a0822a40e860df302448148c065606ff027c8296c048a01e500f18183c034601ab039f8119c08da0c1b04918308c0a16091304878352c1add028d801d8213c1082084b042680a340a46051f013040a36007603030427821041096084d040382354051a058506a980efc100209170114808cc048a0c4d00f1847241e0903bf82ba80e4413c903b982c2823541ae2057501c8c296c0356098a8146c09840656048905cc8002c1d96011500148041c1ef204b7072540986100e076f036981cb41586067d03828296c156e0233011a8091415a20c4d00f28078c1a1a0ab30577806a4155a0e8905538301415ea07cb057f839cc02ef07db0625400ee109e084104258213400760683036a81ccc0e8e0acb067a83a2415de0ccd001482a0200770303040380ec411aa03dd06f0804bc0176003b01888150419b100bb846a81cfc0176074a8097c2104109608d5081b83c140177058506a98245c13c900a188f880da406ca08070000822a4118a03b1046a8006414420a13049a80d24060a0e9101a9800341d860ee701048365422260eed041b80bd4033a099f0594807bc058609b7001740256100e00010454847c4118a03b1046a805dc012a0305074880c1c001a03030773804bc10fa087f044081aec12ea09ed0050811a40d86049901308149c0a520eaf04e683b94017606bf01c08141c1216090901d7802cc21ea0a7d014980a14051a07ff0607800bc006601090658804cc180603d7064783d740aca06c7060880e42075f03af05c140e460d86080706078329c04320f5d035b80ee4072206b9018c8249c04c702850019409860d8604990440821f4076208d50362820dc1db600e784fa8323c0b1d00bb88f880004118a012f04548201c02ee0095018280c0c1dce046903618126411aa03b104ba8220410fa0e91000680c1c01ce00bb076d841440ffe028506584039e025e00950748847c4000208c504548201c02ee0305018183b9c08d206c3024c800341dca06bf01be8235407620975043e8220413da00a1035d8196c1fa6030707c2827d407ae0c8f02c781b1c0a4e09170294815940a36055f04e68350c0f7208b30254808cc046a023b0149800cc19ae0107008480a0c21ea07a900738098c04c20b83073f8292c06ea03bf08b082ef2095306bb03598303c194e0941010c8086c1eba06b701b78268208d303b1043e8220413da08d504ba81acc05aa1113028f81b1408af0a5b00a7c0b141b2d012f80008025406060e910182805dc115211f1046280ec411aa012f01c083aa4029e042f888983abc114e032b01cdc148c13d9014f846280c0c060a0ee7016a80034060e0807077283c9c029e007b019a804541dda034380d08357a029f08c5018180c141dce02d5045480ec411aa0c7f06e08323c1dda0543029e83d0c106e0a5b00ce80914058a01e9060c80714039e039f051f83e7417720343075b404be00020095018180c141dce0e91000680c1c02ee080708f882314114a09c7046b823ec11ba012f039c81264029e0eaf019580ce400f600290765804541e0e01e5008483c9c096e0a790234811f40a52052d07ce81cf402ca0f00819cc0cac118a03b1046a827d407ae0c8f01a6814a40b1d014f88f880004118a009504528271c02ee0e91009781ce4093208d7018180c141dce000d01838201c076208d5077283c9c06720f83003d8245c066a0029008a83c1c03ca010700d08067c1ee6014f08b481ee405820cb107a180e6604660285060780d3e059a0282819cc0004012a0303018283a4423e208c504528271c02ee012f039c81264001a0ee507938236c11ba08fb07f38164c1dce030707c28167c100e08a901d8823540b6209f501eb8323c0b1e0f43048b80ce41f2e034d02b28157c15320a9503dc821ec08ae034f07af80ecc07760e9b044c83e740f9a117481a7c3b94152a0739046d8237411ea08a507e98201c22b20ee905d7843d40f9a049b014980a14051a042f0607800cc005e0cd70084801940f520e7b054840d36115208d5051f827b4012e0460819cc0004060a030307a1826940b1e05db0793816ec0bba08a504e380ce40e71) (ReplayFast.packedGroup 3 0x201c2cf4048a092b01df8078c0956091700d181d42068708d5045480ec42226032901a1840e40ede000306718100a068708d5045480ec422260329042382114100e08c5052d808ec048a01e300d1806a4099a0ce3043c80d0c0cfa0b5704f680fa412f2010704898333416660e89045783e52099b084503a8819e418760ff9075e40d0e108e084504548338c10f2067d05ab80fa4020e0ccd074483e5420f608cf048982cca025f003b004a8028423e2036901b280004025e06d7034181b040e6a07470773836b4138e0e89066683b2c0052110f03aa404be007600950050847c406d2036504038000407ba0de1009780c141d22000d077683c9c06860114825dc068418b9))
def a11 : List (Nat × Nat) := [(29,0xf907803801900b504c822810e07102c0140050011), (74,0x7803801900b5050026411407102c0140050011), (80,0x3c01c00b505082641140710348140050011), (93,0x7c83a41900c105a82a413c09c04381f0098048), (115,0x3f01f00f0070030416a0b00500264100040), (117,0x14806403140d005802a8140092008), (151,0x1f20f0070032016a09904502000e205802a8140050011), (153,0xa683fc1e00ef06402b812007103401600a004d0248110040011), (167,0x5c41f807d03881840aa035), (187,0x12e08802b812005f02800c005e026010007c02200e), (304,0x7e03c01c00d406102b814409e04e024812008a04202000e206803081600a80500248098040011), (305,0xbc82400a00300088038018008), (326,0x1bb81900c2051024812008a04201a00b00550280124084030011008002200a), (412,0x1f00f207803801aa0c105a82a414e0a004c8248100040), (417,0x3f01f20f007303901c00c806082d41520a204e026412008a044021810007103401840b00540280124040011), (422,0x1e80f206082fc1700b5054829c128092), (423,0x2f00f804001fc0f207403781a00be058), (456,0x7803801ba08003e81c40d006102c0140060020), (460,0x8883e01e008003f81e40e8071034017c0b0050), (461,0x7c83541820b805a82c8148094), (471,0x1ec0c205c02c814c0960450218108036), (476,0x3dc1e80c105f82e016a0a90538290128092), (479,0x2000fd07d03e41e80f007603801780b504001c40d006102c0140060020), (513,0x2e210007e83e41e80f007303901c00c206082f016a0b3054829c14409e04e026412408a04001f40f007103401840b00540280100060020), (535,0x3e41820bc05c02d41480990450218108054), (554,0x1f20f007483801900c105a82b81520a7050826411c08a04382040e206803081500a0011), (555,0x3f01e008003e81c40d006102a814006a030), (564,0xf9078030416a0b00520280132093045021810807103401840a0030), (596,0xb803e81e40f0076039019a0aa054829c12608604202000fe07103401840a0030), (597,0x4001f20d506082fc16a0a90538264124078), (598,0x3f41ee0ed07303081660a2), (600,0x1fa0f907803981c80e0061030416a0a40510278138099049022810c08003e01c40d006102c0140060020), (602,0x3e41820b805a829012607c), (605,0xfd07c83d01d80c103e01840ba055)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x807038583e840ec502ad8005835a4049f07b9001740936106e11630403822a40eda0705038c81d441f4210f503ae8306c049e024d021e810e40a16039f02098437a02230807052d80a4c048a023901d88044407ba01e306f181db40e3210f5015780ab401ce054783b681c6422be0349805b8037202230807052d809140762007b003b8323c197e0c5f004d80674012a01e900e281c6c206a0774804dc1dc40e0a0719088281da2012b0783081a81c8a007700010454847c4118a03b1046a8025406c20363001d80444013610bf029b81b5c0d0606c1039a81dec1dce0dad04e380bb405e602fd074480dfc0706077f01a481df20a6f08a908f882314076208d5017c80bd405de0301075883d140e7206c306d781b6c0d0e078103c180dfc07060e8901a4c392413c6090d01a3c2bb4014310d708be4026e022200950050847c406d2036500008026c0dae0683036081cd40e8e0ee706d680ca41d120ccd0765800a4020e075501f483bca01370111001d80254014211f101b180da406ca0361040380004115203b1004d80d24060a0e9107c280d4c068e000d076083f4c1d9601150783800a4020e01090793807941a1a0537035982244111e088104418196c0d760ac7055c82adc15a20c0502a383bb422e60eaf07a682bc418b600fb007f83e741eba0551826c811e20a8f03dd00d583abc0a8b03e70237414de0002030508f882314076208d50754824d4138e0537077683794122e014907a180714039e0541875b83e720a6f08dd046b80f740356046f07574026e0222003b004a8028423e2036301b480d9406c208070000822a4118a03b1046a80dfc070610230823824340a0e08f3047f8240c12020fc9042280ca41dbe0cf9004b81ee410f20513029b81d240e7e074b0703837841c8a023301498026c0e9a0f2f060f80dac04ce1186829bc144c10f2032904228201c118a03b1046a8149c1c8a0537004d80dac136a056d06f28078c022a024500018381c1b55009b8289821e4108a0807029d814fc1c0e024500f18069c0136056c829fc21e40f72080703ad836ac0e020f690797414ee100e072d038281d441c0e023307be414de10f208b303dc8201c1bc210dd03ad836ac1db20003082b83cbc05060f070119814be03ca02cd81668303a0a4f103903ac8000c1d95051383dc8201c14b60233012283cbc03c601a306d540446007600950050847c406c6036901b280d84000208a9046280ec411aa084b01818288418520ceb01c182a34121a05070412823c411fe0903048080444217e030d03bd80bb405e602fd0262c1dfc0372077c8186c0be405ea02ef018081e040f0601b9860482eca0223084f04208212c109a0807008881a0c0daa073303a382b2c0e120cf507f583a2415de0c4d01198296c1c8a077c8088c210410960807045480ec411aa011100dc81d240e860f87037f80cac147e00b3081281d341dba02b1872281d2a0373086501bb80dcc1082084b0426822a4118a03b1046a80c3403720e450158827a4118207e7051182d0c13d6089702b6827b41bca032b026240ac6115202ab01958376c22e60f29068140aae100e076d03b881c140e320267010c803241f0210e7028b801840eb901b98403822a4106e0a5b0521808cc048a029306268078c1a1a039d00d1806e4055e02b10155806a41e0a0d43087a81ee40eda070b034381b640062032b06ed845cc1ce600970062c1f2c0fc600c5058840c3606ee03730427821040f2a084b04268201c115208c501d88235404c2032b04f6828fc012e039703e58233c118207b90186813dc0f02103708bc802cc000e0c4d008a80a14096e0d3b02338141608fa0776827bc201c106e0a5b04098290c046602450626800c403ca01e3068681eb40fb201a90740813be0fba07df05874044610ca037701b9821041096080701ee837840222074907c381d2c0dfe073f072283e040e9a0741013380864019210e7028b801820223080706f080f740606084103ca8212c109a03b107ee840dc073a0f050722843ec0222100901f5808d4048a008d00f28078c15de01cf00e68067c1d120af508388306c089b021b028b40fae181e044d0097c08640e15011183c183a840d1e0e890879403f61c8a08a90462823540ae60c0902b582264034208d104668078c073e03d500fb802bc101e0b7d006e400ee012a00a108f880d8c06d2036501b08201c000208a9046280ec411aa003b00978162c09de039b01bf80e0c09f204ff04528444c108a08470194813d40d06074706d681dac1d120ce302918122415da0ccd03aa827b410720f8d06bf80fac046601110235808b402120c5104918089401fa0761061180d340efe077302898255414dd04f5846a822a4076208a50889821140b1602f9017a80bfc05de092b025580ef40e860d1f045f8245c20c607508277c47c4025e058b001d802540142036301b480d9406c208070000822a4118a03b1046a813740dae0683036081cd40e8e0ee706d68271c1d12037f0666813e409fe0e4103aa8443c10f2023b0088800bc186a0ccf03ff81c240ec2022d090581454044a08fd03bf828740a5e0a46826ec47c40b160807045480ec411aa02f9017a80bfc05de04b504958136c060a0e91000683bb413ce0fe5068f4136e23e2092b01d8822a4096a08c5046a80dfc070604f9027f812ac06860847019480ef41a3e08bf048b82d5c20a60f0e81dec0d0c108e08a50345840640f0a0e8904f180ef41f1e070c81a1c2294118a0eed07a182144182a0e4908ac404be007600950050847c406d203650000804bc07360343034181b040e8e0ee706d681dac06520e89067183334099f0ecb03aa40e6e115203b1046a80d24060a111307578229c073503438097800ec012a00a108f880d8c06d2036501b08201c000208a9046280ec411aa037f01c1813e409fe08a5088980ca40806034303a181d2c19c60ff9052d81cfc099b023d06684100e11aa08a901d882294222603290423821140a3e0585025882e7c13da0a5b0322819040805) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb3d0464835aa0aaf0b31015680714039e070706b781d7a055b070f03b3836341add024d87cd81c2c0f06110503ba40446114a1163027d80c24100e08a9046280ec411aa0a5b012280a4c0222036101b280da406c603dd00f28078c034601ab01268154c0656048705e18155c090e032b04038296c048a01e300d58068c07ba02930119820dc07b604670657814b4122602ad069380abc1dba10f5002a81bec0e2e0a1f03914154e0eda071903b88026c038a01cf0133843a2049b116304038296c052608a5027d81404061208a90786809340656048705e18154c0aaf0757088d845ba0aa7048701958201c14b602930119820dc07b604670657833940a5a0f1d015783b7421ea005504cc80e72055f) (ReplayFast.packedGroup 0 0x1566109e084b012980954073e))))
def a12 : List (Nat × Nat) := [(29,0x3c01c00c805a826411407102c0140050011), (74,0xfe07c03c016c08003f01f40e206802c01540a0030), (77,0xfe07803581a80b605702000e206102a0140060026), (80,0xe606102d815c0a9053828813c09c049022810c007), (98,0x5c40f403c01d80dc06402f), (126,0x4001fa0f407603801820b805a82b815209e04e024811408003e01840b005502800dc060020), (136,0x3e01e00e9070032418c0c206082d816a0ae054829c132096049023811408404001f40e206102c014004c011), (151,0x1f00ae03f81e00e206f), (220,0x2000ff07e83d01d80c105e02c013809904902280f8040), (294,0x3f81f00f006b02b81520a704202000f00710308140060026), (295,0x88024011a0500180080022008), (341,0x7f03e01e00ea073035019a0c605b02b812008e04001c40c20540280098040011), (342,0xfe07803981a00cd06302b811c07e03881840be04e), (343,0x7c033815c09004001e00e206c0340098040011), (344,0x3fc1e80ec064030413c09c04902280f8048), (358,0x17007802000fe07703881a00be050), (390,0x1f00f407603041780b004e026412408a04081c40c2040), (417,0xe606082f01700a9053824811408604201f80f8040), (419,0xaa80e606102d815c0a9053828813c09c049022810c00a), (420,0x14004001e408203e01e00dc060020), (461,0x1f20c105a82a4142099045022410c054), (478,0x4001f80e606082fc1780b8054829c12408a04301f80f8040), (501,0x2e00fe07c03c01c00c6057024811c08a04202000fe07103401900c205802a8140092037010004400c004), (513,0x7e83e41e00e607203801820b5054829c13c09c04c822810c08003881a00c205802a0140060020), (550,0x7f03c01de0ea07302b80fe071), (610,0x4001e80ec07003041780b004e026412408a03f01f00c0040), (614,0xb883c019807d0308134088011), (615,0x3c01c00cc04802000e20680300080022008), (621,0x10007c832016a0a904f027013208a04402180fc07c03c0154080028), (622,0x1f20c805a82a413c09c04c824011408604081c40d006102a80a0040011), (631,0x2e206c01e00c004600c), (634,0x1f20e607203201820b5054829c13c09c04c822811008604081c40c2054), (635,0x1e00e0064024010007d03881a00c205802801240740350100044018006), (642,0x1f80d906a82640f8056), (649,0x1e00e0048023410a08003e81c40d006102c0140040011), (659,0x7e03c019809004302000f80710340124040011), (663,0x1700b003c01c008003f81dc0e206803081600a0020), (667,0xf805a82a413c09c04c822810c0810388184080028), (669,0x1e00d406602b813c09004282000e206802a0140040011), (671,0xfe07802b812008d04282000e20680280130040011), (672,0x3781b00c304b0218108056), (674,0x6e03601aa0d206682500a8045), (675,0x5001f00d405b02b810005402080f0060020), (680,0x6c035c1a40cf06302580be056), (681,0x3f81f00f007303501920c605b02b813209604001c40c205f02a0140060026), (683,0x7f03c01cc0d6068033418c0ae04701c40c205f), (684,0x3f41d80e6072033417e0bc05c02d41480a204f027011408703e01e40ea055)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x395821e8099c11520435021b8073c082a041300f283a641132029101ca8067a08371163027d83e0408360723038b808640ae1041b848b813ec22c6057304278212c0a0208a902cc8106c043210250607802cc048a039f00f182cf4034301a102b64106e122e0573042782104109603090403822a40d1e0ea103b383a24087a0aef015680794048a01ef01488303c189a10f5011083e5c04a6043701a580e7c1ac20b3d020d815b20b33116302958146c21ea103b074c80a4c0ece04150607810f40442043682cbc45e40e1a078508828032404ce07770873812040b2301cf05bd400e60056036901b28212c1082084f01b980ddc10c2086500888229422c604fb028080c24100e08d5001c8024c037a01c782bf82dac22820de500f1809141b060d87040082cb40ea101bd880c81d640d16076f074483b2c065604870688834120127084f04208229422c604fb02808378422de075703ac815fc16d6114106f28078c048a029106c1843d4100202550680400e60056036301b480d9406c2084b04208213c06e60377043082194022211630403800e401260f810386842ec0e090093843282184109e0841042582294076208d502cb82264012601bd08bc4024e09f60501085d815fc16d6091703ae8340416fe009280dec021c0612103703b781d940656048705e18349c0172060d0626828fc050a0e0c8043c1e042176076c801cc00ac06c6036901b280d8410960841042780dcc06ee0861043280444114a1163027d814040612080701d882354038e0039038581c340afe01bc801cc213c10961163040382314076208d507c08165c11320bb102c88021c00721025005b80f52038f086101b98213c1082084b04528235422f2039d02bf82dac122e014907cc834041bca052b07d84021e109608d507c08165c1762089904278458c0a020807046280ec40b22003901ea8030405a6008700dec245c0292112f007e4021e0eca0777024083bdc09ae0971051e400e60f960f8104278212c22c60501045480ec411aa057f081b82afc0e7606dd034581d941a620aeb021e83cb40f160e8b020a83a64072a003903bb8120421d9003983d883e04100e026b00cf80a4c0522028506078079400620087001c4067e22ae10f4801cc06f41e1a01c706c28306c15e6022100cf800e4181e0df505854165e0b260765048b81656094a014882c9c10f409ab0413026a810e20b2304fb028080ec411aa078103b1815fc16d610fb048b8052401fa01f785bf8321c012710ef045783a620057084b04208213c06e60377043082194022208a508b1813ec06120807046280ec411aa0de30015807dc0af20de1004981d6c22de070103ab84414204a0753005c8317a0af3076d038281c640aa6077101338137e16a210e68049c213c10961163027d8231411aa04df04fa8024c0b1e057783e38459a09bf057304038137c0e1e06fb05be802dc04ce028b013e4137e0ae6080701d88235409be0b51010c8303c1bea023901228037403ca00b7005f8071418be071a826fc15cc100e03b1034781c8c1d420b7d074480b4c0ef20c5f02f3834441f020f0703b380794087a02ac8049c13ec22c605730280822a4118a03b1046a827d407ae058f004981c3c0df61009013381c0c087a04df00f280714039e10e902ab4137e048a02910607843d404360fa702ac4024e122e04fb08b1815cc109e08410425814040612080704548137c019e02190607808cc046a024500478079403c607e703f580714039e019f0460821d4005e009301ce81c6c000a0c5e8049c033c109e084b081d840940ab200b904468222c18be035702028024a09bf084f04208212c09f60309040381a3c0e460ea1006583a2415de07b1026f828441a220d4f03b3810f4197202ad02b2c3c1c03c904df8240810140aae056504518137c112e03cc82b9c1c2c0f061009010c81d8c0ae30c0f021e835bc0ad7024501a4c073c03c901f7842782104114a1163027d81404100e08c5064780b7c1416057f05b580f2401a2114106f28078c048a01f706c18361c0ffa116f01a481d5a05bf03b10184821841bc602df03b740f26109e057f05b58065c097a1140816fc2314191e086101bb8213c1082084b04528201c0762103703c0845e40e1a07b1005b8030405a60777062f812040bce000507c0800bc0eca0285077b8187c04f902d3805b809ac2036028b86508085605160e3280cbc213c10960a0b02bf806dc176204a508a0400ae0762030904308378c10960841042780dcc06ee086500888229422c6080704628235400f6006500388300c00ee03d706478317c06ae035d004d81014064e021506cd800ac050e019700678086404a3115b060740856100e084101bb809340b1e086501b98213c109608a508b1813ec115208c5046a80854111a088b045180f24012609e901438065c04320c0f011a80224011e001f03f38230412220517021a81d7c220a071680cbc201c0e02070707038066c1361009384038155c0aca0093037d81c6c04ca10e68049c099c21ce06fd03668199c0e0e0aeb074582bcc15f60add055582ac4159e0a5303c3815ac032e0ac7056482ae40f160ab7056882b8405be0093014980b9c21ea02d30128838c20adf02130606415ae062611fe82b2c201c0e1e0563000f8362c043a115a82b1c368c0ecd021584038210406ee024d02c78219406e608a508b1822a4042a09e901438156c22de06fb038d820e4033609ee82adc099c019a03cd0465823241182080102b1832840166039e8143c210410960807034783a840eb60e89041c81ed41c0e019b084c82bba042b084f04208212c22c604fb0280822a4122e0559010a81bec0e460e9b038d4085609f6055705fc82ad4155e116302808201c21ea029301438360c181e044b0046820cc106a079103c782bac1d160af3057e82a9415560ab105678294c0f0e0abb057280854019a0ca7010c8086c079a0703021a8225c09bd0215838782b0401960d8b010a80884157a03cd03b382b9c119a0cac82acc245c0ab1) (ReplayFast.packedGroup 3 0x373042782104109608a508b1813ec0a0203090403822a4076208d50088800ac06c2036501b480d8c0072021b021c806f40ada059901228361c0b3b0c0f02cdc08640e01059980f28078c0aa60de501958121c0a52117302b8c2cf41ff5056d834783a840ee2075b074480cac090e0ecb05778001406b1043984328218406ee037304208201c1bc2028708b781c040eae00c90133840ec220a10e707cb81d4c039e034b05bd4086e10ca086101bb80dcc108204fb04038086c010e0597085d81c140e32041b82a981dc40192026708734086e10ca086101bb80dcc109e084104258229422c604fb0403815cc0b2e041b038781bec20120703021e80e5404360c0f028b80914082a01e50209c073c0871))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x50105b5845040e12084b01e48245c097a04a501b080d9406d20b7f044c83e041d3208af07bd81d820223077b052d840d40526076b001cc2f2421e9002b84328218406ee) (ReplayFast.packedGroup 0 0x437))))
def a13 : List (Nat × Nat) := [(21,0x7c03c01d20e0064830416a0ae054829c13208e045021c10007103081600a0011), (28,0x2f00f806a82f01700b5052026410007d03c81a00b0037), (67,0x7c03341920b504c81f00f0054), (73,0xff07c03c01d20e006603241820b5054829c10e08003e01c40c205802a8140060020), (136,0xf807803801780b805a829013208003e81c40d006002c014006e030), (203,0xff07e839819a0c105a82a41440a004e022810e07c), (207,0x2f00f805e02e016a0b205202000f207603401600aa037), (208,0xfd07d03d01d80bc03e01840ba055), (222,0xfc07803301920c206082d414409904b024812008a04402000f80710340150040011), (227,0x7f83f41d20e607203801980c906103041780b5054828810007c03881840b005402800c0040011), (251,0x2000ff07e83e81f00f507603a41cc0dd06a033c19a0c906102d41520a204f024811407c), (266,0xbc82000da04101f00e0060020), (269,0x10007f83f41e00e9073038019a0c9061030416a0ae054828813208a04382000f8071030014004c011), (296,0x7802b810007103701a00a003e01800bc04c00e), (323,0xfe078033011408704001f80e206803081540a0011), (325,0x5e41f00f004001e40ec07103401600a004101f00e0060020), (361,0x3e01e008003c81c40d005802b81540a004101f00dc060020), (367,0x1fe0fc07c03c01920c105a82b81520a7050026411408704001f00e206802c0140040011), (420,0x160070037c10007f03081600a0020), (458,0x1f00ee074838019e0cd06483181840bc05c02d41520a204f027012408e04502000fe07903401840b0055028013806e020), (484,0xff07e83981c80cd06082d41520a2050022810e07c), (521,0xd0067832818c08e03f81840be04e), (525,0xfe07c03c01cc0d4064831816c0ae04c825810007903881840a805001b80c005e026), (618,0x7f836c1a00cf066831811c04e), (623,0xfe07803041780b805802b814008003f81d80e205e02800c005e026), (684,0x1fa0e6072033417e0bc05c02d41480a204f027011408703e01e40ea055), (685,0x8083f81fa0f807802fc1780b805b02d41600ae052027811808003f81e40e206802c014006e030), (689,0x3f81e00e606f034019a0c605702380fc04e), (690,0x1e00e004802000e206803081780b00500180080022008), (693,0x171070037c10007f03081600a0020), (695,0x1c0c0fe07203881bc0d4064), (696,0x1fa0f407303901b80d806a83081780b3051027813809404902280f8054), (697,0x3f81f00f0073038019a0c906302b811c08003c01c40d006102c01540a0020), (699,0x3f419a0bc05a828013a099), (700,0x3f81f00f007303501920c606082f01700b605802b814009904b02000e206102a0140060026), (712,0xfe07c03981b00d706302d812c07f03b01840be056), (713,0x7f836c19e0cd064831811c04e), (714,0x7f83f41d80db066830417809e04e024811407c), (715,0x1fc0fc07c03c01cc0c906302d815c0a9053826412c08404001f00f20710308140060026), (717,0x1980ae03f81c40de04c), (718,0x2e00f006602b810007f03881a00a004c)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x807046a8007c00620683036081cd40ef60ee706d6833fc06520e8903aa82bb40f6a0e07011980a4c002a0a8707cb81df40ed6052b024380f8417821173023583cbc12460369070280ce2002b06c1039a822a423e208c501d880c24070608a5067f81d540f6a0dad074480ca4141e077b034180dfc11aa10f5013d81c74169a0709000a800d406d200d900288377407ad003581d883cbc006a036505cd8344408020c12803fc0da401b20c8e8018c007c000208a908f8823140762003b018480e0c114a0a0f01bf8458c0a020807046a801fc06d601c70018800fc108a0847067f80ca4063202e702d180a14048a029300f1837940b5a076d038c81dc421ea026708258027c04f9028588b180c24100e0d8306c381ffc0ea2075b03ab81c541b8e0fc505e08099c1b560c1f014283cba063303b1046a80da400f6007701eb832fc18be035d01e081c64125a0768801fc0004115211f1046280ec40612038304528283c06fe1163046a83d141d5e05a108bd80cac14b60a87021d400c6038e00010454847c4118a03b1001d80c240706007f01b58007c114a0a0f01bf8458c100e003104228211c19fe003f0173837840eb6067903ab81c541cca07590804843dc1d12074f014980a1415da0d8303ff83cbc06ca08710020c11141365003f81948211c108a116301848201c118a03b1046a80da400f60c03003b80f5c0b1e0ba1062f80d7407820401019f833e410ee1189001f801041b560775070380a4c21ed003180e3801fc003e000108f8823141152003b01848283c0762037f08b180e0c100e0f4507a1845ec206a0eed020a81aec076a0de1080483c9c1eba043d050182a541ede0de50252812f40f72087500f182ebc048a01ef0607800c40632108a81dac3d0c100e116307a2840d41dda0415013380dac118a03b1046a80da400f6007104a480f5c071203c101da80e2c08520f27041c8381c03360c9f0122807a4095301cf04fe410a611b606bb046b8201c22c60f45081a83bb41e8608d50643845a4054e052b087a80a4c1b0e0ca707b582492082b08a508b1813ec0a0203090403822a4118a03b1046a821441f9205a5028d8336c05260291074c8361c181e0ca704568143c1e4e0f5d0254810f4082a056102af810a418060349078d4071e003e00010454847c4118a03b1001d80c24070608a5050780dfc22c604fb02808201c11aa002b01738071c000208a9001d80c2423e208c5050780ec406fe116301c182294003e002b0173801fc0786036b027d8201c11aa0de1019082114108e0cff0194819e41cca075703ac81c541f2e0e89060a8282c016e10f7053e82bb406ca05b1814280e8e0ffe0f2e8190c47c4078608a9046280ec4070608a5046a83d141dda117b07938282c122e036101b1815b40d760e4508978052205070de5089540796052201e2803fc007c000208a908f8823140762003b018480e0c114a0a0f01bf8458c09f608d501d180c84050605a104228211c19fe05ab02d1816c4059e01e5012280dd400fe01e3038c816ce1bca05ac82d8c0ca4100e070103828381c090e03e10294809140b5f0b5b00f1407960f260807046280ec411aa02cf0119808d4048a008d00f1807941a1a0de502d681b4c0e5a077103a880864190601cd03da806941d660e81004483cbc06ca0b5082d6c121c0b4f0529065b40b3e1b0e103f060740a0e09f6116301d182294100e03b1046a8169c108a0847067f816ac1bc2075b033c839940e02075703ac808641d120ed9060782bb418420235012280a4c002a01e5014180b3c011105ab81948211c108a08a50184822a4118a03b1046a80da400f60077062f80f5c06ba089d01d580cfc06f605f702fa816a61c7a03cc82d3c229422c604fb01848201c115208c501d8823541f220f43010c8303c046a024501498169411f208d9046d845640a2e037502d383784201201e5079383d74039e093a82d3c0ec411aa0369003d801dc16a203d7004480eac1e1204050508416961e8a085105dc821f412ea0ef1013d8334c017a0f9d024082e3a064311f10000800ec118a08a901848283c0762038301bf813ec22c6001f01d1822940a020807046a800ac064201c782d082114108e0cff00e38168e100e000108f880ec420720759086a81dba0b430eaf077680cac090e059f829484442064308c50015813ec22c603a3045281404100e0de1019082114108e0cff033c839940e0207590744815fc16d60aed06108450406f60de507238078c06ca05998122807bc1e5e056783ff8360a064308c500158201c1bc203a3045280ec41f220eed07938245c0ada115902b38391c06420f1e82b6c3bb40afe0f4504548231411aa085105dc8390c10fa0ef106f28078c052210f5013d82e0c1d260e4882b3c3e44114a08c5046c8236c22b20375072380d941f020f5d021e83dda074708a501848201c115208c501d88235405ce0369003d8300c00ee002b01eb8163c17ea0cbf02b380e8c1e8a0f91075783d0c10a20e2708ac811be16a60f9c81d1c0ec417ea08a5046a8211c065209a3062f827b406ba03a3044e8477205cf0807052d8091407ba01e300d580b6403460f2703a882f040a260b8a816cc2eb41d5e032b0243829e407b6046f04418214200570369003d8323a003f00010454847c4118a03b1001d80c24070608a5050780dfc22c604fb040382354109608410427830a419d6037704308219400560683036a81ccc0ef60acb077781c2415d60cf5074583a2415de07b1008881df40436077f013384094207600c9010c8439c0166052b06078376c147e0235011e80b9c0ed6032706418023c011202d903f68006c003e081f03b08361415e601d5087f81d5401de04b980d78046a03ab04d900ea81dca0437077d03418210410960733042781b5415960cf5074482bbc0f6204fb028080c24100e08c501d8823540afe0b6b08a08086c0eaa08390703808f40872076b01958121c1bb604b9025180d640c160bb2821cc03bc036301b1008d4086e0efa084f027d815fc0435) (ReplayFast.packedGroup 2 0x8d5017c80bd405de0301039c81b0c0d0e06d9039b82a7c0f0207830601824ac13ea0d31060a82dac113603b701b280d8c0f16070b08a08321c11320537067a81d5c094608df047182104185208650744820e40f6a0deb03b682bbc0ec60031821c810cc003f023d0110808b2002b00010454847c4118a03b1001d80c24070608a5050780dfc22c6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc1505b583924176603b7038484504094608df04718321c1842076b03aa80dec1b92083903da837ac0f2a0c2903b0800c41849003584528201c000208a908f8823140762) (ReplayFast.packedGroup 0 0xc605da02f3024c80bf419ea077f03be80d8406ca036901b1824ac1d12))))
def a14 : List (Nat × Nat) := [(10,0x3c01c00b504c822810007102c0140050011), (15,0x14d07803bc0e206c034014006002f), (21,0x7f830416a0b004c8184042011), (24,0x37703e01e00e607203801840c105e02e016a0b0054829c1480a204c824811408103c81c40d00600280108080030014008802200a), (26,0x7c03c01cc0e405a829c13208a04081c40d00610280100050011), (31,0x3c01920b5057826411408604202000e205802a0140060028), (32,0x6783241600af0500244118088), (63,0x3fc1820b50580264072021), (216,0x14c06e83300d8055028013408800c), (234,0x1c00df06781fc0c005f), (242,0xbc838010006102e01600a0020), (269,0x1fe0f007483801920c105a82b81520a204c825811408704001f00e2068030014004c011), (321,0xfd07c03801ba08003c81d00d006102c014006e020), (359,0x17007f03c01d20cc06482a4100071034014005e011), (364,0x1b80cd06482d4144099045022010c054), (400,0x1fe0f8073038016a0af0548264114088043021010007c03401840b00550280130050020), (465,0x8802400da0500180080022007), (540,0x14c06e83300d80550280134018005), (567,0x1920b805b828013208804302100ac018), (596,0x3b818608e03f81840be04e), (604,0x14c06601b00aa050026811003a00c), (691,0x1700748324152080038814006000d), (694,0x1fe0f807603981c00c206082e016a0a9051022810c08404001f00d006102c01540a0020), (716,0xb083a41920a904802000e20500180080022007), (719,0xfd06c03541780b805a82901440940450218108054), (720,0x6482f01700b5052028813208a04302100f8054), (721,0xfc07803301920b504c821810a08003e01c40c205402800a0040011), (723,0x7e83701b00d506482d410a054), (724,0x7f02fc1780b805b02d415c0a404f025007c034), (725,0x3f81cc0c906082d415c0a905382641140860428184042011), (726,0x7e83701aa0c905a826410a054), (727,0x2c00fd07a03801b00d5062025010006102c014009a020), (728,0xbc82400da0500180080022007), (729,0xfd06a832416a09904281840ba054)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x118f08c8823041dda080100ce8296c220602c507a183064191e0df308c94048e0cde06cf0394820e403360db7006f808ec047a0dc3008d8013c2331004588f880da4002a000101d8844f4234a08c5052f822a406fe001901c1823541096084f0614833ac10c2004503f982014100603d3063f81a640dfe070d02a1800c4185e07010027801962272012706e140116000208a908f88231407620015089e846940706037701b9833ac1852084f042580da406fe04ff04868235400ca051f02c2827cc1402007904be80114122e0031034d81aa422d60b6b01e38029e076e00738643815d2008b11f101d880054227a084f042580004234a036904628019413e6007904be822a407060861028f80cc4064e0073046a828040b0a10cb01bb80dcc19d60c2901bf80064008a1195034a81a740d3606a90351845ac1072019b06db80f1c047a0beb08b64011623e203b1000a844f4109e084b00008469406d208c50032827cc00f2097d045480e0c10c2051f019880cb4064e00d9046a8280401a20585086580ddc06e60c2903ca8297c06fe0019041b8067414ba0a5b0320808dc0476023d012080914073e01e9031a826d4014e0325002281ee4024500a7834a8195c0d42069b03548454402ca00a68022c264c064a057503dc810e42336039d03a28029c008a00a88032c000423e208c501d8822a418520369000a844f4234a0a5f01bf8006400ca0325001881ee400da023d013981d2c206e075900748353204e7000108f880ec4118a08a9000a844f4234a037f000c80da4185200650018801b4048a0241011e808ec046a0325043981ee414be0961022d80e0c10c210cb01bb80dcc19d6084f03ca8212c11aa083700ce8297403d207d5009183a942272011d01ce819d40da20ad3037f804b41cf60c25001383a2404920ea1012bc08641a290249851880f1c035703b706024048e23e2036901d8844f40e7e0f0500748041c009e079904be8466a00db0a5b06db81d6200cb00010454847c4118a03b1000a844f4234a038301bb80dcc19d60c29042781e5410960369052f80dfc0032069903578195c0d42069b052d808d4047602450162827440faa00650358845ac0392021900648320c038206a90044825f4004e006d0742401960d3a069508f880ec4227a06570575839dc19ea078b035780674106e06a1034c80da411aa0a31064780f2c00f2081108b08454412fa09d3015981aa4107602570727400c610ea0324800ac0004115211f1046280ec411aa0807000a8198410ce08430424821ac0ce60685078582004006202f9017a80bfc05de0301034483bb40d220dc106018147c23220915048882d9c182a03650859819ec19fa0669033b819fc1982012307f7400c6000208a908f88231411aa00150785820040d0a067304248210c0cc2080701d8800c406120a0f01bf80e0c142e068908b18360c048a006500f1808341dc6032b0243806ac1dda117302948337c1bca022b8491811b203570849042183b8c0d0a067303308311c0356067b048980f6c195e04668106c1a141bc2020987b8819ea00cb0689046a83c2c100206850436821ac1092084304448219c10d2080701d880da400f60c03003b800ac041203d7065f81a442322067f033d8066c153a01e907ae80714039e0f9d01f982d4c0866066d01c58156a006300010454847c4118a08d5000a83c2c10020685042181974100e0677001880c1c001a00650761808a40466023b00848080c0cf60917011580826076208d50601800ac0b1d0203833b8210c0cba080703da8034c04050065800a819dc0062000d000080c1c115211f10462823541e1608010342821241086065d044981984100e03b1003283b8c0656052306f9827b4012e00cf01048081c041a02290014808cc0212022b8626830040f520f488103c22a423e208c501d88081c0701020984248210c1dc606770342808240052011507658041c0c860df1033d4081e11aa0df301d88148c065609ed004b812240cba0893033083fd41ab20d248067c122410020369003d801dc07ae035b063f80e94072e08f704788248c0a120071823580fc408d90065800a819dc0062000d000080c1c0cba0849042183f3c1d1608a908f88231411aa0f0b040081a140ce60671032f822140cc203b1000980da400f600650038800ac18fe0af3034881a3421060207000c8033c070102078346819dc1086065d0403808a40466023b01628274c02120a8103fd8080e1e9201ef83d4800ca0027065d04248210c1f9e0e8b040081a140ce60671032f8221410d2066104038080c048a01ef0161808ac1fde0c4d0600833dc005e0f9107a48004c002e067b03fd81ecc1eba09170579814540d1a0cc904e980f0c210606908101c1a141092084304c78267c0cf6091707764033e040602070104819741092084307e783a2c115208c5046a83c2c100206850339819c40cbe0885044481984100e03b101b4801ec00ca0071001580f5c18fe0af3034881a3415fa019d084182a94155600cf01b580dbc078a066d018c81e2c04920c0d04138083c12f2108d08ff809cc1f3a048302a64092610020829012482774057e0ca907f140c660ce60671055882b3c14a607870449822540f120ac9055c81f1405cf0ab70142c2b4415c100cf834681a441112089303348033c043203cd01158071e06ea02c506fa80ad200630015033b80004115211f10462823541e1608010342821241086065d040380ec406fe0a170106823fc045205070119808ec00620ee30195812241be6003b004f831341e920003800183f02013f036502f282f420077036901d3400c610020807033b80834045202c50122808ec11fe05070342819cc10920843032e8198411520a8107a48000c18b60109077283e7401f600ff033d8120c1eba0917048981a3418320979061182744073e053104918136408f50015840380004115211f1046280ec411aa003b01848283c06fe03830280813ec22c608a5000a842fc006a0683036a81ccc0d82073503bd82b2c0061) (ReplayFast.packedGroup 2 0x8c5052f822a406fe001901c182354008a0fcb00b281fcc100a0803064780f5c07a60c7f07c883d0c0a7a0eed01c580e241f92019d050281a7c2206087504fe81ca4039e0273889c807ec13a10165800a8000423e203b1089e84694118a0a5f002283f2c1fa60369045480dfc00320383046a811a410a208f9034f8048c006208750191811040e56))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2bd004e40dd60a120b91035781a840d46036f860c80afc2271035b852d801b4006206ae8184c08dc058a00a900b2c365c0e41004588f880da4002a000101d8844f4234a) (ReplayFast.packedGroup 0 0x2bd81bd80e24070a030901ad81fbc0fe207f303fa80dd4006206af059483064013b))))
def a15 : List (Nat × Nat) := [(1,0x5202200c804801a00b00500248080022007), (9,0x1e00ed070030412008b04001c40aa0500248080022008), (10,0xf007002d413207102c0140050011), (24,0x3341600a00488238110010), (29,0x7c83a41820bc05c02c01320940440184042011), (34,0x3e41e00e005a826411408404001c40c205802a8140050021), (50,0x33019007d03401840aa0500268124018008), (54,0x2e00fc078033010007103401840a0030), (56,0x3d01b00d50690334128054), (57,0x4001fa0fa07a03b019a0bc05d027812408a), (78,0xbe81d007803801a80c8048014), (79,0xd806a830416a099048822006a011), (83,0x10007f83f41f40f407603341820bf05e027812408a), (103,0x7c83d01e00ed06a83041780ba05c02cc1600a204c825012406102a00c8042011), (145,0x3c01980c8061826411008003881a00c205802a814009204201800a0042010), (178,0xbe03f016c071030815406c035), (213,0x6602bf83fc1820bf0510278138022), (227,0x17107e03c016e0ae054829c10007d03d01c40dc06c02e014007c02f), (247,0x110048014008e0300088030010007), (257,0x2200f0064024011608003881a00b0050026811c022008), (259,0xf9074035416a0a904c822c0f0028), (260,0x19208b03081740aa04c), (262,0x78038019208b04001c40d005d02c0154060020), (277,0x7a03cc1b80d806a82cc128054), (292,0x33015fc1fe0f906082f01600a20500270132022), (299,0x12e05701fc0e203701800bc04c00e), (313,0x38019808003e81840bc055028013409200c), (322,0xd1463706102e808403a), (350,0x1f80f907803a81cc0e406402fc1780b605a82c01520a70510280128088043021410007103401840aa05001f00e006a0320130058028010), (371,0xd6463706102e808403a), (396,0x1bb8c6e08b), (429,0x2e00fc07802c014008e04402000e20680308140060010), (439,0x7e033010007d03601840aa050026812406a00c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d900ed8072407ae047302198056408c208eb031b81062025b083900cd836dc14860235011e80914011a011b008e807a401be00ef009681f540da20f87037f81d341cf6021900648009c011101f5852d808f403e90381819281ee40062035b011e807d40eb2074b01bac20e4063f019b04b6407d603521181089c840d422dd01a983a4840d41f0d00458000822a423e208c501d880054227a11a501c180dfc11aa0a5f002281cd417ee06ab00fa806a40613076b01958148c219609ed043080c24177101f5835581cd4115208c5046a82014100603d701e981c240a7a036d01c4839641f9101a9802281a0c002a06ab0000847c40762113d08d281b040e660735036a82b2c19ea0e8904628297c0e8e11eb05fb822a406fe001900d483b9c15da0871068e80c8c064a023b018f8296c08b6119f03be406a6008a06c1039981cd40daa11f101d880054227a0acb067a83a240d560bf7000084694118a0a5f03a381a0c1152037f000c80e0c11aa0c290430800c4064a0993086581d5410e608390114804e40efa051f02c2845da008b00150000847c40762113d08d28231414be08a901c180dfc11aa004501ba806a40fea0805040180e0422260845019480e9406ca06a7034c8338c0a46048906f980dac06e206a304f681a6c012e09b501e681614182a092b08e481ac4095601e308608099c016601f502fd80292079b06a3035381abc1ff201a3052282e1a074b03290422813fc118a03b1046a80fd407ae03d3063f80d7c113a03ab029e80c2416ba034d035381a6408be08f7067180e1408d60509059940e0623e203b1089e8469411520ceb01c080d940d3101a981ba80114000211f101d88231411520015089e8469406fe04ff052f80e0c121a0019046a806a422260329005880d8406ca036303538100c19c6006d035781a8c070f02450622402c611aa08a901d88444c06520845048680064234a08c501fa82e8406be0043018481a9c19c6052306f981a8c13da05ff0305836dc012e03a901eb808dc06f6069b01e2802c401510309819482e6c10e20323019280c7c08b60ce3020e81d74172203870184406a606ea00450000847c4076208c5045480054227a11a501bf813fc14be001901c18212c1082084f01b982184074a036101b280d8c0d2a069d035381a6c17d6048905e180f34035203e7887d81aba035306a703508195c14b6023b01228078c096e01a905ff82bdc07ce0e79020ac367c020d03cd835381a840d460a7506db82ffc048a01a700f140e96000208a908f88231407620015089e846940706086101bf80064057a10cb035381d441b6e024500f18068c009a076e81bac0114000211f101d88231411520015089e8469406fe04ff052f80e0c121a0019046a80dd40fe60805040180e94079a036101b281a7c0d2606a1034c82144065203f3043c8482c12f20c23083d8268c13da0921020081614122e00728200c38740d5d03f383518263c033600df08b240f361006080501d882354191e03d701e9831fc0a86053d079b80f3407e6069f035081abc10a2099f04d180b0c1b2d03f38018821d407120323038780c7c2012070281e6c0f340e1a0eed035780f9610e211a081e6c1fd4033a01e300fd80b0c183209a3079383f2c076b00df05c340e9623e203b1089e84694118a0a5f0454830a419d60699037f80d9418fe0031038681c04133e01fb089c40dd6008a000108f880ec4118a08a9000a844f4234a037f027f80e0c121a001906f080f74096a03b501ba80d8406ca0363034f812c40d5d037588f880ec4000208a9025a82314227a11a501bf80e0c121a03a5034f81abc10a2058501ba40e96000203a508f880ec4115204b5089e84694118a0a5f01bf80064070608d50018821d40646031f01e68147c0b0a09f308cf8351c23260fca81e6c0ec4115204b50486800641dda076501fa8402407ca03cb82c081e12076b0001000a847c4076208c50454844f4234a037f000c801141bc203dd01d2812d40706090d0614833ac06e60861043280ed406c2036501b181a6c0d5e051f02c280efe122e00fc81dac006407ba04ff08d2822a4118a03b1046a800c40d3206af028f8161413e60a01048b80f24066203bf062e81ac4064e0d5305a184024114611910352810841add03a588f880ec4115204b50462844f4234a037f01c1824340d46075901b281614009a0f2701bac0fd407c9004d88f8816140a3e03650454823140762113d08d280e0c11aa0c29043080c9413260c670865821cc172900458000847c4076208c5045480054227a11a501bf813fc0706090d046a80da4008a0375002681fd4100a080301eb80f4c18fe0543029e83cdc07021113019482e841346035f04f680d340bfe03ab0491823dc06f6050901c282e441666046b035340e06115211f1046280ec407060ceb04308432c0e09037588f880da4115208c501d8844f4234a038301bf82354057a1113042280ca407ea0ba10671821e406be0079035380c8c07ae0031018f80e240eba030984fb840c2057b08a908f8823140762113d08d280e0c1852086100188432c0d4d004d8022847c406d2000101d88231411520015089e8469406fe038304868006411aa004d088982114065203f505d080d7c00860051003c80f5c07a60c7f01d5814f400da09a304f6808dc0bfe0609004b80dec0152038901c28395c0d35004d8022847c406d20015000080ec4227a11a504628297c1152037f000c80e0c18520ceb01b980ddc10c210cb035381c640ea2074304b0836dc08b60235011e80914009a119703b7801e413e5004d81d880da42196072d042782b0c156e0ad1035380c9410e607b903a8820e40e0a06d3033e81e54109608d500d18330c023a01e908928038c025a07d50744839ec04920027012b84332008b11f101b480004076208c5045480054227a11a501bf813fc14be038304868006411aa0045042282104065203f505d080d7c009a00430028801e407ae03d3063f80eac0a7a09a304f680d340bfe0609004b823dc0579) (ReplayFast.packedGroup 2 0x1901d882a340a0e045b047882404065e032b019680e0403ea044f0096837840eae070108b781d6c2076021900648441404ce100906078145c0ea610e7029c8091409b201e30239810cc029a0ef88096c22a4118a08d5009681d5c0e02073f0782845bc0eb600e9081d808640192110501338409404a60c0f028b81d4c21ce0539006c80e7c0482))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xea1054e81c0c204a076280edc20dc07ba019d031180144191e0e2b004a82a740ec5014d8073801e41bce0de103ac404b6234a08c50192821cc0f72099304b0800c4121a) (ReplayFast.packedGroup 0 0x1f580fa81d5c22de093703ad407d622aa023d041c8066c023600ef01ce82bbc1d12))))
def a16 : List (Nat × Nat) := [(34,0x3e41e00e005a826411408003881600a0028), (38,0xfd07c83801980b5054826412208703e0184050010), (88,0xf907803a41c00c806082d41520a7051028013208a04302000e206102a0140060010), (150,0x7c03c01d20e006403181840c105b02d415c0a9053828814009904b024812208e045021010007103081600aa0500180098020006), (166,0x3f01f00f007003301820b5058028013208003881a00c205802a8140060019), (212,0x3e01e00c8054829c10808003e81c40d005802a8140090030), (237,0xfd07c03c01c00ce06082d816a0b0050026410007d03881a00c205802a8140060019), (250,0x5e01fc0f8078038019c0cc05b02b81520a7051027012408a04202000e206803081600aa05001c00c001800a), (350,0x1f20cd05a82a41400990438150050010), (388,0x1f20f007003201840c105e02e016a0b0054829c1480a004c824411408803001500a0010), (399,0x14c06601b00c2055028013409200c), (442,0x14c06601c40c2055028013409200c), (448,0x1f80f807803501900b0054829c140091047022010808003881a00c205802a8140060010), (451,0x17107002000fa06102c014009a020), (466,0xf907803a41c00c806082d41520a7050026411408804302140d8054028010005c010), (474,0xa603300b80550280134092031), (479,0x4001fa0f407003341820b805a82b815209e04e024811408003e01840b005502800dc060020), (485,0x2020fc07c83040fc07c), (498,0x7803801980c805802bc14009104402140a0010), (499,0xd506682e016c0b5054828813209204801f006e010), (505,0x38019809004001840aa05002480c4040010), (512,0x7e038012008003881840aa05002480d4040010), (522,0x15502900c804501a00b0050024811003200a)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77d025a81cd40d56100306948264c168a091708d14009e000211f101d88231411520015089e8469406fe001901c180114004e0683036a81ccc0d820735056582fdc0d560cf50744803b418520ceb04308024c0062070903b581d5410060de30683820e40452074706cf808ec04fd00ed8355847c417ee000101d8823141152113d08d280dfc1dce01f500a64024e004e06c1039981cd40daa11f101d880054227a0acb067a83a240d060aeb074581aac17ee004503bd80004118a08a908d280dfc00320383046a81e5410820c29067580ddc184a0eef01928264c0062070903dc821cc0eaa0803041c803bc04520111011a808f40efa0439008d80b04033201af03bf82bcc04ce00c9010c8320c1b0a10e703ec80222004f00450000847c4076208c5045480054227a11a501bf80e0c121a0019046a8024c004e036101b280da406c6069f034981ab40d4e032b00768214419c606a3041c80734048a02910114820141006069901b581a6c21ea0a87071a81abc183e0c15013381ac2039b06a7019581ab40d2608d506238078c0d5e01a706ed814a40b5a0167028381ac412060f2505ad8056608fa06a88076c0cac0d5a0693034f8000423e203b10462822a4227a11a501bf80e0c121a0019046a8210419d60373043081a640d36080300768121c06b200b9076e840940d5e06b102bf814a422e60e45083382dba01db0699040181a6c065606ad034981a7c003208a9046280ec411aa0a8d0657828fc13da00b3009683b7407ce09e88013c024c008a000108f880ec4118a08a9000a844f4234a037f000c80e0c11aa002700a6803b4100a03d3007380564108a032900fa81a9c090e03e100b0c45cc0672015f849182e0202b308a907578168421c6061306ed403b6003211a5045482314076208d5007681a7c0d2606ad03538214406560de308718338c1b8e0bd90351821dc10720db70149805640d3600b9087a83b7404fa052d03578099c089e06b080acc2354075203ab076d80f5a02ab037b0087c28d40d3500ed80fa836cc1d5e0f2707a281684065610e306db83b740346005104c54009e012600450000847c4076208c5045480054227a11a501bf80e0c121a0019042581e54109e0c29067580dcc06ee086104328009c100a080303828378c0672007984788141a004f001908d282314076208d500138378c0d4e070502bc836cc16e209610647845540eba040508af808e4043a035706fa801e40a8d0027800c84694118a05070412823c411fe0901019780cac064e06a7033e81db40e860705038c800c4064a075103dc820e41b6e02350149843d401da07710133803240432102508738327c183e00890846802dc039a0027041d8039c04be02a9012e403b60eda071903a8836dc052610f5011e808d40e0a072d0369819f4118a0c8f02318457c016e0cc308b0809f401c611848049c0114000211f101d88231411520015089e8469406fe038304868006411aa00930401803b406ca0369034f81a4c0d5a069901b680dac10a2069b019483e5c21ea029105b983ab40d4500ed80498200c100a07f503f980114000211f101d88231411520015089e8469406fe038304868006411aa0c8f01eb8039c021e014d0280805540d3e0693034a81a740cae06ad034c81ac415120851057580f04070a038b087b80ca419fe0e77014980a3c0d460cf506078329c0336078b01078084c0d4a0b87008e8260c01da0cf90574822fc10ee096b07704055603ea0db3079383e441e86019b054d8049e22060f5c8087c47c4000208c5004982014191e080303fa81fcc008a03b1045480054227a11a501bf80e0c121a0019042581e54109e0c29067580dcc10c20865034c81c2c0dfa06cd0387800c40e02019b088181c0c16e20507037f8209411e20901006f80ce4065e011b0196808f403f6015f00938055402b20c0f00f48043c048e016100e2c083c042610a48049c0114000211f101d88231411520015089e8469406fe0383048680064012601c501b280da40d3e069306f0821440d460329075640716012600450000847c4076208c5045480054227a11a501bf80064070608d500a6807140d3e069303568214419fe0329035183e5c10720de106db829f4052600d90028843d407ae035d01d581a6a038b090d000c84694115208c501d8823541b6601f5079383d14038a0db704ba82fd406470293005ec02f4129501f585cd821c407fa032280e2c2314234a0db30793821441072019b06db8091403d201f501a583d0c038a0a9d00e783e741eba033b054d84562069708c507238282c04a703c308ac4073e038a01cf07ce812041d7101f587a283e0c01cd014d8000847c4076208c5045480dfc0706090d046a8141c090a08f30480821141f91009380228000423e203b10462822a4002a113d08d280dfc0706090d000c823541096084f0614833ac06e603770430821940126036101b280da406c606ad034d8378407ba06a303578245c029a050700fa815fc1c860e45025f844b203eb069903588099c019210090873844040d49014d81b281abc0d360699035680d8c06c20019046a823c412020e450358845ac04ce103b006481aa421ce053907cb8073c069604748049c219410c2037701b982434003203b1004981ab40d32069b081a81abc029a01f5028080f240d62116b081281aa401720c6080fac1abc0d36069903568212c003211a505468141c11e20901019780c9c032e06b1013380864019210e7028b80724039e01db860d81a92029b0699035682104003208a9046280ec411aa06a306f0836dc052610f507cb8095404a6032701cf827a4025a014d064781ac422d6102503548014418c1014d83568213c109603b1003c8036418be0bd28096c2a340a0e08ff08724024e10ca086101bb80dcc109e084103ca8212c003211a5046280ec400620961019281ee410e6012d05b88101422aa035701498053403b601f506f08024c0eae116f0201c1d6c079b00b9049b407d622aa0293011a8231400a2007906478023403e9) (ReplayFast.packedGroup 2 0x36101b280d8c17ee0693017c80bd405fe02ef01ea812ac0d4e11f101d881abc11aa06b1060a81a64100600010462822a4227a11a501bf80e0c121a069f067d81a4c07aa0bb1046f8129c0cae0aeb073b8347c122e0c39040081a740d2a0beb052f81a8409fe0019026d8354c1082107302be82fb401be001f008d401160b1608d5054780b541b82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11f1000082314004e001f002280d9417ee02f9035640116217e049904fa80c040ef5001f8000847c4076208c50454844f4234a037f01c18243411aa058b052f813fc008a) (ReplayFast.packedGroup 0 0x49c219c0cb2036501924009e002a))))
def a17 : List (Nat × Nat) := [(15,0x3e41e00e005a82641140810388140050010), (19,0xf007002d413208a03881600a0028), (34,0xf8070030416a0b00500264102071), (60,0x3e01e60f00748398190068), (73,0x304160099047022c110010), (94,0xbc03e0100079034015406a019), (118,0x3e01e00e005a82641140860340180050010), (135,0x16c0a9053824004e010), (147,0xf0070033810c08404001fc0e206803081700b0050), (150,0x1f00f007483981900bc05982c015c0a40510230114068), (166,0x7c03c01900b5051028013208a04402180d0028), (170,0xe605b02b81520a7051024010c010), (172,0x1b20d504c82400ac010), (175,0x10107e83cc1b00d506202cc128054), (176,0x10107e83e01e00e006c03541880c105c02d41520a7052028013209404902000a8040), (226,0x6301fc0e407103781900ac04e0238108044006), (231,0x1920c304c825811408604201fc0c205f), (237,0x77037819a0c6048023809c010), (250,0x1d20c905a82c0140099048822010a010), (297,0x1fe0e6061830417e0b6054829c144086), (401,0xb883e0100079034015406a019), (421,0x3fc1fa0e6061830416a0a90538288140086), (486,0x17807c02000fe079034016006e019), (513,0x5e01fc0f806602000f206802c013006e019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16d007a806140ee6004b02c5802c41dce0aed0194846341aae033d038e8020406f6103303b0803fc021602f101758089407aa077d0116820041a3d010b839a81b040efe03c304f88273a01ff0ccd0119808ec01f7029b0673402c60ee60683036081ccc0e6a06d5045282b2c19ea0e8906668201c0f2a084106758218410ca0c25038481ec4189a0cd9011982c140ff2022d0112808741ae60d2303b04012e0d060747036081ccc0e6a06d50565833d41d120ccd0403813fc09f20019045482314076208d5001483c1c19ce029b0119808a414b6080103be834a40a3e058504f281dfc1a560d5308fe8433a003f000108f880ec4118a08a901bf813fc09f20019052f80e0c001a036301b08007c0162004b027a830a419d604548025c02c4003e08070000822a423e208c501d880e0c114a037f000c8297c002a0497000680d8c06d2036501b08235400961113042280ca40176018d0682803ec0a460df30671827b4012e03a904da803fc0cf20e65074482bb4199a00290081808cc04520a5b0036820040b0a09e48081c33341e5e029b03dc8436a01ff0807041c844641d960db702938040c047a058508e48289a01f70171046a822a4114a03b1088980ca4108e0845027f813e400320497046283fdc0cfa071903b4806641d120aed06668020400520ecb01bd81d4410f20b57090580fa412f20c23083d8042c13da053104918226401f600ff023d8134c0eb90199839682b0c156e0ad1055982ab4154e06d3060383014154a0897055582ac4159e0a530562805d61e820b770563402ee0f260675036881c940e860ce3039f83b2c00ae00ce8025c02c4003e08070000822a423e208c501d880e0c114a037f000c8297c002a0497000680d8c06d2036501b08212c1082084f067580ddc10c2086500258063402e20bc3033e81b4c0e5a0ac303b481c14156e0f11056881d7415660d23055684334154e021906078265c04660235000d8313419060aff0577801661cc20e888025c219410c2037701b982104100e0019024b822a4076208d503a183e1c0dfe032b0291837cc17860f1104f68025c00b2004b002b805d40e820ecb03a28348c017610cd052d80324046e00a88058c007c000211f101d8823141152037f027f813e400320a5f000a8125c001a036301b480d9406c2017d00bd802c405ea02ef0180813740e960d730088c147c239d00b188f880004118a0a5f000a805ec0d7a0675057583a2c02d60745039281b440e4e017f00be8007c100e08a901d880e0c114a037f027c80064092e000d01b480d9411aa00b1042881e4c06521171038982a0c06f600cf039f821e42416097906118268c0a62054f02c28115c0e9500cf840381ed41d960db70869839d20163001500bd847c4000208c5052f805ac0e8a0727039282b4c0da2017f00ae8201c115203b101c18229406fe0019024b8003406c6036901b28210419d603770430821941f0e06ff068283c44065a07410691835cc0192021906078265c1bea023501228006c1906008f049f81fac03820b0b05798026619560d0b059382b52003f00010454847c4118a03b101c18229406fe04f9000c8297c002a0497000680d9411aa069f034981a540d3a065703508007c15d6018b00bd8063402e20e77035381aa419ea032b06f982f0c1aae033d03c58394c02aa111301b88338c0d460839004c808a4181e07f103f982014015e058102c281ac40d5e0ff900d183974149a0cc2804cc20e406ca069b01d8822a40656052304f6823541be60097034980da4046e024501628009c015e058102c281ac40d5e01a304098257c056602b5004c80b2c015100af846280ec411aa04ab01ea4009e07a200af02a7814d40149000d800a847c4004e0685000681a240322018b00c7805f41d220bd1033f40036000208a908f88231411aa0f0b002e819741126066101d88125c05aa00b1074880c1c001a018b00bd8063402e2067f034080cac0a460df301038326413da0097000c8033c072e0ecb022f801c40cf500b188f88231414be067700bd806341caa067e802ec21a40cc2065908d28264a004f00150000822a423e208c501d8802c4004e0045002e81b5c0d82073503bd8271c06fe0383000c8024c0ed6032b024582f4406be0053002b8064c10c20747077383604178204ce8049c1cd40d8206d700c18061c02de110b03a3401760002005d07488062c1d61005d8000822a423e208c501d880dfc070600190452807340332049500f183cdc10c201e9042380ca417420d8100c78017400ae075703b682f041d9500278000822a423e208c501d882354092e0027036b81a0c0daa0733036081cd4159609c7067a80dfc07060a5f0744800640e8e0ccd008881dac0656052306f983954219609ed004f8182c00a6086105dc827d419c6061502674009e000208a908f880ec411aa0027018283a440606017b02174009e23e20001046280b54092e08a901d88235406fe0383052f80064114a00270049821842226032905d0800ec00ae018d03a1837cc19c6009f00fdc3b2c0e7d00b1800a80004115211f1046280ec4227a11a501bf8006403f6001f0058407ee000208a908f8823140762113d08d280e0c03f6077b007682184048e076b01958122c06bd024780c48061c06ad01fb8000822a423e208c501d8844f4234a038301bf80664039a049500f18218403d201f505d08063c0d5901e9875783d14031e0bd080f1c12541bc6035700c781db2039b11f101d880664000208c5045480dfc0706090d02838053411e20901042580dcc10c2032f019583bd40ed9019980be805ec02fe016b039c81b0c0e920c5f03ba402c6000208a908f8823140762113d08d280e0c06fe0015046a8297c01620735035581d1c06120111839a8125c1e6e016d00c2825f40ee500b188d2822a4076208d500138024c10c200b1088981fd4100a080301d24024e092e10cb01ab806340e850027824b83cdc02f6017f00b581c9c12fa0744800ac47c4000208c501d880054227a11a50013821a40125) (ReplayFast.packedGroup 2 0x3b101c18229415960cf5074483334100e037f027c80064002a049701b480d9411aa0ecb03aa8338c1dce0aef067582184189a07090860808cc1fd60a5b08624012e003e068308f880004118a0a5f03a38003417ee06c1039981cd40daa08a901d880e0c114a0acb067a83a24199a080701bf813e400320015024b80d8c06d2036501b0823540306))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f036081cd40096076b0058809e40b1600af068d80bdc20060def0802402c6003e004b03b580cac0d0611f100008231414be0747000682fdc0d820733039a81b541152) (ReplayFast.packedGroup 0 0xfc0ec406fe0383027c813fc114a))))
def a18 : List (Nat × Nat) := [(6,0x78038016a0a004c81c40a0028), (10,0x78038016a09903881600a0028), (15,0x7c83c01c00d806082d41600a9052026411408803881640a0028), (19,0x9b03e41e80d806b83041700b605081e008203701a80c804c016), (44,0x16a0aaa0d4061028813809202a00e804401e), (46,0x1da0a90500264116010), (73,0x1c00b805a828013208a03c81800b2055), (76,0x1980b4e0c806102880b404802100e804401e), (87,0x4001f20d506082d41520a704c82480f0040), (93,0x3c01900a904c825012008804282000e206803081640a805002400a0040011), (103,0x1e009004402000e2068030814009a04802100a004402000c0044014004), (125,0x1550290110064024011406802a81400920300100044014008), (127,0x5540b8832012008a03401540a0049018008002200a), (129,0x155029011006a8320148099048022811008503401400920300100044014007), (136,0x8003fc1fa0f907303901b00b805a821c0f8078), (186,0x6db3301750afe0da0510278138022), (204,0x15fc1a80c20510278138054), (253,0x3c01980c804802000e20680240080022008), (291,0x5c028013209604401e40b2055)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11085f80bb405e602fd03bf81df41c920c1505b582ecc0e12114106108238406f60dc9043082d2a0023000f000a8007c0ef6018303a381b040e660735036a80004115211f1046280ec4070608a50565833d41d12000d05fb8201c0d06037f01b480d9400220ee7057680ca41b02075503da800d621a60d868008c000423e203b10462822a406fe000f000a8007c0ef6018303a38140402de077300c48003417ee0807039a80e0c121a08a5000c80d8c06d203650420830a419d603770430821941dde0709078881d840022004b03bf843fc04ce00c9026c8439a00230683036081ccc0e6a06d50565833d41d120795061281ec40e120aeb07458201c00320755041c8361c01de0f3b011a808f41ac6011f000d8046c0436081900d781dfc15e60c8306c24003e000211f101d8823141152037f01c1824340032001f000680d8c06c2001500588003c00220195017a80bfc05de06c303b681e04006a07830294823fc1c8900118007802c4000211f101d8823141152037f01c182434114a000d01b180d84002a08d500b58125402fe018b00c7805cc171e018100d282f0c00220bad016c821441e4604a1059a8456411320421020f83b22002308070000822a423e208c501d880e0c114a037f000c80da406ca08d5000883f4c10a205a1079381b3c0cde0837052d8068c0f6a0ecb089a8033a002301a504038000423e203b10462822a406fe001901c180d8c06d2036501b082f641b8e07b9000881d4c1b560e2d019e83cbc1d76023300568020414b6006d0294802941c8a00f3813381d6a0023000106e381ee407c207930403847c4076208c5045480dfc0032036901b2820e41b0e0ecb086a83cec047a001103d68294401ee00cf0411803cc1986011b02d18069c0b5901a58000822a423e208c501d880e0c114a037f000c80da406ca072f033e81b4c0e5a0eaf03c980ca41b0200cf03a840606002a017f00b98063c02d604950000847c4076208c5045480dfc0a02000f0403802c40706090d045280064003e000d01b480d94109e0c29067580dcc06ee0861043282f0c0e320769038283c440eba0181020d8012e09ae0ef70025828f20303000f00588005402fe018f00b581254000208a908f88231407620383043082f0c0cfa079505c78003406c2036304528213c03320e89061281ec406ca037f000c833ac06d20377038283c440eba0aeb0745805cc0ed20373038c81cb40da6018b02808201c121a001f03a8820e41b0e0ecb088a83cec047a079d00de8006c023e011b040c8069c034a0af3057e82a9415560ab105678294c158a0ac7062082cfc09a6049b08a082e141236057f0136814e202ff016b00078201c016200010454847c4118a03b101c182294003e000d01b481ce40d860687036c81cdc153e076d069880cac0f160cf50744805fc10a20aed06c0843540ead017f800a81254000211f101d8823141152037f000c80e0c001a036901b2833ac06ee0861043281c2c17860f11002b806340ec60ecb069381d5a02d7000f00588000423e203b10462822a406fe03830486822940032001f000680da406ca00150283823cc120600b3043f80d0410c20851005d833e4031608790343836bc0eae015d87448042e199a0eca8059c02cc0322018f086c402ce12ee076d03a4806341785000f80588000423e203b10462822a406fe03830486822940032001f000680d8c06d2036501b0800540d3e0693035681a9c05f2019100c58063c02e6032b05e181a840d520b89019d80cf40a02085100aa81e4c1b020bd906e380f84145e07b900078303c016606a5022c8329c043e0a0d035882fbc1372047101e1815ec19ca046a8059c1a8c107206ad017c808a41006080503f88303c114a0693032b82bac1cee0f93051a81a740d3e0695067a81e2c0d4206a70195822a4118a03b104c2832cc0a2a010b03588099c194e020f01098045c0d5e0ddb0052802cc1bfa0129814480a02022f08a9046a82a1c0346011705ee82de4175e092a808bc163c0566092b015f82ebc0712011d02698044e082e04328085c14540d460839017c81a9c0cae069d046a80f0c02ba0c1501c782a1c0346042d021880acc058602bf04af8330c023a02d1040e820bc022601170113803cc104202228007c47c406ca032b035081a7c0d2608a9046280ec4070608a50428836040d46083906e381ee4145e0bd903c980d8c0cae0aeb073b83e4c146a037f0486805540a0206ad017c8006406d20361046a80914058a016b03588057402520e5105438068c12be010b00078305413ba02b303528207c102a080d00e583a0a02d70245011b81a8c107206ad017c81a7c04ce00a503578257c02d6016d80e481a92014b032b0454845cc1bb6009700598029202d702c50149808f4065608a905438068c128e011d06ed8268c13ba0caf041880a5c0a1a0ee08094c0914047a0365032b81a4c06c20363034f81a540d3a00f5073c82bb40d460839042880be406d2015d00d18257c0216011d0352804a402560b0880aec1a4c0d5e052907224042e0a2202c5011e80cac06c6036101d8823541ca20a8700d183054023a0c6504ee8268c10620caf067283b8201eb0beb055182bdc0f760c4305ed402c6000211f101d8823141152037f01c1824340032001f000680d94002a017d00bd81ab40e920501005880bfc006900b1800f8005402fa017b03a4847c4001a0365035681cdc0db20687036181ce402d6017f00ae80604000208a9046280ec4070608a501bf8006406d200b107a281e4c06520d81006781d5a01630775035680dfc0706090d04528006418520ceb01bb8218410ca070b078881d8c01620d87060781d5c04320221085c81e0a01630763035681a1c0d860737039c81b64153e0d3103c5833d41d120795061281ec40e16080703ba808cc047a0245061a824fc0f3a04d905c2811e412360e990025835540ead004b887f8142c1835001f800680054000211f1000f80c141d2203030773805ec0735001f800a8125c000208a908f882314003d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x365067580ddc10c20865038482f0c1e22005703b083b2c1a4e07548056c122c065606c1039981cd40daa08a50565833d41d12068306668064c1d960bc303aa8218419c60ee68008c003c0d820733039a81b54000208a908f88231407620383045282b2c19ea0e89000f81dec0d06037f04868003406c60015046a8060c0312016f03a381dcc0a02) (ReplayFast.packedGroup 1 0x35802b83b9c15da0d8106e381d540f720034802bc1d1c002a048b0006847c417ee000101d8823141152037f000c80e0c06d2))))
def a19 : List (Nat × Nat) := [(7,0x1e00e005a826411408803881840a0028), (8,0x1e00e005a826411408803881540a0028), (15,0xf9078038016a09904501c40a0028), (26,0xaa80f007483801aa0c906102d41520a204c825012409004502201000710300140090030014008002200a), (37,0x3fc1e00e607203601ae0cf066832418c0c2057028812c08e038815809c02f), (82,0x13607e83541700b605a82a413207903b00dc04c016), (86,0x3c01c00d505a82a414e099048022811008003c81c40d006002c8124040011), (89,0x1f00c805a82a413209604401840b2054), (121,0x1fc0cc03c81dc098037), (122,0x16041840a204f0270084022), (133,0x2aa03c012008a04001c40d004d024808002200a), (137,0x7703781b60cf063023809c04b), (139,0x1fc0f807803b81c00d806b835419e0cc06303101820b805a82bc1520a704e025012408a04001f40f206c03081500a004e026810007800c), (148,0x9b83e010007903b01d00d0038), (174,0x57e078024812008a04001c40d004d024808002200a), (182,0x19c09003f81840be010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a3052d803d404760e790083801ae01d20aee8017c1a840d46001f041c825ea00230367046a8298c076208c502c480f6401a2080504308123c06ae037701b98210410960c3d019282584132607b9022384554046a0237011c808ec047a02c5000880614003e0107002780154001200dd07828204422b9001f84208212c01be11828008c182c100a08a901d8823540cea06d107c381bfc0e7e0741005a820e4043a008906fa8023c004600dd03f1801ac008e00a9005181814107e039f07358147c1d0e0e6303a54003e000211f101d8823141152037f01c1824340032000d01b38235400ae000f032e8210c10920f0b002e823fc0022067f06ec83b3c0c3a05e9003b83b2c14c60f59028340046000208a908f88231411aa000f0785820040762037f000c8003406ce0057002e8201c045202c5011d808cc10ce086901c18243400220a0f061581a24003e0ecf030e801dc1d96002f06e5819ec1ee207fb051481a32003f000f08f880004118a08a9000680d9c0762037f000c80e0c121a08d5078580174100200570403808a40466023b00088283c0d12017d04348219c18560671032f821bc10da086b04248210c1b4a001f050d8372c0756068d081a819b2003f08070114808f40c8e0f83003d83d9c2322019b03da842dc019d001184548231411aa0f0b047f8210c0cba067702838352402f60a6306df83d2400f600028007c0004115211f1046280ec40706037f000680d9c11aa000f000881234141e0501079b8007c012e00ef0195837640c3a0611050d82efc147e0607007bc147408c100ef81b382314076208d5075782e840c3a06110064c372c1e310097800f847c4000208c5045480034001e001105078235407620367002b80dfc0706090d067580dcc06ee0861043283694205a061d03828323c10060578800fc47c4001a036701d88007c0c5a0dd8800fc007c23e203b1000680d9c001e0011024683cdc000208c5045480dfc0a020a0f01c18229411aa0097030e818440c520dcb04fa83c6409da00ad859a82142012f001f0007805f423e203b1000680d9c0022048d079b80004118a08a905078235400ae0383045280dfc00320da505d080d5410a2032d004b8201c015a0647050d8372c07560eed081a81c42015b048d046b82364015a0807046280d9c00ae0e8f07a382cd41072019b03da8361c088604ed0119808f4048a0f5d060183afc023a00b18095807aa015b045102f982832012f017d08f880d9c115208c501d881a7c227e0d7d08a383c9c0f720647006f835ec1b96073c800fc003c02fa000108f880ec4118a08a901bf800340022050105078123411aa0367002b80e0c121a001904208213c19d6037301bb8218410ca0da5081680d7c0c3a062901968372c13ea0c8f0276828340c4a03ed080f80054100e0597052d8067404960980800ac450c0d3606990401840d2002311f1046a80ec4000208c501b38015c1152037f01c18243400320015042582184002203570318818740c220507050d823c41202039f0303811820023090d01b380ec411aa04eb024780f4c07b20507031d823c41202039f031981182001f11f1046a80ec4000208c5000680d9c00ae08a901c18229406fe0019000780044091a0a0f000f83cdc0e72068703b683d1406560dd905e0836041b5e06ad03ab83a2400ee0f208008c47c411aa03b100008231406ce0057045480e0c06fe00150614821840022102d01ab81db40c3a0a62802bc07b4006b02ff01e94003e000211f101d8823141152037f000680d9c11aa000f02468283c0a02001f07a282e840c3a061103168372c13460bf1012d81e02003f11f100008231411520a0f0006812340762037f01c18243406ce0841067580dcc06ee0861043283e6c0e160da504018187413ea0c8f027281e0c049a110505bd818bc1709000f8000822a423e208c501d880e0c001a0367000a82184205a000e800ac000423e203b10462822a406fe038304868229400320367046a80534091e0a6302c483cdc0c3a03d906d482e8c142200d1044e80eac064e085102fe8456411ba08d9019f8387c175e038901c58193409920f4304fe811ec194e01c9010b8193c1271000f88f880004001a08a9046280ec40706000f00bd80dfc121a001901b382354109608410614833ac10c2001101ab818741b960a63028381c2c11e20901040181034070206ac8008c212c121a001901b38123c09d20507047882404081a096103564003e06ce08d503a48123c14c6061d05d18284410c20fca8006c000423e20015000680d9406d2000f0342800441d22030b01a98062c02f601710344819fc0d02020701be8007c05de030106da81a42003f0019034481964100e08a90462823541e1608010339821ac108608690330808a41d960233033d83fbc1226066901c98308c079e0531068d40046000208a908f88231411aa000f078581a140ce60661000a80ec406fe0a170008806440316017300be819dc0d02067f01958007c07b60913074c832bc179d001f8007800540d0a001100be819fc065611f101d88063c02e6068107168003406ca0659040380004118a08a901bf8006411aa0f0b040080be40452023d01198062c0cee0191050b819cc0ce2065f0437821240cba066101b4819ec0f6a0ecb006783cbc0f3a1115008d81a34208601a70294845cc1e520ffa8008c0004115211f10462823541e1603b101bf823fc1002065d0449819840d120497052f819dc031a017b00b8819fc0d02032b0291837cc1c5a09ed004b80e5c11ee0531022f8346c08d6046d02c280fc40a11000f800a80004003e000f018283a4406060eb100c583b9a001f001f08f88003406c603610000822a4118a03b1046a80dfc070608a504868003c0d82073503bd800440ed60035085f80bb405e602fd03bf81df4128a0bb3025184502006b000f000881dac065606c1039981cd40daa00010454847c4118a03b101c18229415960cf507448003417ee0807000f81dec0d06037f000c80da406ca00150056800d40e8d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xecb011b808e4000a004900548028c15160e7d0302820fc10120e6a8008c0d9c11aa0a6301d8823140b1203d9006882184091e035f01938201406ae037701b98213c109608a5000881a840d2a069d032b81a640d360185005a800bc009e0d9f073c803d4078e06b1010c801de1c460c0e8017c195c0d3a069503508213c1082084b0017827142296) (ReplayFast.packedGroup 1 0x9781b38235414c6060b04028162406ee0373042081e54118a03b1033a81b440e4a0f87005a800bc20d2007b84088296c04720a8a8017c02d40bce03d90068820141c0e))))
def a20 : List (Nat × Nat) := [(6,0x3c01c00b504c81c40a0028), (7,0x7802d413208803881840a0028), (8,0xf907803841900c105a82b81520a704c823811408804382000e206803001540a0010), (10,0xfc07c03c01c20b805b02b81520a404c824010007903881a00b00550280120050010), (15,0x19808a0438154092045), (23,0x8003c01820bc05c02d81600a004c82000e2068026810808203701a009804402000c8044014006), (26,0x10006082f01700b005002040e2061), (43,0xe106082f01700b005002040e2061), (53,0x155011408402a812408a00a), (59,0x1e00ae04001c40dc068028010407c03801800bc04c020), (61,0x10007803041780b8058028010007d03881a00a004101c00c0032011), (75,0x1f20f007083201820b5054829c13208704001c40d00500240080032011), (86,0x1b00d0064828812408a0440218108048), (88,0x2c008003081700b0050027812c04000f), (100,0x7c03901c20d406082f01700b505802a414009904281e4080034), (123,0x7a835417e0b5059829c124032)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa0f000780dfc121a08a5000c82354100a060b030b80474048e00bf0715805c402e6007500088161c07b200d100c480954073e06050464826d4146611410400824c41b0608a30119808dc047204f1006e81fec140e00050024802a4073901898402829f4042a027a8008c21040e1a1179016f8004202e700010454847c4118a03b101c180dcc19d6084f000680d9c091a0f3701bf81404141e090d04528006411aa1143034d81a640b0e102501ec81ac416d603b701e38452202e311f1030b822a4076205e708a340476001a11f101d880004115208c501c1821841b4a061704028219419d60c2904278210406ce048d079b8283c114a037f000c81a1c0db20737054f81c2c1a62078b067a83a2415de000b003a8179c000a0ecb061a81d5c04660a8506074002e228e06ac8003c003c000211f101d8823141152037f01c182434114a0019000680d9c11aa000b00048001c029a04ff071b804720013058d011f4001e23e200010454823140762038301b98229410c2000d01b38212c06fe00190486800240a0e08f1048080cbc064e08ff05468002c048e0ceb042082354000e0171050d8372c191e017b046081ee402e601858386845e40f0a0183805c8409202e70373067582104109608a501258036402e60807040181a640df6101f08c581c0202e71035052d838ac073a023b002a829fa02e308f1045280d9c115208c501d882354100a00bf0305838ac073e06050230826d407b20cdd02c181c3422f20011881281e12000f11f10000822a4118a03b101c180dcc114a0861000680d9c1096037f000c8243400120507047882404065e032d047f82a3400160247081680ddc19d60c2904278210411aa0d8900088286c1b960c8f00bd823040f72017303a5840dc0e1a117903c2803a4100600cb010c805c4000e10c880b9c0dcc19d6084101258036402e6101f00be80606100e0803034c405f6206a0095037d8389c0e35017381258007c1af60e9c806cc3e1c0dfe103b03a640046109611f1000680d9c109e03b10000822a4118a038304528362410c20a1101b980dfc0032090d00048141c11e20901019780c9c11fe0a8d00058091c19d60c29042082354100a0011006c805c402e6017d00bfc161c07b2017b04608257413d1017d8420840dc22f20777066b802dc2129017b84658288a02e7000108f880ec4118a08a901bf8240406ce03830430840b406e6084b04528006411aa101f02f780e7c0bd609b5066e841840eb10171842080d9c076208d500b881a6c0d5e0587035782574229d017184278212c1aee096102238454a01b3080508f880004115208c501d880e0c06e608a504308003406ce084b01bf80064121a00090283823c41202032f01938002c048e084108a6840d41c56116f01ce80364203e0f4d034d40046100a0865042083e1c0dfe01a903a2802dc20b20df9080d4002e000211f101d8823141152037f01c182434114a0019000680d9c11aa001100a68123c14c60589079b80f6400160a8f01788008c02d7012b05d04008e114a0851077680d2c1e85000b88f88003406ce03b1046a80004118a08a901c18229406fe00190008805340b1203d9024783cdc09fe0a63000782434023a012b04288002c0bbe0389044f80c6c22b2031d065280eac0766044708838401a001711f1000080034115208c501d880e0c06fe001904868003c002208a501b38053409fe011d046a8298c091e0f3702c480f6402560fcb00c2821440c02060b04028008c06d60e1f08bd83d0c016a016b003a8002c07f60a5b011c833ba02d7080501d880d9c091e0f3702c481a7c140a0c3d04c981ee41e4e08390114808f4227200df039e4008e1f9608a501d880d9c091e0f3704288162411aa08c501ec812ac14c600d1040283e4422b20e2508a280eb4077603b307a180c9c0a9e0899010c814940a3e07cd0607837d41dda0235012080b14106e10a306418022417e607290257806cc1a120f51034f8008c1f99012b830580ec411aa032904d180e840a32011f830281182023b036701d882354118a058901ec8123c1e6e08a50454836a417460a110193821441f96089d01d5823e422b20711070f82ebc0712038501c5827e41e86033f02648271409e609fd07938127c042e0839077681424181e08c1011e803060f7211388008c000423e203b10462822a406fe03830486822940032000d01b382354109608410427830a419d6037301bb8218410ca0009028383e6c11e208ff048080cbc064e032d000881634151e03d303c080bc4089e07828008c1d240d0e0737036c82294153e0d3103c5833d41d120aef007481c2c1006036701d88235401820a1b04fa8032c1d9a0011011d80614082900c183a481a1c0e6e06d9045282a7c1a62078b067a83a2415de00e903858200c06ce03b1046a803040022018506cf8182c020e039f011d818141d9a011b823080f6200230749034381cdc0db20a9f069881e2c19ea0e890577803a40e16080305088124400220ccd03d88020c219200ef854281d5a00230a11024881cdc0db20a9f069881e2c19ea0e8903858200c0e9206870356830f412c20757022384554027211528004c0004115211f1046280ec4070608610675830a41096000f01bf80064001a0367046a8123c14c6058901af80d5c100a03d9019380044151e02f1006d800240bce00ef00c28002c1fba0e410835403be06ce107903a581d3406f2007b824f82ec2001311f1000680d9c11aa00010531822a4118a03b101c180dfc0032000f0614833ac002202f1054782184091e035f01938201406ae058901b982104109608a508d3830f4064a096104c981ee4088e007b00048037c0eb20097069e4037e0c1603b1046a8147c0665009783b2808740e190009800f806141082084b011d84574020e00090782401ee23e20367045480ec42286074d028f8113a0023036701d882184091e035f01938235414c6080501ab8162406e60841042582294118a001107ed8179c012e0185000583f741d96039d0835802d400f5) (ReplayFast.packedGroup 3 0x2b00070507812341e6e08410427830a419d6037706d280d7c064e032d046a8001414360dcb04fa8323c00220247043280dcc114a001b04038451c0029001b824680d9c118a1035052d838ac1e06009500be80e740df60235002a809a404ca0b51010c811d4011e04e303f481fac141a00f1058040046114a0687036c81cdc153e0f9b038581e040f060aeb06988200c01960ecd041b808641d16078b011a80b141bea008f00448320c13a607eb014a800441b9e06ac8008c006c1b0a0af3003484052000b11f1000680d9c07620007024680004115208c501c18218406be032706d280ddc06e60ceb0427821041e6e))
def a21 : List (Nat × Nat) := [(2,0x7802d413208a044021c10007102a8140082028), (3,0x1e00c805a826411408803881540a0028), (4,0xe106082f01700b005002040f2071), (5,0x3e01c20c905c02a414809903c0120050010), (8,0x8083f81f80f807803841920c205f82b81520a7050027012408e045022010808003c01c40d00550280098032014), (10,0x3c01c20c105c02d41600a9053829014009904b022811008704001f40e206802a8140090028), (17,0x73030416a0a9053828012408a04302100fc07c), (61,0xff07e83841ba0c105f827012408a), (75,0x1f80ce05701f00e206f), (96,0xa6033011a07d02a814009a049), (108,0x7f03e01e00c805702a414e08404001e40e807103401600a0048), (111,0x2000fd07c83b01820b605a829014409904901f0082019), (119,0xf8070831811c07803881bc09802f), (141,0x4001e40c105e02e01660b00538280124032), (143,0xf206082fc1660a704c8248082019), (149,0x3e41820bf05a829c1480990490214082019), (181,0xf906c030417e0b50538290140099049022010a041), (184,0xe106482d41520990488104050019), (189,0x1d40bf05702ac14408a), (190,0x3f81f00f006b02d815c08003e81e40e206802c01540a0030), (191,0x1fa0f407603a81c20c105e02e01600ae052028814009c048022810807c), (192,0x5702400e2031), (193,0x7c03c010007f03c81c40d005802800dc05e019), (194,0x7f03f01f00f005702a414e08404001f00f207103401600a0019), (196,0xf807802000f207403881a00b005002080f8070020)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1700c3800cc14360dcb0647801a4108e032906c080d7c1f2e004301d58022406f6038d01c480f141e7e00bf0403801440e4200b903c2402fe0d3606b1005cc02e4011f026705a340146030e1035071582a240e2a005107ec402260c0605ff078c401a623e2000104628003406ce0033064780ec41b9608d5050d8001c000a0015000b8061c091a0f3704548283c070608a5042883bb41e86024b00348010c07560ee904ff802e401030267003ac0334168d00698002847c4001a03670000823140762003306e583bb4106e08a901c182294000e048d079b8214411b608d9047c8323c1e8608d5050d80054002e018701bf81404141e090d000c80d7c064e005508bd80e24070a038b005c840d4204e07f3040383d74086e0a9b04944015611b208dd045283e4422b20803071380eb405f5003380068001c000a0015000b8061c23e203b101b3812341e6e00010462822a406fe0501050780064070608d504028182c0c2e0171005f818641c560033019483c64134603a102c38146c00930605008d400ce017e08050462822a4141e037f01c182434114a001904288008c1e8e0b35034f820e408860075065083ce404ce117a800bc0034000e0005000a847c407620367024683cdc000208c504548283c06fe0383048682294003208d5039c81a1c1e8a032906c0836bc06be075707448010c10720aed000d8286c1b96089d01d581e04067e071f00d68020406f60389079f81ab4100e0d8703da834440466023d00198260c2272001703b18110c1965001b834380004115211f101d88185c02e2000b003a83c82002b11f101d880d9c091a0f3700008231411520a0f01bf80e0c121a08a5000c823541b4a0ba101aa821441e8a0327047d8237411b20015050d8372c191e089d01d583bb41e860ee908ac8092c04ce094904fc80e2407160baf029c80cfc099209fd023d8085c03a2016f05d3400561e8a000108f880ec4118a08a901bf80e0c121a001901b382014002a036b070f80dc422f60f43005b827e404ce1045014482532002b0f45045280d9c118a03b1046a83e4422b20e2507c580eac1e86073101ec8389c0b0e0eec8002c47c4000208c504548001c141e000d02468003c0762037f000c80e0c06ce08d50420833ac10c20da5000281634151e000901e9846a40e16078100b880bc401b60e2903c181d5c1c02001186f581d8a000b11f1000680d9c07620007024680004115208c501c18218406be032d01938369406ee0ceb06148213c10820f37050780dfc003208d500028286c1b9609f5064780044048e018508f880ec4001a03670000822a4118a0383043080dfc003200070507812341e6e08410427830a419d6037706d280d7c064e032d046a8001414360dcb04fa8323c0022024708168219406e608a5000a8101c003608070401825840d31001b8125840d414b60f03004a805f4073a024103158099401d2047703138055a002b11f101d88003406ce00010454823140706086101bf800640029) (ReplayFast.packedGroup 3 0x8a5000c8235414be048f05318162406ae0e37001982a3c00290033830580ec40ede051f006f8005e0a9e0969066f400560e3211f1000680d9c11aa00010531802d422be074302c481c141006072d0369819f40f2a08c501d88204414b60235011b808e404761161054580374057a005300238013c0ea200a9005180424020e083f04158038c000f00e1073f40016001e00010454847c4118a03b101c180dfc001a0367046a8001c091a0a0f079b80014002a058d05478002407a60781034383d14100a02f1006d838a415d6032905d0836bc0f06075700b8818041cee0e25041c8417a002b000508f880ec4001a03670003812341e6e00010462822a406fe0501050780e0c121a08a5000c82354002a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x101d028b807440087043503ae400ce0eda0803065084094106e046303b840056001a11f101d880d9c000208a9046280e0c10c2102d01bb80dcc19d6084f042580dfc121a) (ReplayFast.packedGroup 0 0x4f85088011e209a102f0135800cc016e0a1b04fa8323c019604e1027381dc40432))))
def a22 : List (Nat × Nat) := [(2,0xf005a826411408803881540a0028), (3,0x1c80d4066026812408a042011002800c004), (8,0x7c03c019c09003c01c40d005002680bc040011), (10,0x1f20f005a826411008703881500a0028), (11,0x2000fd07c83d01da0e606c03081700b505101f00f0034), (13,0x2aa03e01e00e106482d413208a04001e00e20680268104050019), (25,0x1f00f407803b01a80c105a82a414009c049022810007603881a00b005402800e006e02f), (33,0x7703781a80d006302380a804e), (35,0x1f00f407803b01d40e607083641a80c606103041780b805a82c015c0a90510280138099049023811408804001e40e206802a014009203701800bc04c018), (36,0x10007903041780b805982c014e0a004c8248082019), (39,0x1f00f407803b01d40e6070835018c0c206082f01700b505802b81520a20500270132096049023811408804001e40e206802a014009203701800bc04c018), (42,0x3e01e00e606c030c17e0ae054829c12c08604202000fe07d03c81c40d0055), (58,0xf805f82d810007f03c81d80e805801c00dc04c016), (64,0x7c02fc16c08003f81e40e805801c00dc04c016), (68,0x1f80f807202f01700b5054829c13208503c815404e019), (71,0x7c02d810007f03c81d00b003e01c00dc04c016), (92,0x7c02d810007f03c81d00b003e01b8098032016), (95,0xfe07c02d812008003c81d00b003e013006402c010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2316 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2316 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2316 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2316 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2316 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2316 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 41, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<2316 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<425) : outRef i%2≠0 ∧ outRef i/2<2316 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he3_5 : i<320
    · by_cases he3_4 : i<256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases he5_6 : i<384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<425 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<425 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<425 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<425 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<425 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<425 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<425 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<425 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<425 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<425 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<425 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<425 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<425 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<425 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<425 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<425 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<425 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<425 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<425 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<425 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<425 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<425 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<425 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<425 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<425 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<425 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<425 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<425 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<425 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<425 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<425 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<425 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<425 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<425 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<425 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<425 → wantedMask (newAt (2240+i.val))=get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 12, newAt (2304+i.val)<425 → wantedMask (newAt (2304+i.val))=get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2316) : newAt i<425 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
