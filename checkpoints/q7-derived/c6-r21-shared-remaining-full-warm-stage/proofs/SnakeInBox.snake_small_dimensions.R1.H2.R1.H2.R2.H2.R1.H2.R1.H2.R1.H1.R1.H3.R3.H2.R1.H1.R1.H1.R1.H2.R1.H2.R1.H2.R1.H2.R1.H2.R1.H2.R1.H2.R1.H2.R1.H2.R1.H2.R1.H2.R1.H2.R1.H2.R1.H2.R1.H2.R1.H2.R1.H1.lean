import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0xbbc2f40cdc14104fc87604f835910f86400f783dd1b843fc0fec3d71c203fe0ff43d85bf81c3080420018fc1ff15385a404f013a04e0136163855902f00b802dc554154054f02cc0b2111015c058026105ac43c0c6831907d00d80ce83200c781220484120047c1f501fc115044c112 else 0x35417255c657021d3c7ee1f947e93018c7d1bfc9c32eb070e309cb9a26fc70b1c349b226f4b995c8d71216e45bc19e065d2be065c2e5cae51964ae45c0486215d456d15c456e21e8a60166c59a5c61700210452c148c528296ca591554a5c2950a5f2968a582958a555bfc9c10bb4855) else (if page < 3 then 0x13e04f73b54e091368e08381cf3613fcf3413f8f331394e125c703030c2434d0d14e6539903445d157275c102b50a9d70c08f571a5c0ce313858d3f07381d207741d835380ec053814c052c14a361c1493618d830520d80355404801280d1033c0ce03340cc355c0cb3558d520324d51 else (if page < 4 then 0x4104ee61bb0ff11bbcedd3b7108e1bc4ee51bacee33fb0fe83b6cee23f8506e3b8505b38d869641786ab1a54e2e3f7c6a61a48e203f746a53f70e1f38a904038a4fd83878fd715e457b36605ad16b0f8e5d497475ca0d46152053b359c55d3e1850a1420f721410e1c139ce191398e18 else 0x5d557495cf97335ca971f5c20f5e28c8a2428b0a2645549d33d20f4a27909d246289e33d2c9dc45049df38fce3b38e913438f4e3c45017655d817595d517485cf57325ca571e5c1cf591f687d61f347c81fcc7f11fd50581c087143ce8f3942b87183d047133cfd0441c550433ce1070))) else (if page < 7 then (if page < 6 then 0x5d8d7575d2d7355cb17215c28c3e3134c4c3120c4342510925d0d287307928630bd178480976f5db17675d897565d2973f5cd172b5c817094150c022ff8bfa30411635da975d2d38bbd2f14bce2ef1048489cbcb412914341252002cdd0022c78b2c2cd8fff2cd4ffb2ccd76b5d8575a else 0x52f85634e2c56452ed38a4fa83ae0ecd4780c443580d5547551d03514f1420b502d403082937b4de93794eeccf333dd11133e9112343511647b1114343d11844711f149c97745dcd7715db975b4284c6931a0c6642d0c7f42c90b7320518d32110b348a8c8742d518c5dc97705db5768) else (if page < 8 then 0x56cca7f264498026209e752009eb55b947f520556d51f956c252c92024dc922504155e21b8898224d3db225d56b4f6889655a53d955a07fb539948f536d4df1b693f31804627180c612182c6bb1b0940950186bd52f14051ae5408501d40452e458316d45b453293d04f3d3ce152c565 else (if page < 9 then 0x37b0ded37cce5558d4e525841626589562935f13e6367d62a588d60a352cd7035bd39a35d0d6e4e5d396547ccc23354cc53460d1a5490d17549552331c0c905438c8b567150932355d0542d598577159a57394ea53b4b712de4b722f7157153414cf56d14d255bcac62b74a4a2930a81 else 0x53c906553e14f1418d4f553d14f753c14f653cd03a4099034409d02e40a54d7413d4d95360fbf3f00fc23f1d00b401d61d5a1161c3e08f8359ed6773db0f673dfd4a03ddd63659414975261634526d64d58c0f153c84f1958a16273aa4eb23aa8ead51b8e5a39d0e71590563f58f8deb)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x47851db477d1dd59cd6745b3567559c96ce5b6918446551995681193465159f56915a259a16d645c115045a157b459d58058f157955f557c55fd57e441910143f966c42f10b9544166142e96635a3165f421108854055034261653541509a595950259556515a756545a150684159066 else 0x57e15f957ed5fa57f15fd4cd53324cc132f4cb932c4d055e44bd52f24bbd2f14c196a74c213094c312824a052904a4929449b526c49a926949dd27949f169949e96975a616d25b4123157515d7574d68e57616925a4120d48695c357195c8486d5c548795cc5b0d5c457296e547ed5a7) else (if page < 13 then 0x5bc96f05bb9271489520e5b811ea5b756cc45496b35ab10a95a910575a2103e5a0cfd659d966b3db565b3cb0ecb58f562f380562235f960733655ea31d15da5734b8256ed5ae294d593265893f559c87354847e018b54c552e054c52314730c513ff07a97795e117864d1934c57d134d else (if page < 14 then 0x2c2cb0a2c24b082c1cb052c10ae629f0a7529c4a6f29b8a6929a0a6729989b5224888d223087e21f068c1a1c6861a0867c19b0661197c65e195465219285b116a459f167859d158855c13484d0133c4cc12fc4ad12a44a80fbc3ea0f8c3e10d0c3400cf833d0cd032d0ca53475bcd338 else 0xe003cf0dd83700dbc36c0da43640f3531a096825948f425846c0257435025640782543edc2533c3025137f024f515825f2da824b2af024a25ec24924bc247514483e097944e09743c80910d0e342cd063410d013400cfb33e4cf833d4cf433b8ce83398ce4338cc882f44b0e2c34b0c))) else (if page < 17 then (if page < 16 then 0x2a1cae12a18a8225c497025bc96e25b096b25a89682590963257095a242090624108ee23a88e423748d5232493922b089f20ed24f20e91bf20e510720d88353f4483437f8831556084020b482b24d123e46ed0d93ee0f2352b0ac024c54a920fc3940e4438f0e383880e1c3840e0c382 else 0x405101340490104030fac3ea8fa83e8cfa03e70f053c10f033bf8ef63a4ce913a40e8f3a28e843a00e77370cdc236fcdbc36e0db536c4dac3694d3849bcd374790d364424d3440e4d333f48d323800d2b2d78b5d2d60b542d48b4f2d34b4c2d28b492ab4aa32a68a972a50a912a34a8a) else (if page < 18 then 0x4600c580b4cc570b408500b30a3e0b3ca38212c9580b349542124959254894d253085121300c120b082a0cc47091b8c55341e8c321c646f209547171b942d400002c202382500920243090814204a411704580b9020015003517a65e957a15e7129848e123546a11a143210c743150c4 else (if page < 19 then 0x4e15464518d3830971457513544c4f7d3d14f253c64e313844df13784d5d3e04f613cd4f053954e413894e0536329cca7b3e58a7a3e552013ba513745f1175255d177223914244fcd69481117a44e4e6c3e4d0713e48d3134a4b003144c24254ca642540c26128ca3a12889ab12189aa else 0x592167e5a7964759f569c580960158015ff57994ff56fd5db56355b656295dd562d5b556a9577517d46f57a146b559946855954695585588561d3925581391557d5575559555543d47d51f14cd530142c577d45552b94ab545545052a150453f944f529d4fa52b54aa52994a55199387))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x5248bab4ad8aed14b94355604ede28a87c12e7942e24d54432c842c443ec1e52efc80d10951d55098cce2bbcec456e968256e56e856e16e65b9165a59656db5afd6d4563d591564157255d557455cd6c6588561f5aed549556d606556960558116ca55656035b096be592567f59196a0 else 0x2820cb314e83b53320b01268d4b42528d5a4d701944b6ccd0290848e510830a41f12892878c3a3854e264fb540143cc7862688a513a64eac3ac002947d0ab21ea411e1e1d0050b587a817982b8553805840c905a31d4ed74ca0abf54cc1e350c83ba499531350cc5f517b480f2940be1) else (if page < 23 then 0x137c4db32dc6672798df84704be434d4a2819f43b4436c49e5e745ec3a989380e90a152b3138f0734e573510ac426349364578365249461849214e433a84d44b413eb0f191c95694915244818b473cfa14ba931150d0916247551e4254ff00ec551d2224f125470f110b145a6162d3a1 else (if page < 24 then 0x1846fa1b7403e038424144a4c203470d1d349cd26349510e41ad06d3f50fd33f552fc5e8979e5e657985e5d7955e517935e4178e5e3578949c0a1b3cc43be0c94ea83b0945c0f443e23f8d1f345443e50da8643484115d174488402b45e91508a0338502990f40ce045fcfbc2460e0c else 0x4d909104700397169461f27094e33f68af546c4842247102841351ac15c0b8a149944a49d5548505cde337753930e5808440b52c53e992eb42050804ab52b132f869720b8e40495046f1910818204080e2918867251894725102900a542930b802860a140f903f00fd03f8059017805c))) else (if page < 27 then (if page < 26 then 0xe8861c2ac4fc52f88ab00e6cf4f35b536d2b712112fc53590a2cbdf2fed2d432a143c50d93744e0941d372c7ba0f085dd2ad081f554d36c4eb52d54e208aa17686004d9c9d717912c24330a3c1e7d1a240450233f10fc350714124e9c7b91ec4cb10ea86c52bc954b26d860a0e78ee0 else 0x188c15705e49111cb073d2bcd11b009152f08e152e210c86a3cbcb233c6cb182884ccf1780ebe3d8912817592ed208481e111d4de05f07cb3608fcd512d2262dd435d4208ac50e248fe1820cd117fd067312c2f22a6c525149c3c34e6cc1d553cfba551836146454270d9cde55388cc0) else (if page < 28 then 0x5cd1592f815391be11e93d140c4579d0f72810cb82c9444932d51d2329cf5618a444818ac0a2173ccb2454ccaf5100cb6216c6c81708cb40b7493b4ec48b323e83a82dac39a18945d504748b53330b264bdc10f2b88c3c02602d5066c15a05d07b226e006b4728a0924b8cbc0550c3d else (if page < 29 then 0x6bc5f64c412a10598ec327405244f4ce7d02141ca50e97a803d028d0e8d2434094e9a4aa01460e95259175c1eb1f0c6f723fc6111810eae4b2137d067081c05d8749243d01c076c92c506cebc561955155400af262cac83f6421907b52c714c11ae0da0c79066029a2d98af6221cdf7 else 0x29385442a842671884a02269c1bf5384e86365017e26a143809bc17043e04a044a8924383d3b7169c85649ccad750552414240ad81d6461a2bdcb1415045c618a0a490c481e440dce272dd0a1a1d383bf4bd923a432c0ef183ca96015852014a81ee2c6525b2ad8cae17ec6f428bd37f)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0xfc22513148d3026862607ec1ec3d7c08d4cd952d3028c0b23214a3529023408c422f08b822d08b022b0888006088001000680140f303cb0890d1e01108024dd4ec83480bc12cbc620491ccbf32a9246187837332e53f74734ce2414cc7654653773310cd233512b2497019350e519f else 0x100400a36c90b10850037141c19d06e01ba06814531f483210690e7c0130a1f035c42624ccb5f4174b504c0138e2d4529c3a50b6243281bd3ec0e2d39b4ffc0c089020bd8eca516515b09141ae3ca91be23e14b609c453237a88f948f11ab13002364c5d2fe072c1b954e102135ace2c) else (if page < 33 then 0x151c2bc3ff50f41b64b7e3c409730868b6308e41be085c5db3a245c413104c13a9c31f215ce9543814b12d2083d100841f0d4062a3c285e81ffc1f9126d228025c84f48e530e0c7520628a53f1237011b3a5819e0634a882c88433040cdb614187a31f4021212506d72aa00ee0aec446 else (if page < 34 then 0x10e08cb08700991f4c8cc044009f344c42b358841838746f3037818953b10ac3eb4419108425b13ad4dd247935b37153582ae040f0428a9c24e812f04b91454318a98227809013247ca0278053469440a200c4002d545d42da01ad40604e94d68fae38cca902d5d006130d055106818a else 0x625d8cb647d86662557b3613983d628d8ef63598715ff185b62b19015ed58e7604987560bd7de63997ae61857b16158e0e04e51e004305452e9140a06dc1832194e4c0664bec2e884c215cc0394a740f037009f9041c99b30ec02825a4f9b4ff04913884b9f2e30e3426bc43d45212cb))) else (if page < 37 then (if page < 36 then 0x6e25ba26af1ba76b01b4a6f95ae46bb9be06cb5b796b11ae36f01b556f85ae66addb9e6e71b0a6ba1adc6ee5b526d59b956dc1ad46f69b126ca5aec66919a766c9a8d66fd9cf65b99916601a9267d1a496a05a66672da3c671da0969eda466929987675995966ed967652d85162c58c4 else 0x79add237829e117a29d087851dc07611da776a5e4174b1e087521e7677d9df074edd3d74f9d427a25d34745de8b7a69d0e7505d0574cde2177ddde47835e9873edc4c7015cf77279c6e7039ca67059ccd7045cd47329c476fd9c3c70d9c497049beb719dc297111c2771d9b456b49ac1) else (if page < 38 then 0x7b25f077c59ec27dcdfcd7d95fe97e95f1c7669da67a79e8276a1e307945e1d7651dd074f1e60774dd047985e6275c5e937585d6075b5d627565dd17749d737459e9f787ddcb7955dca7619e887921dd67a89dd574b9dd7780de327601d8175e1e277965e8f75ddd587855d257809ea1 else (if page < 39 then 0x7dadeda7cf5fd47f41f487d85ec57da9f1e7d3df007b35f3e7ef5f407cfdfb87d0df3b7db9fc97f21f797db5f4b7bedf707afdf127d29f767cc9f2e7c61f2a7f75fc17f11f287c9def67dddfcf7b7df557ad1f2c7dbdeb97bf9f8b7ac9f2d7c51f507c81f5e7ec5f137bcdec67b29fe1 else 0x1fee7c2df017c09f057ab5fd97be9f467d1ded17bb1ee67b41ece7d9deff))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x52014e04ec13400c81a900f409001bc14b00b004001f015c062417d038402f02c814004300da03280d004e413a02dc1a000d40a8003c0ec06c80920654143007405a06c40a7006015f028406e056c13f000005e01b00f5044c0cb057816601c00a0055c0f20498058027816503d80f7 else 0x3000f106c80ce06c817406c80c803941b2016c00900d80bc04000e8001016b002c02b045c07a05b006a00d000d0080114033c07303341b206c807b015008600fc0c101b40bb067c0ab05c0177007806002e00ed03d01b2009415502d414c02e810e02d019a01480f9038015d037c105) else (if page < 3 then 0x30c06701e0031048413c058c01c059c075029008503a808305a016106c818f050416d06c80660434071045413806c0002008c0bd06c80ad03ac0e900a41b203f018a009001f045802d035c19e04c413e013816f001806405600d802a401b06c80a6046c01106b818001ac03c031c17e else (if page < 4 then 0x6c813705281b206c806906c81b206c818701881b205441ac069814d034c17806301b2009802e06c81b206c81b202c40b006c818e06c81b206c81b200681b206c802806c805c06580fa01400aa00a80fd04c019001940a505b812205d419104d40ee06701b206c818305180f302e41b2 else 0x6c81b206c81b206c81b206c813601d01b203241b206c81b206c81b206c81b2049c1b206c80e206c80e606c80220164012009c11a00381a206c81b205581b206c81b206c801906c81b204101b206c81b206c808404401b203501b2034417a06c80a306c80dc06c808b00581b206c81b2))) else (if page < 7 then (if page < 6 then 0x6c807706c80d606c817f06ac1b206c814506c81b203f81b204941b2040819206c8144065019306c8128000c03803c00d500280e302701b201281b2001c112005412a02b812e031816006c81b206c818505a81b206c811c01d80cc06c81b206c81b206c818606c801306641b206c81b2 else 0x6c81b201541b205081b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2015801406c809606c81b204241b204281b205881b206c81b2060413d06c81b2014403e021c1b20610048017417b06c81b202200c406c81b206c81b2017c08a06c807906c808e03481b206c8021) else (if page < 8 then 0x2bc19b062c1b206c81b206c81b206c81b2067409406c81b205a41b206c81b206841b206c818806c81b206c812f06c81b204801b206c81b205c41b206c81b206c81b206c81b206c81b206c807e069c1b202241b206c805706a017902681a306c815906c81b206c81b206c81b206c8147 else (if page < 9 then 0x39c1b206c81b206c81b206c80ac06c810606c81b206c804106c81b206c810806c8053048c1b203641b206c81b206c81b206c81b206c81b204b01b202cc1b206c81b206c81b206c81b206c81b206c81b203fc1b2042c11f06c81b206c81b206c81b2025409b03bc04205681b202f8118 else 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2054807f04640fb06c817306c818d012c08000e81b206c800806c800106c809706c812906c81b2041c1b200400e406c80b606c808d05401b206c81b206c810f06c81b206c81b2044409d06c801706c81b2)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x6c81b206c81b206c81b206c81b206081b206c81b206c81b206c81b200e41b206c81b2052404606c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b200141b200dc1b206c819800301b206c81b2013410106c81b206c81b206c81b206c81b206c806806c81b2 else 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c813206c81b206c81b206c81b206c81b206c81b206c81b2) else (if page < 13 then 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2 else (if page < 14 then 0x2301b206c81b205900db06c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b201301b206c81b2054c1b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b205c81b206c81b206c81b206c81b2 else 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2065c1b206c81b206c81b206c81b206c81b2))) else (if page < 17 then (if page < 16 then 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2 else 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2) else (if page < 18 then 0x6c81b206c811e06c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81aa06c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2 else (if page < 19 then 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2 else 0x6c81b206c81b206c809f06c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then 0x40c1b205501b206c811d06c81b206c808106c81b206c81b206c808206c81b206c81b206c81b206c809106c81b206c81b206c812d06c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2 else 0x6c81b206c81b206c81b206c81b206c81b206c81a406c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c80a206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2) else (if page < 23 then 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b201101b205d81b206c81b206c81b206c81b206c81b206c81b206c807d06c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b201841b206c81b2 else (if page < 24 then 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c80de06c81b206c81b2 else 0x6c81b205f01b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2018c13306c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2))) else (if page < 27 then (if page < 26 then 0x6c814f06c81b203e01b206c81b206c81b206c81b203741b206c81ad06c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2011c1b206c81b206c81af06c803b013c0c201241b206c81b206c80bf06c80c506c81b206c81b206c81b206c81b206c81b2 else 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b201c81b206c804506c81b206c81b2) else (if page < 28 then 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2 else (if page < 29 then 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2 else 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2024c1b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2)))) else (if page < 35 then (if page < 32 then (if page < 31 then 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2 else 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2) else (if page < 33 then 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b200cc1b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2 else (if page < 34 then 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2010c1b2 else 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b200c01b206c81b206c81b206c81b206c81b206c81b206c809806c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2))) else (if page < 37 then (if page < 36 then 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2 else 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2) else (if page < 38 then 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2 else (if page < 39 then 0x6c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2023c1b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b206c81b2 else 0x4901b2069412b06c81b206c809906c81b206c81b206c81b206c81b206c81b206c81b2))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 20 then (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x9702b80dc03001780a804c00e9702b80dc03e01800bc04c00ede02f015803e9c06e027003d380bc04e007a701b80bc04fb80bc04e00790028008002100f0070030010c2041010804708104042019c202100c804608084032011c204101080770808403a0118202100e8046100e80640238408202100fe1010807c0230404201f008c201f00c8046321118c016007002000c80580280089902c80640133203900c80266407202100ccc808403200999010806402b2e05701b805e5c0ae017003cb80dc02e007ae03700b801f700f805c00f5c06e01900bca815406a0159502a805400b2a03500a8016a80d402a005aa03500e80565406a01900ad501a806402b54032015002ea01900a80170814404201188014006002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a00300100044018008a2031010804644042011007d1010804401f2201100780261c08e027007802000f005001a3c09e02f007c780bc02200f9e02f008803e3c02200f003cf008803c00f7804401e007f804401e0079201900880264804401200592019004801e48044012007c8044012007,0xd580cf40c900c620c330c040bd50ba80b440b160ae80aba0a8c0a5e0a300a0209d509a70979094b091e090808a408750846081707e807b9078a075b072c06fe06d106a306740645061605e805ba058b055d052f050204d40470040c03a80344031602e702b9028a022601f701c8019a016b013d011000e400b60088005a002c0000) else (0x2a8134092045a084d68212fa084468008002080f8078038018008304102041010e08104072021c102080fc0438204101f80e70417e04101fcf817c07e02000fc07403600f5f81fc07e02fbf03f80fc06ffc07e03700fdf81fc07e03bfe03f01d80dff810407e02f8203f017807e080fc06e01f8203f01b80be080fc07602f8203f01d80de721339c8486700b802000e406c0340140062700b803c01000720360140063c8104072019f203901a8067c81040720358203901a8067c8104072037f203901b80d7901b80d40330407203701acdc2233605b01d807c03801b80c804d3605b01d807c03801b80c802d3605b01d8070037019009802d3605b01d807c03801b809802d3605b01d807c037019009802ddc06e033013f701f80dc067f80dc066017e406e03300bcd425f35088cd016807401e00e006a0320124d016807401e00e006a03200a4d016807401e00d406402400a4d016807401e00e006a02400a5a81d406a033b501c80d4067c80d4066015b505980d4067c80dc06a033b301d80dc0676603b01a80cecc06e035019f301b80d4067d80dc06a033978447f81bc07e02f9702b807c03001780a804c00e9702b80dc03e01800bc054026,0xdda0dac0d960d800d6a0d060cd70ca80c790c4a0c1b0bb70b880b590b2b0afc0ace0aa00a720a440a1609e809ba09a4098e092a08c60898086a083c080e07e007b207850757074106dd0679061505b1054d051f04f104c404970481046b040703a3033f02db02ac027d0250022101f401c5019601670139010c00f600c800640000)) else (if page < 3 then (0x710288134023840a204d008f1030814409ba2051026812688134092011e205102681270814409a049d1038814409fc40a204f008e881840a204fc20510278047881840a204fa204f02480470814409e049a784be9c0ce02f014009e04a023003a9c0ce03701780a004f023003b7817c09e00fbe04f023803f3c0be04f025ef02f813c0973c096047007d342934d09ad342234c06601b00b805002681280194c06601b00b805002681100194b08ad2819406a02d013809604200552425f49088f90348164093840b2051024d2019006802c0140092046022520190058028012408c044004520190068028012408c04400452019006802c014009204600452019006802c014009204400459024811c08b4606301980ac04e023810800d8e057023801eb813c08e007c7024811c00f9c092047003e3815c092047ae049023801f3815c092047c7027812408f3c092047003d7027812408f640aa049022d10188064026012008a04200251018806402a013008a04200262815408a005c5026811400b5409a045002e2812408a005ca0490228017140aa049022d5024811400b940aa049022e281340920459a049022801728134092045,0xda30d750d470d190cea0cbc0c8e0c600c310c030bd40ba60b780b4a0b1c0b060aa20a3e0a1009e209b3098509570941092b091508b1084d083707d307bd07a70779074b06e70683061f05bb0557052904c5049604680439040b03dc03ae03800351032302f502c7026301ff01d001a101730144011600e700b9008b005c002e0000) else (if page < 4 then (0x6102f816c0afba07d02e8137e817409a01ddd03e81740abf40ba05500eee81740aa04dfa05d02a8137740fa06102efd030817403bba06102e81370817409a01dfa06102e8137740c205d02afd03081740ab840ba055026fd02e816c09bf40ba05b02afd03081740b7840ba05b026c081e40c2059d903c8164093e40b204900cec81e40c2059f206102c806708164092019f206102c8127640f205902af902c8154033640aa04900cf902c8154093b206102c8157081640aa019f206102c8157081640aa049f205902b8127c81840b2057c205902b8127c81640ae055b205702a8127081640ae055ab03580ec05802b814808c016ab03580ec05e02c015c08c016d702f815c08fdc0ae05300bdf02b814c02fdc0be057029d5429b550a4d5426b5406a01d00b805802a81480895406a01d00b805802a81480295406a01d00b805802a8110029d40ba055022d5029811402b6c0ae055029e881c40a2011d10308144023a20710308147881840a2011d10388144093c40a2049008e881840a2049c20510248047881840a2049,0xc570c290bfa0bcc0b9d0b6f0b400b120ae30ab50a860a580a2a09fb09cd099f09710943091508e708b80889085b082c07fe07d007a207730745071706e906ba068c065e0630060205d405a60578054a051c04b80454042503f703c9039b0385036f035902f50291022d01ff01d101a301740145011600e800b9008b005c002e0000) else (0x1710a6dc4293710a0dc426f7109adc425f71088dc01e008003881b80d80680285c01e008003881b80d80680185c01e007103701b00d00500185c01e008003881b80d80500185c01e008003881b00d00500184081c40da069fe06f02780bff81bc0ce04ffe06f035813fbc0e206f017f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0ce02ffe071037819f881bc0d602ff20710348127c81a40ca049e20690328127c81c40d2065f20690338127881a40ce049f2071034819ec2157b08556c214fb08536c2149b08506c2137b084d6c212fb08446c00e004001840bc05c02c0142c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083081740b2021c205f02880870817c0ba021c205f02e8166bc0de03f017c0b4056027007bf817c09e01fdf02f815c09ffc0be057027ef81fc0c205ffe06102f807f7c0c205f027e102f813c03ffc0c205f027ef81840be057c205f02b807ff81840be057c205f02b813ff81840be05b,0xc410c2b0c150bff0be90bd30bbd0ba70b430adf0a7b0a1709b309840956092808fa08cb089d086e0840081207e407b60788075a072c06fe06d006a2067406460630061a060405ee05d805c205ac05960580056a050604a2043e03da03760348031a02ec02be025a022c01fd01cf01a001720143011500e700b8008a005c002e0000)))) else (if page < 7 then (if page < 6 then (0x17d0aadf429b7d0a4df426f7d09adf425f7d088df010007d03d01d00d805c01e5f01f808003e81e80e806c01e5f01f808003e81e80e805c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e7e81f40f605dfa07b03a8176f6145fd07d81f40f77a07d01f80f60720350168075f607f03e81eff81f40f603bfe07d03d81aff81f40f6073bc85c6f2161bc855ef2155bc8536f2149bc8506f2137bc84d6f212fbc8446f00f804001e40ec0740340162f00f804001e40ec07402c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f206901cfc81e40ee069bb857eee153bb03d80fc07703901980ac036fe07702b80dff81dc0ce037f703c81dc06fe40ee05701bf903b819c0afee07f03c81dff81e40ee037fe07903b815ff81e40ee067f2077039815ff81e40ee073f503e81d406bea07d03a8157e81d40aa035fa07503280d7d40f207501afa81e40ea055fa07903a80d7e81e40ea055fa07503980d6e2161b88556e214f,0xb9d0b870b710b5b0b450b2f0b190b030a9f0a3b09d70973090f08e008b2089c086d080907da07ac077e0750073a0724070e06f806e206cc06b606a0068a0674065e05fa0596053204ce049f0470045a044403e003b203840355032702f902ca029c026e0240021201e401b501860158012a00fb00cc009e00700042002c00160000) else (0x6a82d41320959904a821402b6a09904a82167413209500ada82741320959d04c825410ba00b0050024411c08c04458028012208e0460220021a00b0050024411808800868833c12208fce057027811e08a043003b3c15e08f007d7824411e00fcf04f824411f5e09f048823e4411e087007e7824411e087a904c8224013920a904c8226a4132091044cc822410a009c904c822410b52099044821664122089042d48264112087810388184083020790308106040f2071030c081f40c20418103e81c40c30207d03c8106040fa079030c081f40f20718103f81c40c30207f03c8106040fe079030c081fc0fa0618103f81f40e30207f03e81e6fe17dbf85e6fe171bf8586fe14fbf03f810007f03d01d80dc05ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03eff03f81bc0bffc0de05f01fff03b81bc0bffe07f03d817ff81ec0be03fff03f81ec0dffc0f606f01fff03d81bc0bffe07f03d81dff81ec0ee03ffe07b03b817ff81ec0ee06fbe85e6fa171be8586fa157,0xc470c180be90bba0b8b0b5c0b2d0ad70a810a2b09fc09a609770948091908ea08bb088c085d082e07ff07d007a107720743071406e506b606870658062905fa05cb059c056d053e050f04e004b10482046c04560440042a041403b0034c02e802840255022701f901ca019c016d013f011100e200b4008600580042002c00160000)) else (if page < 8 then (0x7982ec16e0b3bb05a82cc067dc0be05802bc1540a60177702c015e0aa053023805ddc0be05802bc15408e01757829c11e02fef057829c11f7e0af05380bfbc17e0af053df82bc14e08fbf05782ac11fde0af055829ebc1560a7047df82bc1560a7ea05d02b81560a204500aae01600a90530290110028e805c02c01520a605200a3a01700b00548290110028e9054829c113d20a905382979816c0ae053828810c026e7054829c04f520a7043809f9c1520a7043db82a414e027e705b82a414f6e0a9053821ebc1520a7013f382bc1520a7af054829c10f6e0af054829f04142099010f08304142099c10508264123820a104e82670414209f04cee02f014009d04a0230039b00b8050026412c0940445c028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031b209904480676414209900cec8284132089d904c82541134209904a80676414209904ad0826412a0899904b8224033b209904b822684132097044cc825c12a089a104c825c12bac0b604f025c12408600b6b826412e017b704c825c02fae0b704c825f5c132097043db826412e0879f04c825c10fa80b404e025412408400a5a826412a015,0xe570e280df90da30d4d0cf70cc80c990c6a0c3b0c0c0bdd0bae0b7f0b500afa0aa40a4e09f809c9099a0944091508e608b708880859082a07fb07cc079d076e073f071006e106b20683062d05d70581052b04d5047f042903fa03cb039c036d033e030f02e002b102820253022401f5019f01700141011200e300b40085002f0000) else (if page < 9 then (0x3a01a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e90688324093d20d90688327a41920c5024f483641920c5e906c832418fd20d1064831f7c1ae0cf063f303381900c7061021808dce0d7063821f5c19e0c7023f3835c19e0c7d7067832418fa20cd0648317901a80cc0628308108044d5062821408b9a0c504281179419a0c5042ea833418a045c9062821408baa0c90628217341920c5042c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820bc05c02c014004080830414204180830417a04180830417a0a1c105f82840830106082fc143820bf05e8287f817e0ba05b02b813c03eff06082fc07ffe0c105f827f0417e0af01fff830417e0afc105f82bc13f820bf05b80fffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb057e082fc1760b7c105c82a4133820b905a8266f81700b7059029812c036f605f02e016e0b204b00dbd81700b7059029812c036bf05b829c06fee0bf05b829efc16e0a704bdb82cc14e097f705f82dc1677e0b7059825efc16e0b3053de02e016a0b20520250069e80bc05c02d41640a401a7902e81680b30510248065e40ba05b02cc1440920197982dc166033,0xe5e0e080db20d5c0d2d0cfe0ccf0ca00c710c420c130bbd0b8e0b5f0b300b010ad20a7c0a4d0a1e09ef09c009910962093308dc0886082f07d807a807780748071906e906ba06640635060605d705a80579054a051b04ec04bd048e045f0430040103d2037c032602d002a102720243021401e501b60187013100db0085002f0000) else (0x1f20d90648267841b209902cfc83841b2099e106c8324133b20d504c8167e41b20d504cf083641aa099f906c835c133b20d70648267841b20d704cec835c1aa099f606f03601ae0d2063015b781b00d7069031812c056f606f03601ae0d204b015bd81b00d7069031812c056f606f03601ae0c604b015bd81bc0d7069031812c056f706b831c12fae0d304b815fdc1ae0d304bef835c1a6097dc06c03541a40c404a0153d01b00d50690310128054f406e03541a40c404a0153d01b80d806a8310128054f506c83540abb20d50628157d41b20d5062fa83741b20d5dd06c835418be40da06a034c1840920297903681ac0d306102480a5e60db06b834f6c1ae0d5069f803801a20ce06603200a1c00d106703301900900287883841a2051f10708344123a20c90488147c41c20d1064f883841a20cdd10668324123a20cf0648247c41a20cf064e8833c19a091f1068833c19ba20cf0668327781a00cf065031811c04eee06f034019e0ca047013bb81bc0cf065031811c04eef067832c18fbe0cf065831fb01a00cd065031011804cec06e034019a0ca0460133b01b80cd065031011804cec06e034019a0c40460133741a20cd046f5036819c0cb0610228095d60cf065812f6c19a0cb025f5836c19a0cbeb0678334197b60cf066832f601a00c90630310110048,0xf410f120ee30eb40e850e560e270df80dc90d9a0d6b0d3c0ce60c900c3a0be40b8e0b380b090ada0aab0a7c0a2609d0097a092408f508c608970868083907e3078d075e072f06d906830654062505f605c705980569053a050b04dc04ad047e042803d2037c034d031e02c80272021c01c601970141011200e300b4008500560000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x2000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107603a01a00b00384041e20e9068c041e20ed068c041e20ed074c041e20ef068f883bc1d20d18083c41de0e98083c41de0edf007783a81cc0ce05701bbfc1de0af037ff83bc19e06fff077833c15fde0eb05781bfc41de0af037f883bc19e0afff07883bc15fe20ef07582bfc41de0eb067ff83c41de0ebfa07703b01d60ca05501abe01e00e90730390190068f907482a40d3f20e906482a7c41d20a9034fc83c41d20a9f907883a4193d20e506482a7e41d20e5054f883a41ca0a9f9074839c153e20e907382a6000e106f03701b00a00304001c20de06c03401400608003841b80d806802800c1c20dd06c8347fc1be0cf02fef835c19e05fdf06b833c13ffe0df06b833f7c1b60cf02fff837c1b60cfff06f836c1afbe0db06b833f801ba0da06a033013805cfc07003741b40d404e0173f41ba0cd04efe83741aa09ddd06a83340bbfa0dd06a8337f41c20dd04ef0837419a05dfd070837419bc20dd06a8277f41ba0db066ee836c1aa0cdfd07083741b7c20dd06d8337841ba0db06afd03781b80db06903280b5f00e006c83581a80c802c7c8364132059,0xdee0d970d410cea0c930c630c330c030bd30ba40b740b440aee0abf0a900a610a320a0309d409a509760947091808c2086c083d080e07df07b007810752072306f406c50696063f05e8059105620533050404d504a604770448041903ea0394033e030f02e002b102820253022401f501c6019701680139010a00db0085002f0000) else (0x8083e41e20c18083f41e20c18083f41f20c18083fc1e20c18083fc1f20c18083fc1fa0c18003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f4041fe0f703fc001fa0fa07a03b01b80bc8003f41f40f407602f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fa0f506e81f7f41ea0ed06ec041fa0dd03ec041fa0ed03ec041fa0fb03eff03f01f60f207502e80f5fc0fb07903a81b40ba03d7f83ec1b607bff07d83ac0f7fe0fb07981ee000f907b03d01d00b803c4001f20f607a03601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3e41d20d903cc041f20d903cc041f20e903cc041f20e906cfc83d41d2079f907a83a41b3f20f70748366020f907b83a7e41ee0f5074ff83dc1ae077ff07b835c16ffe0f707982dfe41ee0d705bfc83dc1ce0d7ff07c83dc16ffe0f907b835fe41ee0f306bfe03e01ea0f207203500e9ea0d505a81d7d41ca0d505afe83d41aa0b5fd07a839416bf20f505a81d7e41ea0d505afe83e41ea075fd07c83d416bfa0f907a8397d41e60d505afe83d41e60b5fd07c83d41e7f40f607a03cc1a40b20394001e20ee07603a01a00b0,0xee80eb80e880e580e280df80dc80d710d1a0cc30c6c0c150bbf0b8f0b380ae10a8a0a3409dd09ae097f094f091f08ef08990843081407e507b6075f070806b1065a062b05fb05cb059b056c053d050e04de04af04800451042203f303c403950366033702e102b202830254022501f601c701980169013a010b00dc00ad00570000)) else (if page < 13 then (0x1fd07e7ec1f5f907c7e40f1f703b7d40e9f10787c40e1ef0777a41d1e90347841c1df06f77c0bddd06e7640b1d706b75c0add506a7540a9d30697441a1d102873c19dcf027734099cb065724191c902471c18dc7023714189c10206fc17dbf01f6e4171b705b6dc06db505a6cc165b30196bc15daf0176a4051a705369c04da10506840419900c65c12d9504a6540299104863c11d8f007624111890044001fe0fe07e83f01f60fa07c03d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc065032018e0c44041fc0fc07c03c01c00808083c41820818083c41c20c18083e4182081,0xbb50b9f0b890b730b5d0b470b310b1b0b050aef0ad90ac30aad0a970a810a6b0a550a3f0a290a1309fd09e709d109bb09a5098f09790963094d09370921090b08f508df08c908b3089d08870871085b0845082f0819080307ed07d707c107ab0795077f07690753073d0727071106fb06e506cf04d702df00e70090006000300000) else (if page < 14 then (0xf706082d40ee04101af8830416a07102080d7bc1820b5037810406bc20c105a8184082035df06082d40be04101aeb830416a05702080d7541820b502a810406b820b705a810406e035fd07c82cc0fa079019fe834c16607d02980cff41960b303e812c067ae0cb059815c096033d306582cc0a604b019fe830416607d02080cfec1820b303d8104067e20c105981c4082033e106082cc0c2041019e082dc15e04101b80bff41f20a703e81e404ffa0c105381f4082027f1060829c0e2041013e082d414e04101a809f041660a702080cc04ffa0c104c81f4082019f106082640e204100cf0830413206102080675418209902a81040338a0c104c8114082019f705a82640ee03500ce382d413204701a80670416a09902080d40337e0b504c80fc06a019d505982640aa03300ce082cc13204101980670414e099020809c033fa0f904b81f40f2017fd060825c0fa04100bea82d412e05501a805f4c16a09702980d402f820b504b810406a017fd07c82540fa07900afe830412a07d0208057f418209103e8104023f20c104881e4082011f106082440e2041008f083041220610208047141820910228104023820b5048810406a011ff05982440fe033008fe82cc12207d01980474c1320910298064023820990488104032011b504c824406a019008d9826412203300c8047f418208f03e810401f920c1047812408200fc705a823c08e035007e082d411e04101a803ff414e08f03e809c01ffa09904781f403200fc104c823c082019007c02080ff83fbfe07e,0x11a8115f111610cd1084103b0ff20fa90f600f170ece0e850e3c0df30daa0d610d180ccf0c860c3d0bf40bab0b620b190ad00a870a3e09f509ac0963091a08d10888083f07f607ad0764071b06d20689064005f705ae0565051c04d3048a044103f803af0366031d02d4028b024201f901b00167011e00d5008c0043002c00160000) else (0x19009002400430c120010900218042d81200360085a0240068010ae04800b802150090014004240046010930480043f811607efe03f002ff00f800bf804581e3e00f000bf004581c3c00e000be00458183800c000bd6045815b580ac00bd40458153500a800bce045813b3009800bc804581232009000bc3045e1802ed8116036b601b002ed0116034b401a002eb811602eae017002ea0116028a8014002e8c11716023a3005c9822e4c0172008b008480040017fa0f906081f40f2041fd07b83040fa077020fe83c418207d0388107e41e20c103c81c4083fa0ef06081f40de041fb07783040f606f020fe838418207d0308107ec1c20c103d8184083f20e106081e40c2041f507083040ea061020f883841820710308107f41aa0c103e8154083fa0d306081f40a6041fd06683040fa04d020f8833418207102681078419a0c10308134083fa0f905f81f40f203ffd07c82dc0fa07901bfe830416a07d02080d7ec1820b503d810406bf20c105a81e4082035,0xb990b6a0b480b260af70ac80a990a6a0a480a260a0409e209c0099e097c095a0938091608f408d208b0088e086c084a0828080607e407cf07ba0798077607540732071006ee06cc06aa06950680066b06560641061f05fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000)))) else (if page < 17 then (if page < 16 then (0x1900b402400d30c168034b402180d2d816803601a7f02b80fc02efc05701f005df00ae03c00bbc015c0700177002b80c002ed6057015805da80ae02a00bb3815c04e0176602b809802ec8057012005d6c0ae01b00bad015c0340177f02a00fc028fc05401f0051f00a803c00a3801500600146b02a00ac028d405401500519c0a802700a33015004c0146402a0090028c305400a2d81500360145702a005c028fc03e008fe0146078f803c008fc0146070f0038008f80146060e0030008f580ac023d40518153500a8023c8051812320090023c3051e1808ed0068023ae017008ea0146028f804981e3c0126070e0049818350126054ce049813b0c1276809301a54024c0514609393011ff02400fc010fc04801f0021f009003c0043c01200700087002400c0010d60480158021a809002a00433812004e008660240098010,0x9f909ca09a809860957092808f908ca089b086c083d080e07df07b007810752072306f406c5069606670638060905da05ab057c055a052b04fc04da04b80496047404520430040e03ec03ca03a803860364034f033a031802f602d402b20290026e024c022a021501f301d101bc01a701780149011a00eb00bc008d005e002f0000) else (0x7f03580fc056fc06b01f00adf00d603c015bc01ac07002b7003580c0056fe06a01f80a9f80d403e0153e01a807802a7803500e0054e006a01800a9ac0d402b0153f019c07c0277c03380f004ef006701c009dc00ce030013b5019c0540277f03300fc04cfc06601f0099f00cc03c0133c01980700267003300c004cd60660158099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123c01900700247003200c0048d60640158091a80c802a01233819004e024660320098048fc03e010fe0186078f803c010fc0186070f0038010f80186060e0030010f58186056d602b010f50186054d402a010f20186048c8024010ff816c07e01b7e02d80f8036f805b01e006de00b603800db8016c06001b6b02d80ac036d405b015006d9c0b602700db3016c04c01b6402d8090036fe05a01f8069f00b403c00d3c016807001a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034,0xb170ae80ab90a8a0a5b0a2c09fd09ce099f09700941091208e308b408850856082707f807c9079a076b073c070d06de06af06800651062205f305c4059505660537050804e604c404a20480045e043c041a03f803d603b403920370034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 18 then (0xed036de80f768037680f7d006ed012ca00dda031c401be80c71012ed015d600df405758096ac057ac07602bd602f015f602f015d28097280d404ba809400b9808eb011df00f803ef808403f7404201d8403a015db02ddd80ee7c03f3a01db600bb601fec03b1a00d9a011006f402200d8803400b2c0175802fc017a00b8e027003c7007801e3802400f3802400f1402a005a802400b0e00785002f02377eee36dec4358e9a343ff03f00fc07cfe07c01f80f1f80f803e01e3f81e007e0387c03c00f0070fe07001f80c1f80e003e0183e01c00780307803800e0060,0x6dc06c706b2069e068a067706630650063c06290616060305ef05dc05c905b605a10580055f053f052a050904e904d604c304a2048104600440042b0416040103ec03d803c403b1039c037b035c033d03290316030502f402d302b20291027102500231021c020701ef01d701bf01a701780149011a00eb00bc008d005e002f0000) else (if page < 19 then (0x9d04682173412208d9d04882364411a0858b005e5822e3c1171a08bc7053821e9c12e087a7047821e5c11e087c504a82165411a085c5044821634112085c2051024811408604261821e8c10f260878b043e182168c10b260858b042c382179814c067ec0e6033f6073029f703980cfb81cc0a7ec0ee073fa06d026fd0368197e81c40dbf40da06bf606b015fb03781af3811c04fdc0de067de069033e90328117cc0e7d606be5032fb02d812fd816c0a7ec0be05bbe05b029d3021c5021fd01e80d7e810407bf407a03bf603b015fb01d80cfb01980afd80fc077c4062011e2041018c10188047880c405f880bc0230406202f,0x798077607540732071006fb06e606d106bc069a067806560634061205f005ce05ac0563054e05390524050f04fa04e504d004bb04a60485046404430422040103e003bf039e037d035c033b031a02f902d802b702960281026c02570236021501f401d301bf01ab018a016901480127010600e600c500a400830062004100210000) else (0x6f836c197be0db069fd83741b7ba0db065ee836c1a7be0dd06de9830f2c1878e0c3c5061fe830417b820bd04ee082f416b820bd05dfd82ec157f60bb059dd82cc157f60bf05ddf82ec1577e0bb059f88304163820b1054f602f01600aa0520233b411bda0bdbd046f682969411b7a0a5ab046d58297ac15e0abbb05782aed414a085e50548296a414a085b50548296cc147560a3a7051ef82fc13fbe09f047df827c11f7e09f04bee827412bb40ba04f027012408adb05ddd822f6c12776093db04fcf822e7c127b609dbb04ece822e741273e09dd3049d9824e5c1272a093cd04e82373411a085,0x73b071906f706d506b30691066f065a06450630061b05f905d705b505930571054f052d050b04e904c704a50483043a0425041003fb03e603d103bc03a703920370034e032c030a02e802c602b1029c028702650243022101ff01dd0194017f016a01550140012b0116010100ec00d700c200ad00980083006e0059004400220000)))))) else (if page < 30 then (if page < 25 then (if page < 22 then (if page < 21 then (0xec06682f01600aa0520247041780b805802bc14007f01f80df0415e0a304801f2f00f803f81e40e806803080dc06b3405a01d00700350190053fc1fa0fb04f027012408afa05f02f01760b20557203501980c506102100aa04db803c010007f03881ac0a0030b0038010006102f01540a0020bf03f810007f03d01840ae03e01bfd837c17409e04e0248115d00b8058028c051fa0e106e82e813c0920456a02d013809504902100aa035fd05e02c0146011006c001c20db06c0340140060a403200f206802b814009e0490046b02d813c09704902180ae0379981c80d4066032010804510048013c09a02f0100046000f1074038419a0b00386f832c17409e04e02481150006082f816a0a90205e01f008003f81e40e806801b80d7701a00cd0650310099f60f3059fd83cc1a7ee0f3059fd83dc1e7ea0f3059fd83d41e7ee0f5079fe83b419be20ed066fe83c41dbe20ed072f883b41d7d60cb055fd83ac157de0eb055f3831c14fee0e7053f7839c14fd20e7053fb83a41cfea0e5062f4839418bda0e9072f903a81cc0e4061028bcc147e60c3eb051f5830f9c187e60e7e5051f2830fcc1cbd60e5fb06d832fec1b60d3db069832fec1be0db,0xdd40d7e0d0e0cd20c610c0a0bb40b6b0b080aa40a4009cf0979093d08e70884083b07e40773071006b90662060b05b5056b04fa04b1048f046d044b0429040703e503c303a1037f035d033b031902f702d502b30291026f024d022b020901e701c501a3015a01450130011b010600f100dc00c700b2009d00880066004400220000) else (0x7c03c010007903b01d00e206c034014007003080030416a0b005002640813506a01d00b805802a8110029e20e105002441180880087e83e41820b805802800810006082e01600a001e80d7c01c008003f81c40d806102e01600ae05001800bfd01820b805a82c8148094ea05982b81560a204500abe018a08503c012408b9809c0480234114084c804801a00c205502681240600200088022000fd07d03e41d80bc05a81f2000ff06082f01700af0207c82f01740b805b02d41480a204a0248068032ee06f034019e0ca057027812008a02700bc023c20dd06a82e813c09204558419c06e02f014009e0460075f01f808003e81e80e805cfd07d827813809204501efc01c008003e81c40dc06102f01600aa0500185f01f808003e81e80d805501e5801c008003e81840bc0550280127901a80c80628308108055024e7833415e0a00488230111840a9051026412408a044c001c20de06c0334140060f007002000fe07103601840b005002780c0041e00e004001c40d806102e01600ae05002780c005ff60b60598288124032ec06783341940c90460214099d80dc067833418808c02676037019a0ca0648230099a807d030817407401e0030013de07f038fa02f01700b504c82140696007002000fa06102a8140092020a703380dc05e028013c09200e003f8038010007f03881b00c205c02780c0041dd03e8156e20ae04801b80a003001780980400110075801c008003081540a004d0248083601ae0b804c825011008700c5301920c504281b00b80550280134019fa0f907a83a81cc0c20516a02100e805c02c015408802400a0030010005f606f03601ae0cf06482580adf00d904c81e00c20598003041780b8057810007fc0090038814409b0007f83e81ec0cf05f01faf01700b5052024c069e40f107783901840af05152019006803081540a004d0248023f41f60eb04f027012408ad0050024411c0880084001fe0f907a03601ae0b803c4001fe0eb06f02f815e09e04e024811407eff07d83ac13c09c049022b601ae0b8050026412208700c6c035c1700a004c822010e0189f81c80d40660320108045f60f205b02cc1440920197f03e010007f03c81d80dc06802f016007c038,0x193f18a8185117ed1797174116ea164615f0159a15511508147e141a13c3132c1295123f11db1184112e109710330fc20f5f0f090eb30e5c0dc50d210cd80c750c1f0bc90b660b430aed0a7c0a0b0981095e08d3086207ff0781072b0694063105e80591055504fe04b5045f03ee0398034f02eb0260020a01a7014400ed00970000)) else (if page < 23 then (0x14c06601f40d805502681240234c06601b00b80550268124023f20f106082f01400990205e01f008003e81e40d005801a8067f817e0ba05b02b813c07f017fc83a019e0cd06483081440990490228091f20f10708334152070f806a02000fa068030810c0715406a01f40f2061021dc01e008003e81c40d00500185801c008003081700a00490208067c41920a00488230110010ff07883841b80d705002640c17007802000e206c0340124060011d60689f906c02dc140099044021c031b80d0066831017a08c0267402e016e0af0548290051a00b0050024411808700878032010007103601a00b005002180c3d01780b805a82a4128034e106a82f014009d042c44190058028012408c0440047603a81b80da066831018408c04501300954c06601700a004d0250112f01700a304a00d2f81600a304f024005df20f105c028c051700a905302200f2071034d4829c1200370138043a01700a90530220051b00d706082e013e0990440062000f907b03a01920c104c81e3fc1f20c105f02f01600a004cdf01f807d03c81b00b8055020d3019806c02e0134092044008c001fa0f707982ac0f9e20e1058028012208e04602230815e0a905282881400990490244114010ff07e83c41d00b005781c2000f107703b01d00e106682c3a01840b805782a41440920450220051d00b805802a414808701470024010007f03081600a004f01800bc0400110047e83c41d00d006082c00e1de0d406781bc0a90007e83e81c20cd05e01f2000ff07b03981c80de06102f815e0a204f027012408a03f7f83ec1e609e04e0248115d00c205c02dc1600a905102481140880147402d41600a904c8220051fe0fd06082f81780b80580283741aa0c303e81774018607d02e81570c1600a00470230110010fd07c830417c0bc05c02c0141860a905380dc04fdc0de061823809de20e106082f81780b80580283781a00c3047013bc41a00c300880365c11408401b805f2012e056024006002f8c0a604b0238110087,0x16e51681161d15c7155614f31469142013bd1373130f129e124811e51174115c10f910a3104d0ff70f7a0f240edb0e770ded0d960d5a0d110cd50c7f0c360bed0b8a0b260ac30a5f09fb09b1094e08c4086e080a078d07370693063d060105aa04eb0495040b03b50352031602da0284022101e501a90146010a00ce009200490000) else (if page < 24 then (0xb0821008802400a0030010005ba45a7051027804401eb4c57d04e0072aa022810800a0025540450218014006aa408a00570307503981c806a03301933018dc17403ad1465f0640308090042cc20c80610120085a28cc20c202168832f8308085a18cba0c20216ef0700183771b141b405adb60da02d6da35883500a9b10d360d402a6b306a0153b583f00f9b68d67ac8d17980c73978c6f970c6b8e0c238d8c1f8d0c1b840bab838ba7830ba35f0aabdac1f0078f007001fc0e206c03081700b005002780c2c00e004001fc0c205c02c014009f9e0c905782801220880086a033815c054008803fb01b80cd0618230099b80d006181337016a0a004e8264119b80d006103041440a004e82440214008003041780b8058028010003c01a80640237c07e02000fe07d03a016c0ab820bc05c02c014008103e81c7e01e00eb07483200d14008003041780b8058028010003c01c0064023820bf04800d805c0109a02d012a07401e00e006a02400cde02e016a0a404a01f40f2075b805802a414808703c81c40d3c20c304e82500a8018c8054829c090037013d2019006802c01540a004900880176016e0a9050026411008700c5501a807d03a01600aa04d0248053e01e008003c81d00e206c03401600a003801867032018e0c2053821809e049fc06601f40f206c02a814009a0440208033401520a004e8264122010be03f00fa079036015409a041f006601f40dbb80d806a830c128054e805c02a411a0880147203301900c5061021009a049,0x1164110010b41082104310040fdf0f860f540f080ec90e970e650e330e0e0ddc0db70d850d530d2e0d090cf10cd90cc10ca90c910c790c610c490c310c190c010be90bc40b3a0ac90a730a2a09e109b2096908f9086107fd079a075106b9067005ff059c053904f004a7043603d3036202cb026801de0188012400f500ac00630000) else (0x310148094046022010b700b705802a414808804380a2000ff07883b01ce0b005481c35016809c04a8240108010f004c825c0e003700beb83241700b70500264110018c105e02e01600a003f80fc05f0007f83041780b70580280133d302b81576603701af8033815c09704781c2c20f805a02000f207402c00fc07803801b80d40496e0b005782a414809904400a3fc1b00d7069031812c056fb81e40afe00d405a027012a0840387c02d810007903b01d00b003e01c00dc04c016f807002000f207403081700b0057028013c070037f805a02000f2074034016007803801a8090029f60ae0558288115fc0f807b83c81cc0b603f81e7f41f60e6072036c1840a2fd07d83981c80c2059828813c09c049022ba01ae0d006783241320880246b834019e0c90620264110048ec06282f01600aa042d1024010c0840085501a807402e01600aa009002fa83cc1bc0d806b831812c0568003f41de0ec07303901b80c205e02880f9fa0f506a01e40ea0548003f41f40ec06a82f00f90007e83d01d80e006a033017809c03e0172000fd07a03b01c00dd06a033017809c03e0173fc1fa0f106a82f013c09c04902280f9fe0fd07a03c417809e04e024811407cc105e02dc16a0af0500103e01a80590248066680b403a00f0070035011fc02a00e2069024c001f20e807083541700b503c5301a80cc05401f40d80490140046680b403e81540700350120066f607203501980c80420115140e406a03301900840229c81c80d406603201080457d07901e80ec07403981480657107301d80dc068033811804d7d05d01e807c03c01d80c80557f05d01e807c03c01d80c80557105d01e807c03c01d80c80553503600f006002a0120032f206c01e00c00540240065840d803c01800a804800cb082780bc03e010007c02c00ebe82700b803c010007402800cbc82700b803c010007402800c88821808c02600b0038010007a4821808c02600b0038010007b0821808c02600b0038010007b8821808c02600b003801000788821008802400a0030010005a4821008802400a00300100059a821008802400a0030010005,0x182e17e51782171e16c8167f161c15b915551532150f14c6142113be1368134512ef125811b4111d10e1107e10280f9e0f3b0ed80e8f0e530def0d8c0d010cb80c610bd60b3e0ac10a4409ee09b2095b091f08bb084a07e6078f073806e1067d061905b5055104ed0496043f03e80384032002bc025801f40190012c00c800640000)))) else (if page < 27 then (if page < 26 then (0x2c014e0a004882301100870086c03541820b50500264110018d906a83141780b805a826410a034f407983601ae0d506202500a9fc0f804001fc0f207603a01b80bc05801f00e30816808a0430210069e20c905002441100850086702b813c08f045021810804fd505202641180880428117541920b5048822010baa0bc05c02d41640a401a5c02d416409403e81e40eb7807c02000fa07903401840aa038c2059822810c084e006602000d806102e016009e04d0220080019f80f804001f40f207403601a00b805801e00e2fa0f804001e40e806802c00e2000fd076035419a0bc05a81f2000ff06d03041780b004e026412408a0207f83681820bf04e0248115b40c105f82bc13809204566832416a0990440217f41d80b505802a8118085ff07603ac19e0cd055027813809204574035c1a00c904c822010e048b0038010006102e016009e020d005e82801220880086c030416a0a004c822010a018fd07c82d413208501a5d02be828813c09c0117c83c81e20ea0748308145880b504c8244110085d7067829812c091044021e000fd076036c1aa0bc05a81f3b01780b505802a8122085e806b03081700b0049022811005601b00a3601840b805102641140880430210031b00b804c824c110018d5064829013208c04402171e04f017eb832417009904a022010e018ff07e83d41e20ef06102d414407ce006702b813c08f04502180c14c06601700a004d02200c7e01c008003c81d00d006102a814009a0380107f83f41e20d006102d41600a204f027012408a03e01c3f81f00e606f03601ae0c605b02580ec056db06c035c1aa0cf06302580adfa0db06c035c1aa0c404a0153701b60d806b835418809402a7d036817c0bc05902a813c09c049022bb01b40bc05802bc14809e04e024811808ac605b82a413208e044021ec00e004001e40c2057028013c0416007002000f206102a814009a020fd078830416a0b005002640819e0c906102c01440a004902441140880085d22be828813c09c0110078039740b605a02cc14409201b80d7fc1f20f707503901840a2bf03f810007f03b017809e037017eb82e014009904a0220031ac0b604f025c1200860087203501980c806283080aa04d,0x194618e31880181017ad171616cd1677161415be1575151f14c91458141c138512ee128a1226119b114510ef10a610500fd30f700f0c0ec30e600e170dcb0d750d2c0cd60c720c1c0b920b150acc0a760a5309f00980091d08c6082f077e06f40691062e05cb054e04c4046e03fd038c0329029f023901d60180010f00b900630000) else (0x3601840b8053828814009904b0248114018aa811004802280a004f018008002200a0044802000a004101f00f0070030010004401c008b805802a414808f04380a28008002080f006e03501800bc04140040010407c03c01b80d4060020f205b02d01660a204900dc06b0007e83e81d80e006602ec0f8061aa808a0050018009f20f207503a41840a9051554054829c11402f013802bc81e20ea07483081520a29a02d00f607301e00e006e0350127782d814e0a2047821804d6007002000fa06102b81540a004fbc03e010007903b01a00b0035ee06f033c19a0c6047013af80fc04001f40d806102a80d6e00f003e81c40d006102800c3fc1fa0c105e02e015e040d806282e014009904280637019e0cd06202ac0997007802000e206e03401438181c80d40660327c03801a80c805c028013209404401600310007e83d01d80db05e01f2e915fc14409e04e008b3015fc1740a204f02700450006082f01700b004c8184042011d5066830417809d04cc40120050010004401c008b003800fa06102f01600a0020de06c035c1a4096027812408ff20dc06a831016a09902a7782fc1560a20457f03dc0fc07903bf982f81700b7053025806d380700240060021f80e006e835019e0cd06582700b97e0bc05c02dc16a0a70520250069820a104c8180021e00b8058029814808803800a2fc1700b705982801320940440063fc1e20c105e02e016e0b00205c02801320930440063f81f40e006e036c1ac0d2067032813c05e02d5f01f20f505a82000fa06c02e00f25c0ae03f81dc0be03e01800bc04c00efc07c03901a80bc05c02d413208503a00d3e41820b805a02c014008003e81d00d805c02000f00700350120053f016808003e81d00d805c01e00e006a02400a78833414009104400438a0c9042de81fe09e04e024811407e03d81c80d405a01d7903c41da0e6061028bd01e60d806a831016609402a7903c41de0e6072033c1840a2d806803081700b005102801320920488228030010f107781fc0dfba0d506682e813c09c049022ba01700b0048022010a0280087883a01ae0cf0648264110048ff07e83041780b70580280133fe0fd06082bc140040,0x18d6184c17bf172816d2166115f0158d151c14dd1487142e13d81367131112a0123c11e61182111e10c8107210290fd20f930f090eb20e660e0d0d9c0d530cfc0c980c350bdf0ba30b670b110ad50a6509f509b9095608e60883083a07a3073206b4062a055204bb0472044f03b7036e030b02a8020401d50172010f00ac00490000)) else (if page < 28 then (0x11004801840920410180044018008f007481e40e0069fc07c02000fa07a03c81d80e806c02c00f0071ea0ea07303541840b505165e2d3828807402200f70307801c2e00f004001fc0e2068030813e680b403a015407803801a8017e81dc0eb06502f6000e106e036019e0a00307c03c010007903b01c40d806802c01400700308003fc1820bc05782640817c04001f40f4079036017006bfa0f106082e01320610108047fc1fa0c105b82801320408003c41dc0ec06482c00e10007f83f41ba0d506082f016009c04c8248114040b0038010007d03c81840bc0550286b83541700b70500264128018fd07883041700b004c8184042011d706a82e016a0a004c82580317103600f006a030015004400be80dc06c03541840b8051028013209404902280a8018ff06082d41600a004c81038181e40e407103501a7041780b705802bc1400990207e837419a0ba04f02481150007f830416e0a004c81025c0ae03f81c4076030017809aa00b403a0140078039fa0f807003201780b805a82801320880428160068018fd07c83041600a004c8102b813c08f045022410c01100757f05400a33c19a0b00500244110087be03f015008003a01b00b803c0147883a41500690146783081600a2050024812208f0450220021ec0b805b82c813e09904780db401600a0048822010a010d706483081700b705102801320920450063d81bc0d806b83081700a2050026412c09204501580311004801400920300178044018007c105f82a007e02880030417c0b80500102f80fc04001f40f206c02e00d7f41f20f4076037018207ca403200d006102b8140092008003d7f05a00d3f01f008003e81e40ec07403601a00b805801e44012005002480c0040011002cb82200ae048014007c03001780980400110077002400fa07903081600a004d0180080022008aa814806402280d0058028013c09a04900880280117906402400d005f02c014009e0490180044018008b003800fa07903081600a004d0107302d815c0a7051021806e02f8882100880350120064018008002c001e20ec070833c15e070f807802000f207403881b80d806802c00e0061f20c906102f41700a90510248114028ff07c83041700b0050027c081550220090045014006002f0100044014008be03f010007d03a01b00b603c,0x1a5919e819ac191518bf1873184e17ea1786174a16f3165c160515a1153e14e8149113ec137b131812a8124511e1113010da108e102b0fd50f7e0f1a0ed10e200dca0d670d420cec0c7b0c3f0bb50b520afc0a7209c10950091408ca08660810079f077a06e3067f05e7055004a904040393033002bf026801d1015400f100640000) else (if page < 29 then (0x11004801c409a0200088023601700a004c825010e018fe07c828410e07e8003f41f20ec07303701960bc04381f33012006c02e014009a044018008002200c00478837019e0cd06503100997007802000e206c028013c05f3405a01d007803701a8090029fa0fb07c83a415209e04e021fc01d80e006e03341900c404802300a004caa809004502100a004902200c004802000a004401800a002fc032010007903a01a00b00500248110070008e106f833c17409c049022bb51c0e2005001800bc040011006002000fc00cc04001fc0fa0610278134088020006578280132091046021c0210007c83d01b00d705b82640f1fe0f906c035c19e0c604b015bac19e0cd064823010a04c8003f41f20ec05f82f016a09e04e024811407ca403200d00580280124088007d006682c01400910438042000f907b03601aa0c105a81e3c01b00b8050025811007000c554045006402200a004d801c0080030816c0b00500106602d3836c14403a011007bc01d00b805b82c01100700146a82e014009904b0220031b00c104c825812808800c7e83701a00cd06202300990007f83f41f20e606e03081780a203e6203081520a204c825012408c045021620090030813406002000880237715fc1840a2021008aaa04401e009004781c006002000600228007f03e81040700370180082e015e0a9052022010e028f606f03601ae0cf04c821c0ad4806401a00aa0500248118011f20c906102bc1520a204c8248114028ff07d83d41cc0e4061028813c09c049022bb01b80d0066831014a04cff07d03b01d60db06782abf41e40ed0730308145fa0f507903b41cc0c205152019007903401540a00490088017b817c0bd057823805d760b805b82d414809401a5e01f008003f81e40e806802b8156aa044012008a0278124060020008802aaa02280920110050026000fd07d03e41cc0dc06102f014407ca083f016808003e81d00b803c01c00d4029e00ce064031c14e0860387403081700a905102801240910450220050010f0054829c0fe07002080fe2009002681240600200088023f019807d03c81b00aa050026812408200cf605f02e016e0a904c821c06df008003e81e80f207603601700b003801af802a414e07001b809f5c1a00cf06483101840a204c8248114048,0x1a0919b2195c192018a2180b17b5175116ed168a1600153f14a81452143a13c9133f12e91285122211cc113410d0107a10160fb30f670f030eaa0e470df10d9b0d450cc70c4a0be60b9a0b1a0ab60a6009fd0999091c0892083c07e6079d074706d6068d063705c6054604fa047c03f1039b030402ae024a01c0015d00d3008a0000) else (0x1e40bf05b02cc1440920195501a807d03c81600aa04d0248053541780b805a82140ea03488026412005902800c00320110066b83541700b705a8264110018f807802000fa07903881a00b005502800e0061f00f004001fc0fa07903881a00ae05501800be900c803401600aa04d0248044011fe0e106082d41600af0500267f41d80cf066831011806102e8133d81bc0d7069033c12c056023dc415c090037014007c030017804401c008b803c00fe07903881b00d0030017ed030417e0b704e0248115c009004001e40c2057028013c06002f01000440199009003c81a00ae050027812406002f0088030011fe0f1070836019e0a00305c01e008003881a009a030008f0303f81f40f60660327c83241700a90530220051d20cc064031418408902681273c1920b70578264110087a304b80dc02f7105701b807c03001780a804d820bc05c02c014008103e81e7e41aa0bc05a8290132034da06082e8142099049022a000f9074035416a09903c7e83740c205dfd06a82d415209901a5001fa0f905e02e01600a004001040780380180083841aa0b805a828013208800c5e01f007d03c81a00c205801c00d6f80fc04001f40f206102680d66a0d403e81d00b00550268124029b00d505f82f01700b705a829014009901a00636017e0b805b82cc14009904a0063c817e0b3051025c124032ce05f829c11e08a043003a900c803401840aa04d0248023d81bc0d806b831816e09902b7483501900c506102100aa049f605f02dc16a0a604b00dae00f004001c40d006102680c26a08002080f80780380180083341920b00500244110010fd07c83d01b80cd06081f2bf83e010a078afe0e004281823410a04c0037c838418209904a0220031c00bc05c02c814809403000d3200d0058028012408802400a0030010005f807802d010007903a01c40d005802800e006a0300120053e016807d03c81c40d005801c00d4048014aa808a0248064014009be03f00fa071030815406bfa0f907403601820b503c7c83541780b805a8214069820b705a82c013e09902070835c1840b805a82881400990490228110018ddc5a706102880b404201d008803d70074832415208003881b00a0030cd06483081520a204a0248114085,0x1989193318c2186c17fb17981701166a15f91596152614c3143813c7137112cd122911d3116f112310cd106a10140fe50f810f1e0ec80e720e1b0dec0da30cfe0c9b0c2a0bc60b550abe0a4e09f809a2093e08db0878082207be075a070406ae067c064a061b05c5056204d8041a0390034402ed0297024101eb015400e100700000))))) else (if page < 35 then (if page < 32 then (if page < 31 then (0xd405701680a804201d007002200f0026501a80b404e025810807401e00e002af814c07e03841ba0d805c02d413208a04302101000790360124082011c905a82a01320880428130051710480140092030010004400bb00b80500264126018fe04902280fc0490088026bf024811404900880280134107802000e206e0340142980cc03e81c40aa050026803000b5fc1fc07ef207503a41920c2054828be01780b805a829012604101cfc02f01700a304a01040733208902400a2be154c1255f8aaa092bd816807401e00e002aa605a01d007803800aa5816807401e00e002a8e05a01d007803800aa2816807401e00e002a7e05a01d007803800a9c816807401e00e002b901a80cc06402d010807402200f00700156808403a011007803800a0030012a80d405a01d00b805602200f0070015c80d4066032010804400a003001272042011002800c00487810804400a0030012c0155412409000857e2a98248120010fe07d03d81980c8042011007803800aa903480e405a02b014c0851404a015006801800a8012640b203900e806c0330116a833416a0990440216bf833009997c1b40d406101680a8042bf03f810007f03e81d40dc05e02e80df8181fc0fa07503881bc06bf20d705c02dc1400990440062000f907a03a01920c104c81e3fc1f20c105c02bc140040c105e02e01600af053828011e040ff07c83a01ae0c906082640f1f20d505a828013208800c7883a41820bc05c02c01400910460220080010fd078830417c0b004c81035c1aa0b805b82801320940447f83c419e0cd06082c00e17c06a830416a09904282000fa07903081340837c0bc03f01f008003f81f40f2074034017c0b8058ff07883041780b8058010007ffe0f106082dc16a0b00506a833416a0a90440217fc1820bc05c02c0140040ff07e83041780b805b82c0081fe0fd06082f81780b80580103fc1fa0f4076030413c09c04902280f90007e83e41ec0e806082d40f19009003401600aa04d02480c00400110046f836817e0ba04e02481150007f83e41e20e806c03081700b505802880f0070,0x17dc175f16e215fc1599153514ec1496143d13e61375135012fa12971241121211ed11c8117e113410ea10a01056100c0fc20f390eca0e4d0dde0d940d4a0d0b0ccc0c500bf90ba20b4b0b020add0a840a0609ad094a08e60890082007bd076706d0067a061705c105290484042103cb0382032c02c9026601e9018500fb00a50000) else (0x3c015c09004001c40d005002780bc04c020008d30198084036014009c04400a0030013901a80cc06403141840550247f837c0c205faa80c8048022810c06802c014009204401800bc0400110055841e009004402000e2068028012008403001780a004402000c0044014004f006401840a2011fd07883801a80cd0640288124090045021810808003081600a004e0180080022008e004802000c205502681240820110047e038012008604202000f206102a81240820110047e83c41c00d406803201860a2049024010c08404001840b00500180080022008ec05e02c014808bb003f41c00d40680320144092043021010006102c0140041dc0d006180bc02200fb083c012008003881a00a00300100044011fa0f0076038019a0c806202e813c09204802301140500266602481140840260013e01e008003e81e40ec07103401600aa050018440120088028012008403001400880400180088038014006f007002000f207103401840ae04f0178080023e20c905a82a4132028f606102e016e096049022810c08401b6a03200f206102cfc035016c06102c80dbf607f03eff837c1ae0ba050827010bc00a905382100c0036fc04302100f9b80d4068032014409204302100996c08604200db8010c08403078032010007103401600aa04d0248044011a80860420153581900c7061029c10c057024fd03b81d80eb06782a80d404bfd05e02e016a09904281e40ea055a703ac1c00cd06581c40c005702800bc01df00f007303901900b8054829811007903880a25c0ae05580f806002f013003be81dc0eb06e034019e0cd02657f045fc03a415207803881a62009002800c0040011005f8024010007103401340400110047703ac1bc0d0067833418c04eafe0f006102880e1e20b505482641100690147e83cc1700b705a8290129e009004001c40d804f01800bc0400110067e03500fa07903a01600aa04d0248104029d00d80618220091f00f005482641120690147c02a413208903c780218108070fc06601f40f20550268124082011fa07203501980c805d02d015408403a0110078015fe0f607983b81bc0be04f027012408a03f7f03f01f60f206d02e80fe07dfe07c03c41a00cf065032011c08003f81e40e806802f015c0a004901f0023f019007d03c81a00aa04d0248104022008f507883bc1cc0d5067830816a0a2de06c035c18609602b66829012808c044021408b7807c02000fe07903a01a00ae049,0x1bea1b531ad61a731a44198318901854174816cb1627152814ec142d13e41359129b125211bb10fc1065101c0f9f0f630f1a0ef70ea10e580e290db90d8a0d5b0cd10ca20c3f0bdc0b6c0ae10a4a09e60983096b092208cb085b07f807b90763070d068305f905bd0567052b04fc048c03e9035f02fc020a0180011000c700710000)) else (if page < 33 then (0x5502000fd07d03b01c20d405e01e40aa04d0248052000fd078838416a09904a824011a08a04482100c000cbc05a82a413209403c81d40ab0007e83c41c20d806682800c15fc1a80ba051027010a05400e57f05b0288138036f106f033c19a0c3047013ab810c0840175540a4824011404f02480c004001100555407302d815c0a9053822810c036aa80e605b02b81520a7051022810c02f0056603200fa06802c015409a0490088022aa032012008a04301a00b004d0248110060020008802b841700b5054826412c0880428062000ec070836c1a00cd04c82300c004ce105e02e016e0b5054829c13208804280d0031f80f1070834410c08403c8154092041008fe035019008b04302100f20680268124082011ec068033418608c02667021810802f008803e5c0f107782b80fe04101800bc054026fd07883841940c404302100990007083781b80d004c8183f41e20ea07483081700b705a82a41480a204a6402a414e08402400daa4132089011f802b8120080038814009e02f01300800231006a027812008503881500a004d02100bc040011cf06482dc14c099049022810e00fe106b82e016e0a004c82500319c086042013b601700a7050026411008700c6ee2d3830814405a021010407e02f0116702e813c09c0428138092011004f8032015c09004281c00d005802a8134092030008fb82dc0f2077c804801e40d005502801240600200088016f80fc03e81e40b80550208097e010c08403c7f021810807ec804f027010a048017804401ffe0fb07c03d41cc0e406a0308144074be83c010007d03881a00a0030d805c028013209304478834419a0a802700a22009002800c0040011006001f3010c0840267883801aa0d0061824010007d03c81840b00500180080022008e006a833818609904a024011408604202000fa07903081600a80500178080022008f107682e016a0a40430210098034b083e010007903b01a00b0035e006601f40f206102801340920440100047e01c00c804302000fa07903a01a00c2057028012404c020007002000faa0c805c02dc16a09904401e40c20590246603200c2051008fa83801aa0b504001f40f206102c014009a03c0105801c00d5068030c10007d03c81840b0050010554078024011408003881a009a02000c80440155c09e048023c1140860178046bf835017409c04281680a801cfc07c03901a80bc05c02d415209904281e4069f808503e010800d4c075833c1980cb03601700a004d0067c03801a80c805c02641280880308160042011,0x1ceb1c461b941b311acd1a671a2819d219a3192318b0182317a616f216821604156d14e3144c140313ba133c12d9128211eb11a2117310e910440fd40f710f420edf0e5f0def0d4b0d1c0c920c2e0bff0bd00b6d0af00a8c0a4309fa09960967089c0790072006bc0632054d04c3048703e3034b02b1024e01e80151011500970000) else (if page < 34 then (0x1c00cc04001f40c20550268124040011f907a03c41b00b805b82a00c205902480a2aa038019a0c805a826411408804001f40d006102a812404001100558412005002480c0040011002d801c00dd06a833410006102c0140041a80a80308164092028b083200d006102b8140092008003f0032010006803081700aa049010004400be00e004081f4083e00e006a030815c0a2049024011408003e81c00c20490180080023f80f9070035416a0a404c822010a07d030815008b4c08803c019809204802280fa06c030814009204401800bc040011f906a02dc13209404401840b2054024eee2be830814409c03e81740b405502100e804401eb6051027012408a04300d8014006f907883a01c00b805a82c01480a204c824010c08404001f009203001780800220088003e41ec0e806a82e016a099d604302100fe06102ffa03601780b805a82901440940450218108054880240116084028012406002f0100047f81e00e0061028812409004502000e2068030012405e020008d48264124089005d3019808604201f40d805502480478419a0b504e8267e41e20b50548264110028aa4086042640218108048f406102f01700b505202881140860427e83541700b504280d3801980a803e81e40920440140080023c00c804802000d006102e01600a00490100044010007fc07c03a41a80bc05c02d413208503a00d3c41da0d406403141500288003e01e20ec0708320150090038015409a04902080a00220078804001e20ec07082a01200700268124060028008801e000f807883b01a00c806282c01500700344001fa0ec07083601a00bc05d027813209204502140f80608003f01f00f106a03401920bc05c02d416009904281d00e0034f207883bc1c80c2054028805c028e006a02000e806102e01600aa050018008002200e002fe03800fa07903881840aa041008df41c008003081700b005001070035012008003a01840b805802a814006002000880173012006c02e014009a049018008002200c0040016000fd07883901b80d006102f01600a203e01c33015009003e81540920300140080023ec07e03b81c80d4066032015808403601157024010007103601a009e0300178098040011fc07c03d41c80d405b82d414c09904b01d006daa0b805b828013209404302100ac018f807303581840b805482981320960490228112036e006402000f2068030815c09e0490100044011ac086042015a000f107603841b80d006582c013208604201440920118003f41e20e106a82e016a0a904c8218109e80d805982501140860420153801aa0b805b826412808803c8164093c20d806a82f01700b705a829013c094045021810805401a7c02a414e08403c00da000fd076035416a0a904c82581100558003f01e20e807082c010c08403c81c00aa0490208046f00f807b82dc10007903a01a00b1fa0f1070035019a0c805b82a4144099049022811208003c81840b005001800bc040011e0069031816e099048022810c08404001e40c205802a814009e0300178080022008,0x22a9222c21a220c720631fe51f9c1f2b1ea11e651d8d1ce91c101b931aec1a7c1970190c18c3182c17ae16e316a7163615fa15a4157f155014d3148a140d135c12d2127c11b010fe10730fb40ee80e780dc70d570cf30c420b9e0b060a8909ff096808d1085407b0071906ea063805ad054a04cd040f03c6034802960225010c0000) else (0x3c01c00d8066832418c0b8054824011008704201a40a004801478037819209904381e40ee07001bff83f41e20c905781c37c1a60b604f025c12408600b4001f20f106c02e016a0a804c82140f803701444012007f03e81ec0d40660320140084030011008002200a004001c009e20e106a82a010a05102480a0023c20d805c026412c0940208084023e20e106a82d415007c01455016a09904a81f40e805802a81340934d08003e41d00d805c02d410007d03c01b00b803ca803f81f40f602800f0073e41e20e807083301900b805a826412008604201e009204100880233813c090047821809e011ff077036817c0b0057829013c09c049023805ddc0de06802a4144099049022409dfc0fa07b03501980c8042011007002200f005001218108043fe07d03d8154092047022808803c01c0055a7061028812408604201fc0fa07b021008803d4806401a00b00500248110032011aa80c804802280d0055028013c0920300100044014008003e3706d030817407f03e81ec085fc0fa07b021008803c01c00500180093605b01fc0f606f02080e006e02600b5701fc0fa07b03501980c802e0050018009f20cc05a82a413208604201f40f20550248104023c80d4066032016a0a404c82301100850268127841700b5054826411008501b805c00ffa0f107703a01c20b00385e419009003401600a004901000440100078003f41f40f807603841a80bc04001f00f2076034015409a04900a7882c015e0aa047021810804101f80dff41e20e106a82e016a0a904c8227e01900b5054826412808604202000f206802a81340920380088023e01e20e106a03201700b505802901320900430210100079034013409203801b80c00300110044d81dc0d605b02c015e0aa04b82480f205702080dc04dc80d4066032018a0c2024ea033019009004302100d005802480c00400110045e01f00bc05a82a413209404001e40d005502480e2000ff07883901bc0d706102bc14409e04e024811407e02080fc06f7c0a603841b00b805a82a414409904902281120790360150092041008cd816c07f03c810406e02600b4b82200ae04801c80d4066032014008403e01800bc04c0220100044014004fd07883a41c20cd05a82a414408503e7e02180f80068003c41d20e1066832016a0a904281f0091f00f004001f40f207103401600aa05001b80c32010c06802a813c09202600b0044010007f807802000fe07903a01c40d806801c00dc06002fbe03c41c20cd061821810007d03a01c40aa03cd602d015808403a00f007000c004cd05a82b8152088043015005dc20d904c81580a9c20d505c02d414009904b0222e00f004001c40d804f0178047141700a004c82140b2055024df81fc08003f81e80f205e01f00dfe01e008003f81e40e206802c014009e03801bee030c16a09903c8164093f00f004001fc0f207103401600a003801b80bf841b00c805c02d414e0990440120082021008fc03c01d20e6066832018a08503457f07e030814407c,0x2226215b20eb20a2203f1fa71ec11e511de11d8b1d0d1c681c121b3a1ae41a4d19dd193a1918188f17f5178416c3165d15e1156314d91435139e132112cb1240116710ea107a0fa20e6f0dbd0d670cc30c1e0b450a5f09fb0908088b085c07d1073a06b0060c0574050404a104650402039e033b02ca023301dd014600af003f0000)))) else (if page < 37 then (if page < 36 then (0x6b030816c0a204f027012e092045021806d9c0cc0308144093840b60510278138092045021806c006f806a82e016e0b504c82200f006102c81278019008003401840aa04d0248110040007b804c825812809104401840820218003f41f40f4076036c1aa0bcfd07c03c41d20e006a03201700b50578280132091044021810808003e01a00c205002480e006e0180087882e01520a4050024411008403081440920280087602f01600af053829011e08cf0061028813809204501c00b403a0110078039e00ae02080c6c20c803401600a0049022001ff41f00f107003501900b705a82b81520a004c824411008604202000f807903081340920410140060021ec0d706182580fe06102fdc02d415e0a9044021006c028fd06a82e016a0b20520252c00e005a82a412008804282000fa0790280124040010a4032011006802c014009204402100a00440180080028009cc0c805b02b81520a70510218091f20c805b826412808803081640aa048cc058028814009104401c40c20510087f03c015c09004001c40c205702800dc0600260084b815c07102780c005e02a013003bfc1ec0d7067832413209602b4b815c07103580f806002f0137c03c41c20d4066030c16a0a904c824411e08d045021010007d0388124082028fc07c03c81c80d405c02d413208d04001f40f206802a8134092041fd07c03c41d80e1067830c1780b705a82b81520a704c824812208f045021810808003801a00c005802a8104061f00f107603981c20cc064030c1780b5054829c14409c04c824411e08a043021010007c03801a009204100673030c16c0ae054829c144086b005002441160880087e03e010007d03c81b00d005c02c00d4033a00c805c02a41480a004882200900280086c03401700a9052028814009204882281100480140042e014609901400434014008b0440042000f107083601ae0cf0500183e01e20e106402d415009904301f00e004d02481040500118003fc1c20dc06c02d814009904b824810c06000b4401e20e10610288132092045021409a0490180080022008a603300fa055028013409200caa80b504c8244114088026812408a00afd07c83d01e20d806482e00f1f00e003e81e40d006102a81400920370105841f008003c81d00d005801bfc82f01700b5052028813208a04302100a9f20f0074038019a0c9053826412409004502201080500247c83c015209903081440237807c03a01c00cf066826411008003e818009003801bdc01e008003e81c40d00610180047f81e00ae04001fc0e206102b814006e030017809bc01c008003f81c40d006102e01600a004fbc03f41f00b805a826410a08003c81a00c205501bde01f008003c81d00d005801bf0033010006c03081700b0050026811004000cd506482e016a0a004c82200314808803200d005802801240600200088030010007fd07c03b01900b505802a810a07803401840aa0490180080023cc0b6057029c14408601b801e2c1080060025c025c0f005702000e204f01f00c005e011ff06a033418c08e03881bc0c205f02a013805f7807c02000f207302c0154070037,0x237f22f522b9223c21b2212820b820541f071e631e001d691d3a1cd61b891b331ad01a7a19c819091899181c179f16fb168a162715c314c413ec1285112b10c8107f0ff50f6b0eba0e7e0e420dde0d200c7b0bbc0b580ad80a7509eb098708fd083f07e9073706c60622059804f3048f03f8039502f0022501c20193010800710000) else (0xf606c034818c09604302100ad7c0a403f019008003f81f40e806802e01600aa050024808803c01c0050023c817e0b30538248065f00e0064030416a0a004c825011005802a810406bfe0fd07a03b01820b5054828013809204501f2d814409c04902281080360027902fc16c0b50598288124035f007002000fa07103401840b005502800c0041f20e906082f01700b005002641280880308084023e40c105f82d81660a204c8248082019f406082f01700b5054826412804100cf703401520a204c824811207f030817c09df20e006082e016a0a9050025012008003e81b00c205502801240600200088023c817e0b30538288124032aa808a0430210015d20a903881a78416a0a804c82040f20710147082d415009903c81640aa028aa811004802280a004902380c0040011005554070033012008a04001b00c205c02c014009a03001000440155501c00cc04802280fa07903601840b005002680c0040011005554070033016a09904502200f207103081600aa04d0100044015fe0fd07603701820bc04f027012408a03e5241e009004001c40d0050010004401148088032012006802c01400920300088030010007ff07e83b01b80c105e02e01600a004e024811407cff07e83ec1820bf04e0248115e00c804001c40d00580268124022005aa80e006602d413208a04401e40e206102e01600aa050026808002200aaa80d605c02d816a0a004f026412408a044015c06e0180050013c01c009004001c40d006102e01600a00200088022f808003e81e80e806c02e00eed41500a404c81f40f20750147c82d41500a004c81840ba04d0147c83301900c205e02e016a099048822010a04d02480d2000da06082f01700af050027012408aeb06682f01600af0520233e419a0b5054028013209104282000fa0610280124050011e006402d41600a8050026410007d030815c0aa0500248110050011003fe83ec1f20c105b02d41480a204c824810bf20cd06082d415007c0308174051c00cd05a82a013209004402000fa05c028012406002801052019a0c8052025011808804281600a004902300230016a09901455405a826412208a04401540920450054001fa0f407602f00c205d026d54048823c11404f007802ac00e004001840b605802a814009ffa0ec068033c19a0ba04f027012408c0450133c419e0c205102801240910450220021c00cc03e81e40c204d024808000bf00e407082d41520990488230050010b505482641200850408104050010f1070828012208e0440043e80fc07b03901a80b403a00f007001571070032013208804001f40d006102a814009204402100a00440100050013c01840a204e024811407f03e81ec0e006102f8168039f20f007483801a80cc05c02a41480a004c824411008704001f00c204901800a00300108003f41e80e006a03301780a004e024411c08803e01840214e06701b80c2057028013c09200ef007003501900c2051024811408604001f40e006803081400920440107c038010007f03c81d00d006102e01600ae0550107c033010007d03c81a00b0055028013409203700670032010007d03401840aa0500248110040007,0x23f8239522a2225921b5211e20bb20581fc11f1d1ea01e231d991c9a1c441c051bd61b731b101a8319b518e71819178f1711166c15c8156514e814001332128e122a11c7115710a610280fd20f140e2f0da50d350c770bd20ba30b230abf0a6609f5095e08e1087107f40784072e06b105be050d03f4033502c401df013b00970000)) else (if page < 38 then (0xe004802000f206102a814009a030010004400f4007c03c01c007002080f006e02f008fc035010007903401700b005502200dc06a014cc06402400d806802e014009a049022008002200c004001ef80e106e835410007d03a01b00790007c83d01e60d806b82e00f1fc0fb07903a81b40c105d02d4082035d605b025c117cc0e106c030417e0b6054829c13c094049022810c08402a7083601820b504c822811008602a0063f01f00e405e02e016a0a9053826410a07902a809c0330007903041780b805982c014e0a004c8248082019ea05f82b81560a204573030416a0a9053828012408a04302100fc07cf206082fc1660a704c8248082019cc045021c0aa049022fc032016a0a904c825811006102c81526e0f804001e40ec07403400e26c0fd06a82e016c0b505482640f207601b809802d6041840a204f0270084022aa8171064024011406802a814009203001000440155fc1a80c20510278138054db66602ea15fc1b40a204f0270045e009004402000e2068030814009a04802100a004402000c0044014004e005c02d414009904501e40c005902adc028013209604401e40b2055e605b02b81520a7051024010c010ff07e83981860c105a82a414e0a2050021bf01c009004001c40c2055028012406a02000870033012008003081540a00490188080021e00e006603201600af05002441100850280043c01980c8061826411008003881a00c205802a814009204201800a00420109702b80fe07101b80c005e0260076602bf83fc1f20c105e02c01440a004e0264045980afe0ff06082fc14409e04e008b341600a004882381100108802400a00470180044018008003eee31b822f5918dc1840ba02100eaf20e004001840b80580280083f41b00d505e02e016a0a405102501140860420153fc1f00ec07303801840c105c02d41520a2045021810808003e01a00c205802a8140041fe0c105a82c01320610108047fc1fa0ec06d83341820bc04f027012408a03e7f836c19e0cd064831811c04efe07c03c01cc0d406483181820bc05c02d81600ae050026412c08003881840a8050018009bf419a0bc05a828013a099fe07c03c01cc0d4064831816c0ae04c8258100071030817c0a8050018009a2009004681400600200088023f81e00d606a02d815c08003881840a8050018009bf81f00f005b02000fc07d03881a00b005502800c3701b00d50690334128054022f803501980ae04f024010a08003881a00a80500100047c01c0090046821410007d03881a00c20580280080023fc0f807803a81cc0d4066831816c0ae048023810007103081500a00260100046000fc073030417e0bc05c02a414e09204502180fc07c0207c830416a0a905082641140890430153e41820b805a829012607cfc07803801a80c2057028813c09c049024011408404001c40d006102c01500a004901300800232e08802b812005f02800c005e026010007c02200ef606102e01640a604b022810c08401b5e4120050018004401c00c0047e03c010007d03881a00c205502800d4061e80f206082fc1700b5054829c128092,0x2334229d221f218820ca20591ff51f781f491e8b1e0e1d5d1cb81c6f1bd81b681b1f1aa21a3e199919401899184017cd16e8166b16081598150e147713ed1356126411f3115910e61090101f0ffa0fae0f4a0ea60d8d0d2a0c930c300b0a0ab409c2095e08ba081607b30702065105520493041603c0028d01e8016b0107007d0000) else (if page < 39 then (0x1ec0ea05c02dc15c0ab0510258114036aa80e607002d815c0a90538288114086030002b8019a0b5054828413205502400a2000fd07883b01d20c205d82d41560a905101f2000fd07883b01d20dc06102f016a0a9051027813809204501f2020e006682d41520a104c81540517c07e02000fa07402e00c7e019008003e81e40d0055024811006a02000c802000fec0e606102f81700b205702a414e0a204f027012c092045021806df00d404001f40f206803081600aa04401a8066d41320870147003300fa06102a81340920410100047801980b5054026412007d02a81240500200088022000f107603801980c805802a012007903481400920288003841aa0d00668280132060f107403341600af05401c009c0288003c41d80d005802a00f206902480a2000fd078838419a0bf05e028013809204501f00c1f80e006b02a010007f03e81e80f207403081700aa0500145f01f80a804001d00b80310145e01f008003f81e40d005802080dffc1e20ec074030415e070f1074033c19a0b005781c3fc1e20c105e02bc132040f606082ec1700b705a825806de20c9061030416a0a8051027813809204502040f20610147883a01c00c105e02a013c09c049024011408003c81c00aa04901780a0040011bf04001fc0c105e02e015e08003f81e40dc05e01bf403601920c6044015408a005e806b832413208804381840a2011f1068030816a0b0054028813c09c049022810207903080a2000ff06783341920c105e02c0138099047021c09c040f807001fc0fa07903401840ae0550107c03d41c008003c81a00c20550280134070020f806a02000fa07903401840b005502200e002911040010407c03c01c00c0041e20cd060828012208e0447883041780b805002040f2061f107782b80dff00c105e02e01600a003e81e40d005802a810407c0370180083e010007903a01a00b004101f00f00700370180082020f106082400f80108003b01a80cd06082f01600a104c821c0fc07c02a0102000fd07603541780b805a829013c09c04a024811407cbc82b812005001f00c005e026010004401dfe0f106082f017003f01b80bff810e07e0027c03801780b805a829012808003e81e40d006102c014009a0370105e01f00d505e02e016a0a904a02000f2076034016006f90090034016009a0490180080022005d4066032013c09c048021c0d005802a0124060020008ea82d415209904b02200f2059024f0021c0c0004f807002000fa07903401840aa05001b8083801900710288047c016a0990147083601820b705a82a414e09904a0220033f00f004001f40f207103701a00b005501b80c3f81f00f0073032418c0b604c82580e006102ffc83801520990388144023c00b0050024411c0880388144021f009004001e40e806802c0140082019008803000faa0c105a826412008504001f40f20610280134082020008801ff81fa0fb07903a81b40b304f027012408a,0x215d20e020461fd61f3e1e721e011daa1cf91c211b8a1b5b1ade1a3a1988192418b41836179116d3166f15fe15a8155214fc149913db12dc123711d4116410a60ff40f770ee00e490de50d8f0d2c0cfd0c320b8e0b440a9209e0095508f208c307eb073906bc060b059b056c04e204a6047703ed035602bf026901f90155008a0000) else (0x4001f00f107603a41a80cd06403081820bc05c02d415e0ab054829c14409e04e026412408a043021410007c03c81d00d00580280124088011fc07c03a41a80c805e02e016a099043021410007c03c81d00d00580280124088041008c001e20e906683201840bc05a82b81560a90510278138092048022810c07c03401600a00490220080023f80c806102b8144092048022810c07c03401600a00490220080023c00cd05a82a4142099044021010007902a80a00230007883ac1c00da06683101840bc05d028813c09c048022810c08404001fc0f806102e81600aa049017808804001100500139816c0ae0538218109e20d406683201860ae051024812008604201fc0c205d02a814007c02601000478019a0b505482841320790300154051c00cd05a82a414209903e8154051f80f907a838016a09004001f40e806102a81240400110045c02a413208901400428010007883b01820b805a82a410c08404001f40f206902480a0040011007fc03c41c00cd06403041700b5054825812008604201f40f206803081540920200088022f811007883341880bc05c02d41600a4048021810808003e81d00b805002600bc0400110045f010007f03e81e40d806b02e00d6200f607602f01740b805802b81480a204f027012c092048021810805602800d8040011,0xf2f0d6c0c530b050a2d098907fa07b106b2063505c5050704be03cb02b2018b011a0000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2513 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (8175+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8175 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8175 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8175 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8175 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8175 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8175 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8175 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8175 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8175 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8175 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8175 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8175 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8175 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8175 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8175 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8175 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8175 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8175 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8175 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8175 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8175 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8175 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8175 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8175 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8175 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8175 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8175 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8175 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8175 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8175 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8175 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8175 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8175 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<8175 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<8175 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<8175 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<8175 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<8175 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val)<8175 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 17, refAt (2496+i.val)<8175 ∧ rawSeed (2496+i.val)=rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2513) : refAt i<8175 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8175, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2513) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8175, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2513
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12d902fe803fc1e860d6f08fb8485c0672079106f4834a425950155891484c4426d60fd7009080e7413ae0353058d83e8c1fce01f500df81504136e041f01f08289c219e0955044d8253c12a2095301dd80f04077a03b904f38404c206e112502fe828e426ee01e700aa80d2c06920339029182d3c1ee60c3b066d830e414ea0ca508a48161c097209c50713835a2169f00ff0809843820a4709d703a883cd410be0f5f06f4834a41ade07e7003bc01dc07ad015580df844941472094f04a88254c12aa137700f38404c0a82037b04db8089405a61195089f8055420a211fa80aac404c03ce113f0112808ec0472022f051c82554129e095104a9824a415260c4106b88148c226a09f9071e822e4138a055302ab83a7401fe0eb1009e832a4169e103d00aa80092227f000308614449620261125042e8000c01fe01e30870c3ac4210701530782440de2452131109b583f5c0242039d04eb80d4c16360fa307f3807d4136e041f01f08289c12a609e70426817f4206e034b019c8213c1bd20d2908ec440de26220fd707f3821340242083f091484dac073a09d701a982c6c1f4601f508098433c077603c101de80ee4136e041f0649808bc05a611950528407d612aa089b04a78254412a603bb01e080ef4077209e703ae834bc108e0885074f8215c038a05fd051c84ddc1ebe00ff00bb807d41ade10670817c395402a70153065443f9e2622039d01a98433c1f46095504a78254412a60121091480eec078203bd01dc83f5c136e136b04eb80f8c06820eab03bf81dc40ef6072b03c084b6401fe11f707a182fda1d57034100f2806fc1136094f04a88404c044a131501178294421fe0751079a83d7c1ade0e1708614294606a6083f0408822dc18ce07e50481840bc004903e384a7825440eba0d2f042383a7c10ae01c507af8385c20d1039d8090848a4077603c101de84c441fae09b709b58275c083e09e707e18432c204600ff00b98078c18ca101907e4817f414720fe905758274c13660a5101ae80e741946044b01f18267c1312079b05788477c0b0e052302f083164146203e5067bc35a407bd03e3891484c4413ae09e709b580f040242102307e183f5c21960173007f80ef418ca101907e4817f4083e0a5101ae8328c0896039d083d828e4136e03bb07f482bac13a60c7b0470826cc037a03b904af84384142a03e309a880f940852103101ef83f140672054b08d282ab21947034b07f7429460242136b07e1848a407821023098883f5c21960173007f80ef418ca101907e4817f4147209d704f3826dc07760fe905758274c18f609b300f180ee4083e03e1058d83e8c219e0a5104cf82614130e098903cd8422415e2052302c38178414620d688528c238413660fc907e18279c12be09a5050a8353407c6028d08f080f9414a2034b00618329a18f709e306b84319626d61229020f82cc623720c4a8090c48a4077603c101de80ee426220fd704db84dac13ae09e7051d83fa426ea137b09c78048414f6095304a88255406f6035304c082c6c1f4610cf063f8274c1106078d04468116c037a018309bb84e7415d309bf06e5429ee26d61311091483f24206610cf02a480f56074a0e8c8090c4e3c26f6137504db848a4262209d704f3828ec1fd203bb01e080ef407720fd709b58107c2722137901a980d74074a039709c583f24030603d501a580d240672044b0818837a4084e0d29063d83c6c20e21395082180f7c0026054b06a18050c1c5e0a5d00908425c18ca098b01fdc372c24a503d589bd84e442452041f09bc84e2c030609e701ce841ec26d6138f01a983f24072e035d00e284dd4136e131104eb828ec1fd203c101de83f5c07aa03df02a48152c07f6079503d78298414f6107104818008c0582068f88c980afc1f8a103907ea40fee0a960549029e8150407aa0a3b04f380d4c1f920cdd00c180e7420f6039701d280d74209a01c504db8275c1fd203bb01e080ef40772041f05988267c133a0989039781e6c15320af1075684ab40b0e103106b482ba420e20a9704e080fec07f2042907e28464c054202d3016080b2c14da0d430717808140426068f06518425a15d3018300e2828ec12061037057482ca4272e1043011281294090a022f094f8125a1663018304f380e7420f6039701ae80d4c038a09b704eb828ec1fd203c101de84e941fce0fc5015f840e41d560429083880fa61206108281eac060c13ce039d083d80d4c1f92035d00e2828ec077603c101de80ee4136e09d7020f826c407b603d501e180f1c1f8a03e904c481e6c251a0af102ca8161c152e0a1d02bf848dc1216024f045c8464c0abf02c1001140fa607860fc504d8828ec13ce0fc9066e80714136e09d707f484384274a024f02bf82cc426a603ef02af80fa407e61031082182944227e02a101058030c19ed13a7819780af2274b01c507f38464a21c309e702c68395c16ae0701052843f9e030602d3016080b2c14da0fe706a1838bc210304a50687c056c208503d581ed826c4147609e701a983f2419ba018301ce841ec06ba01c504db8275c1fd203c101de8107c20e20903087084e641312098b03cd82bc40b2a058706568410c16520b8f0840840c4272a03d50127831ea195b09b1051d812940b020a29068740f5620e2090304d883f24136e09d704f3828ec1fd212ad065680f3407aa058107e28129423261325082184c9e0026132689ccc0d4c20e2090304d88257c21060a1308e144de62722138f09ba826dc2452131104eb8279c14760fe901dd80ef40772136b020f80f84163609b109d284e640efa076f03c784ddc12be0dcb04c084de413a513a58513826c4136e09d704f3828ec1fd203bb01dc8107c06960339022584e8412a2095504c084a4426ee09d309d1c276c1b9513a184eb840c41bd20d2909ca44e6626f6139100c1826dc2452131104eb8107c07c209b1086783e8c163601c509c784dd413ce0a3b07f480eec078203bd01dc83f5c26d6139904a88255406f60f1104c0841ec18fe09d3022d84e842739) (ReplayFast.packedGroup 2 0x1f580aa80484245203c101de84c441fae09b709b58275c083e09e707e18432c20660a7b0811831940bfe10cf02a4843fc26d203a502e180f7c066e0a2b09d0405560242122901dd80f04077a03b9098883f5c136e136b04eb8107c13ce039d04a982544129e089b04aa80d4c07c20b1b07d18289c1fce01f500aa81dfc0ee2077b039581e3c0f02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4a504af80ddc1612052f09c04048626220fd7091480ef40782012100aa807d412a2094f01a983e8c219e084b044181d940f1a0ea1042d806f41ebe01e301cec385c169d) (ReplayFast.packedGroup 0 0x5560462022f04db828ec1fd20d9909c38004c002a000908218349c190a))))
def a0 : List (Nat × Nat) := [(59,0x7302d815c0a7051021805e007), (144,0x38016a0a905082640aa028), (169,0x52419805c0280134088031), (170,0x5841f00f607883801ae0cd06403041780ba05c02d41600ae054828814009904b024011008604201f40f206803081580aa05002480f806c0300178098040011), (462,0x15501980c804802280d006102e01600aa04d024808002200a), (490,0xfd07c83a01820b50508264112078), (497,0x7003301900c1050826410a07d03c81a00c0055), (500,0xfd07883801a80cd06402dc1520a204c824811408904001e40c205802800bc040011), (509,0x7f83f41d80cd06082f017409e04e024811407c), (657,0x10007883981980c105e02e014e0a204c824811408603f0130080004), (687,0xbc82400a00300100044018008), (839,0x2f00f806102e012c092045021810808003c81d00d0058), (1320,0x11006603201600a9052027813809904802140a004801b00a0040011), (1396,0x7e837419a0af055827812408a), (1432,0x2e01320900430210050010), (1447,0xcc06402400d006102e01600aa04d0248080022008), (1586,0x16a0990480210050010), (1597,0x10007e83b01c00cc05d82ac0f8061), (1617,0x1c009003c81840aa04d0248104022008), (1622,0x2000f207883a01c80cf06683081600a7), (1659,0x3c81e20ea06102e01600a90530290144028), (1671,0x19c086042017c08e00f), (1877,0x7c03801980c805802a414809e04e026412008503e81e40d006102a80a0040011), (2071,0x33019006802e01600a004d0248110062007), (2112,0x78834419a086042017c08e00f), (2113,0x5241980c804801a00b805802a814009a0490220080022008), (2194,0xfc066032012008603e01a00c205802a8124040011), (2207,0xe0064024010006803081700b00500248080022007), (2451,0x5e415c090028013c07c0300178098040011), (2508,0xfd07883801a80cd06402b81520a704c824811408904302000f206102c0140040011), (2512,0x8003c41cc0c105e02e014e09904302100fc040), (2513,0x7e837419a0bf055827812408a), (2514,0x3f41f00f1070035019a0c8051024812008604202000f207403401840aa04901b8080022008), (2515,0xbf83e010007903b01d00b0038)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93f01448078c02e600ff04f38107c266a01bf04eb82adc194e0239011d808fc0606013508d6845b400a208b9047b8353c1e4202e90146c1bcc1d89001b89b583f0c02aa102300f184c441fae10cb00b9848a413ce041f009084cd4037e115d04eb822dc0036104d01ac80d741fde0afd06e8817f420620fc90144843fc235a1069002e80194029e02fd01238093415b61373079f822b4004d001b89b583f0c02aa102300f184c441fae10cb00b9803fc245209e7020f80484266a01bf04db8275c07c20fa30867826c4051a0fc902fe828e41bca0449022783fa4155a09070076808c4046e0239011d804d416fa00090474823e41a4e00f704af8030c018e0a1508f083f141d8a12e7083880f3c1a9e09d3004180ddc00360aea8146c408c116e0fc300f1805cc037e09d7020f80a2421fe11ad095583764047602cd017e840c403cf0f1706ee4065e06160ada80aac048426221229020f8055427160d1906324055626220a3b09148279c083e012109b583f0c266a01bf07eb8432c136e09d700c1805541f9205fd06f2833740892044f0483803b40576035901ae8065c0f2a099f04ce82614130e098904c581e6c1532128d07b3841ec15e20af50361816540b0e00f707ba808dc059200f90281829b4044a1131015e837fc0dea06f700f38152c0dfe08b9026f8178407be09d30516828c4205a12f280cbc0aec02421229020f8279c262209d709b5805541f9205fd0227828ec19ba0fc306f283f5c2196018304db83fa4266a01bf00cb8152c049e03df02bf80fbc27310197815d80d7406b2012109148107c13ce131104eb84dac02aa0fc902fe81124120e12a307e1837941fae10cb00c1826dc14760fe9099a806fc051a09b104da81ebc16920a6106ff808bc058201430112804d403ce019709268464c057202bf081883d9405460395094340a3613ce09d707e4817f4089209070227828ec19ba10cb07e18060c1fd2133500df83fc412be0feb0292810c408520cd7072b83f141a9a028d09d2414961fd2095f050a83f241f861071097382ca413a610310247849320577012109148107c13ce131104eb84dac02aa0fc902fe8112425460fc306f2806fc1fae09b701f082c6c1f4610cf051380aec130a1279054c40aee136e09d701f0826c413ce0fc902fe81124089e00ed051d8337421960fc300c183fa4266a01bf04af84b94142a02bb0973829fc097102bb80df8279c23c20431021280fbc07da0cd7006180a841b9602bb02f080b4c14020a6d010582c32097309b104af83f240bfa10cb07e18060c1476107108e1810ac084603cf06e58402c134a139304fa8178420860a0108394055626220fd709b58432c1f86018304db848a413ae09e7051d83fa4083e0121099a84574051201e500aa801bc2556005d003283764089a1031025c841340a4a054b01278091c049a0a6701ef81284133e099d04cb8263c0e5e079b093183cfc17820adb05fd80c0c05ea0bfd06ee82f140402020b05e582f8420860bd7025284d4c17aa057d083882fac145213330481831cc17e213950040c236c079e00808250c41341f8601e501448457421aa095f079f827bc13e20adb0181837740416021308218129426a604a1083880054187709ab06df414960972035d082684dac2452131104eb83f0c02aa12ab08188048413ce006f05bd8107c089a006b06ec8019400ba01e5014483f5c2196018304db828ec1fd2133500df845740a4a079504cf82674132e098f04c28261c1312098b039781e6c15320f7505788498c0a560a4f06b0813340a060bc107c083f1405460bfb0214810bc08320bfd083880f3c178a09f505e58410c22a60adb018180bec1bba0e2f061cc084c1dd50525825c80d7406b2104d09b5848a4262209d707e1805542556103100908279c00de0b7b020f811341bb20065002e8351c03ca028907eb8432c030609b7051d83fa4266a01bf086a814ac232602bf07c083f1405461097021480e2c0a4a07af07ea4149626d610710481840c42452041f04f384c4413ae044d07eb8432c1f86018304db828ec1fd2133504af8285425ce052508f18274c07be022d045c815b40aee022f07f28009a0a5702cb0183849f20a4b09b704eb8279c14760fe904af827c413de0a150509840c416f6041f02268432c1f860183099a841c4272a12e7063980f3c1d12042304e98260c134a09f5082181294201604a10295814941f16109684fac240c041602650009808b40a0b0231003e412e626d6122909888275c1f8601550955840c4024209e7003782dec083e044d00358376400ca005d06a383f5c2196018304db828ec1fd2133501f082c6c1f460d2704d88289c0ada057704af82854160e05050973829fc0971050584f8827cc136e03e100f280a2413ce0fe900df8478407ca119304e980b4c060e098306ee82b6c175609f5066b8084c05ba0504825cc1d240f5a0fc300f280a242196018300df84574272a04b9020a8104c0006000701d68391422a20503056d8478c14f703030116427d6051201bf08f080fb419ae119304fa80b4c161a020b06ee412e621960fc300c1806fc20e21395048183f94082a0413001380eb41c8a022f02818478c1bb9015589b583f0c03ca0289098883f5c21960183051d848a413ce041f009084cd422ba09b7055b808bc046e030300aa8413406b2035d06a1822b409720247012684e240bfa05f9056d84dcc20620d9b016b80b640a5f117507a4412e621960fc300c18279c083e1335055b80c0c0472022f00f280a24037e09d70758804d4021613850838812e41fda05fd03948113c234e042907e2412e61f8609e705bd830dc234e0fc480aac4c441fae136b086583f0c0306122904f38107c02421335055b808c4147609b704eb80f841f4610cf04d884c5423c20fc5083883c4c079e09030818831cc02aa133704be8005403eb0fb304e940556083e10cb07e18060c13ce1335098a83f14051201bf055b80b4c057e103904eb83c4c2062133f084b80e2c269e107106398240c02a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d30844825ec23ca0c3f006584cf200a310cb0811803fc13ce041f07e184cd4037e09d7002880a8c0bfa04490389801b401e60d4f01c084cea05471023049f8279c083e0fc3099a80a8c171200f301838339a057707ad03a48476a0547028907e18408c03c6017304f38107c266a01bf04eb837441e421031045c846b4047602cd017e8079a00a3) (ReplayFast.packedGroup 1 0x547005107e4817f4089e0449051c826dc07c20a2708e0846e41f86102300f18432c02e6133509ca84b9c0826))))
def a1 : List (Nat × Nat) := [(13,0xe005a82a413208403c8154050011), (40,0x7c03c41d20e006603201820b50548280132091044021810807d03c81a00aa010), (64,0x25c0b705702a414e06e01f00ec06002f), (170,0xe006682d415209904201e40aa028), (203,0x17c07e02000fe07d03b81d00be05c), (243,0x17c0bc05801f80f807002000fe07d03c81d00d006102e01600aa050), (250,0x9703b01780b0057029011803e01800bc04c00e), (326,0x7e83541820b505482640aa041), (337,0x1f00f107503a41c00cc06403041780b805a82c015c0a9050026412208804302100f206802a80a0040010), (349,0x2900c806182200d005802801240880420140060020004), (592,0x3f01e20e8070033417e0b00548288132092045022410c08404001fc0fa07903801980c80550280078038011), (604,0x1e20e6070035019a0c806082fc1780ae054829c138092048022810c08404001fc0f805802a80f8040011), (642,0xb082b80dc03e01800bc04c00e), (661,0x2f20fc06402000fe07d03a01a00b805802a814009202200f0070014008), (663,0x22009003f81f40f607203501980c805002100c00440200088028010004), (1274,0xe005702000fe06102e01600a004f01f00bc04c011), (1341,0xbe838010006102f01700b0050), (1564,0x1ec0d7069033c12c07f030817c0ac047), (1565,0x5f82b811e08a044821802200e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11df065e831041fd209890525829d4152613008146c27840b9d001d891480f0426d60fc3098883f5c2196018304db8275c083e03e104d88433c1f460b1b000d83efc06fe01cd04f380d04173e001d048b80a34204601e9049f836442022030305ab81c1405d1028d82208107c1f7e037f04f382e7c1f86034101dd80f04077a03b904eb828ec1fd204d1054c83d9c0dfa0ebf016983504171206c3014642e261f8609d7064a808142086056f878d840c209a30a3b048b8241c1f86034107df80dfc12be09ed04f980e9c170a04d1027584044212e0bb305da812940ade08b904e28410c1dc60aad88b28146607ee107081d3c3f0c06820b17028680894134a02d3015c8464c018e0e1d07e2400762452041f04db84dac00360fbf01bf8279c173e0fc301a080f04077a131107eb8432c030610cf07d18275c163603e100e680e9c20460d910990808bc05a611e107e2841c41a52090308188382c0012001c81d3c107c1f7e037f04f382e7c077603c101de80ee41f8610cb00c1826c4039a09d7051d83fa40a4a03a7000481c4c0f360b8502868269414fe0519035a429fe147609d702bb8123c148b044b0456c276c13a5071385cf83f0c068210cb00e683efc19ca095f02048262c01920b79073480b4c08ae0225035fc07c409a906b581a08403c170a1021018182c5c26e5052587e180d04144e09b100e68107c13ce04cd09d08007405a60d41010580814208610970252813ac201e0cb68266c3f0c068201cd020f817e40aee1031000e80b4c201e0d4104af80814051b0cb50090c13ac212d001d87c08464c212e0ef707e24006e26220fd704db84dac245209d7020f8279c0242001b000e8255406a603e1058d83e8c219e0a2702a08212c051a071303c640a361106084b00de80d4c06f6095304db8275c083e09e70146822340bfa0a3906f281124120e127908c581ad41b85028d84a78212c12a20ea107af81d941c2e088300de80d4c06f6095304db8275c083e09e70265828ec1e22098101468353c13a60605035a4132e10961069042d40a36037a035301bd8253c1e221001087d4007600360121098883f5c136e136b09148275c083e09e707e18432c206605ff08678152416f6044f09c580f7c003a0fc90946816341d1a0f0701d1828e40bc60a450940400760306006f048380d7406b2041f00f28245c068e0ab7011780c0c1bfe08fb09338348c074605c0800dc048426220fd704db84dac245209d7020f8279c0036095101bd80d4c07c20b1b07d18433c0a82001d0456806fc051a04cb093c82ae408120a430266817f425d20dc28266c0d4c083e09e703c78401c0a4a0cc08265c275c083e09e7057e829b42659028d81a981504003a08ad00df80dec083e09e7037b8133413ce041f01bd80d4c0a82001d0456806fc0dee01e5014684cd412a209b704eb8113409960a6d03c0824fc237e0ab90803833ac0b1206bf093d429b613ae097907904298602e611fd090e81e020997037b020f833241a9e03b306428132c082609a906608320a051b035302a080074115a01bf051380dec12a609b704eb8107c13ce0a3b0788826041a32028d04e98353c0f1e05fd035a422b612aa09d7020f8279c0f1208470389c330412f20d19089a83c840a4b06cb0265833f2003b09e701bd841ec06a6095104db8275c083e001d00df84cd40a4a07130456829840bfa04490227849e415720dc30010c008408110a618809806fc107a085d0802803fc1caa11f70165801bc00d61193022680ecc11f304130410422b6202609e7020f84cd4037e037b04eb820fc109a05fd06f281124194e127900658370a0e27052504f38107c003a133500df8289c06f6107b01a98254c136e09d7051d83c4413020d4f063f8274c08b606b502fe8213421820183037fc00240d7700c9073441ad6083e09e702248113c24f206bb01f281024081603d68292c279c083e001d099a806fc0a82035301bd82544136e09d7014681bdc0a4a06b502268133624f20ab90803813340d960cfc835ac06fc06f6089b04a782544083e09e7037f801ac20020cc901d983214099a041304d482ae40d6a0390837fc404c03ca01bf087f84c540ea20f35040983d7c0816041306b78102407660697089f4149620260525041f41bde13ae05fd0028811240e260d4e8292c24fc037e041f04f381494089a0b89003781bd606060d908292c149400d606c181d983214082609a904228296c10210525849f806fc262a0d91040880c0c081602a386ae81022051b09e7020f84cd4037e037b083d80d4c136e0f1104c08353c18fe0051022d84db42181001d81a980dec129e095104db8275c083e09e7096780074110a05fd02248113c24f20ab906e183a6400430587097140076129e084703ae825441d3e0f5f070b8107c259e001d08348215a003b09d7020f8279c1d9e094f042381d7412a20e9f07af8385c11360d6f09678150406f6107b01a9826dc14760f1104c08353c18fe09d3022d8238400a210c10975849e40192137105bc811341cd202c3036080f940042001d00aac020c0fdd005184eb817f40da20448800dc048426220fd709b5848a413ae041f04f383f0c2196133500aa8408c02e6001b09c58319416360fa30867801441f9205fd022480a8c00da00f3029284784051a11f08292c04842452041f04f384c4413ae136b07eb805540036138b063282c6c1f4610cf002883f240bfa044907e180a8c00da044f051c826dc07c20a27081184cd42196139502098422423c902a38090848a4083e09e709888275c26d60fd700aa8006c27160c65058d83e8c219e005107e4817f408920fc308658408c02e6133504db82ab405a602a304c283d9c226102a389b583f0c26220fd70865848a413ce041f009084cd402aa102300b982ab405a609d7000d84e2c18ca0b1b07d18433c00a20fc902fe81124136e03e1051384704237201bf04af84b94142a02a309ab847820547012109148107c13ce131104eb84dac1fae0155000d84e2c18ca0b1b07d18433c0545) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9d70292829d40e960fe9047f828d414720a3b02b9837e42046044f05ab807a4237e0c94853ac245c1f86006f020f80dfc13ce0b9f099a8060c136201cd04eb81334019606c3015c82a6405a602c904af82e940aee100e8266c26c406fe09d7020f8279c099a0c9502274149613ce041f07e184cd42196018307df80dfc039a09d7057e83744089a057302bb840c41fd20c950035829d40a4a02d306c88408a192b0d2701d983214082609a90389c425c14b60fc48292c107c1f7e037f04f382e7c1f8610cb00c1826c4039a05250004829d405a60d4108078081402420712853ac2e7c23260b79069883f12003b136b000d83efc06fe09b7091484c4413ae041f04f380ee40776001d07e4817f41472) (ReplayFast.packedGroup 1 0x14eb0449022781b0c1929052584f38107c1f8613350513826c41f7e037f086580734136e))))
def a2 : List (Nat × Nat) := [(13,0x1c00b505482640aa028), (14,0x1c00b5054828413208804201e4050011), (16,0x3f41ea0c105f82f01700b505382901320940490104068019), (40,0xfd07883041780b805002640fa019), (144,0x1b20d504c8218108056), (170,0x12e07002b80c003e01800a804c00e), (326,0x3f81f60f2075036816607a), (337,0x17c07e02f01700b5059029012808003e81b00c2055), (467,0x7c03801ba0d5066830c1700b50520278138094049022810c08403e81e40e806802c0140082020), (613,0x1f00cc06401f40f006802c0154022008), (614,0x1f00f107483801aa0c105a829c140099045022010c08403e81e40e80680280124040018), (616,0xf807883a41c00cd05f02e016a0b0052028813c09c04c824812008a04302100fa07903a01a00b00540280104040011), (652,0x7702f81600aa047021810802e), (658,0x3e01e20e907003201820b5054829c140099044021810807d03c81a00a8011), (695,0xf106783341820b004302100fc070), (858,0x3f01e20e006c03541a00c304a02400fa07903a01840b00540280080022008), (861,0xf806402000f207403401600a004902200d4032008), (863,0xd806a834818809403e81840ba054), (864,0x6402fc1700a705002641280920440218090018), (890,0x17d07001f40f206102c014009a020), (891,0x3f41f00f107003201820bc05c028013209404401f40b0055), (895,0xf806402000f207403401600a004902200d4032011), (905,0x35816c09e04b824810c084), (1110,0x3b017e0bc05d82c014808c), (1148,0x1f80bf053825c0f8036), (1314,0x2000ec06082f01760b80580290118040), (1328,0x7883301840a205002481140880308144092010), (1334,0x3c41d20c105e02e01400910440214080010), (1338,0x2000c105e02e016a0b005382801320940440218108035), (1343,0x3c41d20dd06883341820bc05d82e0148040), (1366,0x77033817c0b00550278120086042013c05c011), (1476,0x2c00f1070033418208604202000f207002f815c0a0020), (1610,0x17e0b805382801320940440218108018)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13080d5c3efc1f86020500d5808b403d204c08359c077409b702010116406ae035604db035f808b2098309a907df83f0c212e02050116807c409aa0a4d02418269409820423035980e421a6309e7020f80dfc169a091904d982e7c1f86133500c18073413ae03a70811828ec13a608b9069881124089e090707b2803b4267200228698c3f0c030601cd04eb817e40ada103102638348e23260f8105bc83262098f0fc3016980b041a820d4300118082c12061043083880da407f1012781ed8152c0a92041f04db83efc06fe09e705cf83f0c266a10cb00c180d7406b201cd04eb8049c204608b700f4824fc074e0d4709558376400d6056d02bb840c4098e079b05838329623260f81064cc42741f890b0780c180d7406b202d30183808b426e60d9309344131e136e0b9f067282b340812098706d280c1c09a103a787e18279c1b2e132104838240c1f8a0c3708384049e07b6054b02a4814f4083e09b707df80dfc13ce0b9f07e184cd42196018301ae80d64039a09d70093801bc1a8e12ab06ec801ac089a056d02bb840c4074e0b070263813ac212e0f81010280b4c045a0b4b80f48155e03e20bb28263c27cc0f3609ed04f383efc1a8a037f020f813540762050d04d48269419ae0b4b0211841c41f8a090307f284a1414f103a78818826dc06fe0b9f01ae8432c1f8601cd0566843240ab2098707ba81624098e04d106eb8133405a602cb084b8081414ba022d0821807a41f61012784f383efc1a8a054b02a48107c136e037f05cf83f0c266a10cb00c180d7406b201cd04eb8049c13da079b04f98155c0892044f048384084094a1043080f8426420e210970218813ac074e04d482abc3f0c030601cd07df817f40bf20577081881ad4201e04eb01698056e1f0210968093c0f6c0a960549029e826dc1f7e037f05cf83f0c2196018301ae80d64039a0acd02ac8261c131604d1016980b040596051b06a08350c026e04eb00ad8425c208601270104812940aae0fa68268c339419490397800e84dac00360fbf01bf826dc2452131104eb8107c13ce03a501cb83f241472059708ef83fa421210397800d84dac1f7e001d024780e5c09a1048f81bf826dc26d6122909888275c083e09e702ff82d240a92128f02c88437c07be074b07f482bc414560a47068940e5e2452041f04db84dac00360fbf01bf8279c173e0fc301a080f0426220fd70865800742716018301ae80d64039a09d702a58093c14ce03df01cb8408c1b2201e9049f8365c045e02370181823b41a8602e902fe828e42711039787e180d04074a03bb01e080ee406ba035907df80dfc136e09d7020f8279c14760fe901cb815fc0af20a2902528410c0aaa055903cd82e14203e050d02478326420e1055986fc843220aab0fc302ac815541a13107108188119612060b2881cbc26dc13ae09e7051d83fa4083e0fbf01bf82e7c1f86034101cb80e94077603c101dc80d7406b2043f02fe817e42062046503cd82e140d6a050d024781294134a09d3080f826fc20e1046584db828ec1fd2035d01ac83f0c159a10c904c581194044e022f06a18139c0afa04a50821845940026107101e380fdc19c309c106fc41666023a0d3f084b4139e0b120599051482a5c1bf2107102ab8416208cb0a3b01028084c0416109708218139c094a046507c3815f209a31229020f826dc26d6001b07df80dfc13ce0b9f07e180d04003a039701d280eec078203b9098883f5c2196138b00c180d7406b201cd04eb8338414760fe902688299c07be0cfd068481e6c13e60b85028d81434232602bf04d283f142072134e8684c26dc1f7e037f01ac80d7419c20a3b07f482e7c1f86034108658060c039a0acd08648262c0b320589028d832b4232602bf082183f1420720b8f084c849fa19fb0fc301a080e5c074a03c101ae8432c039a0fbf021f817e420620ce704f9827bc0a361193015f83e041f8a1039093f4339e1f86034101ae8432c039a0fbf067282b341316051b08c980afc1f8a0a75881c8106a0a3702d3016580894026a01f1094c41346136e09d704f38107c1f7e037f01ac80d74078203a501cb8338414760fe905cf83f0c068203bb01dc8432c030601cd01ed829d40a360cb70220813441312098b03cd82a641ece0ca7015c8115c05a610f7026a43386173e0fc301a08432c030601cd07df8408c1b2201e9090d8365c05a610c304768461c2022068f086d4146e13ce0b9f07df8275c14760fe9053a8112c196e12af028d432de14760fe907e180d042196018300e6826cc13a608b9034780b4c058202cb0654835041a861081009b41a3e0f5e07950347432a61f8610cb00c180b4c058202cb06a08350c0046013700ad8242c1206104302bd829fe0aba1070828dc275c13ce0a3b07f482e7c1f86034108658060c039a0fbf05a5829fc1312098b03cd8329c08ae04d5028d8089405a60ca588c983292194f10cb009a839a4059600c10652c0afc1f8a10390943429fe13ae0a3b07f483efc1f86095f035a82e1414fe0d0885a5c3efc1532040904af827641a120b84853ac275c13ce0a3b07f482e7c1f86034108658060c039a0fbf021f817f40bf20577081881ad419ca04090578824642022041d0060829e41cd202d301608115c044a01f1026a81244131608b904af8008c12060b4a820ec10741f8904cd84ce8267c1f19001d89b58006c1f7e037f098883f5c21960fc304db848a413ae041f04f380f8416360fa30867826c4003a0c6501de847bc099a0fc902fe828e41d8a11df06208113c13120095020582b12099b03bd068c8408c13ce041f07e184cd413ae11c101bf80734136e0b9f00f4824fc14ea09170266801b40d86101105ab41336122e09e7020f83f0c266a037f00e68275c192a04cd0227803cc0bfa0ce0853ac0ef41a321023049f8289c13ae041f04f382bf4089a05fd02bb83254152211bf01f6810240a4b040b09ca40076262210cf07d1848a413ae0b1b04db8107c07c2136b000d83efc06fe0fd704f3800740a4a0fc902fe829d41d89) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd4701d3402de07b6054b02a4814f4083e09b707df80dfc13ce0b9f07e184cd42196018301ae80d64039a09d70093826d41436073303ca81ebc169a11df0698801bc1a8e12ab002e8019400d6044d02bb840c4194a0307005b83af4204500b7881880d74209a10cb07e1807341f7e115d020f80cbc05960137009a802dc073204eb084b8426c1b4201230098c039c14d611510086c04341e7d00b787df8432c1f8601cd0165804d408ae0137016380cbc05a609e706a2840c406fe041f01d8802dc14ba020b084b808b4071601f107e28135405420c87025e8335c20e100b787e181acc13ce0fbf06a280dfc22ba104300d58425c0716038f023383f1401ce00c10150802cc016e08a90499802241eae) (ReplayFast.packedGroup 0 0x2470fe9051d815cc2046))))
def a3 : List (Nat × Nat) := [(14,0x7002d415209904402100f2028), (91,0xf107483801900c105a82a4140099045022410c08403e81e40a8011), (134,0x3f81f40f6066024811408402200f0070014005), (145,0x1f00f107483801820bc05c02d41600a40500264128090045821810808003e81e40d006102c0140022008), (152,0x2fc0fe05f82000fe07d03301840ae049022810806e02200f0070014006), (173,0x5e01f00d6043021010007f03c81d00d0049), (459,0x7002d41520a104c82100f2028), (467,0xf807003041700b50520280128090043021010007d03c81a00b00500268080022008), (526,0x5f02e01640a604b0218108036), (562,0x70024010007f03081600a004f0178080022008), (583,0xf906a82d41520a104c82240a8028), (611,0x17907703801600aa053024010c08403f81f40b00500100044018008), (614,0x3f81f80fb079024c0fe07d), (616,0x2f00f806102e014c096045021810808003c81d00d0058), (621,0x16007002000fe06102e016c0b0050), (627,0x7a83c41de0d506102d414e0a2043021002200f), (653,0x2f20e006c03541a40cd064025010007d03401840b00540280124040008), (658,0x39817e0b3057029c10c084), (682,0x1e20ef075838012008604202000b00500278080022008), (683,0x1a00c303e81840ba04c), (684,0x7503981aa0c205e02e016a0a4051022810c084), (716,0xde06c034812c086042013c092047), (839,0x17807c02e0146096045021810808003c81d00d0058), (857,0x16007002000fe07d030816c0b0050), (1338,0x5f02e016e0b204b01e40ee036), (1343,0x1e20ef067821810802e), (1411,0x2f20fc07703801a00c8054828813209204482000fe07d03a01a00c205c02c012402200c), (1445,0xd006181f40c205d), (1612,0x1aa0b80500264128086042015806c018), (1618,0x17807c03541700a004c825010c08404001fc0f20740340160092018), (1619,0x3e01900c205c02c814c096045021810808003c81d00d0058028011006a008), (1620,0x2f210007883b01c00d006402c012008604201f40d00580100044018008), (1627,0x2000f8078838019a0c805e02e01600a4051825812008604201f40f20740340080022008), (1648,0x7a83981aa0c205a82bc1560a2), (1651,0x7c03801b00cd064030817c0b8054828813209604a022811208604201f40f207403401500a0020), (1662,0x4041f00f107003341900c105c02a41440a104c825011408904302100fa07903a01a00a8050), (1668,0x1fc0e0057024010c08404001840b00500278080022008), (1681,0x2f00f806a82e014009904a021810808003f81f40f20740340160092035)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9290626807ee09aa09f904fd8154a03c3017701bd80b1c058202cb018384b6c1a860e0b045384dcc027201fd022e8135201cb02a1006184b74225500bb820f8211c06f6086d08478206c054201bb043b813dc10ae093f00bb8253c0eba0951074f83d7c1c2e0bf705fa83d8417ca083103dd8279c173e03bb01e080ef40772095504a98275c087e057302b68091c149e0ab9074c837e413820c4d0099807f403c204d5044a812f416c609a505f480ff417a20bcb05e2802ec03f60c8c805dc002c01ca0d43005d802c202670177012680fdc00220d4306068053c02660b388126c22dc02ee090306d5800341cee013306064078603c201fd064e82f8a048f02c101658350c001a08a70008804e401c703f704e2833ba016f081b01dd80f04077a03b904eb817e41bd2043302ad8241c122e00c30705802ec01f2112b007b844bc264a052702968458c22ca08628054c1d7413ae060501a180ccc110e0de9069484df2010b001d04a784c441fae084703ae825441d3e0f5f070b80d4c1f46122901de80f040036086d07888215c02ee136b05fb8450c077603b90867826dc13ae041f08c980afc10360c67081c81fbc12060d8300a1804dc1b2a012500958218c10ee04eb01c583284269e09a4800ec006c136e136b091484c4413ae041f04f383efc06fe0397000e83f240bfa0a3907628165c23be0cbd0620817740892044f07f48262419ca09d903818292c0a3a1277050a8173a003b122904f38107c2622136b07e180e5c266a0fd70865800742716018308268006c1f7e037f00e684574219a09b704eb818a4173e00b7053380f7c01520d4709558017400ca0dd90818802141322073103a583fa41ec20a3b02b5815d417f6102308ac807a415b60303004cc08b40426020b08b04021613ae0fc30955840c413ce006f05bd8107c089a006b06ec8019400ba0d47005b819b4136e0fbf01bf82e7c266a10cb00c184134039a115d00428408c116e01e9049f8026413da0a1303a48286413e609ef04f88038c194a0247012683cfc15b603030116808140426109702758376c18ae04e88071c408c127e0fc300f4840c422ba02d3016680c940d66022d00a680b6405b6020b07be402662062037f07e1826dc19ca0acd02048263c1b4a030301988038a010b061f08188279c16f6041f04eb81134136e0fbf01bf82e7c1f86133508268432c039a115d032483514074e024f0123809340ce2009904f681e6c14260a1503a48286413e609ef04f883cfc0c8a032501cd840c413ce0b7b020f8275c089a09b707df80dfc173e0fc3099a8318c040a029f015e80c9c065600848193c19940c96065703208279c1f7e0d45081883f3c16f6067b033f81a0c083e09d70226818fc136e037f05cf819d41f86133503428188c0ca6035d030780d640c2e061b0330819640cd206390359808b403d201f10326829340cc604d502b881294073204eb0337819442086061d032f80c9c0c6204090060818d41f8a0c3701e7810bc0c5a10710312818ec1962060a8193c2764081605d109ca8335c08620d248192c40c41f7e032f018382b6c043e01f1026a813ac212e029f0042c0c9c064a008501d4402662062041f04db80dfc13ce0b9f082683f0c22ba0ce5056681024133e099d04cb8261c0e5e091906eb8498c1e7e109705e080814053e0bfb05fe82f1417960435015e8030401320fc5021780c9406560331035980bbc17c208e905eb8307425650435881883f0c05a6032f0071c1acc01c503a784f383efc1a8a1031020f826dc06fe0b9f07e184cd406ba10cb00e68329405a6032f016581acc026a0457007181e6c142609f100d580e6e212e04eb06ed82e14272a024182868335a035710cb07e180734040a0a5d01168410c03d201f1073a4038e2062104d08ae82b34133e099d04cb8261c0e5e0be106eb8498c17ae109705e082f54040a029f05fd82fac17fa0bc505e58454c17e200e30192402a62452041f04db84dac00360fbf01bf8279c173e039707e184c441fae10cb000e84e2c0306035d01ac8073413ae01270811828ec1fd200a88093c279c083e133504eb807a41b220d9701818241c192213728054c4c441fae136b0865848a40036001d020f84e2c072e09d7005b8299c024e024f04db80f7c13ce0fc3099a8060c06ba035907df80dfc039a0a3b00548113c0afe057901f7828a4094a107108218407c0aaa05588054c4c4414760fd709b58432c2452001b000e8107c2716039704eb802dc14ce012701278279c136e11a301ef83efc06fe0b9f07e184cd40306035d01ac84134039a05fd02fc840c40356039b03cd82864074e04eb084b80814053e0227015e80904086a04a508218407c023a107100d682d741f8a00c30060802a4089a127b0204410d61f861335011380cac206209d702be840841a160907048180c84089a03a9821a841c2074f074901268091c1f86018300e683efc22ba0b85035a82c5c094a02250821808bc06060d43056d84dcc001e02d9016b8366c1e91039b851d8279c083e0fc3099a8432c0306035d01ac80dfc039a09b704eb83394159a10c9020480e6c09d61097010280a7c044e02bd011783d9c01820d4307e28139c186e057d08388129412060b29082140e6e1316098707ba80324057a02a1036380a7c1f8a109701e68138c09ca06c50236811aa03570a3b07df80dfc1f8602d30160808941a820d4300f880814041610970821813ac094a0b8502be8139c2191012784f3826dc083e11a307df80dfc173e0fc3099a8432c0306035d01ac8073413ae03a708118049c206205f9078983744089e0fc504838245c01da00c309974049e136e11a307df80dfc173e035d086583f0c039a012704f9827bc02461193015f83e04194a0fc5081c8425c0752039b02714049e136e11a307df80dfc173e035d086583f0c039a0ce505668102413160d230091c3efc21960fc301698146c1a8204eb086e402de13ce041f07e184cd42196018301ae80d641f7e037f00e6826dc13ae054902a58048c016d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xff68042c48a4083e09b7000e80dec13ce0b9f01dd80f04077a131104eb80d4c1636054101f08289c219e0fa304aa8253c12a20953000d83f5c26d6075d042383a7c10da0f5f078882fdc1c2e085700548021409ee01bb084784c6410ee081b01c7801e407ae00b7044380a84017600e5022580fbc19ae03e5025e80784149e0ab902c4837e41a26) (ReplayFast.packedGroup 1 0x78612a6001b07eb84dac13ae12d5042181d541ebe018305fb8385c227e114300f48464c10a6081704c08319c18fe1117022d802ee1206))))
def a4 : List (Nat × Nat) := [(14,0x38016a0a904c82100f2028), (66,0x1c00b5054828413207d03c8180050011), (76,0x5801dc0e006802a4144099049022410007f03081700b0050), (84,0x55407883981c00c105e02e01520a7051026411408604081f40f2060), (91,0x7f83c41c80e006b83081820bc05c02d815e0a40510284132092045021810007d03c818009a0490130058022008), (93,0xaa80c8048022810c06802c0140092044017808002200a), (113,0x77035417c0b0057829013208e044021408a02e), (114,0x3e016c08003f81e40e806802080dc04c016), (145,0x2f20e0069033419009904a021810808003f81f40d005802a0140040008), (147,0xf1070030416a0a004c82400fa07903a01840b00500268080022008), (153,0x3b81980be05802bc15409004301b00b8059026812404c02000b0044010007), (213,0x2c0148078838019a0ca064031010c08404001fc0fa079034015c0a0008), (240,0x7c03c41c00d4061030416a0a9052027813809904a024812008a044021410007d03c81d00d006102c00a0040011), (253,0x7703b01d60db06c03541a40c405502500d4054), (288,0xdd06a83341820bf057827012408a), (291,0x5e41dc0d506402f81600af052026412008804281a00a00490100044010007), (294,0x33012008603601700b204d02480bc04c02000b0044010007)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49f0801837e2028f095504a78254412a609d7020f8279c1982097905368487406e2036f02bb8113c1d6606870346833ec1991010184a982544129e095501a983c4414c209d7020f8279c1d9e037b04db81e0423ba01e9049f84c8406060779078c82bf4089a05fd0205836940811006184aa81e1410860cc1068c844d200b3037b04a78254413ae075d03c48211c1d3e086d0660825e41a32014707af8117406de0857016582fdc02f20e548024c48a4083e09b7000e80dec13ce0b9f09888275c010a0ecf01a982c6c0a8210cf07d180f8412aa089b04a78254412a6001b07eb84dac00b2006107888040400de12ab002e801941bb2006b02268332407660c8504d48104c0722014500f48012423fe097f05d88131418fd004988c980124008a03070416821fc0eb207b900a4c454415b50145842a8012410250101808084c441fae122909b58006c003a035307d18433c010a005904eb82c6c0a82006107888404c083e09b701bd8279c173e0ecf01f08253c12a2014906608117420320751079a83d7c17ee0e55011c80b2c028a0d41015f8464c10260c67078980f3c0fce085f0481831cc001a0d2080a4c040426220fd7091484dac0036001d01a983e8c219e0085002c8275c16360541003083c442026041f04db80dec13ce0b9f076780f8412aa094f04a88254c0292101906c884c84024e0cef01818002412fe0f1901d983214089a09a90209847fa02930101098883f5c2452136b000d8007406a60fa308678021400b209d7058d8150400c20f1108098107c136e037b04f382e7c1d9e03e104a7825440ea20f3507af82fdc1c2e1143015f8464c10260c67078980f3c0fce085f0481831cc001a0d8301178021c1a420d408080c48a42622136b07eb8006c003a035307d18433c010a005904db8275c083e03e101bd8254413ce01010037801ac0d82044c8080c007406a61229098883f5c00360fa308678275c16360541004284dac00b200610788820fc127e01e9045b8404c083e09e7076780dec136e0d910990808bc0476030304088052c1e320e890677825e412fe0a508030c107c136e037b04f382e7c13ae0ecf01a9840041a9e084300288002403061007034b82de40192012708a1839a410a60e9d07c140166083e09b701bd8279c173e09d7076780d4c129e095103ae81eec10620847074f821b41ebe0f1105fb8385c10ae0177045b824fc028e02c1016580c1c1caa013708d580404024a08a700948450c10ee00270642823b4120e0051002c8018405de0dd1079f8221a028f09d7020f8464c10360f13044383e041e3a08768042c4c44245209d7000e80d4c1636054104db8107c07c20a2701bd82554129e095104a98006c1fae03b901de80eec010a014900f680784039a0fd300a38213203db078500a381e3a03c31229020f84c44136e001b000e8254c12a2094f04aa80dec13ae0353058d80f84144e054101dc80eec010a014901e080ef41f460fd709b58279c03c2014700f680c960c0a034b019c84a44089501ed898883f5c010a1229020f826dc003a095304a88253c12aa037b04eb80d4c163603e1051381504077203bb09b58006c1f4603bd01e08052403c201470426820f4200a000307888404c2286110107af821740ed210cf089f807b401360c6703fa84e6c1206045d0705808bc0286022706ca83684026e0869043e804ac0a6204eb01c58133c09c2059b08424026e107a100504a88254c136e09e704108464c00f2131f077d8166c013603d7015080aa415e20ac50448817e4086602dd82ad817c2028f09e700a340786144e09d7020f8279c25aa0873042181d541ebe05fd051c84ddc03060bf70763844fc06960339043a837a41a5203d703f5801d420d9014984f3821b4110a014782fe828e423be0c53062040216245203bb01e080ef407721311000e80d4c219e0fa301bd82554129e095104a98006c1fae09b709b58275c083e09e705cf802141a5e0771039581dfc0ef6078501a084b6417ea01cd078883d0c1e82078105fb838e402e601e9049f8364426420899011c80b4c06061075072a80afc1e320101069481e44053a0edb056d8379c218d008589148107c136e001d01bd8279c173e03bb01e080ef40772131104eb80d4c1636054101f08289c219e0fa304aa8226c129e095104a98006c1fae136b004280d0403c212df00e68074403720fd3080a81d34104a0b030788820442026083f05cc822dc03d2093f01eb807f41ebe0bf7098184d44109e02a10192829e4157204090762816241bf20d13054b824a4138202dd0812823b426e60303017e808a4029a02010105808441082048b02a98051c158a0149004883cec18220f588192c0b1c05820307096d84dcc204902dd8494820fc127e01e901178053c05e6022900a682b6c041602dd07dd8210203fb0955041282fb417a60bcd05e381ec412a60d4b06a482f1413460bcb05e882fbc17aa12d305eb40786010a034109148107c136e001d01bd8279c173e03bb01e080ef40772131101a98433c1f4609d701f0825541136094f04a88254c1fae136b00f083c44202601fd0192822dc03d2093f080c836442642113f048d80404047602d30181847ec029a02b9015f83c6411620d2905fb83d7c1ed60f81014c80a74064e0d97000483bdc0f720f4707a484e0c019d032786c880c0c03d20341020f826dc13ce0b9f04eb823b426e6101107d084a041e3d032580fe84c441fae0085000e80d4c03c20f11080980d042452041f04db80dec13ce0b9f01e080ef4219e0fa304eb80f84129e095109b581d441e6a0f5f05fb8385c22861193015f8204c18ce03cf081c81f9c1206000d06c18405c045e0143042a83504026e04eb01c58047c025604e102988214203fb131107eb80214003a035300f083c4420260341091480eec078203bd01dc8433c1f46037b04db8275c083e09e7041f836442642022f052840786010a034109148107c136e001d01bd8279c173e03bb01e080ef40772131101a98433c1f46095504a78254403c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x77f03c082984020201e9049f805e403c20f1900798337a03c309d7020f8279c1d9e0afd0226817f40826040b01d9846fc0811017981a983c44028e0781049f807a4083e09b701bd8279c173e09d707678289c12aa0953096581de4232602d3016680c1c045a0f19057e83744089a05fd02b6815dc0f2203ed06d280ba404160213055c823dc0f06) (ReplayFast.packedGroup 0 0x4984a78254412a6001b07eb84dac00920059003083c44028e))))
def a5 : List (Nat × Nat) := [(36,0x3e01e20e907203801840c105a82a414e0a4050026412808804282000fa07903a01a00b0028), (66,0x38016a0a905082640f2028), (77,0xbc03f01f00f107303541820b805b02d41520a704a021810a08003e01e40d0058), (162,0x1ac0cc05b025c098017), (163,0xf107483541820b50538280132091044021810a010), (164,0x2f80fc04001fc0fa07402e010804401e00e002800c004), (254,0xafe0c804f027010a048), (366,0x8003fc1f40f607882f815e07e), (402,0x7e03c41cc0c105e02e01600a9053824811408604081f00f2061)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x107b184dac0e7607a703e681e5c12be035103b98060c06ae035501a081ce41b7a0f5f05fb84c4413ae09e700f284d9c156e113f0117836dc049e0d4309a58003c008b136103e440006003607d901a084dac0e7607a703e681e5c12be09bd091f848a4262209d7020f8279c008a013f079b81f4403d2000103b98330419da121d022e81f3c0fa611fd00eb8013403b605fd086381c140891004d800d81f3c0e72073b09b581e5c1b7a0f5f05fb8047c0fb2122909888275c00da004d06e8804ec0fbe01e1811c82eea03b7001b03ec84dac0e7607a703e681e5c12be013f079b800040ee60ced03e7801142622121d08fe81f4c198207d1049f807a40682037b09148107c13ce0cc90642813240fae0ab90101829ec1b4901d7849f807a4068209d706c88338c060608f7078c8324405d10001800d84dac0e7607a703e681e5c12be013f079b81f44008a09bd091f81ce41b7a0f5f05fb81f642622122900be800040f9e0e1700eb843142356012680ebc006c2452131103ec84dac0e7607a703e681e5c12be073906de83d7c17ee09bd091f80114027e0f3703e8800040f9e01e901a080dec13ae041f09558017400ca0dd9003581f7c22d203b3064282b6c0fae0301010280a7c008f004700bcc04940359000180be8107c231e0ced003580004024d013f802284dac0036073b03d381f340f2e095f01bd826f42452131104eb8107c13ce07d5009f81f3c02f20773066083464217e0c4d089a8238414120a0b051182ae415e2009504ef82bbc08060c370380849e202f3001b03ea804fc0f9e004503ec80d0426d6073b03d381f340f2e095f04de848fc06f6073906de83d7c17ee122909888275c083e09e700c1805e4156e022f011c8075c198212270919843140fae1235022c832140dee0697068f4075e0036073b03e781e5c1b7a0f5f039c8385c0fb2018309b581e9c0f9a095f01bd826f417ee136706a182604114e122a809fc011426d6001b039d81e9c0f9a079704af84c44027e0cf303b9404fe0036136b039d81e9c0f9a079704af833540fa2093f03ec80794008a017d045b805e41b22013f011d82aa419810179800d81f6403ca034109b581cec0f4e07cd03cb8257c137a123f01bd848a4262209d7020f84aac00ba006506ec801ac0fbe1169064284d6a027f001b03ec805f403ca034109b581cec0f4e07cd03cb8257c137a123f039c836f41ebe0bf7091484c4413ae0d91097f80c0c120e0c9109ac40116003607d901a084dac0e7607a703e681e5c12be09bd091f81ce41b7a0f5f05fb848a4262209d704f380ef4078203bb03b9801140faa0f3703e8805f403d2093f06c884c0c24ae030304768240c26b21011017881f240bfa0a39078f80b84009311f3066b401160036122901de81dcc078207d901a084dac0e7607a703e681e5c12be09bd091f81ce41b7a0f5f05fb84c4413ae01e5002281f3c03060e17055b844fc26ce022f0181836dc049e122d06a184d64164e000f081340116003607d900f2848a4077a077301e080d0426d6073b03d381f340f2e095f04de848fc0e720dbd07af82fdc262209d7020f8279c19aa07d100be8491c25fe093f0649823b4120e0903018180cac0f920db908bd817f414720f1f03ef8378408520d0b02ae81f2c2692001d810581f4a0037136b091484c4413ae041f04f3826dc0036001d004280f84219e103303d281d9c10e2037b0022822340bfa0a3908ef832f41882010104f083b2a008b1311091484dac0036001d00428433c2066087107888216c0eca076703d283a841ebe0bf701bd820ec11060fd704258275c1636054104db8107c07c20a2704d883e8c00920aa108fc804fc25be01b700e78207c10f60cc90022801e4077a03c101dd807a4127e03d703c68385c01360aed067782744138a0173050e82a5c12520133066b812f403f5017382c4833e2028f09d7021f815b40265009b845b84be2010b035307cb83efc0bfe05490764401260092001d000d84c441fae09b709b5848a413ae041f04f380f8416360fa308678220c2066076503d283a840ece0871044d80dec1ebe0f1105fb8216c03d2006100428051c0f19008584418212c02e6076703b280214227e022508d58479a010b076703d281d94083e09e70037801ac089a03b306428104c1352087b09228207a00c309d7030280d1c08910049800e8006c26d6004901a983e5c091e0fbe8024c48a4078203bd000e8006c26220fd704db84dac13ae041f04f380f8416360fa30867826c4144e084b0441840cc0eca07a5075081d9c10e2078d00c183d7c1e220bf7042d807a4227e060501a380cdc111e0de906948008620d607f2800ec006c26220fd704db84dac245209d7020f8007412a2037b01a980f84163610cf0042801840092002100808026c028e078e804dc007412a21229098883f5c06a6008500308012412aa0953020f80dec136e09d701f08006c219e00210080844041ebe083d080283c4410ba076900eb8279c02f21335058d8289c1f46089b04a784dac030608b700018078403b611ab072a80b2c0286009b063381fd412060e6280f0c1da4083e09e70037801ac089a03b306428104c1352087d09228208203b71229020f84c441fae001b000e8254406f609b704eb80d4c07c2008500308012403ae10cf001080404107a10050001805e40306094f03b482fd41ec20bd907328226412aa0953088083d7c1e22085d03e38279c266a0b1b051383e8c26d61143089f8026c03b601eb063383c4c079e139b03fa8224419de090306398360c001a097f01178021c01060bfb01138236c04220e848080c26dc13ae09e700804008606f6095104eb8107c13ce087306a7817f40892044f036180084157101d784db8275c13ce084300808213202f309b704eb8279c10da08850080c17f41472059708ef83104089e0a4b09404018600b2084700e9807441991005980ea8075c1991004989148107c136e001d01bd8279c173e131104eb802141d9e0353058d81504219e0fa301f0825540091) (ReplayFast.packedGroup 2 0x1d703e8807a4127e0d91092b844fc0606135902fe828e426c901d783ec81dcc03060341051d80114027f01e9009f401160fb2077300c180894227e022f06db8093c1a86000f000680112027f07d503b981f640f2e073b00ee807c403de04d5024982b04140607d304d28003c118a0d4306e2808bc041a0d408026c48a4077603c101dc8006c0fb2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7d9000083d8c26d6073b03d381f340f2e095f01a881dcc0306096304b080d5c06aa034104de848fc06f6073906de83d7c17ee122909888275c077203c101dd80e94009a) (ReplayFast.packedGroup 0 0x3af12e70227401360036))))
def a6 : List (Nat × Nat) := [(0,0x7002d413208803e81e40b0028), (13,0xe005a82a4132028), (14,0x19c0a803f81840be028), (16,0x2aa03e01cc0b605702a414e0a204502180f000a), (34,0x78838019a0c805802a012008003c81700b00490140080010007), (35,0x15606b025c0ec05e02c015c092007), (36,0x10007e83e81e80ec06a830417e0bc057827012408a), (38,0x7002d414209903e81e40b0028), (44,0xc105a828013208804281e40b2049), (48,0x7883041780b805002040fa061), (66,0xf106082d415209904482180f0054), (77,0x1980c804801b00d005c02801340920440100044010007), (128,0x7e83c41aa0c105c02d41520a7050025012407c), (159,0xec070036019a0c4054027813809404802300fa06102e81600a80500140080010007), (163,0x10107883a41980c105782a814209004301b00b8059026812404c02000b0044010007), (185,0x7983601ae0d506202d4128054), (188,0x15606b01d80bc05802b812402c007), (235,0x4001d40c105e02e01600ae055828814008a), (240,0x14907002000fe06102e01600a004f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c10988800040fb605ff09b581cec0f4e07cd03cb8257c137a073906de83d7c17ee07d904eb8279c03d2093f00f581f3c1c2e136703ea83b241b6e113f004d80d1c066e045d087581f7c1bbe0d3c80f5c006c0ee601270988848a4000207db02ff81f640f9a07a704eb8107c0a8e04ff079583a340b2601eb01a280cdc1e0207de80f5c1f44127e07d900f481dcc0f2e0dbd07af81ce40e760225092c80c0c26b10045800d848a4077a0773009380f0407721311000081f6c0bfe136b039d81e9c0f9a079704af80dec137a073906de83d7c17ee09d704f3828ec19aa098103e7831fc13a60e17022d8075c0fa6004503ee82b9c0b1a0da300f1c278c1b950045898881294003607d909148275c008a0345019b83c6c0fbd0045800d81f6426d6073b03d381f340f2e095f079b81f5403ca037b04de8260418fe045b066a81f3c26220a3b091480ef40ee6012701e0800040fb605ff039c836f41ebe0bf704eb84804245a0db70485815e20003136b000d81cec0f4e07cd03cb8257c06f609bd03ec84c442452041f04f3800040fba05fd051c80114037e01d300e680744037207d503e783d8c0fae10c708ef8310408a60ef700b9802541505004589888006c000207dd051c848a40bfa0739039d84dac0f2e0dbd07af82fdc0f4e07cd04af81f6413ae041f04f38078c266a044f00f583d8c06a2035501ab8258412c60773015f8334c1bca07d100228337425460ec703ea8178403f60431062c407ae26221229000d800040fba05fd020f8279c13ae01e30227828e426d6073b03d381f340f2e095f06de83d7c0e7201eb03e880afc12f20cbb069d80c0406e2121d04d580fac0fa60327891180daa060305fd020f8279c13ae0449051c81a640d4206a70354837841b8502bf8988848a40036000103ee817f4083e09e704eb8078c089207d9099a828e40e72073b09b581e5c1b7a0f5f05fb81dcc1bca01270483822dc25fe102503ea808bc0b2e020d89128089203d7131109148006c000207dd02fe8107c13ce09d700f18112426d6073b03d381f340f2e095f066a807ac1a320699035081aa41b8501eb89b58006c0e7607a703e681e5c12be037b04de8260418fe0459022d833540f9e0f370988848a4000207dd02fe8107c13ce09d700f1811240fb21335039c836f41ebe0bf703b983794024e0e1700228075c1d8e122f03e98353c094a06cf08534078e2622001b000081f741472122902fe84dac0e7607a703e681e5c12be037b04de81f6413ae041f04f380ee4077a03c101dd81dcc024e132903ea807ac1ec6035501ab808340fa2136500f182d3a041b136b000d81cec0f4e07cd03cb8257c000207dd0988828e4245209d700f58258419a6096301ab80d541ec609e7020f826f406f605fd01dc80eec265207d501e080ef40e720dbd07af82fdc0fb201fb002280d2c06720f1f03ef84aa419b101fb80f183b1c0bc205dd02498494c148209e3054982b6403db0a0702e7407ae0036122904f38107c0e76079709b581e9c0f9a095f04de80dec000207dd0988817f4147203b901dd84ca40faa03bd03b98049c07820dbd07af81f640e7209d700f581f4403da01e303e78385c26ca0b4e80f6c48a42622001b03d381e5c0e7607cd01dc80eec0fb2134d00f581f44077a0773009380f04000207dd051c817f40e72136b06de83d7c17ee09d704f381f5424aa01e3097f83784187e090302ca8161c216501eb800d848a4077a0773009380eec078203b90988800040fba0a3902fe84dac0e7607a703e681e5c12be037b04de81ce41b7a0f5f05fb81f6413ae09e7066a826041e6e07cf063f8334c0faa0e17022d8075c0fa604a509a184d7c008a11f707638487c03b709e302f04075e001e011f05a98350a024f136b000d81cec0f4e07cd03cb8257c0fb2018300be81f3c1ec60f788000c4dac0036073b03d381f340f2e095f01bd826f40e720dbd07af82fdc0fb2122909888275c083e123f01a080004037e01d300e680744037207d503e783d8c0fae0f3708c78114c19660ced077b81f44078203bb045c81dcc0f9601e9049f805f42606004d03e98049c0fbe020b0114808bc06061025052b84d640f920f1f00b0c327c19ad012783b981ce40e76136b03cb836f41ebe0bf7000781f540f4e07cd04af80dec2452131104eb8107c13ce05f906f483c5419b607c9064f8240c14ae0073004380bcc010608e506dc4013609520c4e8000c006c0fb2034109b581cec0f4e07cd03cb8257c137a123f01bd848a4262209d7020f8279c00020f6301a88258c0ee6018300268049c00de12ab002e801941bb2006b05bd81f7c22d2016103e8807a4127e0adb018180c1c05fa022d0359830b416fe020506e281f5c118a04eb06ed805cc0f9602a1004880af4080600c1020440586003607d909b581cec0f4e07cd03cb8257c0002035103b98049c00ba0065091484c4413ae12ab03ef845a4083e09e70026801bc089a0da90035837641ec6018304b182584068209bd091f80dec0e720dbd07af82fdc147609d304708276c03ae07d506a28058415b60303011681acc040a0dc503eb82454183e0ddb004881f2a02c3005d003281f7c22d20da900378060c06820797039d81e9c13ce021f00f4807c409260ac1051981f4c25ce000f008f830dc19ae07cb0244844340652016080ebc48a4083e09e709888275c009a001b03ec84dac0e7607a703e681e5c12be000101a881dcc024e006f022682584137a0a3b04e98276c1a7608e1002e80194255607df08b4836a41bb20f6300c180d04247e037b00f282b6c06060ddd03598082c04260dc503e982454183e04a5004881f2c186e0e8903e484b9c14660ae08048c0244011204088093c0134003607d9000083d8c26d6073b03d381f340f2e095f01a881dcc0306096304b080d5c06aa034104de848fc0e720dbd07af82fdc2452131104eb8107c13ce012703e8828ec008a09d300f88124c15820a3303e98003c023e0d4301178050c1a8201370105836dc049e07df02fc84d5403ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x136b039d81e9c0f9a079704af83cdc0faa01e5066a81f3c26221229000081f6c0bfe09d7020f8279c0ee60d4700938241c245900458988848a40036000103ed817fc26d6073b03d381f340f2e095f01bd826f40fb2041f04f380ee40776004503e8807ac0fba0a3902c68368c265201fb8912830f203d7001b002281f44245203bd03b98049c0776) (ReplayFast.packedGroup 0 0x3d7006100f583464024e123480f5c006c0fb2))))
def a7 : List (Nat × Nat) := [(0,0xe005a82640f2028), (34,0x38016a0a104c82200b0028), (38,0x78835c19e0c90620264110048), (72,0x5e02e016a0a404a00ec06e033), (147,0x1c00b504c8144050011), (176,0xfd06c035c1aa0c406082fc15e09c04a0248114054), (235,0x320120058028013c0920440100044010007), (237,0x8003f41d80dc05e02ec15607c), (241,0x7e83ec1ba0cd055827812408a), (245,0x1f20f107003341820bc05c02d41500a004c822010a07d0308124082028), (246,0x3f81f60f2075032c17407a), (253,0x10007e83d01d80e006e83501980bc04e01f00c204d), (262,0x16008003f41e80ec07002f010006102c014009a020), (403,0xaa80ce057027812208f045021809e00a)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b1048b80cc410e20817076782e7c232600c3016482e9420ca12ed0743826a414b611148198c253c077e09b7009380cc40996033383b283a841ee1033184bf822e406f6094f01df826dc024e09b1020f8279c1d9e0b9f0198805dc20d21203000181d1421c5033184d880efc083e0813074e801e4228e03d7007283bbc10bd0329819580dec12aa094f01df826dc024e09b10421820fc19020cc1071e81dfc138a03288195c0dec136e041f04f38104c0816106503618102206530907020f826dc06f609e7042582e7c077e0ecf0093826c401da081108c984cc4173202c70882801a407ae04ed083280fbc226e08448180c0afc2452000101df84c440c06041f04f38275c089209b7009382c6c07c20a2704d88433c1f460fd709b58433421961033081180c0412e6097103a583ebc1fd20b3507a0828e41a26105d02c480dfc24d60ec08180c48a4000203bf09888180c083e09e704eb81124136e0127058d80f84144e0b0b09b580c0406fe04f307608444c0d96130f04d484bba0603136b04db848a4262209d7020f80f841362000101df8180c13ce044900938257c143210cf081983b3c057e102307eb8432c16360541051383e8c16160fbf014480c0418ca1219090a84724239609ab034980fb406d6107109ca8240413a211c68180c408c127e10cb08348434c001201a308b683252057f122909888275c163609b7020f80f84144e09b100008180c13ce03bf022482c2c26d60a3b025783fa426c6001b04c08274c1a7603e502bd81bf40dae06cf083080f5a003709b7091484c4413ae09e7051d83fa4000204af01df8180c083e0449009382c6c07c20a2704d88433c1f460917058584dac20660fbf04af80a241d9e001b020b8464c272a030701f78446c0af5001b89b5826dc2452131104eb8279c14760fe9020f80f841362000101df8180c0892012704af82864142a10cf081983b3c1f7e0b0b07eb82c6c0a8204af000d843441f4611e107e284b9c0846042b04e9826940a120fc7038784722024f041f04f382a640d860d26804ac410c12be0e6705844011602ee0fbf0257828ec162a05150756842541499001b84db8275c13ce0a3b07f48107c2196084b04c08274c1a76057b039281bf4200d000189b584c442452041f000d81e9c0f9a073b03cb81f6412be000103ed817fc008a0501004a8049c0fba117702c681f2c235210fd03e7402560036000103ed801140a0213110914817fc26d6073b03d381f340f2e095f01bd826f40fb209d7020f8279c1ec6096104b1806f4036e07d503eb83a2c0b220e51072e8169402e60af106898025413a609df02014049e0036000103ed801140a0213110914817fc26d6073b03d381f340f2e095f03ec8275c083e09e7009381124199201c10361804fe1d1607d48093c006c027e07d1049f81f6403d2000103ed801140a0213110914817fc26d6073b03d381f340f2e095f01bd81ce41b7a0f5f05fb80ef407820773009380afc0f9e01bd00db8073c1c2e07d503eb8390c1d9205910728813641b6e04d300828026a057f001b091480ef40ee6013f03e8822dc0782000103ed801140a02131102ff84dac0e7607a703e681e5c12be037b03ec8151c1d920b3f03ea806f4038201b1072181f5c09ba0f250682811f40fbe07d3022a807ae066e0e60809fc011426d6001b039d81e9c0f9a079704af81f6419aa0f37087a81f3a008b131109148006c000207db02ff84dac0e7607a703e681e5c12be037b04de8275c083e09e7002282584027e07dd051c8163419a60ae70578848c418b20a310525810a4198603d50227404fe0036136b039d81e9c0f9a079704af8011406a207730093848a4083e07d904f384c4413ae000103ed817fc1a8e096301ab80d541ec6037b039c836f41ebe0bf700f5804fc26ce07d5069e83b240b2204f506db8134c227e09f701a380cdc00c207df01dd8336a027f136b000d81cec0f4e07cd03cb8257c008a096300f580d440ee6012709148107c0fb209e709888275c000207db02ff8351c12c2035507b1826f40e720dbd07af82fdc147609d3009f81124089e00610483834ec044a113f0117836dc1c32102702c0407ae0036000103ed81f6403ca01f1069e81f52027f1311051d8006c26d6073b03d381f340f2e095f002280d440ee6012709148107c0fb209e704eb800040fb605ff06a38258c12c2035701aa83d8c06f6073906de83d7c17ee03b901dd80e94027e02bf089f807ac1b6e0e8c815fc006c26d6073b03d381f340f2e095f002280d440ee6012709148107c0fb209e709888275c000207db02ff8351c06ae035507b181ce41b7a0f5f05fb80d1c068a033703ef837a41e360f0103e481f4c1b6e0903008f841bc026d01eb800d84dac0e7607a703e681e5c12be004501a881dcc024e1229020f81f6413ce131104eb800040fb605ff06a380d5c06aa0f63039c836f41ebe0bf7089f836dc1d9205c103ea8164c2719013f83ec80794027d00458988848a40036000103ed817fc26d6073b03d381f340f2e095f01bd826f413ae041f04f3801140892044f00f581f7414720cc702c682b9c0d860af10695848c203d7001b0022807ac0fa213110914800040fb605ff020f8279c13ae044f022484dac0e7607a703e681e5c12be0dbd07af81ce4057e0cc104bc80c0406e2121d05b4826ac0fa607cf0911848ec06d606c301f583c8c217e0cba8180c4dac0036073b03d381f340f2e095f015f83304008a01eb03e8824fc245209e7020f84c440fb20061000081f6c247a05ff04eb811241a8e0127045b81a8c232102bf800d8011403d607d1049f848a413ce041f098881f6400c2000103ed848f40bfe09d7022481e5c1b7a0f5f039c81cec0ee60d4700938241c24b101eb8988848a40036000103ed817fc083e09e704eb8113c26d6073b03d381f340f2e095f04de828ec130209d300f581f7415ce123102148316203d7001b09b581cec0f4e07cd03cb8257c19aa07cf0988848a4000207db02ff8107c13ce09d70224807ac0fb1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c3055c810240b1212e2815fc48a40002131104eb80efc083e09e705858180c089209b701f080c040656037b04aa8253c057e0127058d81504144e09b1086783e8c1fae136b0194844d419820e3d04e8822e40662078d03c281e0425960779090b80fbc24060339825b805d602ea057a8198c107c13ce03bf022480cac06f6095504a7826dc024e) (ReplayFast.packedGroup 1 0x180c3efc0512038107ce40afe2452000101df84c440c06041f04f38275c089209b7009380f841616030101bd80afc1d82))))
def a8 : List (Nat × Nat) := [(0,0x7002d4132028), (13,0x1a80cd05a82a413208804201f40b0028), (34,0x8003c41d20e106a03341900b004c821810807d02e8144092011), (74,0x3841a00ba051027012408e045021810804e), (147,0x6082d41480a004c824c110041), (159,0xf905e02e016a0a80428150068028), (186,0x10007883b81d80d0058014409a049), (245,0x1c00cc03f81f40c204f026811004000c), (351,0x5a82a413208803e81800b0028), (384,0xfc06a02d413209504302100fa07902c0134092041), (405,0x3841820bf05b82d41520a704c822010a041), (409,0x7c024811408503c0124022009), (412,0x10007883b81d80e1058014409a049)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98903cd82a6406960af1037e81654164e033b88a2814d414520c448195c26c4136e09d704f380d4c1f920a3907f480d640c06041f01df8112416160acd04f68284c142a0a1904f884b24074e105504e980e5c15d6099504c980ddc0a2e05e102e781c0c0812040b03718100a0187001b098883f5c136e122900008180c083e09e704eb80efc08920b0b09b580f8416360fa30093826c4144e054101a380cec129e095501bd80cac073611350660838f413a2097f01d18030c06f609b1020f8279c0daa0ab902048161c13b206d3020140e8e06f6095504a78107c13ce088d088081da410ba087303c783d7c01fe107b0483805dc20ce00f509cf40e6e144e09b104db828ec1302112704e9820f4200a082101f28462206771229098884dac00020fd704db8275c083e03e1058d80d1c144e09b101df8180c13ce0449009383e8c16160fc90819828e41fd2095f0972827b4142a0a1904f880cec20aa039701d180ddc0736071501d38274c11720aeb025a81a94238a0a9081d3c26c407ca12e681d1c26c4024e041f04f3832540d860409035e8499207371229098880004077e0603020f8279c13ae044904db8049c26d60fc9051c83fa407c209b104af827b413e2105501cb840cc16360a27097280cec142a0fd701a383e8c1616037701c080e8c18ce0423021584b9c14ca09a504e980e6c0bc103a387e4826c413ae0a3907f48257c13da09f1082a840cc1f7e060307e284e54054203e5066b8450413a6050b01cdc280415d60399825a8414a072f0603020f8279c13ae03bf022482c2c21a2070b09ae40e56135e0a6881a3c1504144e09b101df8180c083e09e704eb81124136e012705858432c104e074f0891821341086037b0195828e41ff60811071e82e6412fe00c381eb8109408620063853284dda0037131107eb826dc2452000103018107c13ce09d701df811241616136b000d80d4c1ec6035901ae84e2c00c606cd037c82a64059a00c301bf813cc19d60b4d05ab83ae4148606df077f40b360c06041f04f38275c077e0449038a815240e3202bf85b98459a0187136b000d80d4c1f7e122904f3826dc083e131100008180c13ae03bf02248018c0df20a9909c58351c0e3a0715048380d7406b20f6307eb82c2c01da0f97082f80a24210e054102a580f6c1f12113309988407421a202bf07e283fa4072a042302158427c134a04070284826d41f8d006384db848a42622000103018107c13ce09d701df8112400c600c302a483b340e020c2e8061c48a4083e001b09c580d4c26d6131100008180c077e0063010a8408c116e0f6300bb824fc09e6037f084983f5c136e09e704eb8112416160f97076783824060203df029e8152c0186073703a583fa41dae03428061c107c136e037f04f383e5c173e03bf027980d2c116e0177048380d7406b2035300618108c0852042b0846841c415be06c306f6841142086010587708425a01870f9700bb824fc09e6037f048380d7406b20353048b83f1401861193073480b04059a030700828382c225a12f708b883b4c0a7604d504d4845e206030353030180efc042a1023020f8424c127e09e704eb8112402ee08b70704826dc06fe0b9f0767813cc0696035d01ac82c2c068e030081a5c107c13ce0a99036183dd2068f09b1020f826dc06fe09e705cf8275c077e0ecf045b805dc127e0603010a813cc08920b0b007681d2c1fd20a3705c080d0c078e03cd01988030c0e8d0343851a8344c1bf20d11057840cc6133209a102798241c122e073f021d83b7c0ea6001306bd8009c22e202f3097884bdc16cd0329845b805dc05720e69016080b2c02060027009b8229c230d030184d8824fc09e6090701ae80d6406a6091705668284c170a0507097b8144419ae02f309ca8382c08261170810ac12bc26c5006389148107c0036138b01ae80d641ec60353098883f5c136e000103018279c13ae03bf022482c2c26d60fbf003182d240a9204fb01ef8068c2296116680d1c15240c0609d7051d82dcc165e0723036b80fbc145205c300b3c105407ad006389b58006c06a60fbf09148107c2716035d07b184c441fae09b700008180c13ce09d701df8112416160f9701448018c2046093f00bb807cc01fe1069045b82df4171a054b00d181c1407be116d054c82d5c081205870372849ea00c7136b000d80d4c1f7e0f970144848a4262209d7020f80004077e09e707678180c0892138b048380d7406b20f6307eb826dc161600ed051d812bc1fd2006303ca82674132e098504c3826240f360a9907b382bc40dfa070503618421c0af60f7502a08152c07b60d3b037d813b40b3a09d3084b828fc11721287037880a9c02ce0eef06c5840c41502021508214059e13ae1071021d83c6c2086007380b383b8200c709b7091484c4413ae09e7051d83fa4000204af086884dac0036035307df83e5c0512041f01df83b3c0c06044909c58241c22ba104d07b18245c161600ed086a80afc070203a3083c82b2c14be053704d78336419ae051504d2840c420e208c5021183f14018602a1015e80b0c059202cd016780c1c01ee0f7b00cc82eac00b600630474824ec02120f4d02bd801cc20ad02bf89b580d4c1f7e0f970144848a4262209d7020f80004077e09e7076784e2c06ba0f6307eb826dc0c060449015f80f7c0a82054b019480c04136a0a1b05a682bc40e0a059c8180c26dc13ae09e7051d83fa4095e10d107cb80d7406a603bf020f82c2c159a0fc704f68286413e20509077280c020653070f07c440c061f7e09b703018107c13ce09d701df8112416160fc50061844ec20aa059d0578849cc16ad02bf84db8275c13ce0a3b07f48180c083e03bf022482c2c136203db056682954141a0a190392816742501001b891484c4400020603020f8279c13ae03bf022482c6c219e0541015f81b340df2071d07608006c15720717068f4006e0002122901df8107c2622060304f38275c089202bf036683b040e3a10cf04db80f841fae0b0b09b58432c2066001b081180c041929) (ReplayFast.packedGroup 2 0x8b70778801bc01ea00690079806842276113901c0841f41f8a107f04e9810a4073709b3062c40dde1f920a3907df8180c083e09e704eb80efc08920b0b0868812bc1646051301cb82774249605dd07e382ecc0b0e0a17075682934140e09a502e7826bc0e3610528195c0d4c1f920a3904db8180c083e09e704eb80efc089209b101ed80cac130a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x32b01ef815040a96038102578144c06ee079503cd82a640dfa10a681c0c26dc13ae09e7051c83fa40c06041f01df81124120e035307df83e5c06ba035905858408c2266) (ReplayFast.packedGroup 0 0xe061fd2))))
def a9 : List (Nat × Nat) := [(13,0x16a0a904c81f40b0028), (49,0x10007e83c41d80e907083081780ba05a82a414409e04e024811407c), (57,0x6402400f206802b813c0920300178044018008), (97,0x7c035016a0a904c82200b0028), (130,0x35819009004302100f2068028013c0920300178044018008), (179,0x7b839817e0ae053828810c026), (209,0xf907883841b00cd06082fc1700a9053828810c041), (266,0x8003c41c20d50668280132060), (351,0x1f20f107403841900b805a82a413209004302100f00700248104022008), (358,0x3e41e20e1064030416a0a904c824010c0840308124022008), (384,0x7883841aa0c806082d41520a704c822410c07d03c8180092011), (404,0x7c032012008b04202000f2074034016009a04901c00c0022008), (405,0x1e20e106082d41520a704c822410c07c), (408,0x7883841aa0bf05c02d815c0a004c825012008b04001f40e806c030014008203e01c0044018008), (413,0x8003f41e20ec07403901c20d906883081780b005382880f8070), (417,0x1e20ed07303601aa0c406103041700b50520288128054), (419,0x1e20e907083501900c105a82a414e09904402180f8048), (421,0x6c030416a0a40500264126041), (443,0x3c41d20e106a03341900c105a826412408a04302100f8049), (448,0x10007e83e01e20ec07083501900c105e02e016a0b0054829013208904302100f80580248104050011), (458,0x3ec1be0bf05d027012408a), (459,0x3f41e20e1066830416a09904902280f804d), (460,0x8003c41c20de06e0264122060), (461,0x7d82b815608a), (467,0xea05f82ac14e08a)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1000d813f42452131103018107c13ce09d701df811241616136b04db83f5c028210cf05a48152406a60f6301ac80d74271603df01668068c22ce114b018083efa02831229000080efc26220603020f8279c13ae0449000d813f4136e034b07eb82c2c26d60141007a80d5406f6035301c0405062452000101df84c440c06041f04f38275c0892001b027e826dc06960fd7048b82c2c26d6037f01e38254c136a0a0f039b81ebc0f8a07b305a6833a4038a01d500dd805041d9e01cd01d88425c042a1045081183f14127e0b8102038141c0a2203968203c135409ae053a81e3c48a4000203bf09888180c083e09e704eb81124003604fd04db80d2c161603c701a980f32078f037f098883f5c136e0001000d813f424520603020f8279c13ae03bf022482c2c26d610cb08198071403aa0ecf00e683b04042a138b081180c04127e03df02a0814f4078e074b07f482e04068503c781bf80efc206601d5020f806ec212e104507e28279c173e014100e2813f40696091704af827b41432110905cd8100c0a0e0397897b83364060e0a4f081840d5626220fd700008006c09fa122903018107c13ce09d701df8112426d600f501a982c6c19920541061a81b0c200e084a807ac432c1f7e01c508194006e2452131104eb80004077e041f04f382c2c0c06136b000d81e9c0f9a073b03cb8257c078e0961007a81f7414720cd301aa816341b460ae706a68145c19ae0c5881aac006c26d607cd03cb81e9c0e76095f01e380d440ee60f63091484c44000200f503ee80e5c0fa20177045b8275c077e041f04f382c2c12c20a390669834ec22de07d5030181124120e035701aa81ce41b7a0f5f05fb81f6c2366040b07dc8497c1e0a00f30065403d60036136b03e681e5c0f4e073b04af80f1c06a2077304b080d541ec6073906de83d7c17ee12290988800040c06041f04f38275c077e04490585803d41472070503928334c198e10c7069d81f540af610bd0165c12bc0fa100f589b58006c0f9a079703d381cec12be037b04de848a42622000103018107c13ce09d701df81124161600f5027980b2c0b220ecd057881b0c0de609d901d88374c07d709a9056f40b2e0036136b03e681e5c0f4e073b04af80f1c06a20773091484c44000209bd04b0803d409e603fd03e8822dc127e0f6308b98279c077e0b5503018107c13ae0449048b8258c06ae037b058581f6c247e0ecf070480fac06860a11003480ec4080609a9037c8031c0d6202cb021180e46134a0adf020340b2e2452131104eb80004077e041f04f382c2c26d6001b03e681e5c0f4e073b04af80dec09e603c707b180d5c06a20773030181124122e09bd04b080ff40fa207db0767801a4076209a9091f822dc127e1173048381ce41b7a0f5f05fb81f2c072211b503e98003c004e02c1017980af425ee02a108d881f7a019702b9016080b2c249d006983018275c077e044904838032c00d20ba50204c03e4235d040384f38107c081209d9027980efc07620eb904d48100c134a0adf036f8101e09aa09fd029d40fae003607db091484c44000207a7039d81e5c26d607cd04af826f4078e0961027980ff40fa20603020f8279c13ae03bf022480d440ee6090707b181ce41b7a0f5f05fb82c2c13a60d3b02058101c018e06fd01f580ae208170db70618815fa080f122904f384dac003607cd03cb81e9c0e76095f020f82ae40b12037b04de81024262209d7000080efc161603c704b08274c13b607db01a881dcc09e603fd03e8822dc1ec61173030181124120e073906de83d7c17ee1305075c81f2c08061193037080fae058210ba807ac48a42622000103018107c13ce09d701df81124122e001b09b581f340f2e07a7039d8257c078e035103b98241c12c2035701aa83d8c137a07d501f5813ec07fa07d10852841a4127e01f3045b805dc16fe00f506db8382422d503fd83018107c13ce09d701df8112416160a3b0868812bc13a60d3b04ed815ec0e2a070d083183c0c0a7103eb800d81f5426d607cd03cb81e9c0e76095f01e380d440ee6096107b1826f42452131100008180c083e09e704eb80efc089207db091f80fac1f2607d081f5c26f40c06041f04f38275c077e04490585828ec095e09d3069d82cbc0af606fd086040f1e00360739039d84dac0f2e0dbd07af82fdc0f9a07a704af80dec137a12290988800040c06041f04f38275c077e0449058580ea4120e03c703ed80f340faa00c303ee83ee407aa07cf000180e5c0fa211b300bb803fc049e125f0353839a401e6106681cbc28e413ae03bf020f8279c161606030868812bc13020b23028980e5c19a60c59024a80f6e140e0cd681eac28e406f609bd03018107c13ce09d701df81124161604f9025883324076a06cd0361826a4081209d9085b4030e2452000109888275c077e041f04f382c2c0c06044903d381e5c26d607cd039d8257c079a09bd01bd80f1c070200c281e6c0dec137a03bf020f8279c1d821113036182ae408120589035e83ad2078f03bf020f8279c1d3604fb036180ed4081206bd04ec8103415c50381820f8279c00a2070501d983214081209a9035b81034072100c389b581f340f2e07a7039d8257c137a07db091f81f5426220001091480efc07520603020f8279c13ae0449006180e040fa20f9303e740ea60ee603a384bc82be207030603020f8279c13ae03bf0224813e409620cc9036181b3c216900c383ed84dac0f9a079703d381cec12be037b04de848a42622000103018107c13ce09d701df8112414760cd50257826040f9e135f063f842e408b206fd068f4006e0002136b0988848a4083e001b01958030c0203010101a9844f41f910101891480004077e131103018107c13ce09d70224826dc09e6034b01bf82c2c26d603e10760826c4020206c3098783f241572040902c4849b2065709b7000084dac2452131104eb8107c219e0549019580f7a0187001b098883f5c136e122900008180c083e09e704eb80efc0892136b006180d4c1ec6138b07e4828e40701) (ReplayFast.packedGroup 2 0x7d70013846d403ab000f03e9406ee0282136b03e681e5c0f4e073b04af8030c06a2077307b1848a42622000104de8006c09fa096101fe81f4402ee08b7049f8180c083e09e704eb80efc08920907039c836f41ebe0bf701bd8258c06ae0917092e807540376123f0767807340faa03b103eb846d4080e07d3097b80c06001e02cd81798009a0283))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf5f07b180d4406ae096104de80dec17ee077301fe8241c037607db00a783a2c0b220e5105788291c081e127280a7c1dcc0fa20177045b824fc0faa0c2d00de806cc029e) (ReplayFast.packedGroup 0 0x61c030c12be))))
def a10 : List (Nat × Nat) := [(13,0x5a82640b0028), (52,0x3c41c20c206082f01700a204c824811408504001e409a04901e0064022008), (97,0x15f82000f107083601840c105f82f01700b50540288140099049022810c07d02c810405000a), (101,0x7c032012008003c81d00d005802801240700300088030010007), (122,0x1f00d40640218108059), (128,0x1e20e106a82e016a0a904c82180f8028), (160,0xb505482640fa028), (234,0x19c0a8014004401e007), (357,0x1e20e106882a0098028), (358,0xbe82400a00300088038018008), (384,0x17d048014009e0300088030010007), (405,0x1f20b505482640f8028), (456,0x2000e106c03541880ba050027813809404902280c0054), (465,0x3c41c20a0048822010a010), (468,0x7883841500a00440214050010), (486,0x3841aa0c105f82d4144099049022010a041), (490,0x7e83c41c20c906082d4132092045022010a07c), (493,0x7d832c1820bf057827012408a), (501,0x7083741aa0bf05d025c12408a), (510,0x7883841b00cd06082d41480a204c824811808a), (513,0x4001e40e106a83101820bf05a829014409c04c825012408a02a0104068018), (515,0x8003841b80d806b83541880a004b82500c0054), (516,0x5041e20e10610288132092045021409a0490180080022008), (517,0x2000f807883b81d80b005401a4092028)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x779021f8241401821181006c837c4239a0f488244c2754057211930063810fc138e09cd06bc80f8406e203cb03bc4115e06aa095d04ab8256412b60789022b849841c1d0485819580d3c12ba095704ac8256c13aa0421000081ddc101608090707824ec03ca010102358271c13920b33021f80dbc23d20b3b00c6840aa08d7095904ae8256c12ae07770707804041016032b0719835e407c207e1098380f2c120a045d889081fe206ab028901958257412ae095904ad8275406aa0919022e8079408d6076107d283d7c17f208d5001b811c418b60e1306fe82cac165a0b1d04e381fc4103a12fd021f411c613aa00c70060810fc103a046d84e3831f208d7032b04ea842bc1d1e090b021f80c14138e0b9d08cd4117606aa0919014480cac12ba095704ac8256c13aa075d03dd820c411021317049d8242c116608d5001b8115c24c20b9d05a38092404860b2d04e380f4c1f9607ef021f803041ce200d9068d80b14014e00fd017b8306401ee11cd00ef8232c23020ad504898116600b60f4e822bc4c5c006e08d50440824640512032b04ea8053c1d2603e100638271c087d0355814480cac13aa080b0404842bc1276090b00f2810fc11fa09c7017482e7406a9043f822483c3c0c0d043580358019400ba01e500c58242c127610af014480cac23361121077a80a14060a00cf011680ba415b60915049083d420037000101de80f040036088904068220c10e2078d01a8c0d14081d001b81a8826ec11b209c304e48272c077603c101de80ee4069e095d044e8255c12b2095b04ea810840002032b000d821bc10da0755040281e1425aa093b04858062c1232028b07af82fe411660435093082d1c049e0249012182cb4163a03d104b580f4c12de084303f58205c1f3e00c104308114c03d201f1021f8214c157e048509494114e215a0da4821fc21841086095d041481ed412b6095904ab81d5417ea0f61066282f0c17920bcf05f38224c17ba01dd00f48214c09460cd109538333c17c6086b044c80a9c17e602bd06fd824dc182d04358145824640f0a086d04378062c1216093b03aa820a40f6a032b08cd82e4404e60285016a80c141baa00c906cd83f6c044a0e4b06a08358405de0913049b8233c03de0941018583d741a2a0874800dc0cac06a208d904e380eec078203bd01dc80d3c12ba095704ac8256c13aa0421000080a24086a001b03c5834bc0ee2072b03bd81ddc18f20e8f00f282fd425b20919018180bdc1e820f4301158089417f20181001b837c40efe0e71006380324195e0779022581e1c085a03bf810283daa00370289019580d4411b203bb01e080ef4069e095d04ab8256412b609d502108000406fe001b048c80efc03ca040f03b0831841f4a0f5f05fc800dc087e0dfd05a182cb4163a03d104b6825bc0fe2081d0481803041ce210ed011980b141092022b015e84c2c1ff2117c821fc0cac081e091901448257412ae095904ad8030c18b600c1040e80e1c085a042901d78222c0fe2133f0481821e421da04ef042440efe000203bd01e080cac0512037f048c8006c06a208d901dd80d3c12ba095704ac8256c08420881098b824ec121608b3001b80e0c087e126105a38093c165a0fcb01df81fba087f1317001b822041216032b04ae8255c12b2095b006183a4c0182081b01c3810b4085203af044381fbc1de610d7021dc21dc09de0846821ac0a2406560351046c8270c139603bb01e080ef40772034f04ae8255c12b2095b04ea810840002043f03038006c0f160d2f03b881cac0ef6077707478079417ea12d9048c80c0c05ee0f4107a180894199a0bf900c0805ec0f06003703bf83cd41ce20cd103bc8107e163a038701e580f1e1a6e0f68800dc0a240656035104dd82364077603c101de80d3c12ba095704ac8256c13aa0421000080dfc1232001b00f280f1c165a0b1d020781d841f4a07f1040e83d7c120600c105fc843b41be20037085582124046602c500cf84d14045602bd00cd8069410f1040f80f283a3c081b018b085640f1e03ca032b014480dfc1232034f04ae8255c12b2095b00808030c072e0761063083e941ebe0bf90459800dc18b600c1040e80e1c1c0e03af0512840e40aa20d6106ce811c4058202cf04788325c18920e3681cbc242c03161270800dc0004077a03c1019580a2406fe091901a8823640776034f04ae8255c12b2095b021082204262e093b0485822cc006e038301cb82d0c165a001b07e581fbc049e03bf8060839c41f3e0d1b01628218c03e6119d042b40e5e262e003704408242c12760919014480cac137608d904e48272c069e000101ec804041d2600c300608206c070e0e0701d78289420720fb507ee8367408ee047300bf80e0603f20491042b40dfe12ae0959040581d0410120d9f04858062c03ca037b87af80d5e21560bf881a8c0ef4069e09d5021080004165603e101a882224101a0883043881e34068a0fad07478242c06ab030508cd40d46079603bd008080cac0036086f04368205c100a0785049d8242c0316034b806080d1e05160b908195c0d04067e0880800dc0f2c078203bd01448006c0f160d2f03bb81de41d1e017781838464a0037028901e58257412ae095904ad8006c1232014f00f2805dc1d1e076107d2820741ebe00c108c982fe4037702c506f8405de0606030701128464c0316081c80a7c4c5c1f9608d5001b8050601820c5a8080c49841bf900c381448246416f20031006480b14060e0c5b06f8823d41aba1316800dc1fe41016080900c584c520003122904f38107c262209d709b5800040c0603bf058581124003604fd0061804040f4e07cd039d81e5c0fba116f04af81f54137a037b092e81f6c198e058d08bb81b0c15e20eb703e5404060186000109b584c442452041f00808030c0656131107eb826dc0002001b027e848a4077e136b04eb8107c01ea035301f082c6c19920c3501a34030e0002001b027e848a426220603020f8279c13ae03bf022482c2c26d6014103d381f340e76073906de81e5c0185) (ReplayFast.packedGroup 3 0x115e0842034f019580004100a045701458246410de093b04368257412ae095904ad827541216018b05c884984173a0b47012782cb4163a09c701e8825ac07a6096d04b78210c0fd60817021f84a9400de0d770229809ec046e01e90135839cc1a82046d88c18214a08af09d5006380304087e046d040b40d560656001b01a78257412ae095904ad810840002028901aa812141232045703b083e940f16047107af8383c17f20101046a800dc18b50457848c80d540512032b04ae8227412ae095904ad8275408ae0e8f018380bd405ee02ff05b78122424c20b9d05a38092404860e0f059682c74138e03d303b881cac0eea))
def a11 : List (Nat × Nat) := [(0,0x2d4132028), (13,0x1f80f807803801a80c1054828413208704201f40b0028), (97,0xfc07c038016808704001f40f206802c015406a019), (128,0xf007482a40f2069), (160,0x7c02d010007903a01a00b003c01b80d4048014), (167,0x7c03801680a9053821c10808003c81d00d006002c0154078035), (187,0xbe83e010007903a01a00b0037), (221,0xbc82d00e805501e00e006a005), (405,0xf007002040fa079), (419,0xf807802000fa07903881b00d005802800e006a030), (421,0xf807802000fa07903881b00d005802800dc06a030), (424,0x1f80e003e81c40c205802a80d4040011), (426,0x3f01f00f007003501820a904c821c10807d03c81600aa028), (427,0x554070035012008a04202000e806102e01600aa050018008002200a), (445,0xafc0e006a024812008a04202000e806102e01600aa050018008002200a), (447,0x3c01c00d405a024010e08404001f40e805802a80d0040011), (448,0x1d80e0068031011807d03001740aa04c), (459,0x3c01c008003e81c40d006102c0154040011), (479,0x57f07f01840be057), (483,0x7503a41920c205f02e016e0a9053028812c036), (518,0x17d07002000e206102e0160040011), (519,0x3f01c008003e81c40c205802a80d4040011), (527,0x7503241840be05c02dc1600a9051026412408a044021c06c028), (538,0xfc07c03c01c00b803e81e40e206803081600aa034014008402200a), (541,0x1c00d904c81800ac048), (543,0x3f01f00f007003041780b80580280100040), (553,0x7e038010007d03c81b00c205c02c014006a020), (555,0x7e03e01e00e006a03041520a004c821c0fa07902c0150050011), (556,0x7203501980c805a0210104074022010807002200a), (558,0x1f00f005b02d010007d03c81c40d005802a8140068030), (565,0x1f00f007002e01680b0054829014008804381f40f205802a80d0050010), (566,0x7f835018c08e03881bc0c205f02a013809802f), (580,0x5e01f80f807803801820b8054828011008704001e40e806802c00d4050010)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48f0235824640512032b04ea81084000200c108c980b5405a602c50183837c41bce022105c8809c41bba0909018883c3c2645022180008108413aa034f000d8054413d6048f0235812c4065600c105b8812bc127601e501448464c060e0de7048c80b141be20c33016180b54113a095704ac8063402f6016907ef80884065e090903688019c00be00f10986824d408e61323016b83b9c22a202530457822ac096e0c168239c28f4123202890060800041be20c3304f580d3c12ae095904ea810840bea044f021b8109c08660dcb026083a4c08e604a88260c227411b208e306bc80f84257203d3039581dd4010604bd87a280062065f0a3d048c80a240182000108c980b141be20c330197827ac069e09d50210811241e1e044d02eb84c8c054200e7016c80b5c06420253012c812dc1d2604a90615811ce007a096d073e8353c07c20b430239838a2096f089d046c8235c1c66073d07a4412be12320289006080cac232602c506f880b2413d604b7099183c3c0bea09090257412de127601e5019580a242326030706f380b4c04560921048c80304058a0df1016a8227405b61205010880c4404de08eb0749812a4006a0389088c412c61276001b04f580544091e046b048c80a240656034f04ae8255c12b2095b04ea810840002131703c48053c11aa0037070780f8418b609cb04e4826ec166600c700608032406de037103f7811241e1e081b01b6825a4120a05d7044382e5410c603b30773811dc02e20383013b80a0c108e0ba702a8812ec132a009f056883bf4144a049305a881bac0831046b814480cac069e095d04ab8256412b609d50210800040eee080b0404811ac1c1e0b33049d807941392010103f080dbc06e2090501b6806341006127105c882ef401e6049587878203a091f0151014480cac003609eb01a78257412ae095904ad8275408420001024782464092a076107d283d7c17f208d5001b812c41bfa0b2d058e81fc4103a00c1073880b1401fa02bd097e80a84096b0f0f0445412c612ae076104ac8257412b60fa507af82fe411660037046a8220403ca0919014480cac069e09d502108316c018e00c1006483c3c103a088b05ca80d540056049f043c813bc10920e1705cb812ae02120c02824fc0a241c36020501698377206ab0881090280d52092b09190195827ac069e095d04ab8256412b609d50210800041276090b024a807940316049f093082e74168e024f059682c7411b2096d02558413c0fc604b10037801ac1e1e0d7f0411813bc15e608188258c27ac044a0285011b809ac04b208230787817d4018e04af807b810e4089d04ab80c5807941216093b014480cac018204a9013b808cc058a02f7013580894057a0de70184801bc00d602a70787835fc10fe04ef0427412a612320e71061581296007a03b2824fc062c03ca090b049d82464065609eb01cb8466c1fba006f002e801941a8e0285018283c3c0ba6022d06f38248406160941094d84c8c0ed60dcd06ea81fdc11b608dd09094125612760919014480cac069e095d04ab8256412b60421000084c5c11aa0037024a84984168e024f0596825b41f96084703f7803041ce20277016284444057a0863015080a9c0552088708e7821da092b1317001b823541216093b048c80a240656034f04ea8108418b600c70060803241e1e044d040d82e54110e042903f783bcc1dce0877013e813bc108e131307104123e02a2028901958006c13d6034f04ae8255c12b2095b04ea810840002080b03a0820241b3e090b00f28062c1ebe0bf9006784984168e024f059682c741706096b01e9825b40ffe07e103fc8122406fe10b101b98004e0026048b82558200a091307e104058062c1216006f003583c3c1afe047f8407813bc233208068067c202c1012018b00f28242c12760741014480cac072e119b05c8844841fba006f002e8019400d6028501828033c1e1e022d0407808040616124107a8405460512032b000d80d3c12ba095704ac8256c13aa0421000080ee4077a03c101dd805441a5e078b03b881cac0ef60777063c8079425b2091907a182fe411aa0037024281dfc0912126105a382c7412de07790738808cc033e022500cc80634022b0115023f4122612b20957039582fd41e820777048c80a2413d60c5b00638030401920779065783c340f0e133f07b541216030201090238c08940877023f00cc40546077603c101de80a240656001b01a78257412ae095904ad827540842000101bf8246402a2076107d28220418c20f5f00f282fe411aa0037021d837f4165a0b1d03f882074120600c10738843b4215602c5042484d14057a04578153821e208770037046a8220403ca0919014480cac13d60c5b0063803040192081d01c383c34075e088b099f80d5610f204ef08788212202a3000101de80f040656028901bf824640776001b01a782574113a095704ac8256c13aa0421049d8242c06aa126105ce82d1c049e0249012182cb4163a08d900a88079403160225085580a140466023f016980c0c24ea026b05b78379c0182093501708359c186600a3015e830a41e9200890150822fc05bd01518485824ec12320289019580d3c262e0fcb03f7800dc116600c1073883e7c058a015104318467410ae0a9d07b640d56121603bd01e080cac0512037f048c80eec13d6095901cb84c5c11aa0037062d80e0c018e00c100648206c070e0f0d01d78221c06aa131300b7832bc10c60877076a83bcc0fdd0355819580e5c1216093b013483f7404e6029f06cd810ea0037034f04ae8255c12b2095b04ea810840002001b01aa82224101a088305df81d940f860839043880d141232029300f283a3c1cca0305017b80bfc11320e3907af82fe411aa003707388066421160109008880f841686084b042d8271c1f5a043f04848466c1d4a078c81aac006c069e095d04ab8256412b609d5021080004065603550437821b4100a093b01458115c0f0a0e0f00808122405aa030706d2807a410a6097d06dd8397c06de086103f5806341ce5) (ReplayFast.packedGroup 2 0x1a5079e823041eb504cf80c080cbc0ef2077f03c882e8c18ea09050264c3bcc0f0d04c580f2824ec12320289019583afc05aa02d3016280c1c1be20de70991812bc1746032f0138812de06220ddc8197c256c065d04af848283b9a08e709eb04ad83c3c0bea00c70484831c41dea07790197c06341ca611d48110c12c403ca093b000d827ac02a2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x32b01a78256416da127107ee809dc05060285018282dbc1bba0de704668248406160941041184c8c0ed60d3901c380f2c11aa0037020c80ecc013e019b037680e0c1222) (ReplayFast.packedGroup 0 0x4d3849d824640512))))
def a12 : List (Nat × Nat) := [(9,0x68832416809101a00bc02200f), (13,0xfc07c03c01c00d406082a413208704201f40b0028), (103,0xf807803801820bc05c02d01600a003e81e40d005802a80d0050011), (138,0xe8068032418c08802a812008a005), (168,0x3e01e00e006a03041520a104c821c10807d03c81600aa028), (272,0xf807803801a80c1054826410e08403e81e40e206802c015406e028), (407,0xb0050024411008703881840a2010), (426,0xf807803801b209904001fc0f207403801a00b805802a8080022005), (541,0xb083500e805c02c0154088014), (555,0x1e00d603c81dc0e0037), (565,0x7c03c01c00c105e02a414009904381f40f205802a80d0050010), (568,0x70035010007403081700b00550280110040014), (569,0x1fe0fd07c03c01820b8058028013208804382000fa07903881a00c205802a80d806a010), (575,0x7f03c01b20c905a02b813208003881840a003701a00c005e026), (578,0xe006a02000e807103081700b00550248080028005), (580,0x3c01920c206082f01700b405802b814e0a2050026412c09204502000c203701a0098042011), (581,0x1a20c905a024409c034), (583,0x3e01e00e006a030415209904382100fa07902c0154050011), (586,0xc105e02e01680b005001f8080034), (591,0x3e01c008003f81f40f2068030815c0aa050), (594,0xb8050026412c08802a80d4030015), (596,0x2680b805a028013209604401f40e805501c00dc06a024), (597,0x149042015409202400a0030010005), (599,0xb803c00fe07903881b00d002f), (600,0xf807803801a80c1054826410e08403e81e40e206803001600aa028), (602,0xf006082f01700b005001f80e0040), (603,0x5801c008003f81f40f607903781840aa050), (606,0x11c04e021008803c010007802800c004), (608,0x4b819a0b805802b81520a0044021c09c04201f00c00500250110078020004), (610,0x1fc0f807803801820bf05a02c014008804381f40f207103401840b005501c00d806a010), (612,0x1f00f006b024010007f03e81e40e206802a80c005e010), (615,0x1fc0f8078030417e0b8058028013208804382000fa07903881a00c205502880d8030010), (617,0x1fc0fd07c03c01c00d405c02d01520a004c821c10807d03c81c40d006102e01600aa05001b00d4060018)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1703268215c0c8e064f0431819541d020981022880e7c072603a1001e839641c020481030e8187c0c320f69032f821dc025e0c6f06318190c063e0635040d8319c079e062d03f78189420160ef3030a81a04110e033f858f810b40b52067d031e8106c153603ff02008111c0bea09a50317818fc0cfe052902418199c0c96060c818fc21dc10ae075d04a78253412a20e9f07af82fdc10120831049d80a24065600c108c984c34054e0079002183a4c058e02c50168806b4035e08d7053b8064c0112008d018f8221c0aca0b1f029980464087a044302f640c7e223a031d03f780f0c016501198060824ac1136094f04a880c7c163e033f00fc84bec1c0a0119049a80b8e05c60d14819fc253c12a20d5505268120c015f0cd9064d4005613aa04210000800541f2a0fc3081983efc067e093b00f280a24003600af08dc84e2c189603bd08e08088401fa126105a38093c07ba0b8308658271c06de037101b68410c04e204ef084b8358c050a041f07398242408470f2708384107e20660fc307ca82754177a103107878031c18ba0ac70173c3f1405bf03c30838409c61f36102904af403f60002001b081980a241f2a033f04ea803f4121209050838809c423260fc506338271c1b99027187e1807941f2a093b019f80b5405a603070138837741b4a0de7018883404206100fd87e1807941f2a093b081980cfc1dea0fdd089082db4018e00fc8110c312c030211d507528432a015f0001000a8006c1f7e0fc300f283e5412761033019f827540842090b00c58044424c20f9905a38093c07ba10cb04e382364015e022107e280f3c07861071016f842bc0da20c75084b82bcc1a061030816fc41c41f860f9500c58242c03ca093b078781134206204150209810bc13ea025905798410c15ae10970109813bc1545022187e183e540316090b000d824642066028900f280cfc01820221081883c3c00de02c98112808dc18d200f68110c03040316090b0144807941276033f015080af41c0a02d50169812dc04d500af87ca840cc1f7e001b00888090c04920fc300c58242c1232028900f2824ec067e09d5021080ef4078210ab01128103c050a02d30181809ac1bce09350170802bc1f8a03c308388097c04b2103102fa83c34085a00c702f881c9c057900af8169808dc0466023101178006c2066115d00608359c057a0c6906198028c185202a1007b80224015e1031016f817d41bd208bf0894841c202230fc307ca8062c121601e5049d840cc067e0397089083f74233603c10037803f61f8a02850182837741b4a0de706f180c2c2061001b83fe81d0c19e9001584ea810840002095b04ac8255c12ba034f000d800541112080d044182efc0eca07c3041c821c4068a029300f28399411320e3907af82fe4006e00a7007e81e341c1e032f026c83eb40fe6090505b680a0c0332010900888212c02cb0ea5042d403f610e2080d03b2820e40f860bbf0732822641c720f5f05fc800dc11aa088300f280a4c1232088901a2824ec1216018b0459803f424c20b4305968422c0fe60e71013b808cc033e02f7060c809ac044a022d00cd80bc411b608dd012c8017400ca092104a380b84242500fd8485800dc11aa01e5014982464068a093b01cb8466c00de005d0032801ac04ee02830182837541be20e71004f8066c05e2090f00668248c1ea100a784388220c077a03c103c68242c031610aa800ac006c13d6034f04ae8255c12b2095b04ea810840002032b0053821bc10da0805049d80a2c02ca001503c28383c065e04d9008081fac120a0b9105b68031c018202d5019683c3c089a081706b0821d4085e038701e580a7c04b2086b065f8218404161197017380c8a002b0001040280a2c1232086f04f580d3c12ba095704ac8256c13aa042104858062c002a126105ce82d1c049e0b2d058e8236407a203d304b6825bc108607eb040b84a941e1e06d10037835dc076600fd0356839c2002b086f00c58242c000208050145824ec0eaa082903da827ac069e095d044e8255c12b2095b04ea8108423360b91013a80b54018e00c10064835841e1e044d040b840e410ea04230214810bc163a038701e582e540832029d014f81fac07c2086b012c826ec09de084302a88284408d20405058081a74002a0ee9003e8001c1ff9016580008029c100a028b048c821bc12760755043680cac003609eb01a78257412ae095904ad82754084203b901de80f0407760785096a8242c03160f5f05fc8059424c20b47012782cb4163a096b01e9825bc108607eb08258205c10c200c10110845fc09de086b094e80a9c0bea1341015e80b241aed022183c281d5410da12570429405960f0a08b304378062c1216028b049d8255c12b2042108cd82e4404e602d500608366c004a0d61040b8210c207203cb07038411c02a3042905db4029e0656001b04f580d3c12ba095704ac8256c13aa0421000080a2402a2048f023582464014e076107d2822040f160f5f00f28383c17f20101046a800dc18b600c700608032408920f0f040e8175c1116038701e582e5407660d2d063082724175e037101b6811dc10ca084900b28082c0212043b05694029e003609eb00a88123c08d60289019580d3c12ba095704ac8256c13aa042100008088424c20b9d05a38383c165a0b1d046c80f4c12da0771039581dec0eea077905fa8241401820f410254838e4058a00a7044c84604057a0dcf0150847341ed600d90787408861276001b04f580544091e046b014480cac069e095d04ab8256412b609d50210800040962022102398133c018e0909026283bd41b12044f00c08063402f60169019781c840bae05d303bc81dfc0f02078307d88107a099f042104ea80d3c0036032b00a88123c13d6046b02588088408e601e5000081134098a00c902678134c120a0ba3026a8465c093e04d903f181fb40fd2038701e5832fa09b3034f04ae8255c12b2095b0599838ca09af093b014280b4c0606027106b080c2606120de6826ac208c1b9a07f68269c079409a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd04318215c00060d990423810bc1d020e5901c9800f41ed2041b01ffc1004013d031f81958108413aa001501a9826e407ba010101e080e5c0eba094f04a6825441d3e0f5f05fb800041012062101de8185c077603b9048580a240cea0ab1033581a1407c2061104aa8254c0cf6066103348196c0c7206730319818a42626017f00c3805bc0322) (ReplayFast.packedGroup 1 0xc7e072e075d040483a7c12320f5f05fb80c7c1fba112105b68206c04e60275013b8319c079e1039081281fbc1ffe08b90479822dc1b06))))
def a13 : List (Nat × Nat) := [(10,0x3e01e00e006a030415209904201f40b0028), (13,0x5a0218108034), (83,0xf807003501820a104c82000f007403881700b0005), (87,0x3fc1f40da06082f01640aa04f027012408a), (126,0x7c03c01c00c1054828013208804302100fa06802c01540a0028), (136,0xf8078038018209904302100fa06802c015406a011), (140,0xff07c03cc1a80d006783341880c105e02c813c09c04282000fa07903b01bc0d8068032017c0b405802a813009004201d00dc06a014), (168,0x6a03381820bf05b815002200f), (178,0xf806482c014009104401e0098010), (272,0x1600a2050022010c08403881840a2010), (312,0x3a01b00b8051028013208a0440218108048), (356,0x1f00e005a02000f207403081700b005002080f007003701a80c0048020), (367,0x16e0a9053821810802e), (369,0xa283fc13c09c04902280fc07b03901a80b403a), (371,0x1520a7043021006c02e), (388,0x2f808003f81f40f207703781b00b8035), (399,0x1f00f007483801a80c206082e01680b0054829c1480a20508264124090045022010c08504001f40f207403881a00b005501800a0040011), (415,0x8003fc1f80fb07d03e01e80f007703b01d60ea07483a01ce0e6072038c1c40dc06d83681ae0d406983401980cb065032018e0c403fc1e60cf06683041700b7050827813809604902280fc036), (511,0x2680f305b82d016607401e00d4048014), (527,0xf807803801820bc05c02a414e0a0043021010007403601700b0057028013c06a030), (529,0x3041780b8058029c14008f043021008002e), (618,0x1fc0c105e02c014009903f010006c02e), (619,0x16107c03c010007f03e81e40e206802e01600a0035), (620,0xb805782a4140099048821c050010)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95504a78254412a6044d021f8112418e605d500be8089400d60daf064282e9c12ca018f81d38274a02fb0231016980c0c0106007d06b0823a40611008f8195804041016088100f2820740056016b03b08253c129a095104aa8254c1f4a0f5f05fb81fc4001a0903041a837d41132089705eb82f5417d60bf507b081efc0512035304ea81084085a0f0f06e48378c139e09cd04f48279402fa005d0032801ac17f6018f02f38127c10f20daf064280e2c1092055104b38106c14160405034f8023c20760e49042c814841cd9018f844082544129e032b008080a240f7e08350405807940fe2090303b08253412aa095307d283d7c17ee000d00b5805f400d60065002e82074123203530128823a411ea093f049c824f4170e018f042482e9c0aa20d4f00018282c1442003d00ff80bb4060e02f5017b80bec1ac2007f004f8368420720945012ac24c4214501ff84a88253c0ec20bf507b082fec103a083504aa837d41132089705eb82f5417d6088100f28202c0f7e095300ff821e4071605ab020d81014122211eb0724824940a420b5080ffc21240ec2094f04a68254412aa095307d283d7c17ee088100f280a2406560da100928095403420c0b06b0806a60352019a80c7c2074110201e50405824640512032b04aa8253c12a209530740800f403fe02ed018180c1c05fe0ddd00c78358203ff081d01a9831d410f207f104408079410160919041a81efc0512032b012a83584053602a50542807fc1bba023100418243401d501ff81a9831d410f2080b03df82554129e095104a98063c03fe019f08f580ace1222009e812ac1fc4110207bf019582554129e095104a980b4c05860ddd0041807fc121a11ea8128c20740ec2094f04a68254412aa095307d283d7c17ee088100f2824640512032b01a9835741b3a0303017f80bec20720ddd07fc8063c10920d4f0001800f41c5e0da100cd804a4023e0943048f8086e055e02b3010d4063e06a6095504a78254412a60c75043c80694033a019b022a8060e06fa0e3c80bec2464044a0453011880b4c060608e9049c824f41ac202ed0041801fc1282030f0486824c418520a8500758230c117a0d1480b5c031c00de12b1075f400ae110201e5040580cac12aa094f04a88254c13aa042107f98060c02d6017d00c7800ac10ca085904c083a0408a20375001e8380410f2133f0445810b401ae09cf04f582b0c1a660ac0806bc07941232028907878113c018e05f5075f8316c060e1034805cc2544129e076105fa83d841bea089904408202c106a07bf014480cac06a6095504a982754084200c108c98380c05a602c7016280c1c01ae131506ee801bc00ba006500358081c1e1e044d04458105c0542049f03598039c01720879004483214042f037508f54081e03ca091904aa8254c13d609e906ae80bb417f608f5049083a1401df091100514035e1102095504a78254412a60ff300be800ac10b200d701ba83a0201b3000100678202c084209d5000a80d4c137203dd008080f840c66062901e080eec01ae081d063380f3c0fe2090303b08253c129a095104aa8254c1f4a0f5f05fb81fc4001a06130312818b4103a03c101de8220403ca0289008080cac0cc2065b04ea8108421da00d90112808bc046202d3018183664204a02b90077823ec11ce0d5d06f3801fc13d6031307868222a01b30849068b8191c103a063501e081884077a061701dd80ee40ec2094f04a68254412aa095307d283d7c17ee08810144819d415620101033580cac0d0a03530308819ec0cd20421031c819cc02d6017d00c78193c10ca064d042c8195413020e81022883964073e039301d0800f41c020f690240818740c3e0619032f821e4025e0c6f063184cfc0c860681019f8222a01af088100f28202c123207bf014480cac12aa094f04a88254c01821193098a80b4c058a02cf07f98060c02d6017d00c7808ac10ca0859074081144007a0e0100cd8316c14ee087900c9823cc011202070607847aa019f042104ea8005406a609b901ee80404065603e104a68253c12a20001049d8242c063e00d700f28062c072e119b07ee8448400de006b013a80a14060a0ddd0067835741bce09eb01858351c1e1e044d03b58175410460f6b026a8104c085e03f101e783d7c07660bf704b28003403e900cf819580e5c0e8200cf04f5810d201af031f0485824ec084209d5000a80d4c137203dd008080cac07c20a2704a68253c12a2000103ae820241d3e091907af82fdc01ae0fdd089082db41036027501828319c079e07ef000680364110e0259003e831cc061a09eb056a403660eba094f04a6825441d3e0f5f05fb81fbc001a010101958242c1fba1121040d840e416da03050140809f41dea00c9006382464127609d50210810b41e1e0de304e7827341b4a0ad500fc807cc061e0857006c8211c0aa20003009b82884023e018785608218a01b3085703f781d74129e094d04a883a7c1ebe0bf704aa8254c1b5e0451055f821dc15820fb7043183da404ba012d02e4815a402be021702f44035e0eba001504a78253412a20e9f07af82fdc17ea0f61000082024106207bb018f8242c084209d501a9826e407ba0101019580f8412aa09530989805fc030e016f00c88215c10c609810740811441cb20375001e838041ed2087704958036410360c6701e781fbc001a0ef304438035c139e09eb056181244090600dd80fc8148201af0919049d80a2418e20f0f02fa8031c05720d89074980b0c060e025501288238c11ae0083059d8360401ba00d707c84036610ae0809048c8242c12760289019582754018211930153801e400860e93016380b0c058a03070471829dc01120401006c8221c223a07ef01e1829f418bd040184e7827ac092201f906d24036600f20be5041881eec051209d50787803640fde03c302198317c089e00db02fa82cec1b0210e4806cc0364001a00b3036e8020a063f090b01448108413aa001501a9826e407ba0101019580f8412aa094d04a78254412a6000101de80f04063d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1501a9826e407ba0101019580f84144e095504a68253c12a20953000080a24019e076107d281efc1016088107af8246403ca0bf7006c802e4103a0c6701e781fc41206000d0015805ac011e088b024f821e403fe09eb04f4827940c0e0da70215810bc134a017d0463808941bba005d0032847ac241e08db017680bd4010501ff8195805ac1206) (ReplayFast.packedGroup 1 0x23e1b06000d000182abc1b320843059280964085e0e59043a83da41ff20f8e8015c108413aa))))
def a14 : List (Nat × Nat) := [(21,0xf807803801a80c105482640fa07902c0154050011), (71,0x15502e212e08803d81d20d406783341840c105b82b81520a204f0270124090046022810a071030817c0a805002600c005e0260100044014007), (107,0x1fe0f806082f81780b805a02c014008003e81e40d006102c015406a014), (110,0x7e03801ba0da06a02700fa055), (119,0x13405a01ec0e803c01d80e006a024), (181,0xf807002000fa07903401840b8058028010406a011), (190,0xb083e015c08003f81f40f206802e016007c03501800bc04c00e), (193,0x1880c20548288132092046022810a015), (195,0xec070037019a0c4046018009c04c), (199,0xec07502fc1780b0053829011808a), (212,0x2a80d403b81d00b805802b815402e014), (259,0x37715f42f813406082f416808504001f40e806102f815408403801a808803c01c), (267,0x1e00c2051026412a09204502140e005a01d008803c01c), (269,0x7b03780fc07703901980be05a02b013806c01e), (298,0x3d80fc07703901bc0d406402b010806c022), (345,0x13405a01ec0e803c01d80d4048014), (512,0x2f80d006683101820bd04602000fa0790360154098035)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95300008010c0ec20fa503df820d410160df50440822240f160dfd05fa83d7c12320293044c80d0403ca03bd04bc80dc406de0f6106da8219402da122307598035c139e09eb04f48279402ae081d063380dac18d6099b0290805c411ea093f05c383a94174e055107088282c14420e3d05a88124c007a0c5b0063803241b4e0e4f02818064c035f05ab03034064e135a099b04aa8254412a60db3020281ba409be06e70261405c6110201e504cd81484135a081d0432805b40f160979044480d040002080b0149824641bfa083503df81d84144e095504a68226c129e095104a9835741b3a11bf018180bfc05f61039069a8393c07660d6306d9811e4171e11db007f8140c12ce003d05d381544097604df00cd8282c16a2049303738101202af09eb01a080a4c123200c108c984c5405a602c50183837741aba08cd047a8081c11920c5a806bc220403ca088901a08202c089a00c7075f80b4c1bba022506b18082c00da0879044583214007a00d68021c00ac084209d5000a80d4c137203dd01f082554129a094f04a88254c0002093b09308010c101a088303b283a840f1a0919014980794068a0f5f01de825e406e2036f06da8063410ce119709118223c1d66015704f583a3c060a0303017b8356c1ce6022506b1823ac0fe6087b01e18207c1ce2037d0025c012c1909015781a281134089e090902fa84a0a0087042104ea8005406a609b901ee849841276002b01f08289c12aa094d04a78254412a60001019580a240086017100f28064c1232021f009780a64035e09cf04e6827ac13d209e5074783674060a0303018380bfc1ab60d5306ee8464c16de0905018d824c4053603710665836d4054a0c6703f48358c02ba015703f680dac190a0c7504cd8259c007a07e505d3812ec0a42048d077e8124a054b01e5041181f8c102a0ff9021980d8c07e60d6309108269410320c8502d6800f40bd2019b05028250c1e7a029d815880aba05370779063381dd2035f032b09308289c1372035304aa82534129e095104a982754084201af0226810fc089205d50115825e412ca03b306428104c13520c82814cc246405120031006483bd411d60c5a8115c498412760a2704ea8108413a608e101d380f94174e022b01e78104c085e026f01b880dbc191e0477075981a240759026f83c881dd4120a04af0128c09641da1022b896580f5c06e20c8f034583aca043f01e5019580d4c12aa094d04a78254412a609d5021080604031a017b00b4836c40efe078103c183a0408a2098101ba838040f0e021f04e7827ac09220d3305614087e0f02091900f280a24127601af03c880a7c1c360d9d016a828f4095e049103ba8175c0a1e123880d7c3c3c018e0ebf018383a3c0bea06d90227831c4086603d680c9c07940512032b049d82554129a094f04a88254c13aa077703a08367c12f2037107af80dbc1b6a018d04018488c1d6601930226823f413d602e9018280c1c1ce6119300d6c1f84078607f880c9c0cac12121271007983bd202e3028901958108413aa035304dc80f7424c2093b01f082554129a094f04a88254c0002075d040481e241d3e097901b883d7c06de0db50431805c424460eb300978113413d609e900c983694060a030707398464c034b01a503f74064e129e075d03c4825441d3e0f5f04bc80d4c06e2095504a9836d410c6122301b7805c417ea0f6100008202424c20a2704dc8253403be01f700f982fec10ae0ea502a8828841c7a003d00c9823ac120a0e9303f780304034b03c3040d4064e10c60be5041881eec0656112105b68206c04ea0c6701e781fbc1956025d0461801fc11b60e848097c031c12120ef48021c0cac24c203b901de80f0407760d2f03bb8079400860791099f81e1c01720119826b808920173095104a781cac17ea0f4104aa8254c0302018d00bd805a403fa078103c1802d608a20e008021c34bc03ca03bd03bb80f0406561261049d8275408420043093884c5408a60909048282e8c13d60f0a8021c0ef40e56094f04a68254412aa03bb03bd80ee412a60771096c83d0c17ee0bf507a0834bc03ca077701e080cac24c20a2701a9810840302018d00bd805a403fa078103c183a0408a2098101cf800f41c020e59024081e1c1ed2012f099f82c7c016a09eb02fa828f400860497021681264093605ec805ac246403ca0289049d83a3c1b3a0303017f808ac011f01a500cd4010e0f0e077703c08253c12aa095104a981cac17ea0f4100fe83a04007a045104a681dec0ee212d907a182fdc12320289049d81de4259600c108c982d14054e0043062d80b54058e02d106ce806bc035a0c5f005a823ac11ae026f06ac8064c01aa008d008c400ae084209d5000a80d4c137203dd04aa8253c12a209530000800ac1112080d044182efc0eca07c3041c821c41276034507d68242c1232029300f28062c072e0e6505fa8466c0782006f002e8019400d6089907b080a14060a022d074780bc4124209eb07878223c040a02db043d83a14190a037505fd400ae084209d5000a80d4c137203dd01f08289c12aa089b04a78254412a600010195804040056086f043681ed4105207550402824ec1216018b048c80a2c23360b91013e80b54060a00c1006483584102e1039063380f3c0fd6008f005c821d4053e029d014c821ac07160daf064282e9c0aa2096509bf8249c143e09d304f58369405de01e900f880b6403fe0f48805cc0cac10de093b01458242c10da018b05c880304102e00c900638466c060a0281013e81d54129a094f04a88254c1e1e0de304e78273413d209e506d2807a403e201ef0429841dc1ebe0bf70006807fc18ea0451005c821ac1582021f043080974025b012d00af407fe10a6084302a88000c14420137006cc2b04019f011f0430402e610a6086d0437831d408a2086b056083f6410c1008f83f5821b410de090b08cd80a1404ea027300c5824ec0eaa082904aa82534129e095104a980ee4077a03c101dd84a5c209210a1094a8350425aa086107af8023c17ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd6106c08369405de08c3046d80c3403de00eb87a9803aa02db086f03c2825e406de018d0438820140516091901a0824ec0182119305c880b14060e08eb06d2839c403d2037d0429831fc1d4a110280abc275408420f0f0226810fc089205d501154035e018e090905c84010e0056042104ea8005406a609b901ee80f84144e095504a68253c12a2) (ReplayFast.packedGroup 1 0x5b606820919014580ef412f2037101b7836d4031a0861006b8055c13d6016d040b8319c079e07eb0482809741ce60017013a80b54060a0eb301b5801fc00fa))))
def a15 : List (Nat × Nat) := [(21,0x3e01e00e006a030415209903e8160050011), (33,0x3e01e00e006a030415209903e81600aa028), (37,0x6b82e014009904a0220042015), (71,0x2a80d403b81d00be05c02c015c0aa014), (90,0x6b834019e0cd0648308144099049022810a048), (92,0x1ae09e04e026412008503881840a2010), (103,0x1a80ce02a012408e007), (107,0x7c03c010007903a01c40d806802c0140082035), (108,0x3b01b80d40668310118054026012408e007), (117,0x17c07e02d010007e03a01b007803800a), (140,0x3e01e00e004001fc0fa07903881a00c205c02c014006a020), (150,0x14e06701b80bc057028013c01c007), (151,0x7c03c010007d03c81c40d005802a8140082035), (171,0x7c03c01d20e006103041780a905382901440a004c824811808a044021810007d03c81c4080010), (182,0xf807803a41cc0e006a03081820b405802a414e0a40510264124091045022010c08503e81e40e206c03401840b005401a80a002000a), (210,0x1c00a9053818006c02e), (214,0x1680a905380d806802e), (215,0x10107e03e01ee0f0070035c16e080), (255,0x14807c03c01d80e907303701a80c804601a00b00540280130022007), (296,0x17105701fc0e203e01800bc054026), (311,0x7f03c015c09003c81c40d806801f00a804c010), (332,0xf807802d010007d03c81c40d005802a814006a019), (333,0x1600a9052026412008801b00b8050010), (334,0xa983d80fc07703901980ac036)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74103d581fec10120d9f03ff80794068a127108cd83d7c0782006f002e8019400d60273013e80c1417ee0e17057b82a541caa0da1071782004020e080704548047c114e012904c083cb407ae0803056783ca4004e080f047b800d61e7e02ea8001c010c1216093b000a84c2413aa04210000808ac24c20a6705a180f74170609cb04e38270c11b209bb001d824640526000700f280d140006003508ae801ec00de006b057b83c3c089a0c950747840c4007a0305017b80bfc14de0e71004f8346c0336019901358033411a6094b0496824bc1849007b81a280794052609190485824ec261209d5021080894081e0285011b80c0c0bf60dc1013580bc41d8602e1005e801d605ea0fc4801ac0004002a004301158275408421261053382d0c170603dd04e58271c138608d904dd800ec0006091901498001c068a01e509848256412ae095d04b680f2c006a006f003582bdc1e1e0d7f01d983a3c09e2003d018180bdc1ce2022d041180106040a0cb8801ac0f2c12da095d04ab82564068a01e50149824641216130904ea81084044a040f011b808fc0bf60dc105d683b0c0d560d7f01d9802f4215604ff001e849d4209e0ad100cc82e4c134e0e6d09704000e24c2091901498001c068a01e50485824ec261209d5021080ee4077a03c101128103c215602850117808cc0476030302fd809ac05e2092f0170824d41f56008d00ce8434c049602f507e2839c4006a00030168825cc0e6a10d90838801040882072101fb4000e05260233048c817ec1276130904858001c068a0285013580794060602f1017080bd41f8a0e710018800d4047610d308ae80ef40782022f07d5824d4046e03b904ea810840f26079b065a813fc09e20ad1084b801d4079200410220835dc017a072100518359c01ee03f707a4802ac0022000300928302200eb0fc5049d8242c050a026b02fd808dc0462022f048c841c4272a0075012c835dc1456103102258171c087205db06cc839b400f608b7060a40bd607861071012c8097c206202d7821680b560b4605f08168c257c143207ad050980b84046e0233014982464121609d50738800d405a203c306b9801040882070f05398372c1769004188ae824d41ab20a9f081880c4405ae0f3f08af83d2400820c128168c41c4272a025906bb83c342061019d82fd8432c09fe0b3f079583e6c14560aa700ce832d412be097502a98097c0ac2107080cec0a4c123206d100188112c1ce2041507e2402362612090b01de80f0424c2091901498001c03ca03450112808bc1f56093b0142809ac125e040f02fd808dc046610ab01dd80ee413aa042104ac8255c12ba096d01e280f2c24ea0e71001e800c41c8604ff01638092c15a2089d04ab825641276090b01a280794078202250142809ac05260919018180bc4126a040f0170817ec046603bd085580eec0772019d04d180b3c1cf60cdb0213802f414e6008d005140b3e126a025908a640676113a095704ac8067401fe0fe1097040676047e023b011780794033a091d04a383d2411a207a9060a843a4116e0fe08163c257412ae095903a681ec4104a0bed03f282fe404b20d7707af839ec058b12bb02254001e1f860fcb00c984c5c006e08b300038042418020e70801dc108413aa03dd04dd82364138e0b4305338242c2612000103fe81d0c0f32074104048367c0036021f058e82cb4068a0f5f04b680f4c1c2e07f905fc822cc021202b7016182adc17fe002f8017800ec076502c383f081e640e8607fd0485801bc00d60f0f06bf8203c233202b982788201a056f03bd01e080a2621f20ab68115c242c002a130904ea8108404560919014980a24056b034509388466c078202b1803780c1415ee0e8e8144c27540842000107e184c5c11aa00370459809240a9a04ff05a180f7412de0fcb04dd84d1c1ce20193000383002049308b304238001c04870109074b408ae121613090210800040e86079903a0820241b3e001b01a2849c423360f5f01e0801ac04fa0bf901038153409fe104105a14081e172e07fe8021c24ec002a130904ea810840002032b01448010c24c202b7015a8093c0492024307b182d1c07ba09c7046c826ec1372019300f28081c043e091901528103c215e0d1b0115801ac089a003d0157c25b4192902a58394837020457091900f2824ec081e0d1b003581292043f07fd03a181e640e820d9f000d81ffc1ebe096f027f805b417f1020780f280a240656090b049d80ef4078210ab011280a1404660235011f80c0c04d60b6f0103824641d1e0de7061580274186600a302fd81ca40db60911049a81abc129206ef0225829640e120f390383802cc0d7203af027f8432c0e9a089d07a44081e06fe001a80c9c20cc1f860847098b825bc02e304ff00b6c4d1c08fa047b02308117a0087032b048584c2413aa000105b680c140086035301a783f0c00360397074780f0400de0dc08021c4c241216032b05b680c140512093b04ea810840002004300f280e5c0782006f003582bdc1d1e02e9047e811240b7a05bb01d682d0c07ba096d0064c26e40035004389848242c06560b6d0182809f404ee02730144824ec13aa0421000081ef40eba07bb041881d7c0f420833040482f9412320e3907af800ac0086089b04dc835bc07ba054d02dd8211c1c2e0e5507e0838bc0216085700928047c114e0981043b8218c18fe003d0064823cc004e06a9025381004089100c98404802741ce200c907968206a008707a10418820cc0f7607bd05f2838e41ebe0001040481d7c0eba0fc305fc82354006e0df10738803241f96081b05a1816fc16c1002b83d0820c4106607bb03de82f941c720f5f03af81d741216130904ea81084000203bd01e0800ac137203dd02a684b5c108d002b83d0820c4106607bb03de82f941c720f5f040481d7c0eba0277013982fe411aa003706cd839c4108e0fcb076c4005613aa042100008005412a6095104a78253412aa035304dc80f8407ba0a2700158010c10de086d043881d54100a0785049d8498402d9) (ReplayFast.packedGroup 2 0x81b002783cb20157087702788242c11c608f3001382b3c0fde03d7003f80e2c04b20e5b044340236108e075d05fb84c241c2e027d07178047c10c60125043b8229c11520277013a809cc121609d5021084b5c00520acf0253823cc11ce07ef01eb80dcc1ce2009f004183cb40b4e038b01b281a54085e136e803dc2534129e095104a98242c1276))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7b01498246412aa0953048582db41f820273013a809dc04fa002b042b839541c5e0981022d804941152011f0453804ac18fe08770431800f406ea008d0055839c4013a) (ReplayFast.packedGroup 0 0x8d84a883a7c1ebe0e1704a682fdc0002130901f08289c0a9e))))
def a16 : List (Nat × Nat) := [(1,0x1e00e006a030415209904402100fa07102c0154050011), (3,0x1f20e807203801a80b4054829c13208804201d00c005501e00d4048011), (10,0x1f00f007003501820a904c81f40b0028), (21,0xb883e41c00c1054828413208803a01c40d006002a80f0050011), (23,0x5c0280132096044015402a005), (26,0x5f01f808003f81f40d8066032017008403c011007803800a), (29,0x7c83c01d00e006a030415209904402100fa07102a80d0050011), (32,0xe806b03081700b0049022811007f030817c06c028), (33,0xf007003501820a904c81f40f207102c0154050011), (58,0x4001f40f906082a414e08604201c40de036), (61,0xf907803981c00c806082e01680b0053826411008503e81c40d005802a8140068011), (70,0x7c83c01d20e006403041700b0054829013208a044021410007d03881800b005502480a002200a), (100,0xb4054829410c034), (182,0x7403901b00d406483181840880420154090005), (184,0xf907403901a80c906303081320880420154090005), (201,0x7c83a01c80e006a029c13208804201800aa048), (259,0x2900c805a01a00b005502800d0022005), (271,0x7c83a01c80d405a029c1320880420154090034), (289,0x3200d005802a814009202400a0030010005), (292,0x38019006803001600aa0500120050022005), (324,0x70024010007d03081540a00490180080022005), (338,0x7e83e41820b005002640fa079), (343,0x17e0b8053828013209704a0220108018), (344,0x17107c83041700b005001f40e206102a80d4042011), (346,0xf907803801820b805802640fa07103401840b005502800d4060011), (347,0xe0060828413208003e81840aa05002480c0022005), (348,0x1f20d905a02640ac034), (353,0x1f20f006082f01700b405802b814e0a2050026412c08003881840a003701a0098042011), (354,0x6602bf84001fe0c105e02e01600a204f0270080022), (355,0x14008003e41900c105e02e01600ae051028413c09c0438210100071037812007803701a80c0040004), (359,0x2b80fe07d03d81c40de066032002800c004), (362,0x8003fc1f40f907702f816e07e), (363,0x8003fc1f40f9077030416e07e), (378,0x4001f40f906082dc1520a704302100e206f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b06bf80ecc09e2129d07878096c13d20f5f01c1800e417f1021183f5820ac0eae079f03db8257c10de086d01a28242c127609d5012f8498407ba09c70179821d404b20211013540bce1232086f043680d1412760f0f06bb809ec046e0e730135808941a8208610592807a41ff202ed86af8214a04bf07eb041581d5c0f3e07b704af8246410de086d01a28242c0eaa119b0139809ec050a0d77011282bdc03d208530108821d41b0a0f0f012d827a41ebe128b05fc8385c1b7608b305db800a20423086d043780d14050a022500f48214c1a820275013981fac113a090b049d82b241b8e0211043082af41b760d9a812dc1edc10560d850787827a425a9024b85fc8385c11aa01350118c22841ce10033841581d5c0f3e07b704af80f140fd6096f01e5825b4159a00010402827540842084306c38153409fe047d023d80f741afe03b50230826ec0066045f01c181b241326098d07878113416ee08748046c000c0f6e082b03ab81e7c159a086f043680d141216093b000a84c240eaa042101dc80ef4078203bb096a83d7c17f2008d011882d0c0a9a054f042183ddc23350231841581d5c0f3e07b704af821bc10da03450485824ec2612096b01e980f1412de07eb082582184024a0d9b0139808bc04d60d410592809641abe0ff9073d404960f6e082b03ab81e7c159a084302a684682011b075703aa821b410a601e9092c4000e002a09d5021080004000607c103b181d84106e0fa503d18202c11020f5f056682464052601e5004682534137203e101ee8289c0a9a054302a7804940c0210ef019b8222c04620f2906e4841ac0fe10231844581d8c0f46083703e083e941ebe076104248385c11360d6f04a682204233e03bd01e0808c40fe2090306b58360c07ae022f00a18168c1a820da1071783fe410f2012b027883aba046303bb01e080ee41116084903b081d8c0f46083703e083e941ebe089b06b7822041bd2043304f2806541f9a0ff9043c8069e21e60d4080cac2c84151a0c888092c000c0ec607a3041b81f041f4a0f5f03b080054084209d50566800041016091901498220403ca008d04dc80f740a9a0849070b8153c07c20a27044d835bc129a119f009d8065400de005d0032801ac04620f2d063380f3c10f207f106d080494001a023900d08302c045a038d00d380ecc048b003d00cd408c613aa0421057b821240ec2076303d1820dc0f820fa507af8226c1ade094d04408079410160293048c82b340f7e081d070180f5c1e52088b0118808e406060e5507178456c05d9023184408079410160293048c81e8c0f7e083703b181f04045a06b30102821e4190a003d01ba8483c23d602ed046280384011202f7004f8238c183d019583b181e8c106e07c107d283d7c0ec20849070b8226c1ade094d0440807940526022508618481c0472023f04bc8042c01fe0da10717831fc10b2087904548047c0256003d02788219403360acf01eb83cb40b4e038b034d8138a027703bd01e08430a011b07c1041b81d8c0f460acd07d283d7c0002080b03b08275408420f9505fc82354006e008b04248153409fe0e4705a18207412de0e7109a382bea01170bf904598385c0087010905524000e156200150330819a40cb60421031c827540ce600010319818a42612093b04858194c00860679000180d4c1ec6104d01ac80d6c06ba034f030b819240c1e0fc3000d80794068a0919014981a140cea008d03118067424c2024b0122819b414ce02310037801ac0c7e0af7030f819fc1d1e0305018180bdc05e6026b01168022c0c4e03df04e38270c11b20f0f0341840c41f9e0abb05de8084c04b2025b018e80c6c040a064f08218199c0c561071031d819dc0cba109706e680fe409e2063707e2825cc06d20f750636839c40c2600270566800f4116e09ed04f9827bc13e2061b0326819040cae06450325818220117035301a783f0c03ca034509848006c13aa0421082680d6406ba019d0125809140462006f057b83a3c0606022d049d8242c060a026b017d80be400d60065002e80a4c22ba10cd01ad80b441f8a020904b9826641322073104ba825dc1ec20bfb05fe82f14179612b5044c808ec07920f29081882ef414de0f3f01098096c063a031b01028410c1aa2049d03ad824ac011604670278802c41846013b01c780654070603b0811dc41c4272a0e73012f80964145a1043024e83fe42061020981a980d3c12761309048583f0c068a001b04ea8108415ee0e8f0182809ac05a202fd0869807940606022d017980bdc05f20293048c80d7406b60359011d82b34132e0f7502788425c1f7a0d630102808240f3a103102b283ca41abe100b083840b4607861071012c80ad6206202b182fb8372204770a13000d83f0c12161309021083f14272a0b0f0794840c4177a0213012d80c7406360205082182c34105e036902788009c1f0a08f30582839c4012f00b3004b802c204630293048c83f0c068a01e508ae8242c127602250207842ac050a022f011b80c0c13d605fb06e0809ac00460d4307d580bc41d8608b5049a802f422be0fc50638840c2033b03450485849c40562119a8046c0d4c069e0fc301a28079406ba035b01ac8242c12761309021080f04074a039701128103c24c2022f011d817ec00460e3b08698170411720a3d02ed8162c00f70e6d05da82b420007090b000a84c2413aa042100008000c137203e101ee8289c0a9a054f003d80ad400230001021082754261209b901f080f74144e054d02a7801ec0526091904a68253c12a20953049d81d741d3e0f5f00468180421de03350443800441e520dc909be40046129e042104ea826e407ba054d042381d7412a20e9f07af8385c129a0bf702a78242c261203bd01e0800ac1e0a026d042b82604033a014306be8360c1a86086303f7800440aca0de90115c10cc1c3d019d83ae8253c129a0951074f83d7c17ee0847072a838bc02160125008f804ac18fe08770431802ae073e0393072d40236129e042104ea826e407ba054d042381d740119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x757041581e7c1aee081701c380bcc10ea0c7301028084c01ee086b0062813c40b4e0dac8179c17dc18e1025f8436821bc08920f0f02dc816c410ea0ac901028084c10c20e31043540846011a0003041581d5c0f3e07b704af82b3410de086d01a28242c002a13090000820140eaa09d50210825b412d603d301e280f2c12de081700198084400de) (ReplayFast.packedGroup 1 0x307812c83d2c1ba9025f848c821bc10da0345049d8275408420d41012f803140fd602f9040b810a41c0e05b1022740be6123200bd007b838d401da0b3d043a403160f6e))))
def a17 : List (Nat × Nat) := [(1,0x3c01c00d406082a413207d02c0154050011), (8,0x3e41e00e006082a413208804281f40e206002c0154050011), (25,0x3e41a80c1054829c1400990420150090028), (33,0x6a02100e805c02c015409202400a0030010005), (61,0x3c01d80e407003701a80cd064024011808402a8140098049), (69,0x55406a022810807402e01600aa049012005002200a), (70,0x7803801a80c1054828413208403e8160050011), (75,0x13605b01d807c03701a809802c015), (85,0xff07c835c19e0c6050826412a056), (98,0xa003e41a80c105e02e01600a004c821c10006102f815008203c01a80c005e020), (146,0xf907803801a80cd054829c13209004201500a0048), (157,0x3801900c1050826410006803081700b00500248044010007), (202,0x4001fe0f907303901bc0c205f02bc14409e04e024811407e), (206,0x7c83c01c00c105c02c014007d03881a00c205802a814006a011), (211,0xe006401f40d006102f01600ae0500248080010007), (260,0x7c83c01c00c105a02a414e0a2050026411408903e81c40b00550248100030011), (264,0x7803801a80c1054829c13208403e8160050011), (277,0x3fc1dc0c105e82bc11c02e), (280,0x13405a01d008a03c01b80d4048005), (285,0xb803c01940b6057029c11c08604202000e206f03601840be050), (290,0x15406a02540e805c02c01540a4035), (293,0x5540a404d01900b404502100e806802c014009203c01b80d402200a), (301,0xafe0ff07c83501820b805802800a8040), (303,0xb005001f20f007483801a80c105e02a414009904381f40b005402800d4060020), (344,0x3fc1f20c105b8280132040), (346,0xf906082dc14009904302100fc040), (360,0x7c830416e0a9053828013208604201c40de040), (374,0xee06f035019e0c6047015009c04c), (377,0x7f83e41820bc05b82c0140099), (380,0xa003e41a80c105e02c014009904001f40a804101b80d4060020), (387,0x2e20aa03f81c40de06c035016807803a01a80c004401e00e0044014005)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x135040383a4404d704f1054440236127609d5021084e2c062211b9000081d740f76083104198202417ca078907e18211c12320293071c8136406e2036f098b8062402120f5f03f780d7c006e09050431809a404ee027d0738804d4027a081b0748804741e5a0876803ac01ac0842000309c5846e4002a09d500008023400ea034505d481e241f8609cd067f4023606220761041b83e940f46080b03c583e541ebe091901498383c12d603cb05fc815342572081d046a800dc10920859075d839c200eb006b02108000c2716001504ea800041276008d00f280a0c07ba08d9003a809ac130a098703b781e641a4e11f5048c80a4c0062004f068e409ae084209d5000184e2c050603dd04e382e0c00d6031108dc809ac12120905022680bf412be107101f682c4a05fb095d01e28383c0ee9026b84ea800540006042108dc84e2c00d6008d014182e0c07ba09cb00b48271c03ca093b0188809ac12be0c4b050982c4c06de036d082182ef4206205f7059e831c4050f043309ca409ae0002042104ea80054000611b909c5801ac011a028305c180f74138e08d904e5805a400ea031100bd80a1c052609bb00f2824ec12ba096d01e980f14061a026b0707813c40efe077503c382b4423a60ac7078781e0c01e6006d025480ecc033e003d01c182e4c134e0ac103c040a1e03ca093b0188813fc04d6095f0625809c41626036f01b68410c177a1031078782cf40d220eb28135c0a4c123201e504ae825b4076a0d7f001e8013c00da0d1c803ac2754084211b909c580234170603dd04e5805a403ca093b018880004044a0285011b80c0c061e017b07478370412120075013540a0e002a00030035802340842138b04ea800040a9a054f029f80f64050e00d5017e8356c05060305018740bf60842138b00468153407b200d502a780794127609d50000823ac11da08ef04848241415ee016d014983a3c060a0303017b80bf41aa6022d018980b4420e20fc50794839c42062003d001880814063b0c85084b40c4e0622096b01e281f940eea12b909708052c0fcd016d8000805b2050701e5049d80c442372000106ad82d6404ee027d013f80a0c060a0313048c80a4c1d1e02f104f583704162200f30036837c41866031d04af8312c21960c9503a484b0423b600ff001e80e0c12fa0a3d04d382ed2063b02e102fd827ac0526095d04b6835fc076605b302da800f40706019b053b8269c128e07110372817940b060e248189c0c440eee074106cf8006c0ffe0f5f04b582fe406e212b90084822e4029608008188c47040e59030f83cc8349c1d1e06d106e0401d6084209d509c580f74138e01e5049d846e40002017b048c80a4c1d1e02f102fd837041d8602e1005e801d4061b095d01e58383c0ef1017b83fe8383c0eed016980c08063402f601690110846dc16b60781082d81e0c12b20b7503bf40a1e011a01e5021084e2c13aa000102a68153c07b200d509388089412120905018182bdc1d1e016d83bb8006c09b207e0806ac0604031a11bd03bf402360842138b08dc827540002075f03d0820cc1012078907e183f2c1c1e0919014981364262e096b02a781fbc11aa00370983824141ce2027705b6401ae0842000309c5846e4002a09d5000080ee4077a03c101dd834bc0efa072d03c581dc40e56077b03bb81dbc189612d900f280d1405260f4305fc800dc090a077f02a6813fc168603dd04b7826ec02d90003800a82754084200010001821bc10da079f041581d540eae07b7040284c241276090b01a282b34011a089b04dc80f8407ba054d02a78210c23360273013a809f4050a0211006a801bc00ca006b01438319c079e0f2d043580c3413d209e5083b83d7c1ade0e1706d040c3610da03450179803a40d6608748143c27540842086d003782bdc00d60065002e80c14050a027d02a68210c0a7e054f04a68226c0f3e075703aa82fd41ec20829041582f6c17aa0beb048c81edc159a07b5040b80ab404b60875035980a1c13d209e505fd840241ebe0d6f070b8368410d604f105a0826941c9202db0175807a403e203088143c01bc15ee0065002e80c1404fa0843044d81e7c0eae075505fa83d841052082b05ed82f5417d6091903db81ed414fa126f022680dd412ce0425066b82fec20120e4907af80b6c01120d6f070b80bac05de0c1b072a804dc03d2028701488237c01bf0129006dc309c022d00d580018005410de130904858108413aa07b7041581d5c0f3e0acd0046826e407ba054d02a7821b4068a119b0139809f404220285013a814fc07c2089b000082014105202250725807a403e201ef006a8319c079e07eb018480bcc01d20875006f8036a0613085304c08210c1136075703aa81e7c139e09e904f2840241ebe0d6f070b8395401b30137022d8036205b30ac10430403a60fd6090b041483c3c089a087500748036e1b8e025907bf801f201ab086d043780d141216119b014284c24044a01ef00f8807a41c960d410139809f40422027b03cf81d5c0eaa0bf507b0820a410560bdb05ea82fac1232093b03db81ed413aa0817016c80be4017a09e9007b82fec01b600d50183c39241e660df6816cc2534055a085304c08210c1052082b05ed82f5417d607b703ab81e7c159a086f048584c240eaa07b50436827540842025b043a82b24040a02130430821ac09e20acf000481134139e0e6d022d8455c1aad000981f78109407da043106af8119c026e0009070b80eac1ebe037506a440ab6102e07b706c781faa04b707b703ab81d540f3e09d507948096c0fd603d707af835aa0423084303db81d5c0eaa082b03cf80ee4077a03c101dd84b541ebe0e170073c496c026d008d80008000c100a091903db820ac0eae079f0566821bc10da03450485824ec002a130903aa820a40f6a09d502108257c113a008d010880f84168609c704e18153c2336027b014280cb404be006f002e8019400d60d470787811340b72087505ca80eb40d66081701c48039c10d602050156829ac064202db016c80c1c22a1) (ReplayFast.packedGroup 2 0x42109c580234063e089d00f2824ec00020283048c80a4c24e20d5b05ac809dc050a0305011683a3c05e208cd06e08248401e6006d0033830cc013a0df10051800f4122203b307a6825a406e2072a818fc0604065e077e8141c0794127609d5021084e2c0622000103bb81d041b3e07ff00b680dc4065e0f5f01af8356c17f20803013e80424158e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1e509c580004063e0067047682424120a0af702248113402da0e8f02dc80a4c060602f701128028c1ce2009d05d18013c09b20b9503f14028e007a003101d54019e13aa) (ReplayFast.packedGroup 0 0x141c10cc086e0cf08033c15340a9e09d5021082ea4011a))))
def a18 : List (Nat × Nat) := [(1,0x1e00e006a030415209903e8160050011), (4,0x33005201bc0d806b833c19a0c806082fc1700af0538288140099049022811008503401600a004e024808802200a), (51,0x7c83c01d20e006082f01520a004c824811808704201f40e205802a80a0048010), (53,0x7803801a80c1054828413208403e81600aa028), (58,0x7803801a80c1054829c13208403e81600aa028), (70,0xf907803801900c10548280132092046021010007d03881a00c005802a80a0048010), (81,0x6c02e0140099044015406a015), (106,0x3201700a905202801100710308144050010), (108,0x14807603701a80cd064023010a06802c01500a004c0248114010007), (109,0x3100e406a03301900a804c0228108044004), (111,0xc403901a80c8054026012408e045021008800e004), (115,0x1550290110064024011406802c01400920300100044014008), (116,0x9703501820bc05c02c015c0a003881680a80400130070022004), (180,0x1f20ec07402c01440a004c823011008403881840a2010), (182,0xb8054828013208401a00b8050010), (189,0x7402e01680a9051028012408a04400d0050010), (264,0x14808803501900c105082640d005802a0140060011), (301,0xff07c83981a80c105c02d81520a705002180a8040), (309,0x7c835c1700a004c824410e018), (321,0xff067030417e08f045021810804f), (323,0x7f83981820bf05b029c10c084), (342,0x3981a80b6057029c10c054), (364,0xec06e035019a0c4046015009c04c), (382,0xe805c02a414e0a2050024811408804380b8050010), (387,0x1980b4e0d406102880b405402100e804401e), (388,0x5201b80d4064030417a08503401680b00540280130038011), (390,0xe805c02a414e0a2050024811408804380d8050010), (391,0x2f80f906082e01680b0050026412608803e81c40c2055), (392,0xb0050022c110010), (393,0x5301900b0054829c14008804381b00b805502800b802000c), (398,0xb8050026412808804302100ac018), (399,0xc8058028011008703881840a2010)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x421000080054000611b909c5800c410de086d03cf820ac0eae080503c280ef41c1e054d02a78210c0302000501f08271c139208d904dc82ccc06e20fbf03f5825a406c2035f0482821841ab6025d013d80a04050a025f0027801b4075a04f10904821aa009f086f0436824141ab6032d013b80974100a091901a2811241e1e05b9043a80eb4076a11970105831cc009e0323017282e8200bf044d0227801b4003305b901d6400160062086d0437800540eae082b02108000c2372078501de84e2c0f3e0e0f02a68210c0302053f02a78150c00020805048c80d14127609d5000c8253412f20db101b880db410c204bb010c8005c00be09cf04f48279400e2087502fb8369c12120d5b013e80a04050a03050002808b405d20da5010180a5c01fe086a8002c21d4129a00170430825e41136084300c081d5c0eaa082b03cf807a403e201ef083b83d7c1ade1223008f83954026e045b00028124c034207eb0156809741e5a015f003ec080c10d5007184308226c10da086f00c080d140eae075503cf8465c1be602570105807bc0502107707af835bc00d71223055a4017e0f0a03bd04bc80dc41b62036d04308226c10da086f04218060400020805048c80d1412760755041481ed4089a044f059e824240b72087506ad8465c04ae020b0564809dc04fa032d00ee807a403de006d0079803c400be11db01d58355c0646037d017280b6c013a0f55046b8045a002f086103ab80fb41d66001703f54006610da086f0421806041052082b05ed82f5417d6078501de80d141276075703aa81ed40f3e09d507df8227412d603d301e280f2c06e212b9054881fac102e09cd045c825ec10a604bb0482807a41d520275013f80a140296014d0112808b402060159046682fe41e8a0f5f000c84af4257e08748018c10840006138b08dc8005413aa0001003582544129e094d04aa826e407c203dd02a68153c0212003103b083e940f160f5f04bc836c406e2036d04328488c1d6600710300843bc1b4d007180358253c0006003103c5825e413aa00010210800541372138b01f080f740a9a054f008480dc41b62036d04a681d8412a2095508dc83e941ebe0865091183acc1092089b06b78047c0432088100c28079410160293029f8150c00e209e9003e8111401a6137300664034e1092011f044080794060602fb01168358c16d60e2f01058083c10f208a30445813c41e5a05a105a082c8407ad00cd82228279413d2076107d283d7c10ca122307598108413aa02190440807941016029306ae82b6c11d208f5006680f0c079203f3040e802f401a6088b0105808b404660235011e812a402be0c7708a74034e06c609a502e68034c02bb05f100d08042e1bde0c888066c3acc10ca088103b081fc406d60d6b04d680f5c019a088b07068082c04ca00830083c058c02bd00cd82d18033401a70319018a8034615ba022c8066c17bc0bd605cb038f815a200fb084904328047c110201e500008202c05260919041a81efc1b4e05f702dd816e4111600a30105808b404660239011e808fc06060e5507178057c03360d5d056d8041c000a026101318251c11ea0c25004e839c40199007184328220403ca0b3d04458082c045a023d01818057c1aba0265047f847b40fe1003180008108413aa00150001801ac1372138b01f080f740a9a054f008482534129e00310300843bc068a033505d48369c0f12088704e68332c06e20433021b80db41955003180008108413aa00150001801ac1372138b01f080f740a9a054f008482554129a094f04a8846e400fa01e5006a800c412f20db101b880db4021609190149808641d1e0305018180bdc05fe0d5b06a980894045a08eb048482414119a015d06d3817dc0b7605b900518066c013a0e71004f8252c009e08d306bf8033401a200d30038822ec1e72041104118465c1029015d81f683acc02ba07e8810cc27ac1b820693075982c42021701e5049d81d041b3e080307af8488c232e0eb30407817dc167a0da7047e827ac12120d5b014280c141ac602e9059d8201c052a00ff827882a3a0063042109c5826e413aa03dd02a6803540a7e054f01f08253c12a20001039581ddc0efe0bf5048c80a4c1e8200ff06ad823ac12120905057b81dd405360e8f079480c0c05ee0f6b0569839c4040a037d0018832140f0d00ff83bf800040eee077b039581dc4129a089b04a78254423720305090883a3c01fe010b04f5837040f020b11036c82604147a0e6d04e98147c0a1e03e504ed82694027b042b01eb401f6084209d504dc815340a9e0109029f8150c129a094f04a881d7410120789074f8211c1232029304bc836c406e20f5f00c480db410c604bb091183acc00fa08eb0484824141b4e07ef02fb816e40786088700518206c04ae0e71013b8354a00fb084703ae8253c11360951074f83d7c1ade0863008f8488c17ea0f6104bc82f94106207bb049d8255404d20275013e80a04060a013d0717803fc021608a3063f80dd4033209cf04f58279405d202ef06c0807e403ee049305fd80474110e05f706d3806840fde025d081f801f203430363052980652033f03f508e84047604ae02db008e8057a0333086305f2820c40f76093b059e82c44110e02e901778360404ae02db00fb8057c17f6011d810c83a12021303bd01e0834bc0f16077703bf80d14030212c70938827ac0bf60909048284b14089607750046c2604147a007581f28274a00d70421000184e2c2372001504ea8000400d60311003a80f84168609c9046c815340a9e006703b0820dc1f4a07a30405822040f160f95042483d7c1232029300f280dc406de018505fc80d7c006e0109043280664033e01a10738804d4027a081d0748804741e5a08788033c1084271609d501f082364139209c705a180c440002006704ac8261c1312079b03d081e6420520d27018782464052605b3001880bdc1ce212868033c275408420ba902a7815342716031108dc8023403ca006704af8312c04420b1301b780db420861197081880a0c1679) (ReplayFast.packedGroup 2 0x2770812823cc116e0857074081144007a0e71040d8319c079e07ef0038c3ffc10c6004f82518313a0063084704aa8253c12a2095300bf805bc03220857005a8218a002b000504ac80054037a01bf00e0806c41096080d043d8298c195d001580028256410120883098b80724036a01c5001b821dc108e03830657400161f8601bf08194000e13aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc6701e783a140fe6000b0944402d61216093b04dc825541136094f04a88254c0002075d04048220c1d3e0919014980cac036a01c507af821dc108e0d6f0018809a404e6) (ReplayFast.packedGroup 0 0x66c207c1222))))
def a19 : List (Nat × Nat) := [(1,0xf007003501820a904c81f40b0028), (2,0x1f00e004302100b2055), (10,0x3e01c00d405c02d013809904402100b2055), (11,0x35019c0bf053823c10c054), (12,0x10107c83a41700a004c8258110018), (24,0xe006b826410a0710300144090011), (39,0x6b833c19a0c90620264110048), (47,0xf9074830417c0bc05c02c014009904b02200c2021), (51,0x3e41e00e006082a414c0a004c82100fa07102c0154050010), (53,0x5540a7033812208f04501b80bc0500278124014007), (56,0x7803801ae0cd064831015c099048022010007103401800a00480178098040011), (58,0x7602fc1780b0057829c14808c), (62,0x1ac0d4030817c0a804f), (70,0xfd06682fc1780b0057829c148085), (90,0x3e01e00e005802a414e099048022010a07d03881a00c005902a80a0040011), (102,0x377169c25c11007c03081600a9053829014409904802200f607802f81680a004201b00cc0600280110080022007), (104,0x70033810006e03081780b8058028013c08c00e), (131,0x9783380dc05e028013c08c00e), (133,0x1fe0fa07c83dc1dc0e4065030817a0a2), (142,0x6ee2d3853819c0c205101fc0fa07b03881680a004f023010804400e), (158,0xe606082fc15c0a7051027c10c026), (174,0x4001fe0fa07c83b81cc0e406102f817a0ba0578288138092048823c11407e), (204,0xafa17c0a703e41c00ce061030417c0bc05c02c01440a004e026410007d03a01c40c0055028011807800e), (207,0x25c0a704781c409e03001780a804c00e), (208,0x10007f83e41cc0e4065830817c0ba0578288138092048823c11407e), (268,0xfd07c83381820b8058029c140099047822810c07d)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef90092811f41b1a01130429400de100a079f001b4046e0f3e082b03db80ee4077612d507af821bc077a078500c58242c078200010402824640eae0acd01a2824ec0eaa082903da82754084201b907e980a2c039a01d10435800e4113609b906b780f8407ba1261074184b4404e602770429840941d020451047980df41ce20817063380f3c0fd610a1003cc013c10c10039840281d5c0eaa079f07df82fe4195e0037801c80e0a004f000304ea810840002009f001b8061412a6095104a78253412aa09b901f080f74144e00270280815340a86054f003c806f4038201b1042481ffc0e9a03ab042280a4c01460bf504b280dd41e5a0b4100fe82044173203d7008d83d0401aa037100e5836d404320e8e808dc0a4c1232034504858062c1ab601cb013d83a3c13d60dc1003782c4401da0d74803cc140412aa094d044d8253c12a2095304ea810840eba0809044083a7c108e091901498028c12760f5f00e38046c0366110f06b780eb40756087704b280dd41e5a0b4101c78206c00f203d700ee806fc0f120d0d01b8806241b6a0367010c80fb42586086305c78047c0332026906a98242404ae01c280ccc218c10ee075d05fa83d8412760be5041881eec0502030500cc80ba415aa0d8104e78279403f201f700f98124c134a0bfb05018121c13fe011d027483224110d01bf8440824ec10120293048c8211c0eba090b09848385c223e086305b2809fc037e0acf05bf8215a03bb0881087780cd403870f290443406fe04e60277013e839c4027201b5847984ada004f0003004f827540842003700c2826e407c203dd0513825341136094f04a88254c0002002700de806fc038201b100e18212c1112080d03b283a841f5a03ab043d8028c05260f5f04b2831d41ade0fd1003c80f5c036a078d08dd80dc4031a03e701f68072c1d1e09eb04e981754089d01cb848c80c1405ee0d5b00e4c23ac1ce101b5804f8009c0386042100e080eac06ea096500df82224068a09d504dc80f741f5a0001040680f841216119b018283a3c13d6006f001e81aac089a01b50224407160baa09d28037c27ac00de0d470226806d60baa00748013c027c13aa042104dc80f8407ba0a2704a68226c129e095104a9800040eba080904408220c1d3e0293093080cac039601c900da80714259a0f5f005180eac10ee084706b78259418ea038f040d801e4018203d7001381e2423760ea501b8812cc10ae03ed00f98016c13d601e5022680394110d005b849d8246405d20d1b0182823ac04d1002784a68254c013e09d50210826e407c203dd05138220c038a084700e4806d410ee0c7503ae8253c11360951074f83d7c1ade081b003c80f5c0002080900608072c0756037504b28028c1aae0bf507b080cac11021261049d80a4c12320be5041881eec12aa090b001882bfc04d202a1013b809ec060a08870050810cc011200ad00f280ba403e601df042b8009c095a040107878016c01ed002784a9825540f76083105f282544129e075d05fa83d84013e088300e581084039203ab01ba80714108e01b5043b831d41036000104048246401820293005182754137203dd0440849841276032b0485800c404d20277005080224060a0aff01508221c129a03e105138226c1d3e0f5f06b7801e407ae043300f280ba403be0b4101548066c10c6000f0738823cc05020273001e84594004e08a500ee4079613d60b1880efc077c21c901dd82198233400b6015f0226809740ace0e1e80cdc118c0a5a05630274817a414920a8b07b440616013e09d502108000402de0501081480614037a01c100d880eb407560191000d8432c14c6054d04c88299c04e1019184b680e241686054d0422406160842009f00b78140413aa0fc300c28211c0a9a0b4301ee826ec0325018580e3806cc02ff015901d6405be000a016380b1806fc038201b100e182a1c10f501638441806d4259a015981c4821da013f035307b180d3c037a0fc2801bc0eec077a000304ea810840002003708dc834bc037a01bf00e0806c40efe078d03c3815341a0e0c4b063c832ba006f03bb01e080ef40772000304ea810840002009f0280800dc12a6095104a78226c129a095504dc80f8407ba054d02a7800ac233e01e500de806fc038201b1042481ffc0e9a082503d8821141276090b01a28356c12320293096880c14107e0e8f01788260413d605fb051e80b84029a11d7072e8259c0bb60e6c80a6c28f413a6054d03ff814fc10220b9901eb848dc137e0d6d0553826941916014b84958167c097e05828015c108413aa09b901ee814fc0a9e054302a682554129a094f04a88254c0a0203bb01e080ef40772000103ae8202411020e9f04238246405261309049d8242c1ebe01c500d98385c00560bf7043b809a404da0601019a8221c0b4205c507158042422aa08628084c15940077052d02f9400de0006009f028080eec078203bd021080004006e01bd00e0806c4196a00ff02a682d0c00760f9506308040e12da0e42807fc432c0ffe08450531803c607120e42801dc1084000603bd01e080eec013e003701a28242c1276050100e0832d4036201bf00de8079413aa000104d8802d40a9a03dd001d83e6c13760a630721825b4212e095f079281db41566104302318314408fa04a30069c29c4204500b5865a8432c0ffe096d053180eba006f0501000081ef40eba07bb041881d7c0f42083304048220417ca0fc3098b82464052613090485838e411aa0037045983d7c070600b505a181534108e011b073540336180a0d9a805ac3f0c262e08b30404823541f96096d073880ebc014b00a5077c4027e077603c101de8000c13aa0421000080054137203e101ee800f6007a088100df82222007b09b904aa8226c129e095104a9800041276090b0930802d403ca01bd00df807040316034506ad8212c101a0bbf03b281f0c10720ea10968809cc04ea0277014280c1412320293073282fd41ebe085b011480bc411320f6106b783a0412421025001e823cc116a0e71004f8033417f5) (ReplayFast.packedGroup 3 0xd9c214c117208f30473822d40272000b03f582fec08b60bfd01e1831fc178a081701be82f2c1ce20bd1014b80a4417d2011705b182f7c112e089900c4821d401c30f2f00cc808a40362020105f083d54134600e10044c0224183501b1849080b6c1ea90199810e83cc2031305f705474014e0006002704368046c10e2050103cf820ac0f6e03b901dd84b541ebe0757056681d540842000107df82fe4006e0053042180496036e01cf0555821aa00a70001001380eec0eaa079f041581edc077212d507af81d5c17f2003701de81e1411660805046a83efc0006086d008d821c40a02086f00c58242c159a042102a682d0c12da096f07218073c00a6))
def a20 : List (Nat × Nat) := [(19,0xf007003501820a904c81f40aa028), (21,0x3e41e00e006082a414209904402140fa06002c8154050011), (27,0x35016809c04a82100a8005), (28,0x2aa035c1a80c905c02d013809904402100a8018), (29,0x8003fc1f40f6077035c19e07e), (30,0x1f00f007483801600a9053827013209004402140fa05902a80a0040011), (41,0x1e00e006a03041520a104c82100fa028), (45,0xfc07802d010007d03a01c40d005c02800e006a014), (55,0x1fa0c105c02c015e0a7052028013208c03e8184042011), (60,0x1ae0d40668324188099044015009c048), (68,0x17105d01e807c03c01d80dc06a02a), (79,0x38015209904481640aa028), (82,0x13504c82400b2050018006402200c), (90,0xd806a03201700b405382701320880420154090018), (102,0x90042014009204401800900400140088030010005), (105,0x7203501980c50610218108055), (112,0x3819b6c2fc1710b005141fc0e004001fc0fa07503881840b205001e00dc06a02a010007803800a), (120,0x6c035c18209904a022010e018), (127,0x1b00d4064030416809c04c824811008402b0154090018), (129,0x6c030414e09904a022010e018), (132,0x8003fc1f40f606b833c0fc06f), (141,0x7803501820a905082640fa07903081640a8028), (146,0x3601a80b804c825011008703081640a8049), (165,0x3e81f20f4079836c1ae0b2), (166,0x1fa0fa07c83a41ae0cd06102f016c0b405802a414e0a40510278138092046022810c048), (172,0x1c009904b821c0c0056), (177,0xf807002e0140099044021c0b2055), (183,0xf807002e014009904402100b2055), (191,0x1c00d805c028013208804381800ac018), (194,0x1c00d406082a414009904201640aa028), (196,0x7f83e41e80d806b8304170078), (200,0x1f20b8054826412e0880438158090028), (204,0x5f81fc08003f81f40ea06e03081740b2037), (205,0x1fe0f607483601ae0cf064830817c0af054828813c09c04902280fc056), (216,0xa281fc0fa07b02f807803800a), (217,0xafa17e0b8858029013407c83801b00d706a03201840c105c02d01520a7052028813c09c04c822010a08003e81e00e206803081640a8050026012408c04201e00d405c022010004401e00d005002000e004), (218,0x110048014008e0300128044010007), (226,0x8083f41780b0055029011807d), (228,0x9a02d00e803c01b80d4062014), (229,0xbe83c016807d03a01c40d006102800dc06a014), (238,0x1f20f007003041700af05002040fa060), (239,0x37715f41840a204e01f40ba05502100e804401e), (242,0x3fc1fa0c105f02e01600a0)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe43009a83934005a00bf07638360c045e00570112801540692033d001f82cfc1cf605a104354043e0006087302fd80ef40f0a075503cf820ac0f6e03b901dd84b541ebe0757008982fe411660fbf0006821b410de018b048580f0413d60acd04ea8108410860e1706cd808bc02560b4301ee82e0c07a209cb0087804d41d8e022501a680cf404ce132b08548214a026b05fb04f58368c0bc20129854982a9a021f086f01de81e141216086d00c580f0410860d9b00a181d5c0f3e082b03db80ee4077612d507af81d541c2e087304f584c74263601350087804a41cd9012b83ab80ef40f0a079f041581edc077203bb096a83d7c0eaa0843070b821cc0bf6086d04378062c121603c104f58275424c2053f073784c6c1c2a0a3d0094c3b1c2486034d019e84caa0227000d03cf820ac0f6e03b901dd84b541ebe086d043780ef40f0a018b048580f040006087304f581d5c159a0001040281d54105207b504ea81084113609b901f080f74144e12610029821c40692008700898047c10a60981074081144147a03a104e9804a40fd60d6b082583fd410c20eed0112404a610e60853051e821c413d6075703cf821bc078609bf040b8372c01820ac109298218422160874808fc062c201a12d08089c21b410de078500c581d5c0eaa0475023c8385c24860fa907638214c13020e408043c21b410de087101a481d540eae089b06b781e140316084302a88385c21860a1f07d4849441d8e085304c0807fa00a7086f093081d540eae089b06b7821b40f0a018b0485821cc13d6042102fd8153410860e170029813c410d60da100a1849441b06002703f54014e0eae078503aa8153410860e17043784984144e089b06b78253410da018b04858108400a607eb01568360c045e014306d0804dc023e012b0430821ac10da038b02d3813841cb60531043a8020e067a02268029c15341086087302fd821bc24c2086d03c28062c13d6002700298430c1f5205b7076383a8c10a5000d83cf820ac0f6e03b901dd84b541ebe086d043780ef40f0a018b01e08000c10e609eb03ab82b340eaa082903da82754084200010006821c403b201b907e98074c039a01d10435800e4113609b901f080f74144e126102a284b4410a609810740811440726007f03f5835ac20960078803fc28f413a6123704df82874134a0dcb062a82afc092205df04ff811bc188d000d83cf820ac0f6e03b901dd84b541ebe086d043780ef40f0a018b03ab82b340eaa000304ea8108400020501000683efc17f2003700928210c0a9a0b4301ee8468412de09bb0429811f40226045e8006c21cc0bf6050103cf820ac0f6e03b901dd84b541ebe086f01de81e140316090b01e0827ac0eae0acd03aa827540842089b04a6826e41ade03e101ee8289c0a9a0543042183f4c036e0e1704358014c0fd602ad06b5800341b0610e7072e8021c12ca058505538388c13a608e10517801fc0106025902178019200a7086f0930826e410e605fb03c2827ac0f6e082b04ea8009c1f52085304c0828f4246e09d306b682a9c166e05c48013c0d34067a000b8572821d20007042100018009c10da079f041581d5c0f6e0acd00298002c1f7e00ad008dc21c4001f01b900e980744001d00ad87df81edc0f3e0757041582b340842050100128210c01430033076c40096036e01cf0007c2a1c10d5000b802980004004e0805048c81d5c0eaa0bf503db81e7c10560acd0436821bc068a093b0001827540842089b04a6826e407c203dd0513849840016087100dc83f4c051601d300e68074410d603ad01d58355c18ea0b4101c78259406ea037d040b80ab425aa03c907af835bc001e0f4108dd82ee41d4a037100c68005c10a601cb00f480ba413d601e500ab8039410e9000f8402821c40182086d00dc821ac03a6028b07e9821bc24c2091901a2824ec0f6e0757041581e7c13aa090b00c58356c03960aff0139809dc04f602a90150839c4014208750479802b40866019b00f2821841b4a000f0111807a403e20025007b8214c087e04ad05af4002e10de12610513826e4129a089b03ab81d5417ea07b703cf820ac159a086d01a2827540842050102a68150c10860fd300c0806dc039e086b01d58355c1e5a0b4104b280dd406fa02ad096a80f241ebe0d6f000583d0406e20db506b280d9c07da0861008f8019401670df30037c0a040051006583db81d5c1056079f043a817dc0b4201890715817c20053020b000fc095c02bd000b83aa81d5c0f3e082b03db821b4108601cf0280806dc10d60b41096a83d7c1ade0f2d01568205c075a038f0437806041fa60805048c80d141276090b070b82d9404e6027701828002c022e001f0174839c4044601e904798214c00520acf002ec003c10c1001f819680c14050a0279040b821b4036e086b00c082464068a093b03aa820a40f6a029701488062410ea006f0175802c40452005d00328007c1e7e01290603402c6062e030b0049c02cc012600b0808bc1aac1b81006f843a80d1403d2019904298095c159e08608005c0c1404ee0273048581d540eae079f041581edc25aa0f5f06b7821b410860181040282464068a093b0005839c411e610250111801bc05d1000b818281d540eae079f041581edc25aa0f5f06b7821b4108601b7043583f4c0a02091901a2824ec105207b5014b80a440312087500058017400ca0223003780bac1e7e025300948038605560c208005c21d40522032d0142809f404e60757042181e7c105607b7096a83d7c0eaa0e170485835bc10da018105fa83d8412320345041481ed41cfe1025092d8350c11ce08b5009c8002c17f6011705fe82f1417960bd105f482d8c17be089700708226200a7002703cf81d5c0eaa0bf507b080004100a091903db820ac159a086d043780d14105207b5000182754084203b901de80f0407760785096a8242c03160f5f008d821c40a020053044d826e41ade03e101ee849840a9a0d5b0421809cc04ee027d014280cb4036e0e1707058409424b6086b06a18360c0365) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x90b0439827ac0eae075504218385c1b36024f07f1809cc0582131b09218354c044e0d61051e83b1c06361253043a400b6000203bb008981d540f3e082b03db80ee425aa0f5f03ab82fe4006e0fbf0006821b410de03bd03c28062c121603c10566820140006087304ea810840bf6010f02a6813fc1c5a0b4301ee82c740fd6096d01e88272c102e) (ReplayFast.packedGroup 1 0x15610de078500c5821cc13d6075703cf8490c1f520ec70429828f424a5003f8436821bc10e2034903cf820ac0f6e12d507af81e140316))))
def a21 : List (Nat × Nat) := [(1,0x7803801a80c105482640fa028), (5,0x10006a03041780b805781f80a8040), (6,0x1e00e006a03041520a104c81640a8028), (7,0x1a80b8050026411008703c81840b2054), (15,0x14e06701fc0e205e028013c08c00e), (18,0x3601a80b8050026411008703081640a8049), (19,0x2000d406082f01700af04081c40c2054), (20,0x14e06701fc0e2061028013c08c00e), (22,0x1f20f007003501820a905082640a8028), (31,0x7c03c01c00d4064030413c09c048021c0f805802a00d4040005), (41,0x2aa03e41e00e907003501820a9053826412008503e01600a8020), (42,0x7f83c01c00d4060827813809004001f00d006102c0150040008), (46,0x1a80ce02a004401e007), (50,0x3e41dc0e607203601ae0d406082f817009e04e01f80f0054), (55,0x17106701fc0e2061028013c08c00e), (63,0x7e83a41cc0e406c035c19a0c906203081780b0057829014409e04e025812408c04501f00ac04c), (65,0x16007001fc0e206102f01600a0020), (67,0x15501fa0f807803a41cc0e006a032012008503401600a8020), (73,0x9b02d80ec03e01b80d404c016), (80,0xf906a03241820b805482801320880420150090028), (86,0x3e41a80c1054828013208403081640a8028), (88,0x13605b01fc0f605f01b80d404c016), (89,0x3c019c08003f81c40d0061028013c08c00e), (112,0x17107301fc0dc068033811806e026), (137,0x1e00e006a03041520a104c82140a8028), (139,0xfd07c83041600a004c82440fa011), (141,0x1f00d405c028013208804381840b2054), (143,0xaa80f0048022811008003881a00c204d02401080500220100044014004), (148,0x3f41f60f907a83981840a204f027012408a), (154,0xfd07c83b01cc0dc061030414409e04e024811407c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x4048056c02f41d4e0e708036c00fc1f7e086d0437815341086018109308000c001a00230439827541b82034d0484810840002080502fd82bd413d60b1103db81e7c0eae082b056681d54015a0785026c81fac017e027b01428030400da00c5001b82fe41ebe12d504d580dc4257209c909064031600da11f5073e825a40b6a12b909054030610da00c50113402fe10de034d048483aa41aa60853012e836ec10c100ad8436821bc0a9a084300c08498410e609d506e080d34121204210402817ec15ea09eb0588820a410560bdb05ea82fac0f6e07b503cf8351c015a0f5f096a84af40862042b043a81fac102e025907b7835da015b0fbf044e815341086086f0930821b410e609d506e080d340bf609eb03db81e7c0eae082b0566820140eaa042106b78385c006e12490429828f4015a0699073e80ecc0b6a038507378178a015b05fb04f58351c03020dc101a68242415ea0d9b0921803e41d8e0bad06d18014e0b6a0e7c801fc153410860543029f821bc24c200030436800340046087304ea83704069a09090210827ac162207b703cf81d5c10560acd03aa8226c129a09b901f0800b4007212d507af835bc007e0979002980dc41b6a00168029c1e7c105607b7096a83d7c10da086f04218060410e605fb04f581d5c0eaa0d47070b8014c13a6013504ed83b1c1b960225042980a141db900538421821bc11fe0a3d01348214c04e6027d045b84632007f087302fd827ac10da09d5021081e141a8e0052801cc230406ea097f01db831fc0a3e11348016c10c4085602ac8011c21cc084209d504f582c440bf607b703cf81d5c10560acd0280802b4129a09b901f080f74144e054d02a18210c1fa601b700e7821ac07560f2d04b280dd4055a123901f28315413a60e1507128176425e9000d83db81e7c0eae082b056680004100a0003043981d5410da086f04ea81084077203bd01e080eec0f0a12d504858062c1ebe000d008983efc17f2002d043880d24007e0023093082d1c173a0b2d058e825b407a203d304b78272c0fd608170060802fc045e02d306c1839340072086b094e80a9c1e120c43015e402fe10da086f043880d2410e609eb03ab81e7c044a022707638494c25410023800180004100a03b901de80f040776000d008983efc0eaa079f041581edc25aa0f5f03ab82fe4005a003f0436821bc10e2034903c2822cc11aa018b0485821cc13d60acd04ea81084017e09cb001183934113e00390435804ac10ea0f09062183a54018200c707868205a02570205014f80156203602268011c21b410de087101a481e140316090b001183f8c00aa027301608089c10ea0d530087c0c6c1ac100bf800180004100a03b901de80f040776000d008983efc0eaa079f041581edc25aa0f5f03ab82fe4005a003f0436821bc10e20349046a81e140316090b0566821cc13aa042101f0838cc079607eb040b80304220e0875002a83934113e0039074a821ac051e02a707848015e11fe0dea802ac015410d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x49c801fc000c10da000d0011821bc10e609d506e080d34121204210000820140bf60af504f581edc0f3e0757041582b3424c2054d042180604007e0fbf003682304017a078504bd82e2c09b2037103f5835e406be00bf04e58236409760277028f8044c1b4603b700798163c06f2009c805ec21b410de054d04218060424c2087302108275413d60b1106e0803b4069a09090402817ec15ea0d4700898214c1dba027b0142803dc018200bd009bc1fac085208168089c23041326053f04398108413aa09eb05888370401da080502fd82bd40f6e079f03ab820ac159a0983028f828f41b4603b7070a816d40b1e05af02c282a9c06f20a3104e98236407b200ad040b80e1c172a00f9820c8031e0d7a) (ReplayFast.packedGroup 2 0x19c1084004705fb06e082c4415ea00ed0011800fc168603dd059682c74139609bb04dc8205c1f7e003301e8825ac12de0181004e802f61c1e0784804ec1fac10da086f01a68242410e605fb04f581edc10560d4706bb809ec046e00fb08c280894044e08610763838fc1cf20c45043a801b60426))))
def a22 : List (Nat × Nat) := [(6,0xf007003501820a905082640a8028), (17,0x3f41f20f007003501840c105e02e01600a9051028013209204502200f8071030815006a028), (22,0x7303501820bf053827c10c054), (25,0x1fa0f907803801a80c206082f01600a9051028013209204502200f8071030815006a028), (28,0xfd07203501900c205e029014009d04c822010a049), (41,0xf907a83a41700a004c825010e018), (42,0x7c038010007903b01a00c205e02c014006a020), (43,0x7c03c01da08003c81d80e206802c0140070030), (54,0xee067832818c08e03f81840be04e), (86,0x5a02000e804101f00f006e0350180090040014), (94,0xe806a03081700a9051028012408a0440150050010), (98,0x10007e83e41d20e006a02f01700b00500270132094048822010e07c0308104042010), (99,0x1e40c105d02d01660a204c8248082019), (124,0x3d81e40c105d02e016e0b40530288132096049010406c019), (135,0x2f00f804001fc0f206f034017c0b0035), (149,0x7c038010007f03c81a00c205802b814006a020), (155,0x1a80c105f815006c02e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2516 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2516 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2516 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2516 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2516 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2516 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 50, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<2516 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<434) : outRef i%2≠0 ∧ outRef i/2<2516 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<434 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<434 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<434 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<434 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<434 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<434 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<434 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<434 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<434 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<434 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<434 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<434 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<434 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<434 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<434 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<434 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<434 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<434 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<434 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<434 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<434 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<434 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<434 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<434 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<434 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<434 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<434 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<434 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<434 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<434 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<434 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<434 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<434 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<434 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<434 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<434 → wantedMask (newAt (2240+i.val))=get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<434 → wantedMask (newAt (2304+i.val))=get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<434 → wantedMask (newAt (2368+i.val))=get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<434 → wantedMask (newAt (2432+i.val))=get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 20, newAt (2496+i.val)<434 → wantedMask (newAt (2496+i.val))=get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2516) : newAt i<434 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
