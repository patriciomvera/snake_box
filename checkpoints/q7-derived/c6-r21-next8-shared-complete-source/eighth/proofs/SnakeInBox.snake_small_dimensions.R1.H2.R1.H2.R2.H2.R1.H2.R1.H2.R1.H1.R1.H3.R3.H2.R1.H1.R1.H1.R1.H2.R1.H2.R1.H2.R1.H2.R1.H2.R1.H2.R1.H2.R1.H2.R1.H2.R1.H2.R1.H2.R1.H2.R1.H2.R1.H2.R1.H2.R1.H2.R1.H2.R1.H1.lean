import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xbbc2f90bd033b03a414104fc87621d413e16d843e19003de0f746e10ff03fb1c203fe0ff41c3190858d16445a404f013a04e0594163813515640bc02e00b71550552154054f02cc4440570160098416b07e031a07cc1f20ce812a0c8031e0488121048011f07d408101fc07e044c112 else 0x1200d135a00d035740ce35700cc355c0cb35580c9354172e5c957195c3d7021d3c7ee1f947e931f49c31c30bac26d09b31c289be2e689bf2e8c9b216f065d2be065c19c8b972b946592b917245c3856c218857115b859721ec87a148884114b052314a0a5a2960a5629556ff0bb4855) else (if page < 3 then 0x3518535152053614dc53b1578d673584f8b35817365c4cf853e20f863dc050a1420f721410e1c139ce191398e1813e04f73b544ff13f8f33384d7460c303090d34d8e36297455cc17275c1029c0ad42a7398423d39997265c0cd3f07381dd07602065c540eb053014b05241483600d55 else 0x5cf57325ca571e5c417073d647c51f687cd1f207f81fd07f64164f6f3d10f3a42b87183cfc715410cf385c5908f1b586d53b98ff11bbcedd3b706f13b8cfec1bb8fe83b6cfe041786ab1a54fdf1a986923880fdd1a94fdc387d04038a4fd83878fd74114578160057b3e397525d1d728)) else (if page < 6 then (if page < 5 then 0x2f3cbbd2f14bca412cbbc489cbcb41291434800b1f2c6cb372c78b362c74b2b2cd4ffb2c7176b5d997615d697555d2573e5ccd72a5c7d70828c8a2428b0a2628f4f73455d189274c9dd27809e4274918a278cf4b2771141277d17645708c33914e3f38e913438f11405d957605d51748 else 0x44651f0340d11133e8d05444911647b0d07445111847b911c47c57745dcd7715db974c5d0572d31a4c683198c7f3200c8342c90b55dc97705d5d74b5d0172c5c28c3f310d75e3070c1e30c507945e520330bd76f5db17625d5974a5cfd7345cad7205c457093008bf72ff8bfa3041229) else (if page < 7 then 0x55ad3da22595694f655681fed4e6523d4db537c6da4fcc601189c603184860b1b086ba50246bd52f1405501d4ba52e458316d45b453285b24f413cf16cd4c753193ce152c563159138a4fa83ae0ecd4784e783110d603530d493ca4f1d4740d453c44f0c20b502d4034de93bb4454cf3 else (if page < 8 then 0x547ccc23354cc63314d18346cd175494d195794c70324150e322d59c5424c8d574150b5660c8f577159a57394ea5744b792dc8b7653454d455c54d05284a4a51c497f264498026209ed27a548027ad56e51fc9ea55b547e55b094b2480937248940e504155e503486e22608934f6c897 else 0x40a504e535d4da5288f8259ecf6c3da0f6a3da4f7752714975279498526d64c58c0f153c5cf213c7cf1958a16273aa4eaa3ab546e51b4e7339c564139c163f58f8deb37b0ded37cce55395163539496105839626589562935f4d9b367d3e436753e1588d60a3528d4b35bcd724e5960c)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x48756e547ed18546111925681193465d19b568d170454116645a157b55e557d55e957f5481106440512344951264485124448966e429d0a5428966342f565f430169f5a2d0844221085426d5014281505595909f595509e5a7565441a105641994f253e14f753c14c440e902640d102e else 0x57f15fd57a53354cc132f4cb932c57ad5ee57b15f157912f54bcd2f24bbd2f15aa56dc5aa92804a055e24a4529357855e3576526d49b126a49a527749f169949e127a5a5d6d15a6169a5b41224488d22148c55d448ad22f57495d748c15d35a395d85a496cb5a41208482520b48796c3) else (if page < 12 then 0x489520e5b816dd461d6cc45496b35ab16a442290575a2103e5a0d67659acf6d596cf2c592cecb58f4e5b58bce015888d7e581ccd957a8c7457695cd2e095bb56b9593265893f21cd5211f8062d531458a52e054c52314730c513ff07a97775df177d5e017824d1934d57d534e57d95fb else 0x33c0cef3398ce5338ccdd3368c7e2edca7229c0a6a271c9c6223c88d222c88a1ac069d1a7068c1a2868619fc67e19f067a192c64a16bc5a916a055c156c4d113404cc132c4c712f44b7129c492122c45711583f20fb03ea0f803d50d083415bd13475bcd3384bf56f04a0d6ee49c56ed)) else (if page < 15 then (if page < 14 then 0x2b0098f52a483f0e503910e3c38e0e203870e103830e083800f3c3760dc036f0db03640f3531a09692b5096523d09611b0095d0d4095901e0950fb7094cf0c0948ea20944dfc093d45634f025f2da824b2af024a25ec249514483e513825d0f2024439a4cfb33e4cf833d8cf533c8cf1 else 0x2d34b4c2d28b492ab4aab2a8ca9a2a5ca942a44a8d2a28a872b84a862a0897125c096f25b896c25ac96a25a0964258c992258095c25693204b3483b493c83a46fc839441c83620d4fd120d0f253aecdfe20c48402b6882d264082b4c6d2b748f91bb436501f3ee0eb837f54ac34f4b6c) else (if page < 16 then 0x46991a143210c743150c4405101340490104030fac3ea8fa83e8cfa03e70f083c14f043c0cefe3be0ef63a4ce913a40e8f3a28e843a00e77370cdc236fcdbc36e0db536c4dac36953334be4d3849bcd374790d364424d3440e4d333f48d323c98ec13800d2b2d78b5d2d60b542d48b4f else (if page < 17 then 0x26ac4864600c580b4cc570b408500b302cf28e084b25602cd2550849256494d253085121300c120b08270cc43271c2432f1b8d07a30c87191bc824c1c5c70f1bc06e50b5008f00002c20238250050813b04a4125048c1170450111020c07d34f815003517a65e957a14a6123848d51a8 else 0x52954664e1d38551914634e0d457515144d51313df4f493d14f2d3c94f1938c4e113574f813cd4f053954e413894e0536329ccf963e54ee845f11362558e6e45dd14244fcd69481117a451113939b0f9339a107141bce6a3e44d3134a4b001b90c512bf8afc254ca6430984a328e84a2))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x5b096ba59fd6465a816485a7964759f569c580960158015ff57994ff576d58d56295dd562d5b555dd45f51bd5e851ad56651a1565558558c561d5604e455565555554543d47d51f14ce5335479530146550b15df516145552b94ab545550d51414a854114fe513d4a753e94ad52a94a6 else 0x553827231d4ed74ca0e0650c8f5a15e83ba17b4baa2f852cc18f52a9196cbab14b94355604ede28a87c12e7844a24d51044374c67510cb21080c2c451790fb079498e2bbcec45ba15b85a016e4596958f59296d755c957555cd62d5b196c0587d6bd5aed54958196055b616045b29603) else (if page < 21 then 0x47f493045792f4249461849214e450ed4490f193a5245485d2448fa13e9d2ea2458cd324a87c654748893c48cc33c445a627553a12820cc82c04585268c94a06513a6334128930e8e264fb540143cc9a23a640510ffceac3ac07b747d11710b583ab0eec7a80aa01da17990ad14ac53c else 0x41b4fd54cdd2fc5ea57a25e7979a5e597955e517935e4178e5e3578a49c002b3e00a1b3aa03d14ea80da28fc3e247cd1510f9436a190c39c457488417a4542280ce140f4117f2460beb137c932136cd395120cbd3bfca28127979d134c18617b090c24e14b00e90a154fa06db0a48e57)) else (if page < 24 then (if page < 23 then 0x2ba95484298854378cddd2ec539f3d003570e580844b14f5b4204d232a3130d20b8818204c812204080c211c8460a4c0fc03f40fe016405e018005c016c063016806101886fb1be86f920948241b786dd008c03e038424144a513b44ad1323080c1f26549943470d1d349cd26443906b else 0x50d941d45b4dcb481c33c3184fe94a98a5754fd583207d3ad4abd2b040d50a818005e40e1495b1e7d01a40c55844eb0b911ec4c940dd03aa371c6c514bd54a2bc954b26d860a2e2cee04d90397169461f27085eb4830fda2bd484224710284bc104d46b057015c8c013fd4526504d44a) else (if page < 25 then 0x1ba4abb01ace9d282492e32f044c0550c3d05e49111cb0af3009088554bc23814a41271b486c62c8cf1b2c60a21333c5e03af8f6244a05d64bb4821207844705f0b7557f90830e248fe17fc2c1206c5274e6c8790d84db74eccc1a306d1a753883a20e80f4f1fa8a850a88eee32a143c else (if page < 26 then 0xbcd58624ad5515540b3002bd3be262cfd905581ed4b1c7c00bf03681374aec403c3c031e41982d992ce0bf4df705cd1595778f4503110f7316ca04282d38d32e115332bcdfa5100cb6216ccb429753b10ea0b6b0e685fe189406d33303902c992f7043d3a005bcae2056c0980b55233 else 0x7b93f02c6448f13f06f428bd37f4f505f64c4131c3d840c64a842ce380d2a01bd816612309d037c45244f4d2c402440ae39f41330728a0d50e81c65ea124329d8b774094e9a051843b46205d73fb81eb1f0c6f74fbc8ff18112f8565959d4b2137d20701761d21297243c420076c92c)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x68ce9e32fc3991f4452d1e852c61f50cc433492b23c89446342419305fd0d12c684a105f8e8350e0cba4fe04a011013b72185216077830b10892ca1ff50901e107591608b34331c87206483123a2c1e44828e274864a34286854a0aa83bf287523a432c0ef183c05614812cf05a41b2 else 0x3a50dc42d890ca00481bd3ec0901012c3d3516481a456c2453a901ae46f8dea23e523c46ac0e04084e2c0894faf09f8215189914907ec1ec3d7cc7a4cd8e7a276152d077c8c8037400c528d4a408c82220018010008001d007001800503cc0f2c0010094d1e3c34ec80abc620491d2ab) else (if page < 30 then 0x20f4e761008fea24a051000344283a80e821e20e81137091f0d4089a3c2818c0138eb5126c17148a009748e530e48184230b6843a4fc4b5609dc11b3face960404494100c0ee11184010028db242c4e7e00dc50706e1453069004c287c0d700f443436ac2dc109905d2d4017a2d4529c else (if page < 31 then 0x60b97ae64013b40430e4c06641c10f6c57326dc0f001349f9041c14f266cf9b2e7cb8c26bc8f24b2c09f02c07b8345442a10dc17b1f6441900ec421096c0e812704eb02590174d6cdc50428159051c09002783084060b572d652ec38a06d92df89733a7c1802d8c23906f8b7d3a9cb48 else 0x6e25abc6b01b4a6ebdbe06b59ad16cb5ba36eedb8a6e21b046e31b186e79b9c6e15bcd6d49ad86b75bda6dcd9a366d19a76645a4965c9a66672d9d9671da0969eda31699da0e66f9a4a6aad9986831977659d95d652d94e5f018e561458505f398235ff97dd60257d85f0d8e763718fb))) else (if page < 34 then (if page < 33 then 0x76e1d5a7631e6f7901dd876f5d49747dd7f7891d037899e6475f1e137811e8d7529d077421d767431e4b75f5d4879d9e7a751de377a25d347881e8b7a69d0f74cde4f7511d437a61d357a95cfb73bdcb66fbdcf37045c786ff5c097331cd47329bf771cdcc77105cfd7111cf46d15ac3 else 0x7d85f6c7b81f6a7fa1ebf7c49f767f09eeb7c65eae7ac1eb47bf5eb27c51fbf7ec5f377d11ef07bbdf137bcdf717b25eb87c59f627c25fe97fa9d5f7715e3379e1e3079c9d4078e9dd074f1e607989d7179c1d607815d737709d1674c9e9f7615d1c7621d1d7429dd97921dd67751dc9) else (if page < 35 then 0x822e0017ff600582d617483fe124802e10681960bb81d618b82a20ee83ea0ed8496073831210281ca00d81ba0767ffe003829608c835a006828a0f5846e10f81120f985b60e6803e196865601481360ac849a162848603e80ce021807e08783f219385ea0287c09fd97d65eec7dadecb else (if page < 36 then 0x81aa09a818a132853a0e1831a1798635ff5833e1378396146817214b817605b82a609885ca00c828219b838a0dd838e12782be15b7ff207f825a15585520ba853617e86260a781de066813a06481e6068819e07481a607d7fe2047853e116831619a84d21808062041845e12a85ba007 else 0x21a0))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x18c01a046415b021804b054c041001c0c300a408c0364145044814f028c08d0580011024008b02a00d401500d1010800000ec0b3003816e029011303a00bb004c13d02141340114044023804a05cc0b405ec05503b013801a010f04ec03904e807a00c006202240d302280db0220032 else 0x4c804901d000d05440f804240be048818d013002006340750434084063418806340fe04400660634082038c10b035c05c04a00a0032015d01dc01b011811102fc0aa01a817703ac028063015a045c13e03b400604581520174098039c15903a401602040f704e40150010170046c06c) else (if page < 3 then 0x62c14d057c0780634022061c00102880b90634155010015e031406b043803f007805e04d407100f801d01cc14e01440cd004014a03c402b04dc06501c018d02ac0ce039017d03c003500900ae0530023017c05600700ff00e810805580a9046811e058812f05f002c045014906340d8 else 0x6340cc00600ca002406f063409b06340bc006418d063418d063400c063418d063400a0634060063400b049818d0634067063418d063418d063418d063418d019018d063405803f0038015c061025818d03d406d030018d063408f01f41410634095036818d05c417905bc18d01a414b)) else (if page < 6 then (if page < 5 then 0x63412b063418d05a818d061418d0634052063418d04b818d063418d063417e063418d047018d063418d063418d063418d063418d063418d063418d063418d0634140051018d063418d06340c1063418d04c018d01d818d038418d009818d063418d0634094024c08301b818d063410a else 0x59018d063418d063418d063418d063418d063418400f018d063418d063418d05d418d063418d02f418d06340ee063417f005c148063418d063418d063418d063418d063418d00c418d049018d0634099063418d063418d063418d063418d063418d04d818d063418d063418d0268003) else (if page < 7 then 0x63418d06340b8063418d063418d063418d063418d063418d06340d5063418d056011501f018d0348005062818d028418d063411f063418d063418d063418d063418d063418d063418d063418d063418d063418d025c03d063418d040c12006340fa063418d063418d063418d04b418d else (if page < 8 then 0x63418d059c18d063418d049c02a059418d048418d063418d063418d063418d063418d063418d063418d063418d05e01010634008063418d063418d063418d00840c7027c18d021c18d063418d014018d0634048011c091063418d063418d063407f063418d063418d04cc18d063418d else 0x63407204c418d060c18d063418d06340b5039418d063418d063418d063418d0634163040818d063418d06340b200bc18d06340cb041818d031818d02480b703c80f406340790270043063418d041418d06340af00d0146063418d009418001f818d00dc00f0634012063418d063418d)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x39818d04a409d0634104063418d034002e063416c063401f063418d063418d063418d063418d063418d063418d063418d063418d063418d06340ef05ac18d063418d063416d02c018d063418d063418d063418d037418d063418d051c0b1063418d063413c063418d0634033000818d else 0x63418d062418d063418d063418d063418d063418d063418d02b418d063418d05c809e03ec18106340ea06340de040004f04fc15c063418d063418d063415400d80e2063418d063402d06340f3046018d050812c014c12a03e418d063410c06341070380125063418d063418d063418d) else (if page < 12 then 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d037c18d063418d063418d063418d0370059063418d058418d063418d063418d063418d063418d063418d033c18d063418d01ec18d063418d063418d0634157035818d063418d063418d0634168063418d else 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d03d818d063418d063418d063418d063418d063418d)) else (if page < 15 then (if page < 14 then 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d0634123063418d063418d063418d063418d063418d063418d063418d063418d063418d else 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d0634169063418d063418d063418d063418d063418d063418d063418d063418d063411d063418d063418d063418d063418d063418d063418d031018d063418d063418d) else (if page < 16 then 0x63418d063418d063418d063418d063418d063418d063418d063404e063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d else (if page < 17 then 0x63418d063418d063418d063418d063418d063418d063418d063418d0634080063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d else 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d0634166063418d063418d063418d063418d063418d063418d063418d))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d else 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d) else (if page < 21 then 0x63418d063418d063418d063418d063418d063418d063418d06340a6063418d063418d0634027063418d063418d050c18d063418d063418d063418d063418d005018d063418d063418d063418d063418d063418d063418d063418d063418d063418d063404d063418d05d818d063418d else 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d)) else (if page < 24 then (if page < 23 then 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d else 0x63418d063418d063418d063418d054018d063418d06340fd05d018d016c18d063418d063418d063418d016818d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d) else (if page < 25 then 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d032418d063418d063418d063418d063418d063418d063418d else (if page < 26 then 0x63418d063418d063418d063418d063418d063418d063418d063418d06340ba063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d else 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d)))) else (if page < 32 then (if page < 29 then (if page < 28 then 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d else 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d030818d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d) else (if page < 30 then 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d061818d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d else (if page < 31 then 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d else 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d06340b6063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d))) else (if page < 34 then (if page < 33 then 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d else 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d) else (if page < 35 then 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d else (if page < 36 then 0x63418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d063418d060818d063418d063418d063418d else 0x2b018d02940a705e818d))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x9702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00eaf03780bc01f26053019806c028013808800d4e037013801e9c05e027003d380dc05e027ce037017809f7017809c00f20050018008002100f007003184082021008e1020808403384042019008c101080640238408202100ee101080740230404201d008e1020808403f8404201f008c1010807c0231802c00e004001900b00500113205901080666404201900bcc825c0320179702b80dc02f2e05700b801e5c06e017003d701b805c00f2e03700f805eb80dc032017dc032017003ca815406a0159502a805400b2a03500a8016a80d402a005aa03500e8056540aa01900aca80d4032015aa03500c8056a806402a005c2051010804620050018008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c0040011006002244042011004c8808402200fa201100780261008803c0131e04f017803e3c09e00f003c780bc02200f9e02f008803e3c02200f003cf008803c00f7804401e007f804401e007920190088026480640120059201100480172011004801648044012007c8044012007,0xda80d440ce00c7c0c4d0be90bba0b8b0b5c0b2e0b010a9d0a6f0a410a1309e509b70989095b092d08ff08d1086d083e080f07e007b107820753072506f606c8069b066c063d060e05e005b205830554052604f804ca04660402039e033a030b02dc02ae02810252022301f401c601970169013c011000e200b40086005a002c0000) else (0x510188064026012008a04200262815408a005c5032815408b940aa045002e2815409a045aa04d02280172815409a045ca0490228017140aa049022d5024811400b940aa049022cd024811400b5409a049022d0426f4109ad0425f4108cd0422340040010407c03c01c00c004182081020808704082039010e0810407e021c105f810407f7e07f01f80bff80fc05e01fbf03f80fc06f7e03f01b80bff80fc06e02ffc06e02f00fff01f80ec05ffc07e03b01bff02080fc05ffc08203f01bc101f80dc05f3805c01e008003901b00a0031e407203500cf902080e406b0407203500cf901c80dc033e408203901bf901c80dc06bc80dc06a0198203901b80d66e1359b84666c0b601f00e006e032013005a6c0b603b00f8070037019009a6c0b603b00f8070037013005a6c0b603b00f806e032013005bb80dc04e017b701b80cc04fdc06e033013cd016803c01c00d406402400a4d016807401e00e006a0320124d016807401e00e006a03200a4d016807401e00d406402400a4d016807401e00e006a02400a5980ec06a033b301b80d4067cc06e035019f603701a80ce5e1119702b807c03001780a804c00e9702b80dc03e01800bc054026,0xdbf0d5b0d2c0cfd0ccf0ca00c720c440c160be70bb90b8b0b5d0b2f0b190b030aed0ad70ac10a5d0a2e09ff09d009a109720944091508e608b8088b085d082f080107d307a50741071306e506b70689065b062d060005d205bc05a6054204de047a041603e803b9038b032702c3025f01fb019701680139010b00de00c800640000)) else (if page < 3 then (0x15406a01d00b805802a81480895406a01700b005502901100295406a01d00b805802a81480295406a01d00b005502901100295406a01d00b805502901100295406a01d00b805802a8110029740aa04500af502e815408bd40aa053022f502e81540a7740aa053022d4c27353090d902b81540a7a605702a814ed815c0aa0538103881840a3a20710288047440c2051008e881c40c2051e20610288047440e2051024f10288124023a2061028812708144092011e206102881278814409a011c20510268047881840a204de205102780470814409e011e2061028813f8814409e049a785269c0ce03701780a004f025003a9c0ce03701780a004f023003b7817c09e00fde05f027811ef813c096047a685269a137a684d69a111a601b00b8050026812808800ca603300d805c028013409400ca603300d805c028013408800ccd06581340974a06501a80b404e02581080159606b027812e92135a48446900c803401600a00490230112900c802c01400920460220022900c803401600a00490230022900c803401600a0049022002324092045004d1c24f4606301980ac048023810800d5c09e047003e3812408e007ae049023801e7812408e007ae04f024811ec8154092045,0xe310dcd0d690d050ca10c3d0bd90bab0b7d0b4f0b210af30add0ac70a990a6a0a3c0a0d09de09af09800952092308f508c60898086a083c080e07e007b2078407560728071206ae064a061c05ee05c005aa0594057e0568050404a0043c040d03a9037a0364034e02ea0286022201be018f0179011500e700b8008a005c002e0000) else (0x5842836109bd8426b61097d8423361088d801c008003081780b80580285801c006102f01700b00500105801c008003081780b80580105801c008003081780b00500105801c008003081700b00500107082040c2021e10308164043c206102e8087840c205d02ce102f81740a3be07f02f813f7c0be057027ef81fc0c205ffe06102f807ff81840be04fc205f02b807ff81840be057c205f02b813eba127e106e81840bb5c06e01f00c005d02d01300395c06e01f00ba05a02a0130039ba07d02e8137740fa05d02afd02e815403bba05d02a8137e81740aa04dfa06102e8077e81840ba04ddd03081740ab840ba05500efd03081740ab840ba055026e102e816c0abb20790308167c81840b2019c20590248067640f205902af902c8154033640aa04900cf902c8154093b206102c8157081640aa019f206102c8157081640aa049f206102c815f081640ae049f205902b8156c815c0aa049c205902b8157f81dc0be057ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05e02c015c08c016ee05f02b814eaa14daa8526aa135,0xcbb0ca50c8f0c790c630c4d0c370bd30b6f0b0b0aa70a430a1409e509b609870959092a08fb08cc089e08700842081407e607d007a1073d06d906aa067b064d061e05f005c2059405650537050904db04ad047e0450042203f303c503970369033a030c02de02b002820254022601f801ca019c013800d400700042002c00160000))) else (if page < 6 then (if page < 5 then (0x3dc0fe07701bff03b815c06ffc0ee06701bff03b81cc06fee07903b815fc81dc0ae037f703f81e40effc0f207701bff03c81dc0affc0f2077033ff03c81dc0e7ea07502a80d7a81940aa035f503e81d406bf40ea05501afa81e40ea035f207502a80d7c81d40ca035fa07903a80d7e81e40ea055ea07302a80d6e2161b8855ee2155b8853ee214db88526e2141b884dee2135b884bee2111b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103601a00a0030e206902880c7881bc0d20518103881bc0d30207f03881bff81bc09e02ffe06f03380bff81bc0d602fef03881bc05fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f03380bff81c40de067e206f03580bff81c40de06b8103c81c40d36807401e00d20660320120051d20790348127c81c40d2049e20690328127c81c40d2065e20690338127c81c40d2067b0855ec2155b08536c2149,0xb320b030ad50aa70a790a4a0a1c09ed09bf099109630935090608d808a9087b084c081e07f007c2079407660750073a0724070e06f806e206cc06b606a0068a0674061005ac054804e404b604880459042a03fc03ce03a003710343031402e602b8028a025c022e020001d1016d013e011000e200b4008600580042002c00160000) else (0x10104081e40c30104081e40e3020790388106040f2071030c081f40c20418103e81c40830207d0388186040fa079030c081f40f20718103f81c40830207f0388186040fe079030c081fc0f20718103f81f40c30207f03e81c6fe17dbf85e6fe171bf8586fe149bf8506fe135bf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe06f02f80fff81dc0be03ffe07703780fff81dc0de05ffe07b03b817efa179be85c6fa14dbe8526fa141be84d6fa111be03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cbd854ef40fa03e01ec0e406a02d00eaf40fa03f01ec0e406a02d00ebec0fe07b01dfd81fc0f605bfb03f81ec0d7f607f03d81cff81f40f603bbc85c6f2161bc8556f214dbc8526f2141bc84def2135bc84bef2119bc8446f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f206901cfc83dc0f2077,0xb790b490b190aea0abb0a8c0a5d0a2e09ff09d009a109720943091408e508b608a0088a0874085e08480832081c07b8075406f006c2069406660638060a05f405de05c805b2059c05860570050c04a80492042e03ca039b036c033d030e02e002ca02b4029e02880272025c02460230021a020401ee018a012600c2005e002f0000)) else (if page < 7 then (0x7382dc1520a7b7054829c10f5e0a9053809f9c15e0a9053d782a414e087b705782a414f820a104c8087841820a104ce08284132091c10508274133820a104f8267701780a004e825011801cd805c028013209604a0222e014009904b0250110018d805c028013209604a00636017009904b0250110018d805c02801320960440063601700a004c8250110018d9050826403342099044806764142099044d0826412a019d9050826412b4209904a822684132097044ec826412e095a104c825c12bac0b604f025c12408600b6b826412e017b704c825c02fae0b704c825e6412e08700beb826412e087b704c825c10f3e09904b805f5c13e09904bdb827c1320979f04c825c10fa80b404e025412408400a4c825410a0159d04c825402b3a09904a8217401600a00488238118088b0050024411c08c0440043401600a00488230110010d1067824411f9c0ae04f024011e08a0436702b813c08f045021801d9e0af047803f3c11e087007d7823c10e00fcf057823c10f5e09f047821ebc13e091047c8823c10e00faf048823c10f3e091047821ea4132089004e482a4132089a904c8244113520990448216a4132089043c04102071030c081c40c2041,0xde30db40d850d560d270cf80cc90c9a0c6b0c3c0c0d0bde0b880b320adc0a860a3009da09840955092608f708c80899086a083b080c07dd07870758072906fa06cb069c066d063e060f05e005b1055b052c04fd04ce0478042203cc039d034702f102c2029302640235020601d701a80179014a011b00ec00bd008e005f002f0000) else (if page < 8 then (0x4001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05c02c01400408003041780b805802800810106082840830106082fc083820bf0508106020c105f82870417e0bd020c041820bf05eff02fc1740b6057027807dfe0c105f80fffc1820bf04fe082fc15e03fff06082fc15f820bf057827f0417e0b701fff830417e0b7c105f82dc13f820bf05b82bf0417e0bb01fff830417e0bbc105f82ec15f820bf05d82df041720a904cff83dc17e0b7f605f02e016e0b204b00dbd81700b7059029812c036f605f02e016e0a604b00dbdc16e0a704bfb82fc16e097f705f82dc14f7e0b7053825fc81740b605a02cc144092f205d02d01660a204900cbb817c0b005782a814c08ebe05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eef05f82bc05f7e0af04780bfbc15e0a7047df82bc14e02fef05f82bc14f7e0af053823ebc1560a7017f782bc1560a7af055829c11f7e0af055829fa81740ae055828811402ab805802a414c0a404400a3a01700b00548298148028e805c02c01520a404400a3a41520a5044f482a414e089e9054829c14b520a705282279816c0ae053828810c026e7054829c04f520a7043809f9c1520a7043db82a414e027,0xefb0ea40e4e0df70da00d490d190ce90cba0c8a0c5b0c2b0bd50ba60b770b480b190aea0abb0a8c0a5d0a2e09ff09d009a109720943091408be0868081207e307b407850756070006aa065405fe05a8055204fc04cd049e046f0440041103e203b303840355032602d0027a022401ce019f01700141011200bc008d005e002f0000) else (0x3d81bc0d7069031812c056d7063825c0afee0d7063825fdc1be0d704bf903681ac0d40698308125e40da06a034c18409202979836c1ae0d3f0070034419c0cc0640143c01a20ce0660320120050f0070034419c0c80480143c01c00d10660320120050d106482440a3c20d106682474419a0c9048f0834419e091d10678324123a20cf0668247841a20cf066e8833c19a0c9de068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04eee06f033c1940c6047013bbc19e0cb063ef833c1960c7ec06803341940c40460133b01b80cd065031011804cec06e034019a0c40460133741a20cd046ee833419608ddb067832c097b60cd065812fac1b60cd065e7833419604beb0678334197b60cf066832f601a00c90630310110048e8068032418c0c40440123a01b00c90630310110048e806c03401920c60440123a41a20c9024ec8344192049e906c8344193d20c90628127a41b20c9062f483441920c5e906c832418fd20d1064831f7c1ae0cf063f303581900c7061021808d9e0c7043811f5c19e0c7023eb833c18e087cf064831c08f9e0c9063821f5c19e0c9063e883341920c5e406a032018a0c20420113901a80cc0628308108044cd062821408b9a0c90628117341920c5042f283341920c5,0xf1a0ec40e950e660e370de10d8b0d5c0d060cb00c5a0c040bd50ba60b770b480b190aea0abb0a8c0a3609e0098a093408de08af0880082a07d4077e074f072006f106c2069306640635060605b0055a050404ae047f0450042103f203c3039403650336030702b102820253022401f501c601970168011200bc008d005e002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x1fa0f507981d7f41f20f5079fd03d81e80f306902c80e5fc0f007783a81cc0ae0377803bc1d40e606702b80ddde0cf05781bffc1de0cf057f783ac15e06fef075833c0dffe0ef07581bffc1de0eb057fd03b81d80eb06502a80d5f00f007483981c80c8034748324152069f907482a40d3f20e906482a7a41ca0c9054fc83a41ca0a9e90738324153f20e907382a6000e106f03701b00d00504001c20de06e03601400608003841bc0d806802800c10107083440c30107083640c30107083740c3c20dd0688187841ba0d9030f0837c1a2061e106f83741a3fc0e006f83681ac09e02f7f03801be0da06702780bdfc0df06d035819c09e02f7f837c1b60cfdf06d835c0bfbe0db06b833f841be0db02fff83841be0dbe106f836c1afc00dd06d035019809c02e7e03801ba0da06a02700b9f80dd06d035019809c02e7e837419a05dfd06e833413bfa0e106e8177f41c20dd04efe83841ba0cdfd06e836c0bbfa0dd06d8337841ba0db02efe83841ba0dbe106e836c19bf40de06e036c1a40ca02d7c03801b20d606a03200b1f20d904c8167e41b20c904cfc83841b2099f906c835c133b20d70648267d81bc0d806b834818c096f606f03601ae0d2063015b781b00d7069031812c056f606f03601ae0d204b015bd81bc0d806b831812c056,0xef90eca0e9b0e450def0d990d6a0d3b0d0c0cdd0cae0c7f0c290bd30ba40b750b460b170ae80ab90a8a0a3309dc09850955092508f508c608970868083907e3078d0737070806d906aa067b064c061d05c70571051b04ec04bd048e045f0430040103d203a30374034502ef0299026a023b020c01dd01ae0158010200ac00560000) else (0x10107f83e41830107f83f41830007f83e81ec0ee06f02fa000ff07d03d81dc0de03f4001fe0fa07b037817c07e8003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f40f6077037817c07eff07b837c17ffe0f707782fffc1f60df05fff83ec1ee0bf8003f41f40f407603701790007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e4041fa0ed06ec041fa0f5076fe83ec1ea0ddfc07d83c81d40da05d01ebf81f60f2075036817407aff07d83cc177fa0fb07581eff41f60f303dfe83ec1e60bbff07e83ec1770007c83d81e80e806c02e2000f907b03d01d00b803c4001f20f607a03601700788003e41ec0e806c02e00f10007c83d01d00d805c01e3e41d20d903cc041f20e903cc041f20e906cfc83d41b2079f907a83a40f3f20f50748366020f907a83a7e41ee0e906cfc83dc1ea0d9f907b83d41d3fc0f807b83c81cc0d603b7f03e01ee0f207302d80edfc0f707903981ac0b603b7f83dc1ae077ff07b835c16fee0f305b81dfdc1e60d703bfb83cc1ae0b7ff07b83cc16ff20f706b81dfe41ee0d705bfc83dc1ce0d7ff07c83dc16ffe0f907b835ffc1f20f7073fc83dc1e60d7f807a83c81c80d405a01d3f01ea0f20720350168074fc07c03d41c80d405a01d3f41f20f503afe83e41ea0e5,0xfa50f750f450eee0e970e400de90d920d3c0d0d0cde0caf0c800c290bd20b7b0b240ace0a770a470a1709e80992093c090d08de08af0880085107fa07a3074c06f5069e066f063f060f05e005b105820552052304f404c5046f041903c3039403650336030702d802a9027a024b021c01ed01be018f0160010a00b4005e002f0000)) else (if page < 12 then (0x1f703b7d40e9f10787bc1ddef0377a41d1e90347841c1df06f7741b9dd02e7640b1d706b75c0add506a74c1a5d10687440a1cf06773c09dcd066734099cb06572c095c9064724091c706371c08dc5062704081bf05f6fc07db905c6dc16db701b6d4169b30596bc15daf0176a4051a7013684141a10106640319704b65c02d9504a6540299104863c11d8f007624111890044001fe0fe07e83ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e2070037c1b80db06d03641ae0d406983401980cb065032018e0c44001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e3071037c1b80db06d03641ae0d406983401980cb065032018e0c44041fc0fc07c03c01c00808083e41820818083e41c20c18083f41820818083f41c20c18083f41f20c1,0xfad0f970f810f6b0f550f3f0f290f130efd0ee70ed10ebb0ea50e8f0e790e630e4d0e370e210e0b0df50ddf0dc90db30d9d0d870d710d5b0d450d2f0d190d030ced0cd70cc10cab0c950c7f0c690c530c3d0c270c110bfb0be50bcf0bb90ba30b8d0b770b610b4b0b350b1f0927072f0537033f014700f000c00090006000300000) else (0xf906e83040f205d020f0835c18206102b8107f419a0c103e8134083f60cd06081ec09a041e106683040c204d020fc832418207902481078418e0c1030811c083f60cd05f81ec09a03ffb06682dc0f604d01bfd833416607b02680cfec1960b303d812c067f60c505981ec08a033e106082bc0c2041017ef830415e05f02080bfe41c20a703c818404ffa0c105381f4082027e1060829c0c2041013ef830414e05f020809fe41c209903c8184033f20c904c81e4092019f706482640ee04900cfe830413207d0208067e418209903c8104033c20c104c8184082019cd060826409a04100ce483041320490208067141820990228104033920bf04c812407e019c9053826409202700ce0829c1320410138067e41c209703c818402ffa0c104b81f4082017e1060825c0c204100bfe830412a07d020805784182095030810402bf60c104881ec082011f906082440f2041008f0830412206102080477418209102e8104023960c1048812c082011fb05f82440f603f008fd82dc12207b01b8047ec16609103d80cc023f60af04881ec05e011c1057824408202f008fc829c12207901380470414e091020809c023be099048817c032011c904c8244092019008e0826412204100c80469c132091013806402382097048810402e011ef060823c0de041007f0830411e061020803e01080402080ff83fbfe07efe81f3f60fafd81ebf20f8fc81e3ee0f6,0x10440ffb0fb20f690f200ed70e8e0e450dfc0db30d6a0d210cd80c8f0c460bfd0bb40b6b0b220ad90a900a4709fe09b5096c092308da0891084807ff07b6076d072406db06920649060005b7056e052504dc0493044a040103b8036f032602dd0294024b020201b90170012700de00c700b0009a0084006e00580042002c00160000))) else (if page < 15 then (if page < 14 then (0xb404980d2b812602ea3049c9808ff812007e0087e02400f8010f804801e0021e00900380043801200600086b02400ac010d404801500219c09002700433012004c008640240090010c3048004240086010b604800d80216809001a0042b812002e00848008c021260900087f022c0fdfc07e005fe022c0f9f807c005fc022c0f1f0078005f8022c0e1e0070005f0022c0c1c0060005eb022c0adac056005ea022c0a9a8054005e7022c09d9c04e005e6022c0999804c005e4022c09190048005e1822e2c0878600bb604580dad806c00bb404580d2d006800bae04580bab805c00ba3045c5808e4c1172600b9004580424002000bfb069832c0f6053025fe838418207d0308107ec1c20c103d8184083f20e106081e40c2041f707083040ee061020fa83841820750308107bc1c20c10378184083fa0df06081f40be041,0x9ec09ca09a80993097e094f092008f108c2089308640835080607d707a8078607640735070606d706b506930671064f062d060b05e905c705a505830561053f051d04fb04d904b7049504730451042f040d03eb03d603c103ac038a036803460324030202e002cb02b602a1028c026a024801ff01b6016d012400db009200490000) else (0xd405b015006d9c0b602700db3016c04c01b6402d8090036fe05a01f8069f80b403e00d3e016807801a7802d00e0034e005a0180069ac0b402b00d35016805401a6702d009c034cc05a0130069900b402400d30c168034b402180d2d816803601a7f02b80fc02efc05701f005df00ae03c00bbc015c0700177002b80c002ed6057015805da80ae02a00bb3815c04e0176602b809802ec8057012005d860ae01757010c05d6c0ae01b00bad015c0340177f028c0fdf80a303e7e01f0047f00a303c7c01e0047e00a30387801c0047c00a3030700180047ac056011ea028c0a9a8054011e7028c09d980a302664028c09190048011e1808ed0146034b401a008eb814602eae017008ff812607efc04981f3e0126078f004981c380126060d6049815b50126054cc049813320126048c3049c9810ed8126036,0x9b80989095a092b08fc08cd089e086f0840081107e207b3078407550726070406e206b306840655062605f705c80599056a053b050c04dd04bb0499046a043b041903f703d503b30391036f034d032b030902e702c502a30281025f023d021b020601e401c201a0017e015c013a011800f600d400b20090006e004c003700220000)) else (if page < 16 then (0x7e03c00f8070f807801e00e1fc0e003f0183f01c007c0307c03800f0060f007001c00c1fc0d603f015bf01ac07c02b7c03580f0056f006b01c00adc00d6030015bf81a807e02a7e03500f8054f806a01e00a9e00d40380153801a806002a6b03500ac054fe06701f809df80ce03e013be019c0780277803380e004ee0067018009dac0ce02b013b5019c0540277f03300fc04cfc06601f0099f00cc03c0133c01980700267003300c004cd60660158099a80cc02a01333819804e0267f03200fc048fc06401f0091f00c803c0123c01900700247003200c0048d60640158091a80c802a01233819004e024660320098048fe06181fbf018607cfc03e010fe0186078f803c010fc0186070f0038010f80186060e0030010f58186056d602b010f50186054d402a010f3818604ecc061813320186048c8024010ff816c07e01b7e02d80f8036f805b01e006de00b603800db8016c06001b6b02d80ac036,0xae30ab40a850a560a2709f809c9099a096b093c090d08de08af08800851082207f307c4079507660737070806d906aa067b064c061d05ee05bf059005610532050304d404a504760447041803e903ba038b035c033a031802f602d402b20290026e024c022a020801e601c401a20180015e013c011a00eb00bc008d005e002f0000) else (if page < 17 then (0x7101880bf10178047b40db7a03dda00dda03df401bb404b280371006fa031c404bb405758037d015d6025ab015eb01780afb01780ae9404b9406a025d404a005cc0472808ef807c01ff00b803ef808403f0807c01f7404201ddb02ddd80ee7c03f3a01dec0176c03fd807ed8077b00ec680366803400b3402200de804401b100680165802e3809c00f1c02e0078e00f003ce00f003dc01e0078e009003dc012007f004801e2802400ba009002e1810e1c00f0a005e046efddc6dbd886b1fe07e01f80f9fc0f803f01e3f01f007c03c7f03c00fc070,0x6a7068606660651063c06280614060105ed05da05c705b405a1058d057a05670554053f051e04fe04e904c804a804950482046104420421040103e003cb03b603a1038c037903650352033e032b031602f502d402b50296028202610240021f01ff01e001bf01a0018201610143012e0119010400ec00d400bc008d005e002f0000) else (0x2541279a09d046e6823410b3a08d042e6824411b3a091046c8823410b9608bab045c7822e341178e0a7043e3825c10f4e097043e3823c10f4e08f043cb823c10f8a095042ca823410b840a2049022810c084c3043c9821e2c10f86085a3042c982162c10b0e085e6053019fb039814fb81cc0a7c40da04dfa071036f10368197781ac057bc0d604bf606f035f7037819f781a40cfa40ca045f3039f581af9c0cfca065f605b025fb02d814ed814c097ec0be05bf605d02ddd02d812ee816c0a74c08714087f407a035f406a01dfa04101ec101e80d7d01d80d7d80ec057ec076033f603f01df101880478810406304062011,0x78e077907570735071306f106cf06ad06980683066e06590637061505f305d105af058d056b0549050004eb04d604c104ac04970482046d04580437041603f503d403b3039203710350032f030e02ed02cc02b702a2028d027802570236021501f401d301b20191017d016901480128010700e600c600a500840063004200210000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x1e60e5e7072fd836c1a7b60d3065fd837c1b7be0db065fd83741b7ba0db065ee836c1a7be0dd06de9830f2c1878e0c3c5061fe830417b820bd04ee082f4177f60bb055dd82cc157f60bf05ddf82ec1577e0bb059e082c4153d80bc05802a814808ced046f682f6f411bda0a5a5046de8296ac14bd60bb055dd82bc157ca0a9052d4829410b560a3a7051d2828f7c17e09fdf04f823efc13e08fdf04f825efc13e0979f04b823f7413a0959d04a82376817409e04e0248115b60bbdb045dd822f6c12776093db04fdd827e7c1173e093db04edd8276741173a0939f04ee9824ecc1272e093,0x721070c06f706d506b30691066f064d062b060905e705d205bd05a805930571054f052d050b04e904c704a5048304610418040303ee03d903c403af039a038503630341031f02fd02e802d302be029c027a02580236021401f201d001ae01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xfd07c83d41d40e6061028a20090047814006002f01000440190006082f01700af02000ff801200710288136000ff07d03d819e0be03f5801c008003081780aa0500268127f41f60eb04f027012408ab8838010006102f01700b0050a483580ec05e02c015c08c016d0050024411c0880086c035c1700a004c822010e018fe05f82b80fc03f01bff03e010007f03c81d80dc06802f016007c038f006082bc14607cb0038010006102a814009a02000cc001fa0f407602f017409e04e024811407cbc03e0100079034015407003500ce082f01700b005782800fe03f01bcd016807401c00d4064014ff07e83ec13c09c049022be817c0bc05d82c8155c80d4066031418408402a8136e00f004001fc0e206b02800c2c00e004001840bc0550280082fc0fe04001fc0f406102b80f806f820be05e02e01600a00308084023d00b8058028c0510007083701b60d806b82800c10007c83841b80d006082640c17107f02000fe07a037017807dfa0e106e82e813c0920456a02d013809504902100aa035c1058028c132028004fe82f01600a30088037f419a0bc05802a814808c8003841b60d806802800c14806401e40d0057028013c092008ee06d02f81600af05302781380920175e01f008003f81e40e806801b80d7701a00cd0650310099f60f7079fa83cc167ea0f3069fb83d41e7fa0ed066f5832c157f60eb065fd83bc1d7ce0c7053fb839c14fd20e7053f4839c18fee0e9073fa83b41cbd20e5062fa83a41cbda0e9072f903a81cc0e4061028bcc187d60c3f3075f3830fcc1cfca0c3,0x11f811a2113110da109e10470fd60f800f1c0eb80e6f0e0c0dc30d2c0cf00c7f0bf40b830b130abc0a660a1d09ba095608f20881081107d50771070d06a9065305f005a7055e050804b1044003c30352030902e702c502a30281025f023d021b01f901d701b501930171014f012d010b00e900c7007e00690054003f002a00150000)) else (if page < 21 then (0x74307901cae014609904880a2e01520a604401e40e2069fd07d03d01d80e105e01f3a01700a90530220051b00d706082e013e0990440062000f907b03a01920c104c81e3fc1f20c105f02f01600a004cff83841be0ba04e0248115d40ba05702ac14408ac205782a414a0a2050026412409104500431816e0a604c8238110087e806102e015e0a905102481140880145c025c0f005702000e206e02800f806002f0137402e01600a9052021c051de0d406781bc0a9f20f506a01f40ea0548003f41f40e106682f00f9d00c205c02dc1600a9051024811408801470830417c0bc05c02c0081da0e705c02a4110028a0838010006102e01600a0020fd07c830417c0bc05c02c0141860a905380dc04fdc0de061823809d860be05e02e01600a00206f034018608e0274b822810803700be702b812e08f045021809e02fc6053025811c088043fc03c010007903b01d00e206c0340140070030fd07c83041700b00500102000c105c02c014003d01aff83e41ee09e04b824810c016f007002000fe07103601840b805802b814006002fea05982b81560a204500ab20120068030815409a0490180080022008d7064829813208e044021e000ff06082f01700af0207e83ec13c09c04902280f77c07e02000fa07a0360154079c80d4064031418408402a81273c19a0af0500244118088c205482881320920450226000e106f036019a0a003078038010007103601840b805802b814009e030017f6033c19a0ca064823010a04c9004201400880300120080028011006002000be00ae04802000e206c028013c06002f0130080023d80dc067833418808c02676037019a0ca06482300996007001840b805702a814009e020f781fc0e3f40ee07603ac19e0cd05501aae20ae04801b80a0030017809804001100768033c1840b005102801240910450220021da0a00488238110010b0038010006102a814009a04901055419806c02e014009a0440065c419006802c01400920440046c035c17009904a022010e018f606c034812c09303f81840bfe00d404001d00e206c03401700b00550280110060014b883500e805c02c0154088014,0x18771852181617c0176a172116be165a15f715a1155814ce147813fb1363130d12d11288123111a71151110810a4104110050fc90f730f370efb0e980e4f0db80d620d0b0ca80c040bae0b240ace0a770a2109bd095a090408ae085707b3075006b9061505bf056904f804d5047203e7035d031402a3023f01db0178011500640000) else (0xdb60da02d6b306a0153b583f80fddac1f807ced4743db46b3d6468bcc463bc74613c70611c6c60fc6860dc205d5c1c5d3c185d1b4857ded60f803c554043021000c004de06d03601ae0d4063030812c09202b014bc01c007f03881b00c205c02c014009e030ec06e033418608c0266e03401840c1051028013a0910086b833c16e0a6047022010f0e06782bc0de04e00f003c014006f8050027410e07803880c68010006082f01700b0050020007803500c8047041780b8058028010207d038fc03c01d60e906401a28010006082f01700b0050020007803800c80470417e09001b00b80213405a02540e803c01c00d40480199d0468218021700b0054829010e07903881a7201520a702400dc04fb00b705482801320880438062a80d403e81d00b00550268124029f00f004001e40e807103601a00b005001c00c3381900c7061029c10c04f024e802a414009d04c8244021e00cc03e81b7a01700a904682200517807c02000fa0790340154092038a603300fa06c02a8134092011e806102dc1600a90510274132028a603300d805c02a81340920119d03e810f2c1740ae0558288115f20e106082f01520a00206f034019e0c605782380de04eb803c010007d03881a00a0030b803c010007103601a0092030008eb0344d3019806c028010c0231004801400600250100044011f20d805b82801320880438063a01700b0054822010a028e805c02dc15e0a905200a38419a0bc0500274129a00b0050024411808700878032010007103601a00b005002180c3341920b0050024411c08c0447e838414009d04a02300394d03600f006002a0120033b01d40dc06d03341880c2046022809804a,0x133c131712f212cd12a8129012781260124812301218120011e811d011b811a0118811631124109a10100fc70f570f010e900e3a0da20d3f0cf60c5e0c150ba40b750b120ac90a6609f5095e08fb08a50876082d07bc075806e806840662061905c3056004fc048b0473042903c50362030c02b6026d0217019a013700e1008a0000))) else (if page < 24 then (if page < 23 then (0x17807c01fc0f2068030815406e035fd07d83981c80db061028bf81f60e006f833813c05efe05702000fe076037017807c03001780a804dd00d7068033c19209904401235c1a00cf06483101320880245f81fc08003f81e40dc05e02080df3815c09e049823c114086fe06b01840be04fce057024c11e00fa20480218108010aa03500e805c02c01540120058003f41de0ec07303901b80c205e02880f97907002000c205e02e01600a10007e83d01d80e006a033017809c03e01737618d418409d02170837c16805602700d3f813a08604201fa680b403a00f0070035011dec0e406a0330190084022a981c80d406603201080454b03901a80cc064021008a8a07203501980c804201149c0e406a0330190084022bc83900e806c0340194088024b883900e806c0340194088024b081b0078030015009001949043011804c016007002000f61043011804c016007002000f71043011804c016007002000f110420110048014006002000b490420110048014006002000b550420110048014006002000b350420110048014006002000b2f0420110048014006002000b790420110048014006002000b190420110048014006002000b610420110048014006002000b710420110048014006002000b750b520a204f008803d748b4e0a204f008803d740b4a0a204f008803d748b520a20115d02d382880456a0afe09c00e5a62be82700395f8114086042002800c004aa808a0420028009550114086005001aa90228015c0c1d40e607201a80cc064e8471707503980d4066e8470307303900cc064e2c6ed07201933018dc17403acbc63505d00eb09175415c02ec205d305700bb45197c1900c2024010b30832018404802168a3308308085a20cbe0c20216ef0700183771b141b405a,0x144913d81382132c1295123211cf115e110810cc109010540ff00f650f010e760e370dee0db20d5b0d040cad0c560bff0ba80b440ae00a890a2509c1095d08f90895083107cd0769070506a1063d05d9058d054104f504c30491045f042d03d403950356033102d8028c0240020e01dc01aa0178014600fa00bb0089005700320000) else (0x6d030417e0af04e0248115fe0ec075833c19a0aa04f027012408aff07603ac19e0cd055027813809204501aba01ae0d006482641100870247c03d41c80d405a02cc0e99c0b4057023c06800ffe07c02000fe07903b01d00dc06802f016007dfa0ec068033418808c03081740abfe0fd07c83b01d40e606102f014409e04e024811407cfa05f02f01760aa01b80d4067fa0fb07783981c80c205d828bfc1f40f507983041780bb0555d02be828813c09c0116b833c14c096048822010ffe0fd07c83d01d60bc04f027012408a03e7f83f41f20f407602f013c09c04902280f9ec0dd06d83601ae09602b4001fe0fe07e83f01f60fa07c03dc1e80f007703b01d60ea07483a01cc0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c8063831005ed805c026412608800c6b832417009904a022010e0189904b824010e0560086b029c10e05601b00bbe01c008003c81d00d006102a814009a0380107b03781ae0c904c821c0adec0f507983601ae0c604b015be81dc0ec07583281559e0c90530258122088043de01f008003c81a00c205701c00dec00e004001e40c20550280134041fa0f906402e01600a00240103f41f20b805802801200400086783241840b0051028012409104502200219c0c8057027811e0860245d22be828813c09c0110078039a80cc05a01d00b805802a814009a04401e00e006a014ff07e83ec1cc0e4061028ae816c0b4059828812403701aff83e41ee0ea07203081457e07f02000fe07602f013c06e02fd705c02801320940440063e01c008003f81e40e806102e01600a004f01c00df901a80cc0640314184055026e2029012808c04402175016809c04a8240108010f004c825c0e003700beb83241700b70500264110018c105e02e01600a003f80fc05fb00c105b82801320880438063e01ea0e706a02d00e9d302b81576603701ad841f00b404001e40e805801f80f007003701a8092dc1600af05482901320880147f83601ae0d206302580adfe0fd07a03b01b80bc03e7dc0f2057f006a02d013809504201c3e016c08003c81d80e805801f00e006e02600b5e416c07601f00e006e02600b5841f008003c81d80e805801c7802f017009904281e40ea07002afc02d010007903a01a00b003c01c00d4048014fb07602f01600ae052028811808afb05702ac14408a,0x1abf1a6919ec196218ff18a9186017c9175916a8164515e2157f153314dd145313c913731188113f10dc1093104a0fb30f5d0efa0eb10e5b0dea0d790d160cb30c290bd30b6d0abc0a660a0309ad093c08e6084207df0796074006f70694063105ce05850562053f049a043703e1038b03680312027b021701b3014300ac003c0000)) else (if page < 25 then (0x639061010803bcc0b605a02b814e08601a44410804401a809003200c0040017b01c20d0067833417409e04e024811808a0267c03c010007903a01c40dc06c0340160070030f9064830817a0b8054828812408a0147f83e41820b8058028013e04080030417c0b80580184042011aa811004802280a0030017808002200a0045f01f808003e81d00d805b01e4802000a004101f00f0070030010004401c008b805802a414808f04380a28008002080f006e03501800bc041e40b605a02cc14409201b80d6aa02280140060026602a414e04c01b809fe41e40ea07483081520a2aa80a9053822805e02700550416807401e00e006a02400a6802c012208c04400bc01e007ba857f051027813805b0110072ea15fc14409e04e008803c01cbc03e010007903b01a00b0035ee06f033c19a0c6047013af80fc04001f40d806102a80d6e00f003e81c40d006102800c3fc1fa0c105e02e015e040d806282e014009904280637019e0cd06202ac0997007802000e206e03401438181c80d40660327c03801a80c805c028013209404401600310007e83d01d80db05e01f2e915fc14409e04e008b3015fc1740a204f02700450006082f01700b004c81840420118802400a00200088038011e60be05c02dc14c09601b6630617e03801ba0d406582700b9820a104c8180021e00b8058029814808803800a2e014009904982200316a8138090042013402000db560c20510278084022fc05a02000fa074036017007803801a8090029c50648216fc0fe04001fc0dc05e02080dc066027d806803081700b005102801320920488228030010fe06401ec0ee05f02467831815e0a604b022010f84418405a02100eb1c83080b404201d7e83c01820bc05b82c014009903f01c3fc1fa0c105e02dc1600a004cd8029c140091046022010e010b0050025c12208c044021c0219c0ae04f023c114086042013e000ff06082f01600a001f8087f81680ae02080fc0694c06601b00b804f0268110019c80d4066031418408a043021009b0007f83681820bc05802701320920450103fc1b40c105f827012408a,0x17f717c5176f16fe166715d0155314f0148c13ff139b130412ae123d11da119b115210fc10a3103f0fdc0f760f100eac0e560df20d8e0d380ce20c990c420c030b790b220ad60a7d0a0c09b5095f094708f108b50852080907b0076406cd06aa062c0588053f04e904aa046b03ee038b032802c5026201fe01b5015100e100560000) else (if page < 26 then (0x8882b80dc03e01800bc04c00eff07d03b01d60db06782abbc1ce0b80548220051fa0f207683981840a2fd07a83c81da0e6061028be41ea0f003a81c006b4806401e40d00550280124022005cf064830816e0a6051026412408e045021fb817c0bd057823805d7807c02000fe07903a01a00ae055aa8110057027812008f04500c005e020008802801155011404900880280130007e83e81f20e606e03081780a203e5041c008003081780aa0500104b815c07f02780f406e030017803ba01840b80548288140092048822811002800853019806c030815409a049008d041f008003f81e40d005801b80d7c01b20c904c81c00ada00cd05802801220880087802a414e07f038010407f1004801340920300100044011ec0be05c02dc15209904380dbf41f40f406e02940f92e05701b807a03701800bc01dae0d006783241880c2051026412408a02444012006102481040600110060023c01d207903801a7e81dc0ec075833c19a0bbb803c010007f03881a00c204f9a02d00e805501e00e006a0058003841b80d806782800c17e07f02000fe076038818409e03ef807802000f207603881b00d005802800e0061fc0f004001fc0ec071036018409e03e01870837017809d04c8216000ff06082f015e09902070303c81c80e206a034e082f016e0b00578280132040e806b834019a0c906102881320920450123f41ba0cd05d027812408a8003fc1820b705002640812e05701fc0e203b01800bc04dfa0f906082c01400990206082ec1700b7053025806c033cf06682c0140091044021f3c1840b005102801240910478228110010f605c02dc16409f04c823c06da00b005002441100850087c838418209904b0244110018d706483081700b7051028013209204500629a09502200d4018008002c001820be05c02800810007e83d01b80a0048823811007c0085f01f808003e81e40d805c01afe83e41e80ec06e03040f94806401a00c20570280124010007d0057828012208c044021e20061028013c0820300178044018008afe0b401a5540a4032011406802c014009e04d0248028011100480140092030010004400b2e08802b812005001f00c005e026010004401d0007e83e41e80dc06c03081780b805482880f8078,0x19a0193c18e6189d185417fe17b5174416ba167116001559150d148f142b13ba132312bf124e120511af115910f5109210490fe50f5b0eea0eae0e580df40d900d390cc80c310ba70b5e0b070abb0a5809ce0978092108bd0867080407ae072406c1066b0608057e052704dd045f03fb03a5033402de0260023b01a1013d00a50000) else (0x155011404900c8028013a00cd060828012208e0445f01f807d03881840aa035b803c0100071034013c05e011b803a41920a904001c409a011ddc5a706102880b404201d008803d70074832415208003881b00a0030cd06483081520a204a0248114085da06082fc15e09c043ec02e014009904a021c031fc0f9050821c0fdfc0e006f83681ac09e03f5841e008003881b80d0050d8068032418c08802a812008a0058003f41f20ec07303701960bc04381f2e00f004001c40d00500180037b01d20dc066832411804c024c001fa0f907603a81cc0e405e02ec10e07ccc05a705d028813c09c049022807402200f6602400d805c02801340880300100044018008a703380dc05e028013c08c02f008dc01e008003881b00a004f017f4036019a0c906302200913405a01d007803701a8090029fa0fb07c83a415209e04e021e000fd07c83981c80dc06d83081780a203e52019006802a81400920190088016900c803401840aa050024804400be00ec070037019a0c8062024011805002644012004d02480c005e011003fc032010007903a01a00b00500248110070008b803c00f20710268124082030e106f833c17409c049022a200fe04801f80a00300178080011da8e070007c83d01b00d705b82640f1fc0fb07903a81b40d305d02cc0a6033ff07b03041700b7053025806dfe0f906c035c19e0c604b015bac19e0cd064823010a04ca403200d00580280124088007b00380100079030815c09e020008f803bc15e07f03801bfc01b00b8050025811007000c4001c20d806782800fa05d02ad54045006402200a004d801c0080030816c0b00500106602d3836c14403a011007b8419a0b0050024411c088f007402e016e0b004401c0051b00c104c825812808800c7f83f41f40f407603040f9f40c105f02ec1640afff07d03b01d60ca057c001fe0fd07c83981b80c205e02880f9880c205482881320940490230114085ddc57f0610288084022aa8110078024011e0700180080018008a002000fe04101e00e006e0300104001fe0fd07d03cc19e0be05e02ec0fc07cb805782a414808804380a33012006c02e013c09a04401780800234806401a00aa0500248118011f20c906102bc1520a204c8248114028,0x1981193518df1888182417c0174d16dc166c162315cd1591153b14e4147413f61392132f12a412171180110f10ab10550ff10f8e0f030e920e210d970d330c9c0c380be20b710b590af50a780a1509b2095c08f80887083e07db0777072b06c7066e061805b5055f050904c0047703f9037c033002b0023f01b4015e00e1007d0000))))) else (if page < 32 then (if page < 29 then (if page < 28 then (0x9a83c012008003881a00a00300100044011fa0ec06803341880ba04f024811808a0267f83e41820b80578280081600a004882381100850085802000fd07a03b01c00bc04001f00c20580280083e016808003c81d80e805801c00d4064014f807002000f207403401840b805802800e00410007f83f41d80e607203701840bc05101f2c00fd070037410006102c0140041fe0c105e02e01600a00207f83f41820bc05c02dc160040ff07e83d01d80c104f027012408a03e7703841bc0db067833411c04eff07e83841ba0c105f8248115fe0f907383601700a904081c40839009003401600aa04d02480c00400110046402400d005802a814009a049018004401c0088003841b00d005d028013c09c04902280c1c0c0ea06a03301900aa035b803c01000710370134060011b882b812006e02800f806002f0088038011d80cf066831011806102e8154099b40c105f82dc1380920457f83841820b704c8103601ae0b805b82801320940445c01e008003881a009a030008ec02e01320940440104042011cf06482dc15e099044021fc015c08003881b80a003e01e80bc04dfa0f503c81d6e20c803401600a00490230022e20ce03701780a004f023003bc0120071034014009e04d01780800230007f83f41e80ec07303901840bc05101f3a00f007203501a40cc0640240108050022fd06e81840bbe00e004001c40d006102c015409a0300105001fa0f905e02e01600a0040010407803801800835817e0a704f025c12408600b4001f20f606c02e00fa07803a80d7f41c20c105c02c0140040c705b02b814e0a20136602400d805c028013408803001000440119c0bf053823c1140860077603841b20cd06202300c204ca403200d006102a8134092008fb07c03d41c80d405a01d3a41a80c80628308108055024c001fa0f9076037017807c03adc01e00ef04001fc0e206c03400c2e00f004001c40d006102680c3601a80b805a028013809904b024811008400a5c419806c02e014009a0440066683241600a004882200217007801fc0e206c030813c0615fc1f008503c57f07002140c11a085026001be41c20c104c8250110018c803401600a0049022009002800c0040017e01e00b404001e40e807103401600a003801a80c0048014fd07983b01b80be05e02ec15407c8803401600a004602200a003001000440180088802400c204d02080c0022008,0x1b341aa91a1f19c9197318ce184417ad172216b1165b15f8157b151814b5144513bb13241299124011dc115110e1108b10420fdf0f7b0f180ec20e450e160db20d4e0cd10c460bbc0b8d0b030a5e09fb098a093408eb0861080b07a8074406ee068b062705b6055204bb04570401039d036b0339030a02b4022a016c00fc00640000) else (0x1b80d406803201440920430210099900a204302100916c08604200db8010c08403066206d03081740a204f0270114086042010804400a0030013c019008003881a00b00550268124022008d404302100a9f00f0064030c1700a905302200f20710147e030814409204502100f80420025c4138055026810403a014008d7f045e622bf83681840ba05102781380420117c03a415207803881a62009002800c0040011005fe83b411604cf004802000e20680268080022008afe0f006102880e1d00d80618220091f00f005482641120690147c02a413208903c780218108070afc0920450218014006de06c035c18609602b5e01f008003f81e40e806802b8127280d405a027012c08403a00f0070015a808a04302100a97104e01f409a03c010007402800cafc171049024011405002480c005e020008802b601700a004c824c031f00f007482a413209204502240d1fc09204501f8092011004d7e04902280920110050026820f004001c40dc0680287f03e015c07802080febf83f80fdfc0f807803581a80cc05702000f207403881a00a004cf807802000fe07903a01c40d005702a814005fe40ea07483241840a90515201d80dc066832819008c03401600aa05002601240113208902400a3901a80cc0550268114084022005001bc81d40d406602100d404400a0030012be154c1255f8aaa092ae816807401e00e002b901a80cc06402d010807402200f00700156808403a011007803800a0030013901a80cc06402100880140060025a4084022005001800953021008801400600252c084022005001800927021008801400600243c0840220050018009600aaa0920480042bf154c12409000844012008402801100600140090030012bc0b404e01d00b803c01c00780180095206901c80b4056029810bb81bc0d0067822c09d5fc19804ca603a01b00cf064831011006c02e01540a004d0240033e41ae0b805b828013208800c4001f20f4074032418209903c4001fa0f407602fc17809e04e024811407c,0x171116a1166516361607154614bc148d14031393132f13171297124e11f711c81158111910dd1087104b101c0fd00f870f160e990e5d0dec0d520d090c990c430bea0b930b4a0b250a7409dd098708d508a6082a07ae07890764071a0691062205b30569051f04d5048b0441040203c3034602c9027202290204015200ef008b0000)) else (if page < 30 then (0x548264112023fd07083501900a2049022810c0840270133c015c09004001c40a004f01780980400118003f41f40ec06a033017806102e81579c1920b805b82a4110028e106c03081700a7051026412c09204882280c2011f207503881b40cc04201a80880140060027803b01c00c8062024812008c04502100f206803081740aa0500260124060020008f6037019a0c904581333419208b03081740aa04cf0070034019a0c304602000e206803081600aa0500180083fc1e80ec068031017808c03e01840ba0550265c419806c02e015409a049008dc02c01520a405182200519e0c905b8298132092045021c01ff00f005c02dc1520a404c824811408901700a33810c084027780240100071034014009e02f01000440115501140860420013b01c20db067833411804cf006402b812008503801a00b00550268124060011f004802000e2068028013c06002f0088030011ee0b703c81df2012007903401540a00490180080022005f804302100f1fc08604201fbfc1f60f807a83981c80d406102880e9e009003c81c40a004f02680bc040011e906482a41200800388134060020008803bc019c0ae048022810c08404001c40a004d0100047601700a004c824c111fc0f8073035817c0b805b82bc13208703b00da200c605b82bc132088043814006002000880322009002800c0040011006001ffc1fa0f407602f00c205d02ae6021810804cc804301a00c2057028012404c016007002000f5c09e048023c1140860178047c01d00e0067032418c0b6057026412008804001e40c204801b00c004c020008fe02140f80420037c03801a80c805c02641280880308160042011f00570240100071034014009e02f01300800234c06602100d8050027011002800c004e406a03301900c50610154091fe0df030817fc01d80e006e033819a0ca06402401180500265841e009004402000e2068028012008403001780a004402000c0044014004f006401840a2011e004802000c205502681240820110047602f01600a4045d841e009004001c40d00500180080022008cc049022810804c0027c03c010007d03c81d80e206802c01540a003088024011005002401080600280110080030011007002800d5f812408a0420028009c00cc04001e40e206102a8134088020008f403341920c304401380916107802401000710340140060020008803bc01c008003c81c40d006102b813c05e020008ea03200f206102cfc035016c06102c80db200d005802a8134092030010004401c008e0054829c10806001b7e021810807c,0x1d2b1cfc1c721be81b6a1b141a7019e718db1892183c177e16e71683162d15bd152614f7146d142e13d81334129d126e11e411b511861109108c10020f5e0f150e7e0de60d820d1f0cf00c590bf60af70abb0a24098d091008ad087e07e706f406b8063b05ff0574052b049403d5038902ff02a9021e0187014b01020078002f0000) else (if page < 31 then (0x5201900c505c028013208503401540a00490220064023fc0fa07b021008803c01c00500180090007e03841b80d805001f00c004ecf063029813e099044021ef20c804801a00b00500248080022008003f203501980c80628308093a80cc064024010c08403401600920300100044011e00c804001e40e206802a8134092011004780240100071034013409202000c80466c0b603f81e4082037013005be01e008003f81e40e807103401600a0037017fe02180f8006fc04381f0009f00f004001f40f207103401600aa05001b80c32010c06802a813c09202600b0044010007ee07303781a00cf06683201840ba04e026412e092047022810c04e024801fe01e008003f81e40e807103601a007003701800bf841b209902b0152fc0fe04001fc0f407902f00f806ff00f004001fc0f207103401600a004f01c00dfe01e008003f81e40e206802c0140070037017fc03c01900b8054828c11006801457f07e030814407ce006402000d006102e01540920200088017c019008003881b80d006102a8124022005f007002000fe07103401840aa0500278083f81e00e00408107c01c008003881b80c20550268124060020008f00330100071030815409a0490100046920f004001c40d0049010004401c008b003f41f20f407483801b20cd05e026410007c030814004110048022c10805002480c005e020008eee061028812408a042010804400a0027f03c01c00c2051024812008a04001c40d006002480bc040011a904c824811200b93029808e036014009c044006f006602000e206802e015409a0490180046980cc04302100fa06c02a81240239009003401600aa05002480c0040011002fb03781b00d20630218108056aa4086042640218108048e0064024010006803081700b00500248080022008003d5407803b01c00cd064024010a08003881a00c205802a81240820110050022fa0c803401600a0049022001f801a808003a01840b805802a8140060020008803800bc00d404802000e806102e01600aa0500180080022005a483380dc05e028013c08c00ed604302100adf00a905382100f0036fe07c03c81d20d605f02e016e0a604b01fc0f20368003f41d80df06e036c17807ce406e83501a20c806283080aa049afe0d405d028813808502a0072bf82d814409c01b57021810802eec068033418808b0266a03200fa07903401600aa04d0248050022008aa80e605b02b81520a7045021806d5501cc0b605702a414e0a2045021805e00acc06401f40d005802a813409201100457f06102d814409e04e00dbb01a00cd0618230099900a90538210090036,0x1dc71d151c991c281bd21b471af11a4d19c3194618e2184b181c17ed175616cc15da153614fa148913f2135b12eb12ac12221198110e10d2103b0fbe0f400e810e030d830cb80c7c0c180b8e0b1d0a930a300a0b09dc092b083607d207210670060c05dd059404f0048c041c03b60377034802ff026801f5016800eb009200490000) else (0x6b030816c0a204f027012e092045021806d840b60510278138092045021806c006e006402000d006102a8134092044010001ee013209604a02441100610208087b01b80cd062023011604cec05e02c015e0a7052023c1197106601c40c2055028013408800cf8078035019808003c01a00c205002480c0019e00c2051027012408a038016807402200f0073c01980610288126000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07503a41d00e707303941c80e2070037c1b80db06d03641ae0d406983401980cb065032018e0c4015b981840b605702a414e0a204f027012408a04300dbf01520a704201f006d0007e83d01d80e006a03301780a004e024411c08803e015409a010bf03f810007f03701840ae04101bfc035010007903a01a00b805802a8110070014e606402d815c0a9053828810c048f906402dc13209404401840b20550246602a414e08402600dbf41e80ec06e02f01560a7051023c11407c9702b80e206b01f00c005e026a603e01a80cc03e81e00a00490065c415c06e01f00c005e02600773030c16c0ae054829c144086b803c019c0cc05702000e206802800c3f01c20b8054829013207c02400a0021c20cd05482801220880085c028c13202800853019807d02a814009a0490065841f008003c81d00d005801bd502900d4064017c0b805802b81540a00490220050011f20f0074038019a0c9053826412409004502201080500247c83c01520990308144023bb8b4e0da061028813c09c04902280b4042011007ae00f004001f40e206803080c0023fc0f005702000fe071030815c0a003701800bc04de00e004001fc0e206803081700b0050027ff03c01cc0de06783341920c605702380e204e017fc83c01d00e0066832418c0c2051026412409004502200a0048f805b02000f2076034016007c03801b80d4064026fe05702000fe079030813c06e02f0130046f00f804001e40e806802c00dffc1fa0eb06783341554f07802b8100071037014006e030017803bf81e00ae04001fc0ec07102f014007c030017809a900c803a81a00ba05802a8140092008e605b02b814e0a204300dc00f700a404401e00c804001c40d00550280124060020008802000f160840030012c00fd07803b01d20e006a0320184092048023011408404001840aa0500248080009e00ae04202000e206e028011007c030017809802800c0040017e01c00810388106e012e07802b810007102780f806002f008cb815c071036813c07c0300178046980cc03601840aa050026803000b4105700f806002f015009801de00c804001e40e20550268124022008c603901a80cc06402b013808e042011001a980cc03901b00cc064028013c09a04402100e804401e00e0030015f00c804001e40ec06802a814009203800880168208402a811006a00c004001618108043bf03f81c20df06b821810808003b01c407dd80e1066830c11804c,0x21232099201c1f921f221ecc1e691df81d611cca1c8e1a9619f219a918d0185f17c8175816db1692160815a4153314cf146c13ee1371131b12df127b1217116510a710510faa0f390e950e0b0d670c9c0bf80b6e0b0a0ac10a360992091408b107e507b606a905de05a2051704a6043503d1035402ca01f1015a00f600d400490000)))) else (if page < 34 then (if page < 33 then (0x1f00f004001e40e206802c015c0aa05002080f806e0300107802b810007103701a00a003e01800bc04c00efe078033011408704001f80e206803081540a0011fe07803981ac0d0066831815c08e03881840bffc0f0073034019a0c605702380fc071030817c09dfc0f8078035815c0a9053821010007803881840a00300135001f00d405b02b810005402080f0060020aa80e606102d815c0a9053828813c09c049022810c00ae606102d815c0a9053828813c09c049022810c007fe07802b812008d04282000e20680280130040011f807a03b01820bc058027013209204502040e20610205c01fc0f8078038018c0ae049023811408404001fc0e206803201840b0055028012406e0200088018009cc0c105e02e01520a7049022810c08403f01f0081fa0f907a03b018207c03081740ab4d07f83c01de0c805702400e206802c014009a04902200800237107e01f40e206102a80d7f81fa0f807a03c01c00cd061830417e0bc05b02a414e09c049022810c08404001c40d005802a8140061fe0fd07a03b01820bf04e024811407c9703f815c07101800980178482e00fe078033418c0bf0570288138092047022810808003881a00c205000f00700096c0a204e024811408401b0013c01980c8049022810808003881a00c20550260124060014008f8032010007103401840aa0490180050022005f0070037819a0c6057023810007f03881bc0d006102e01600a1c00cc04302101000710308154092020008d54045021810800ae905481c40d3820bc05c02c014008103c81c6aa05c41980c804501f40d005802a814009a04900574035c19e0cd06482641100870247f83f41d80dc06082f013c09c04902280f9490780240100071034014004001100449c1f407c03d81c80d405a01d7f83f41d80dc06082f01700b0050027012408a03e7f83f41f60c105f827012408ab883200d006102a8140092011002f8038012008003881a00c205c02c01400400110047c83c01c20dc06603201820a004c82400c0050aa80f0066024011408003f81c40b804d02480bc02200aaa8171066024011406c02e014009a04901800bc02200a8003681820bc05c02bc14009c049022ae20ae04801c40a004f01f00bc0220088003841bc0dc06c033c19a0a0eb06682f01600af0520233fc1f20e806c035c1820b803c7f038010007f03701840b805802b814007c037b0833012006c02e014009a030010004400b0007e83d01d80bc05702ac14408a03e554048823c11404f007802bc01c008003f81c40d006102c014009e020a603300d805c0280134088005b883200d00580280124088007b8838010006102b81540a004f026d801c0080030816c0b0055028013ff41d80d0067833417409e04e024811808a02670033010007903601840aa050026808000be00e004001e40e206e030815409a0300107c03c01c00810380107c01c00d106603201840b0051028012409104782281100500087d03ac19e0ca05e82be000fd07a03801a80cc05e028013809104702200f80610087503381560a7051023c1140860427c038010007f03c81d00d006102e01600ae0550106b02d813c097049021806e007,0x23f9233b22a42200216920c520071f7c1ec81e241d801ccf1b811add1a6d19a1194a17fd17801729160d15aa14df1448137d12f312b412851222117b110b108110030f9f0efb0e980e270d830cec0c380b840b060a880a2409ce096b08d4084907cb077206e80684062005af053e04a7041d0393034a027f02360177010700630000) else (0x5f01f808003e81d00b8031f507982f81700b7059025806df00ae04001fc0f2074034016006e03001780a804c00ef6073030817c0b805902b81520a70510278138096049022810c036fb06f82fc1380920457403601920c6044015408a005e806b832413208804381840a20118003fc19e0cd06483041780b004e026411c0870270103e81dc0ec07583741b60aa0355801dc0e0068031812008e04001fc0c205c02c00800214906a01d00b805802a8110029a80c2051027813809204502100a800a0024001d80cd06082f01600a104c821c0fc07c0200013f810e07e0027c038019009004381e00d00550280124060020008f0021c0c0004e006401c40a2011f807803801820bc05c02c014008103c81c00c3fc0f807803981920c605b026412c070030817ff81e00e606783341920c6057023810007f03c81c40d006102700dc06002f0137002a41320890388144051920c3058028011004c0086483081520a204a024812008a0428130021f20e005482640e2051008f002c014009104702200e20510087f03c00f207703800df8012008003c81840aa05002680c0040011003fc03c01c00cc03801540a004101b80bc040011002fc035010007903401700b005502200dc06a014fb07903681a80d306102cc12407b019d8022010007803801820bc05c02a414009904382000e0055028012405e011d605b025c117cc0b6057029c117fc0f805b024010007903a016007c02600c8058021f00f004001e40e807103401600a004101f00e0041fc0f8078032015c0a9053821010007903a01c40d00580280123f019c0ae03e01c40df9808a04381540920458003041780b80580280102071030d54078024011408003881a009a0490100044015dc0de06d833c18c08e027012ec0830814409e04e01080455502e20c804802280d00550280124060020008802abf83501840a204f02700a9700a004c825811007902c81579816c0ae054829c14409004300432418609904b022810c08403f81840bfc00cc04802000c205502801240620200085c01f80f006602000e206803081400619a0b0050024411c08800878038019208b04001c40d005d02c01540600208802400a00470180044018008003f803b41c00c1048022c10007102a814009202000880237718dc117f20e906082f01700b004c82501100610108046f20900368140060020008801ee00fe07803a41980c905482000e206802800bc02361074832415209004001c40a0030010004400f4c06e83300d80550280134018005fe07e03e01e00e6064831816c0ae054829c13209604202000f807903881840a00300137f836c19e0cd064831811c04efe07c03c01cc0d406483181820bc05c02d81600ae050026412c08003881840a8050018009bf81e00c105e02e01600ae05002000fe07603881780a0030017809bf81f00f0073038019a0c906302b811c08003c01c40d006102c01540a0020,0x212320cc20691fb81ee01e971e341dc41d121caf1bfd1b991b0f1a6a1a3b19971968192c189517fe16ff16a9165315c91573150314ba1423137f12e8126b11781149110d10690fc50efa0eb10e680df70d5d0cfa0ca10bfa0ba10b3e0ace0a5109c7094908f3085c07eb073a0715067e061a057504dd046c035302f001ca00f20000)) else (if page < 35 then (0x1f20f006082f01700b405802b814e0a2050026412c08003881840a003701a0098042011e006401a00c005802a81400480140088017200d005802a814009202400a0030010005a4032016806802c01540a00340088016fc1700a7050026412e0940440210031fa0f906082c014009903e81e7e41d00e406a02d014e09904402100aa04801a7c83a01c80e006a029c13208804201800aa048f907403901a80c906303081320880420154090005f807802000f207403881b00d0058028010406b600a9052026412008801b00b8050010f807802d010007d03c81c40d005802a814006a019d704f027013209004281c40c20510087603a817e0bc058029c14808c0456203081520a204c824811808a0428057041780b8058029c14008f043021008002ef807803801820bc05c02a414e0a0043021010007403601700b0057028013c06a030a905382181080360177403601700a205002641140880430210091600a2050022010c08403881840a2010f807002d010007903a01840b8058028010407803801b80d40600240105a0218108034f806482c014009104401e0098010f807003501820a104c82000f007403881700b0005b805782a4140099048821c050010b0050024411008703881840a2010a482100aa0490120050018008002fc03c01c00d904c82000fe07903a01c00d005c02c0154040011002dc0280132096044015406a01800af803241840c105e02e01680b0057029c1440a004c825812408a040018406e0340130084023fc0f006c83241680ae04c82000e206102800dc068030017809b801a808003a01c40c205c02c015409202000a0016c20d403a01700b00550220053fc1a80c604701c40de06102f815009c04c017fe03e01e00e006082f01700b00500200081d40e9064830817c0b805b82a414c0a204b00dabf03801a8092048022810808003a01840b805802a8140060020008802be01e008003e81e40e206c03401600a003801a80c3c01d20a903c81a6d4132028f8064024010007903a01a00b005002480e0060011006002000fd40bf055829c115fa0fb06e833415609e049022b3019009003601a00b80500268124088020008802000f5501f00e605b02b81520a7051022810c0780056b033016c097026005ebf832013c09c0428122f00f806102e014c096045021810808003c81d00d0058de06c034812c086042013c092047f806403081700b2053025811408604202000f207403401600a004401a80233019009003401840b805802a813409202000880239816c0ae053828810c02f003f0032012008003401840b80580280124040011003fe033019009004301f00d006102c0154092020008d2419805c0280134088031fd06e833415e0ab04f0248115fe0fd07603341820bc05d027813809204501f2f209002800c00400110060023f01900c2057028812409004502180f806802c014009204401000479816c0ae05382181090006082f01700b003f80fc05f700a904c8224050010f607502e016e0ae055828812c08a01b57027812008f045021805e007,0x22d121b8212e20a420261fa91f461eaf1e181d741cdd1c601bbc1b3f1acf1a5219c818bc187317e9176c1687165815e8154414d4146413f3131b12ab118510ba10160fb20f1b0e910dfa0d120c6e0c320c100b450b090aa609f5095b091208c6081407a406b2060e05ab05070463040c03a9031202ae01d6018d012900e000630000) else (if page < 36 then (0x7403501840b8054828814009204502200a80280085a02000e804101f00f006e03501800900400148003f41f20e907003501780b8058028013809904a024411008703e01840820210087e83901a80c806102f01480a004e8264110085024f303501820bf053827c10c054f007003501820a905082640a8028f807002000fe07903401840b005702800d4041fa0f907603981b80c2060828813c09c04902280f9fa0fb07c83d41cc0c20510278138092045554078024011408804001c40d00610268120084028011008002200a00255407e83e01e00e907303801a80c804802140d005802a0083f41d20e607203601ae0cd06483101840bc05802bc1480a204f027012c09204602280f80560267803801a80c105482640fa028d405c028013208804381e40c205902a78033810007f03881a00c2050027811801df20ee07303901b00d706a030417c0b804f02700fc07802a53819c07f03881840a004f023003a9c0ce03f81c40bc050027811801d3605b01d807c03701a809802dfa0f906082c014009904881f4023fe0f907a03601ae0c105c01e35016809c04a82100a8005be83c016807d03a01c40d006102800dc06a014ff07e830417c0b80580283801a80c1054828013208402c8154051f20b8054826412e0880438158090028e0054826411205902a80a3f41f40f9074835c19a0c205e02d81680b0054829c1480a204f027012408c0450218091b00d4064030416809c04c824811008402b0154090018e406a033018a0c204302100ab2008402801240880300120080028011006002000be00e006b83341920c4057026412008804001c40d0060028012005e0260100047801ae09904281c40c00510240047e01c00d405c02d013809904402100b2055f8070021810805902ac041f20e905c028013209604400635019c0bf053823c10c0548003fc1f40f907703981c80c205f02f41740af051027012409104782280fdfa0cd05f82f01600af053829010bb00b8050026411005501a8057201600a0044021c0e20610288043a01700a90538288140092045022010e02e0140042980c805802a414e0a0044021c0d805c02a814005c0100065c02a414009904200d005c0280085802801160880087402e01520a7051028012408a044021c06c0280087402e01680a9051028012408a04400d0050010f907603a01600a2050026411808804201c40c20510086402e01520a405002200e206102880a00214806e03501900c105e82140d005a02c01500a004c00e00465c0d406082f01700b005702800e205a02a010004c01c00880133005201bc0d806b833c19a0c806082fc1700af0538288140099049022811008503401600a004e024808802200ae606a02d815c0a70430153fc1f20e606a03041700b6054829c14008602a0102800f906a03041780b0050026410007d02a010406e0350180083fc1f20c105e02dc1600a004cf703781a80cf06302380a804e0264001fe0f907303901bc0c205f02bc14409e04e024811407ee0064030414209904001a00c205c02c0140092011004001eaa035011408403a01700b005502480900280110057c830416e0a9053828013208604201c40de040f007603901c00dc06a033419009004602100aa0500260126000fa07c830416e0a90538218108071037dc0280132096044015402a005,0x25bf251b2484237722d322702200216920c5203b1f531e921d5f1cfc1c7f1bf51b371ac61a5519f11981191e18c8183017da175d16e0168a157114c0145d13b912ba124a11c01177110610b00fbd0f4d0eea0e7a0dd60d170ca70c6b0bc70b300a7f09f50936086a070006aa0606053a04d7046703a802ea024301ac00ee00630000) else (0x1fa0f907803801a80c206082f01600a9051028013209204502200f8071030815006a028,0x1190000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2305 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (8609+i)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8609 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8609 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8609 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8609 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8609 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8609 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8609 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8609 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8609 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8609 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8609 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8609 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8609 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8609 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8609 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8609 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8609 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8609 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8609 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8609 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8609 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8609 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8609 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8609 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8609 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8609 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8609 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8609 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8609 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8609 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8609 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8609 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8609 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<8609 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<8609 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<8609 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 1, refAt (2304+i.val)<8609 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2305) : refAt i<8609 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<8609, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2305) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8609, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2305
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96d04b881f04021b046b022a40306110a08d1046582334119e037301b781ef40d9e07a9075883d4c0f12000308c5838a41bfe10410855834bc0472017100b9821c40133087506a8401de09c204d901b680dcc06de036b001d8479c12a603cd08988124c1d1211cb00cd8067c032207bd035781ac40e4a078f03838471c0f6a096302c0823241276112301cb838a400ee074b062e80e241fba0d39028a80d0c11b604fd04ff833dc23e2095104a082f7c12450077827081c1c22460e2904a9824ec072e080f03de8160412c606b1037281e340e4606af03dc8138c06ea006f03d7847b4060202eb051981efa00df093b0464813840f7a0963038381e3c0e4a06b1026c8254c11f609a708e4847c422560950801dc479c12a603cd089881f840e160797035e81cb40ed60a2908fa848040fca003b053b80e4c14ce0a5b04a4824f41276075103bf839cc00e211e5047280e0c11d211ff03f281dfc015e07e303a8821fc0fc202f903f38258c02ae006f0034837b40fd2108507ab808440f65006f83f281dfc015e07e303a8821fc0fc202f903f38258c0e5a07970037808440f66108508e8815f41bda03e705dc828fc0ac200db06dc8295200df07e5005781f8c10fe07e704b181cb40f2e0f57006081fa401960ded05dc842ec04c20d18801dc1f840fc6120103f280be423ea11e703f38258c0e5a070b035e81e5c1452113103b581aec0f2a072b04a980f34209601ad07398204423ca007703758453c229a0751043f807b407e6039704a382164127a032904718237c1946031303e88089c188a0243012280a8418a600e903f4847440afa0ded060580f6c147e00b707fc801ec00fa077f01428026400de085d004b800ec1c5900e9817c8089c188a024f0121821fc12c60ba301388075c1f6e11df0137809ac04da007b003e804ec1b720847079c8219c10ba089d00878073c1c320b5100868072401d2025d05a640fce0fc6087f04a981f840dd6114d03f280be40fce096301be823840efe0329084e802bc11ea07c307ab823040fd20ab702be80984200d01ed83f181d4410fe095303f081bac229a07e5017c8258c0e5a06bd03cb81c2c018201ed01cb8251c06520ca303e884074044e07e90622815f41bda03db0124828fc20e501ed84a981f940fc602f9043f81bac229a00c104b180df411c2077f084e802bc019607c307ab8366c0fd2024902be837b401e30a3f006d401de079a07e1039681c2c0d7a07970514847d4240207e500d6839cc23ca081103f18412c05f211e703f38258c2262076b035d81e540e56095304428055c03da00690032837b407fa07e901f981d4401a2022306228090c05420c530138809bc04d6026d03bf81f7c067a037d064d80e5c0f660859049e8139c13320a45000b801ec00fa00770433821741c320b51012e803c4169903f384a980f341bda07e901fe81cb40e1606bd03cb828a40fca11e503f180be42262076b01bb8341c196603e307e98250c0efe07df005783d5c1eb2027100e981f4413ce0319053080ec203db07e103f18055c110a03cd039681c2c0d7a07970514847d4240207e500d6839cc23ca104b017c8479c0fce0963089881dac12a60b7304a480e3403da088f005b8306c0ea200c101f98034c217600db0130807fc1bed0c1b83f081f9423ca07e3017c83aac0fd211f303ef80cfc203a0c1a8755c0f8423a10be5819f8122c15a7036701af800cc066501ed83f081f8c02ae088503f284794102202f9089881dac0d7607950395837b40fd211f303ef80cfc1fa60751011183114048202550150807b418a601d700ed809c404e6026d03e881dfc17a20be5056981ecc063a0c8507558284a1fa7033f03f281f8c1966077f005783d64183707d1020ac105418350b7383f081f8c02ae088503f280be412c6095301cb8341c18d2037d047481d440efe00c100578032c1eae07e902be837b4147e10730124807fc01c20f9706cd83114227a01ec80d6c1f8c209607e1090081f9405f211f508f381f9c12c6072d038581af40f2e0a29089881dac12a603cd0464824ec072e01ad0375823cc06520ca303e8846dc23a203fd03f48220c198a022100eb8090c05ba0b7303bf82e5c0702075105d18006c00f501ad84cd824ec1192080f03f18412c0fc207e5017c8258c0e5a070b035e81e5c1452095301e68055c033201ad00348016400be006506f680ff40fd211f708f583f4c2417032d047c8482606ba1203821282eaa1fa707e3044281c2c0d7a06bb058e838ac0e5a07970592842a41c520c6307d881d4401a20223062e83f4a1f6307e503ca81e5c15fa0af3058381cb40d7a072b038580dd406f603e305ff81dfc1a4200af01388021c1f6111eb84cd83abc159204e7046d8463e225a098f04a8406b60fc207e503f18412c1336019900ab824ec05f20963039681c2c0d7a0797051480f34035a083f0196823e406d20bab06dc812a4132601eb03e18139c04aa0d7680d6c1f840fc6015704428266c1192080f082581f9405f2072d035e81aec0f2e070b04a9806b40ea2119701c08030407ba11f701ed842a40fd20e2901118318c1fa70c45000783f4a0183096303f18474407fa07e90447802dc01820223071fc38fc01b501ad849d81f8c209607e103f280be40d7a070b04a980dd40efe00af08f582ffc07c203a301d2806b40fd20f5908f9809c40fa207df065e8103c097208c108c7447ae0fca00af04b18474407fa07e9005f8223c19bb0cdd006d406be052e0c5280d6c266c09ce098f04648258c0e5a07970385847dc073610a904a8838a411e611ea80ccc1f8c02ae0885049d8232405f20963039681c2c0d7a079705148254c079a01990744806bc035a07df01ae80d7c174a08db01a381dfc232e00af01bd8481c07fa006909014481e0efe07e301f180e6c07c2095103f4821ec04e202390902c091c0141120383bf802bc12c611d101fe81fa4017e088f006d803941ed9120188fa8479c0fce0963039681c2c0d7a07970514844c40ed607e103f18254c2401) (ReplayFast.packedGroup 2 0x7bf03698269c1c520e43079440fce146603fb08d981f3a04bb08fb04dd4043e110a01cf02c0836dc11a208c9046582334119e101d008780fec03da0ffd078281de40d4a077b07148000c134e0f2880f6c223c01560d0a80e7c2344119608cd04678092403fe023900f58072610f601ad80dc847c2021f058101d180e9407a20bff05be8339c195e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7c88087c0db406e6036f01b58030412c605810442836dc11a208cb04668233c021e03f301f881a941a26118d06dc825b4124604b1049f809720d4b08cb046681f3c1c76) (ReplayFast.packedGroup 0 0xe170e5f03dc81ffc1c520c6306748462c037201b308f881a96134e))))
def a0 : List (Nat × Nat) := [(29,0x7803801a80c105482640a8028), (55,0x1f20e906b83341820b605a02a414e09e04e02140f8048), (59,0x7c83c01d20e006a03041520a104c81840b2028), (76,0x9a02d00e806d01b80d4048014), (96,0x7e03c01c00c806082d81680a104c821410007c03881a00c205802a814006a011), (116,0xfd07803901c00ce06303041700b0057029814007f03e01e40ee07103401840b0054028013c08403501780a00480220108038014006), (120,0x14008003041700b0050020008203e01c00d4060020), (134,0x7803b81c00de06783301940c804802380a004e), (135,0x7c83c01cc0e407003501900c105c02d81680b0057829c1480a104c821410007c03881a00c205802a814006a011), (204,0xfd07803981a80c1054829c14009904281e40d006102c815006a011), (214,0x3f41f20ec07303081820a204f027012408a03e01840ba055), (215,0xa083e010007903b01a00b0035), (228,0x3f41f20e6061030414409e04e024811407c03681840ba055), (231,0xa083f41f20f0073038018209e04e021410007c03881a00c205802a8140060020), (246,0xa002000fe04101b80d4060020), (302,0x3f419a0bc05802a8148085), (505,0x10007e83041780b805802bc14e0a404281f8098040), (522,0x35c19e0af0530258110087), (850,0xfd07803b40e004c), (901,0xf907803981c00c806103041440a104f027013209204502000f807003401840b00550280044014004), (1385,0x6c03501700b405002701320960490220108035), (1522,0xd706a03241700b40500270132092044021c108035), (1646,0x1f008003f81e40d005802080f807803801b80d4060020), (1823,0x7802000e206e034014008203e01e00e0060020), (1877,0x3fc1fa0c105c02c015e0a0), (2008,0x2d383e01a80c105f82bc1520a704e02000fe06802c015006a01e), (2247,0x1d40e907282fc1780b0053829011808a), (2305,0x7483641920a404a0230110085), (2306,0xb882d80ec03e01c00dc04c016), (2307,0x7803501820bf05e02d81600af053829011808003c81a00a805001c00c004c016), (2308,0x3a41920b80520280132094046022010a018), (2309,0x1d20c905c029014009d04c822010a018)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96304a980e3409de0e63074e413be126e04e301b9822141b6e036f027083efc14c20581026e81364079a04ef046a81a540e0a0707038481bf422120f3304d3826ec1b7201eb088b8095416460c4508c18088c17720e3a84ddc1c140b02096301b980dbc1a260c9104dd81c5a09df0937027180dcc110a0db701b7813841f7e0a6102c08258c09ba04d901b680dac16e609a7065b8236423e20c0b06a780e141b720caf03a5807ac1aba0ead012a81ec4188a04ef0663432de09c604e10530822141b6e0b7304d3824dc0b020963026c81aa411ae0fd103a48413407020eb50756838a418c2104304ec836e423060d6700f5431860e920989071d8088c188a04f9012a8293c183701db04e84302e06e6088501b78138c09c20fbf0799829841b6e0b7304d3824dc0b020963026c80db406d608d908f88353c11ca0db902b2807ac206e053300fa8002c1cca0d1b0590827040c2f0c8907144110e021e007702708136406da037301b780dac007611e701e6844c413ca0443037a81b8c0d2606f1036c81a440dc206dd036b82dac0dca096302c082fbc215a081106a78341c1c2a0c6306738252400720db902b28140c2281044388f382794021e0077026e8138409b204e301b980dbc0076095301e6844c41f7e044301cb82524128a094704a18216414c2061705f781b240d8e07a3072f81c440ee207b9071482c8419d2003904158452c1a910bef818080bac18960be386b583b320c2f036f01b98298413ca036d01b58185c0d9206c703d18397c0e2207b908f8838a417bf0db905e7c3d441641061781b980dbc110a0db7030b81c240d6a0b73874c83ccc0f5d061781b9822141b6e036f05308185c0d2e08d30356839ac0d620afb8516838a41e660d47056e82b461b721116830bc0dcc110a0db701b7829840b0209e501b680dac0c2e091b048c823540d2a06f9038181c140e0e0a2d07998351c1b7201eb081b8445c04aa01f500058385c16460239062282f6c18760d0f043b814cc160e080d00138159415e60d3b05dc82bd415f60aff080e820ec15a20ede830bc22140b0209e505a8836e4195e049f00f580f4404aa01f501fd808e4188a08770013801e4136a061701da42d4615ae11f08530c1ffc0f7a0e81044283ccc1ecd044381e680ddc1cae0e8104b18110c060202eb0502c312c1d99044381bb83a040b020963072b8221406ea0e7b027083cb422aa038d07df8279409ba04d9027180db406e6036f01b58254c079a0db7075c8269c1d3a031f03828110c140a0ecd068982ee41b720565081b814cc00160bda8502c221406e6036f00f6826ec03fe044586f7832420887091b07408395c110a037306db83ae4134e058104b180dbc06d603fb062580e6c074603a5038b82544203a0edf04dd83244088a0443022a8115c03b6041d820e8130a137709050480822140a66052b05ed8002c1d360a0504e840c7e06ee0e81072b822141b6e0eb904d38258c06ea0e7b08aa8279411b2098b04b383194137603f1018f83b34208609d9068b832ba063f0e570442836dc1d72101d00f683b7c049201ff006e808e4188a09d1043b8089403b60027018f831421377037704f2823641d0209a704b18395c12a6106701fd84074074603a501e882ffc149e0caf078c4043e00ee04d9027180db406e6036f01b5800ec23ce095301e6844c4119e08c9049d80e5c021e09bb037a81bc4214a06db04b181f8410fe06e706db80c0405d609e786f581bda1377010f049d8137409c204d9027180db406e6036f01b58254c1f7e01c904f381ee40ffe075703f0826ea14670ed703e44279e0b120fbf049d82344119208cb04668233c09ba04e1026c8138c06da037301b780dac12a603cd044280be4060202eb04f38258c0fc20a33052a81abc2246074b03df838a41bd60f08852ac230412c6088501b680dcc06de036b0073828dc19be0e4308318344c17720c0304b6815e40a560be305da428ce12a6093b03f08258c108e0deb03e74279e11a208c9046582334119e077503de81b3c0f520eb107a9844540eb6110b04038000c00e60e29047d803bc18de038905d58046c0a22035301a58340c191e0543008481fc404d20bcf0283407260e5a07e100e481ee40eae09bb83e4821f41dad01c9839681f84110a01c906db81eba0fc3058104b182344119608cd04678269c0fc2089d8657847c20393088506db81cb40b02096304688203c119608cd0467821740fc20e090359838a418c610ab088b80724047107e184688232c119e08fb04d381f8412a1085d84688232c119a08cf049182df419ce0db90657840dc1c1206b307204211e0b020963049d82344119208cb04668233c12a60fe901c4801d418c20d8d04d3847c412a20caf03f0c2e04128209ff02b241cb611a208c9046582334119e07ff03de81b3c0f520eb107a98445422160885088b806b41c5208fb0077842ac037202390392c21ec1a8d010f849d82344101e08cb04668233c09c204d9027180db406e6036f01b58254c079a010f037a81bc40db20691037081b9412c610ad058e838541c260c63038583824035a030101758312c0ded070b84b182344119608cd0467823ec134e11f101f9c444412a101ad807383fea021f0375049d82344101e08cb04668233c09ba04e1026c8138c06da037301b58254c079a0fbf01f98043c0eea07710350832240eca08850714836dc18c60ce903b38462c134e01ac81f9c2344119608cd046780db406e6036f01b58162407e606c7072f81ee40ffe0e2904b1833a40e1603fb044083d2c146e07c9047d8269c20520bee8385c232c0f7206c7046682344119e0e5f0714833a40ffe096301e882ffc16fa0ce706dc832bc223607c881f9c1624119608cd01b980dbc110a0301017581c2c12c60c4b01f981efc1c860de08385c2344119208cb04668233c06da037301b780dac0f7a07a9075884454100e0003047d80f84196e118d051b8253412be092304b6812f412ea0ea48087c2344101e08cb04668233c06da036b008781b1c0e15) (ReplayFast.packedGroup 3 0x181701eb012a831141816074b0796835e404520d4f06ae8331c0f610c0b87df8221406de037302718138414c2036b01b6813641b6e0b7305a8836e403d601f5073280954188a1037024f832bc0b02096307998002c19d20e29064482704181608d703a483bac1d6a0d790111811b418c209d901e982f840a5609f68605c0dcc1f7e01eb00fa8221406de04e3012a808e410ee0027043a8311403f604e106db82dcc14c2058104b18137409b2036d01b58254c079a0c33046c82bc41a9e0d5d057781594130e0533028180d84067e08e7046f80cf420ae0d510632800dc13ae03f106008416421ce084f02618414209df04e301b9822141b6e036f027083efc14c2))
def a1 : List (Nat × Nat) := [(135,0xf907803a41c00d406082a414209904402140c2028), (214,0x1c00c804001a00c20550268124040007), (228,0x3e41e00e607203801900c105802b814809e04e024010a08003e01a00c205802a8140040011), (399,0x2000f007303801820b805a02bc1520a70508278138092048022810808003e01a00c205802a8140040011), (505,0x7e83b01ba0cd05e02c015e0a404f024811808a), (526,0x7f03801be0da067831c13c05e), (545,0xf907803a41c00d406082bc1520a104c82200c2028), (546,0x16007e83e41e80ec070030410007c03081600a0020), (631,0xf907803a41c00d406082d015c0a9053828413208804202000f807103081600aa011), (779,0x2aa82d0124034), (901,0x7e83e41cc0cd06082c015e0a404f027010a07c), (914,0x3c01c00dc066832018809004601b40a004c), (918,0x7e03c01c00c8057024010a08003e01a00c205802a8140040011), (1008,0x7e83e41cc0cd06082c015c0a404f027010a07c), (1059,0xfd07c83981820b605702a414e09e04e02140f804c), (1070,0x8003f41f20f007303901c00bc05d027813809004282000f807103401840b00500260124040011), (1102,0x1fa0f9076039819a0c206082e814409e04e024811407c), (1245,0x7e83e41e00ec07483981c00dc06082e01440a104c824c11008003e01c40d006102a8140092011), (1267,0x1fa0c105e02e016e0b004801f8080010), (1282,0xfd06082f01700af04302100fc040), (1305,0xf0066032015c09004281c00d005802a8124060011), (1322,0x2000fd07c83c01d20e607203301900c206082c015c0a2050826412408a03f01f00e206803081600aa0500268124080011), (1328,0x7e03c019009004201f00d005802a8140040011), (1384,0x1fa0e006e832012008003401840b00500248080022007), (1405,0xafc0fd07803b01c80e006a03341900c2049024011808604202000d006102c01540a004c02480c0040011), (1448,0x3f41f20ec073037019a0c1051027813809204602280f804c), (1465,0x1980c8049024011408403401600aa05002600c0040011), (1511,0xaa80e0064022810808003401840b8055024808002200a), (1519,0x15501fa0e006e832011408404001a00c2055024808002200a), (1521,0xfe07c828410807e), (1527,0x3f41f20c105e02e015e0a104202040e2061), (1541,0x10007e83e41e00ec07483981c80e006a03341900c105e02ec1680ae05502a41440a104f0270132092046022811008404001f00e206803081700b00550280090040011), (1549,0x160070037c10007f03081540a0020), (1584,0x2bf83f81e00e6070030c15c08e04001c40d006102a814009c020)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10104e580dcc06de036b0799800dc11aa0695034b81c14145a047705918000c146e053707b98351c1b720f2a829bc000c120208d504b180dcc06de0bef017583c441d9a000f052a830dc091a052d808d813b6191e0f1e823bc1c1418660703037c82464026b091b0734400de06e6036f0442800ec1f7e11e701b6801dc06c20f3301e68254c0726093d042c8250c12920aaf053b8173c09de058104b180404139605f501b5816fc226205b1009a8234c11ae038301bb80df411ca08e101c2823a4145a11f102d78171c1b72003705b9842d409620b63041783d1c1182097304b8827fc024a02eb0456809341ad604e90276808f2006f08d7046980dac06da11f106dc8160412c60caf024f83574130e09f302b28140c006e030101758439a006f05fd0304817ac11ae0c33057882bbc0b96059d02d38234c06da105702de816d4110a059902ee8184c0bd2037302d580dbc0b3e060b02f88178c0bf605b906db840dc03d605d500058095403ea01fb02d4808e41cca0875043b82c84004e0e2906448270417360c6506a88168c1a3609d7001b812340a6e052d01f880f5407a6105902f3811dc0c06060102e28439c0b82060f042781784142e0bdc809ac22141e660963009a83ae41ee60f47000180c0405d60f9f08338261411b10135844283ccc0b02096304a981c2c11da08f1035683e7c145a0003051b83c3c1a8e046d06dc8445c17de0301017583c4407f60ecd07a08003c00e603e701ed807d4010a011b06d68442403e2007b0681833ec1d4e0135022841c2e12c608d9076d826141c52070b03f0c0c0405d610668385c2364130a088502c0836dc063e0b51078883f441b720caf075a80e0403d60ead012a83184188a054908c1413be00ee010101b980dbc007611e704a980f34226207ff03ba83a040da2071503d581bd4110a0157018283d9c14c60a77042a800e4127a08e9020681ef41f820491023dc10c421ea04088206c20ac000e00ed08e140d860202095301e6844c4092611cb00cd80674033e019105ed829dc07260e5d08e3824f422e609c101b0847341d020f1f02c08150408f604310217810342389010184a980f34060e0a90803bc0db406e6036f01b5800ec23ce095308988138c09b204e1003b81ccc0d86073103ce81b140e1e079f061781fd4160607f903db84344110a0d0f0714833a402020f3306f082c840f8e0459849d8043a020307f50617843440e1e0733036281e7c145207b703b780db406e6036f01b580f34092601a500808064c0fd60391073c82704140d0391836281edc0d8607f5044281c3c0f3e073103ce81ccc16060d0f0714842ac19d207f902c08258c12a6080f049d8318c021e07c70460839842252023d00e0808c41a2607fa8087c1c2c0fc1007782708138c06da037301b780dac007611e704a980f3422620077008780c1c1c620eff018680c14220a035701a780e3c0722014f07c28395c1d02088504b1816041e660f7304d383a7408b20f11027780c0405d603fb076680f4c0e9206fb048d81a540e0a0c33073b82956120a014f0007830dc02360d0306478042414970b95038641d26134e09630887413be1d0209a7072b822141bc2115500a7840dc1bfe1041076e806e402260edf0648803bc02e20173050e814ac106600250120808e4188a0871043a8088c1aa20ecd069a839ea08b30e8104d38395c110a0de104b184554029e0bef081b837fc208201b900898324401de017100b9814ac1a8e083300128090404720871043a835441cf6044381eb80f12021f007702708136409c6036d01b980dbc06d6003b08f38254c079a113100878110c08b20fc9037a81b8c0d2606f1036c81a440dc206dd036b82dac0dca06db04b181604184e10ad058e8353c029a087f070a8384c19ce0b210687836e410aa003900768203409de0301017581bdc1806049f0373830a41182108b06c480934030a023d05b48086e0436050f810f8099c1bb504ef801c81bc40dea0db708a081b9c04d209a702b2411660886010f003b8137409c204d9027180dcc06de003b08f38254c079a0fbf05308258c0b020afb0442813bc060202eb01fd811640d360697046981ab41cd606b1034f81b541c520f3307a08344c177203e706f582b7403ea0085008d836e41cf6000300078323c00da01f1078f801ec1d4e050f0235c08a40af1045984a98479c0076036f01b98138c09c20077008783efc14c2096302c080f3408860afb027780c0407f602eb04428137409b2036d022c80e5c126a094904a1811ac123608d5038281c1c0dfa0717068982ee407ce0db90258815940a6609ff05ed83eac00160edf000a8089c205a0c37011e802141f29046b84a980dbc06e604e3027083efc14c2096302c080f3407f60afb04428137409b2036d01b5811ac0f1e074b079681efc23e20d4f060180f4c17c20caf04ff82dcc19fa0dbf03d8411ae06de0373057d8221414c2058104b180db406d60f33052a81aa411ae074903d682c841d6a1043060180f4c1c520caf04b68382408d60dbf05254295606e6036f057d822141e660a6102c08258c11b210e7052a82dca08b3036f01b98138c09c20fbf05308258c09b2095301e68116411aa071706f58442208b3093701b780dcc09c604e107df82bec110a0a6102c08258c09ba04d901b680dac12a603cd08338235c1a9e0d6b0470823a419ce0c03024f825b412e2046b05b9829540e960dbf022c81ec215f70737036481b1c0f460e5f038881ee40eae0e29043e826ee1e660b208277c479c0076036f01b98138c09c20077008783efc14c20443026e8254c079a11310442836dc09de0397049a82524128e0943042c826ec0d2e08d30356839ac0d620afb035a426ee110a036f01b98138c09c20fbf05308160412c604dd026c80f34181608d5034a81c140e0e06fd0799826ec1b7201eb081b8445c04aa000b05918311417b602230299836f41c750c0b827180dcc110a0db701b7813841f7e0a6102c08258c09ba04d901b680dac16e60b5106dc8302c195d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xecd02a48281e0a2209f68451c088c220e0a648385c23641316115504b18254c06ea0e7b063280f4407f60d1700f6827641d99017f84428258c20860b510648838ec105e08c100d983d2401ce0a0d028180884043201f501018081402fe0ebd00948386c11460120801bc2214079a0953003b80e4c127a0949055783efc09de11e7001d80db406c2) (ReplayFast.packedGroup 1 0x17f8714825a40e42098507c28152402fd0a37801c810320a9308d904c2822140b02096304a9836e4195e01eb012a807e403fe070b078883f44070203cf077d83b7c1146))))
def a2 : List (Nat × Nat) := [(27,0x7c83c01c00d406403041520a104c82200e20680308124050011), (59,0x1f20f007483801a80c10548284132028), (128,0x1d00c1054826410a028), (135,0x3f41f20e606683041600a404f027010a07c), (154,0xcc457f06102e814409e04e024c084022), (191,0x15541fa0f907803b01c00d4066830c1820b805a02a414e0a204f0270124090046022810c08404001f00e206102c01540a00490100044014004), (269,0x1c0c0ea071037815406a02f), (432,0xf907403801a80c1054827013207c03081640aa028), (456,0x3e41e00e607003201820a904f027012008503e01a00c00550280110040011), (518,0x24010805502801240600240100050022005), (545,0x7b03041700b7057829812c036), (556,0x3f41f20e606683041600a904f027010a07c), (565,0x10007f83e81ec0de03f01c40de02f), (571,0x57f0510278138093), (573,0xe807203601a80cc06483181840880420154090005), (630,0x5201ac0c804302100d00610280124010007), (631,0x3f01f20f007003501820a905082640c2028), (647,0x38181d40e206f035015406a02f), (662,0x4441ac0c804302100d00610280124010007), (667,0x1fa0f906403041700a104c824c10808103881a00c20550280124022007), (676,0x1fa0f907803801ba0cd06082e01680a9053828813c09c049024011408604202000e206102c0140040011), (901,0xa004001fa0c105d82e01680af054829c14409e04e02481140860420200060020), (932,0x1fe0fd066830417409e04e024811407c), (1008,0x1cc0c105e02e01520a7049022810c08404081f00e2061), (1105,0xb804b82000f006082f01700b005702000fe07102800c005e026), (1245,0xaa80c8048022810806802c01540a0049018008002200a), (1283,0x8003fc1f40f906782f816e07e), (1307,0x240108055028012406a0300120080022005), (1317,0x3fc1b00d20630258126056), (1322,0x3fc1b00c804b024c120068030815409202f0100044010007)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d504c683e7c03da054f04d083af413f602d3043b832ec03b60edf01c3c116c08a9035986488140c06ae0eef075c40d5e105e01b300f583c8c03ea0351875e83e7a00db093d04a1825241f7e058104b180db406d6095301e6801b411a608d701c180ddc06fa038508f880fc405f203010175829cc1c0603fb06b5827fc0aae0c0301a7c15b402ff08ad0877401b6110a085904a483efc0b02096301b680dcc06de036b04a980f3422aa0a3700bf83e7c00da0bef017c80c0405d60f11053980fec1d9a007304ce80f2c0711006d800181ab4110a094902488160412c6037301b781644141a0eb9077783bb40aae01eb081b8095403ea021107a083af4186e0a730788821dc0022099d011d83b7c13fe04f1045680d6a001b0fbf02778160412c611e7001d80db400ee036100808254c079a09cb01b980dbc06d6000d071881c1c1cfa07b9035781c8c0f1a06b103c7829dc0726038301bb80e141612094904a1847c40e960db9003680c0405d603fb06b58300407a609d905f08127c187609ff03d7838a419fa08c1059081ec401ea0d048036c1e3c0d62070708f8836e40e9607b904428160412c60efb00f581ec404aa01f90451835ac13b20be104ff822b417f60cfd0258400361f7e04ef02c08258c23ce003b01b6801dc06c2010104a980f341396037301b780dac226205b9000680c34060a035901ab80d3c06a20e5708aa816a40b46088502a280ebc12360905034a81c1408ee038705f780be4060202eb0788814fc0a8203fb0766814040796102705da815b40ade050d02b4839ec1e3e08ad0689844241b7204b101ca8216406b60a37076f82c8c002a111f050c801b4082f004705a340e1e0e0a069504a98272c0a8a0e570442828340e1209a702c881404145a038701ca8251c1286085906a3828dc1b720b2300f58095403ea0025061b821dc001e00110009808ec0dfa03b1027a83b7a070f0705072b82214141a070904d3816440a020a2d034a8254c1396054502cb8160412c605e902f180e2c0bae083300128090403ea0085006e8046c13a201eb00dc8105c1e22046d04ce80e1c0a8208a30108833cc1d9a0a550591411b61e220705072b8160412c609530689844240e2e038104514105e12c6070904d3816040ac205ed02e38140c0bfa050102ea824140bc2090302db81c140b4e05cf02ee8184c12a609cb02fa816ac0b3e060b02f8816fc0bf605b101bc82a3c06f609ff068982d9c0b7a0e7b02d78268c0a9e060f038b817e40ba609b10303807b403ae01d300ed811b40b8a09fb01fd817640bca070d02f781704074e03a302428120c0a2e05b302ce8105c0bfe05c902ca4175e0e0a050105168140c1cae0885050681c24134e069506a3836e4206e01eb07918084403ea0b2302a0830dc133a000f04ff840a40df9059182c0814fc1922021102a4c36e4206d03af81a780d5c060a030d079d80eba0a8b0e5702c08258c12a608ef047881ab4077602f9018080bac0a7e054101fd83b340a0204fd02b482ed40ada050d067c82f32077706ad0477823ac11da0e5704428258c12a61097050683a741d72093d01c5828b41e1e0d470236836e403d6025500fa83d04004a0f1101d8821dc09ea023a81d7c04041cae088507df8160412c6095301e68272c06da037301b780dac11b2104d04b5825a41c5203af017c80c0405d6054101fd83b340ad203d30601815bc0e920845024b83ae41b72082f04608039c1ab103af80808254c079a09cb046c8395c110a113108aa83efc0b02096301b680dcc06de036b050683824134e03af06dc81524093e103700f580e540422025500fa807fc128e05410012830dc1e0608770439811b4047603bb07888088c1d9a0c0302888319c1cf503bb85ff801e409ea09b481d7c3824134e098504b18410c16a20e3b04198009403ea09d100e98076c04670e5303cd400361f7e007700808254c079a09cb01b980dbc0076113101c982164001a06c9036381e8c1cbe071103b88299c1c5207570590800de10fa0a368006c0f3412a6007701c9824f410b2094304a482abc14ee059907df813bc0b02096308f3800ec06da036100808272c06e6036f01b5844c40b620885001b80844001a08d5034a81a5c0e0a06ff023b828b4146e0b23000180ebc17de03010175808cc1e2203fb07668003c00e603e7067f830da075f0003038282354110a094304a483efc0b02096301b980dbc12a603cd050681c241a8e0db900f58095403ea0ebd061b821dc002600110007808ec1dbe06fd027a80de406ea03af073d80f840e2e09d301ad8155c0a8a053f013f826bc091a052481adc250c12920565050a827fa001b021103018173c1f7e058103098258c0bd205f501b9816ac06de059f01b680dac0c1605f102f180f340b7e095302fd816e4001a08d3046b80e0c06ee037d047282384070a08e90516847c40b6a05bd02d3816740b5e05cb02e3836e40bd603f1018080bac046605c501fd818341ad605f701e980f9c13b20c0305f081d240b82060904b6825bc12e20503027e827fc0bae05ef02f08174c0bfa03bb0456833f40b6e04e902ed815b40c02054101ad80d4c091a05a902d18179c0b2103f1846b8234c06d6036d08f8836e4110a037301b7807ac04aa01f500fc83994190a0b21082b838a407e20f47074c40fc6191208d7061982bc415de08d301b580db423e2058104b1832bc10860d5d04c3827cc18ca09d701f88439c11460747038c82c3c03fb0c3d058682bb418fe0c57060b400360416020f04428160412c609530797845541c560a3700bf81ab41f3e0a2d000682fbc060202eb011983c4407f60ecd07a08003c00e603e7067f4003600060885050683ae40006069904768221412a60f0f06a3811b41b7201eb012a807d403fa0f41075e830dc1e220877041682084001a081f01ba808ec164a0b2f073d813d415ca03af057580f8407c61095036a8203413a60a618621809e40112009e8506c28340fc301f5066a405fe12c608d904c281f84209e08d90354805fc2099) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8a3077d83b341dbe03af81ed8144405b70bb904fb40a061f7e037301b78221406b20db900f5807fc11e2058104b18254c079a037901ba839ec050209ff02ab822b41a2a04e9036a80e9405a701ed01fd40a0606e6036f044280d641b7201eb016d807fc03ea091f01b6812c411e208ed02488160412c60e0302b28151c04be0bb904d780a041e46) (ReplayFast.packedGroup 1 0xa0606e6036f01e680d641b7204b100f58095403f2028101f88267c1aa503f18788822140b02096304a9842fc0702))))
def a3 : List (Nat × Nat) := [(6,0x7c83c01c00d406403041520a104c8184050011), (27,0x240108055028012406a02f0120080022005), (54,0xfd07c83c01d00e006a03241820b4054829c14a0a2050826412408c04201f00e206102c0154092011), (191,0x3e81dc0ec07583741b60aa), (254,0x1750afe0c2057028813c09c02100e805c022), (281,0xde06c030c12c056), (320,0x3f41f20f007603a01c80e006d03601a80c906103041540a9053828814209c04c822c11008604202000f807103081600aa05002400d4060011), (361,0x140080030417c0bc05c02c010007f01b80d4060020), (365,0x4001fe0fd07b03981c80cf06102f814407e), (423,0xff07d03dc1d80eb06e836c17e0aa), (424,0x22009004582100a00300100044018004), (427,0x3801a8090045821010007403081600aa05002680c0040011), (429,0x2000fd07d03e41dc0e606783341840bc05282880f806a), (451,0x77037819e0cd065032411c04e), (471,0x8003fc1fa0f9073039019e0c206082dc14407e), (477,0xfd07803801a80c806082a412008b044821810808003081600aa0500248080022008), (523,0x161043015c08c0370130038010007), (676,0x1fa0f0070037412008003881a00c20580280080022008), (1008,0xb0824009a0490180080022008), (1286,0x70024010006102a814009a0490180080022008), (1328,0x38184d816c07f03501980c803e01b80d404c016)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdeb077c810fe016e0df28191c1d34110a104b03e78423c04460a128088c44c4079a003b01b780dcc001a010101838254c1276039708f3801dc018203af0825822141b6e05e302f880e7c0592036b01b68044411a2080f046582334119e08fb0201835c4069603550198813c40646071d03b0832240e860e29062e83a8c1d5a01eb027781da20647104b0442836dc059208fb0201813c412a60963049d8254409be08d104648232c119a08cf0191810fc1ca904f18442839940d3a024100fa835e403d606b70277c116c17e1043f86db8258c11a208c9046582334119e0d91012f810bc016e00af07fe837ac1c76101d08f9810b41b720caf00f580f3c12b6029f01e4809cc18a5042d84678232c17020403047d828741436055f03e9826940a120427828d8440a0647088504cd841bc06460db90846807aa06470b81042f8412c110a0db704b18287420860a1b02238157c0ac2032304d28107c07de1081071a828e4096210fc8164c22142096096304648232c119a0953043d8269c1ae607cb070481d9c0d66074d027480904048602a107148097c18ba0c6f062982c7c22da081906f58320c142602c903e7404462096088506db8258c119608cd0213810b407420111070481acc0e9a0e290674840dc18de01b901208410c211d0111844282344119208cb04668233c11f60d7105f880cc403d6103700fa80814022200030732805d4163e0e2906448097c1b2103a184428232c119a087b04d382a6c1c1206b3072481d32073f05d503088040409be0c230825817cc12c605e902ee80c1c12a603cd049d80e5c1336059904688232c119a08cf030280dcc0b56036f02cf80db406d6060b02df817ec226205b902d882e5c06f605bd02d7813a411f609a70201835c42052095101f980d2c06aa0331071a844b4127e039d01cf80e8408b6041f02168169c0b5205a102e18248c195e074902ce817e40b6605db02e58173416fa05ed050d815840c1e060902af825e412ea043f01fa813fc135a09a902f0817bc0ba205c502fe816dc0c0205928274c2324119608cd03e5838240d66077b071482c7c0ece04b184428097c015e0fad0242c4244156d03f384658233411f603f3022340ebe0202104b00608258c00ee030704a980f341276039704cd8232c119a036d01b980dbc06d604e704548263c1326099106f480ebc08f70f99083540ebe110a093b01838203c1b6e047b035781c8c0f1a07af047d8351c075e0bab06dc81d2c06aa0ea300f5411ee110a0db7049d8203c119608cd0467844c408f6106d04a882e040abe0db9088b807ac206e025500fa80a7c1c860c4504e983994043a022303ac81d0c0e8e071906298120e04d60e20823dc24ec060e08c904658233422620b9701d781f2c1c1207cf035981dec1c520ce9058f83ddc16fe076681d7c232c119a08fb01f98351a0183007701838254c079a093b01cb8040411a2080f046582334119e036d01b980dbc06d6113103ff81dd410060af9036781cf40f520eb107a98412c110a02f9012f834ec163a10cb0714820341c5607cd047d8030408060d7101aa80cc4075e042f005781e24172e038103ad83ab41d4607db04e8807ac1a46045b0666806e4036e09b103f882c94086e01d507de411b610860d748217c361c10e20ab681d7c1f342262077504018097c0ffe02f904428412c0d9e0ce9081b806e41abe087b054d82adc048200af063781e24172e075a8060c04040ffe104b089881dd41276030701b980dbc12a600c105cb81cb200ef010101838254c079a093b01cb8266c11a208c904078232c119a08cf01b680dcc06de036b00cd80674032201a103fe81b2c0e7207a50401836440f760e6703f78258c1c5204df0036847b40f9608fb0201835c4069611e903ac831741df607d9022d8333200db096303658254c0b0a0f99017580fec100a03e101ed8449a001b037301b7800ec12a603cd0898801dc0202000d073c81dbc185e07f501828438414c610d10442829dc10aa093d051b845c2001b007700808254c079a09cb01b680dbc06d6003b08f3844c406c204ef0006844140dc60693037881b740dae0b6b053b80e4c14ce038301c2823a41292093d08f8836e400da014d00ac81b94014f04910217401b606de0691034981b5c0dc6036d01b581b840db210ad070a82c84184e0373003681b9409220fb3023d401b6007206d7037881a4c0b0209630076801b4060202eb01fd81bdc07a60be103a48140c0dce01750614823041415006d801c81bc40db6087f036b81a4c12c6114100f5809a404aa01f906f48228c0ded000d82778160412c611e7001d80db400ee036100808254c079a09cb01b980dbc06d6113107df8003406160491053b80e4c155e0949042c824f400da08d5034a81a5c0e2206ff023b82f6c110a00a701d782fbc05f20301053980fec133a03cb81df84422075f0711044281c140d2e0695046a810c4075e0eb904178230403660ec506028278c04060e0681d7c3c44110a058104b18254c1aa6099f088480f2c07020db9077d807ac1dbe025500fc8228c075e0ecc8218c00c40e0a0697034a8235406f20375073d802b4086201eb04f1806e4079607088218c07d403ee000105918102610560005001240006000203f18020801520797058104b1832440ac2050304ff8268c1436082f00d98278c1e4601f50140c3af4164500a7801880dcc06de0a370323819640c9a000b0591829cc07f6065701df819241cf600ad002080284014e00548036c0f3412a60077000680c2c0726093d042c82abc14ee049107df813bc23ce003b01b680d84020209cb01b980dbc2262006d036481b1c0f460e5f03b88395c1a020e29047481d5c1642087d051b843d41f8204090218401b6127a094304a48124406160fbf01b7801b41cba117301408234c11d20fc102188275408120359887a83a620503030b0248839740b02096304a980f3411b2028105f780be4060202eb053980fec1d9a099d01e5842fa0503091f0185812441cba088507df80db40501) (ReplayFast.packedGroup 2 0x11e7001d800340182010101838254c079a093b01cb8266c119208cb04668233c022202f90036836441c51011188f3800ec001a03af044280404209600c104b1801dc060e095301e6824ec072e08c904658233406da037301b780dac0be205e30898836dc073e02c9008881f2c1c120767035981d3409d2025f071483174163e000f0191815f413b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8fb04d38100c1ae201b905f880d2c2086041f086d40c8e0d8e08cb04648233411a208cf072f838a4163e04e703dc8445c131e099300d6806e40f920111847d8351a00db) (ReplayFast.packedGroup 0 0xe7e119a08cf01b680dcc06d60785005783eb417a6029f03e48274403d6))))
def a4 : List (Nat × Nat) := [(0,0x11802c00e006e02000c8050022007), (6,0xf907803801a80c10548284132028), (54,0xf007003501820a9050826410a0710308140050011), (59,0x3e01e00e006082a414209904281f00c205902a8140050011), (83,0x7c83a01a00c90630264110048), (96,0x3f01f00f007003041520a104c82140f806102a8140050011), (136,0x3c01d80e006e03341900c404802140a004c), (320,0x57e088024011408604201400600200088030014004), (356,0x1fa0f807803b41d20c906082e01680ae054829c12008504001c40b00550280130040011), (401,0xf807803a41cc0e0064024010a08003801a00c205802a8140040011), (428,0x7403601980c906302481140880420154098045), (463,0x3f41f00f007483981c00c906103041780b6054828413208a04282000f807903a01c00d006102c01540a0035), (464,0x1fa0f007682b812008504001c40d00500260124040011), (471,0x7c03c01c00c806082a414209904281f00e206102a8140050011), (485,0x3dc1cc0bf057029c10c084), (504,0x11802c00e006e02000c8050010007), (505,0x7e83b01a00cd06202f01600af052027810a04c), (516,0x8802400a00300100064022005), (531,0x3cc1d40d705c02dc15c0ab0510258114036), (534,0x1fa0f807603901b80d406683241780b805b82d015c0ab04b02140f807402b0138098036), (535,0x1f00f005a02000f207403881a00b005001c00d4060014), (536,0x15f81fa0f907603801a80c906082bc1520a7051024c12008c04202000f806102c01540a00350180080032011), (543,0xf807002000f207403401840b8058028010406a020), (566,0x6ee2d383081760a202d010804401e), (573,0x1f00f407603801820bc058027013209204502040e2061), (577,0x1fc0f207703501980c8042011002800c004), (578,0xbc83e01e009004001e40e807103401600a00380180080022007), (600,0x3e01e009004001e40e206802c01540a003701a8080022007)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11bd06db80c7c11aa0695038281bfc0e26047703848097c089a09a705ed8104c09be048b078f847cc1d9a057d05dc815841b720f2300f584234164504138442836dc0e1209a7038981a5411aa0919048d82b2409ce070704bf826441e660b2300018445c1d360f7700dc83aec13a20c5302af81c5c058b02c502a940c7e2096088501b9800ec226203cd000680db400da038f08de836dc1336038d049b8022c06de036b08f38104c09be031f01fa810d409d21155046c83c442212025f03548262c1d6a03810826814241df60e2906f48318209d3088501e680e3c237a104b06db8104c133603f5021a8258c12a6037d047282384070a08e9027481a841912074303af81d9c1c520efb0590813bc09e30de90821837141b720f228277c1da40e8610d903bb413a6110a11bd06db8258c1382025f022682f641a3604290272838e41d32057d04ec83be41e4504e5812f8258c089e057d03a48410c12420db9021f8300a089f025f083c82744053e0fad03c5847cc0f01044d812f800c4087700b90217410d62096087b04d3835cc0ece0fdb01508097c1f5903f58442836dc126e096303b981b2c0e7207a503d383b3c15be07cb0470823a41a7609a70840820341bd210430687809a41b721136818fc24dc12c6036d01b980dbc06d6095301e6844c4172e031f01bb839ec07ea057d08aa823641d9e00af08338097c1316096b04b380a1423e60271014f81e6c0a4e09d102458076c090d041384cd824dc110a104b0273822a41302098f04c8823641bd2035301aac1a84191207650714826ea06a708850164823a411c2037d01bb82044126e025f085c83ccc21ca105704d980a8420d102c9887181eea0117006d000680db406e6036f01b5800ec23ce095301e6844c40eea0803074081b440e2a07ab039f81bd4033a025f018283d9c110a015707918215400720a3700d981ef40f9a02c905318299c14b60a7704a4825141286093d03ad81e24070608e5047080e1411d20efb0057842241aa607db08438122c17fa0923060081fc4131a055104eb809d401160df481a5c0a4c13b502c988f3800ec06de0373003681bd41d020f67089881dd410aa088500ab828dc0f7a000d04018067404be0f2300d9800e4060a071501b68270412a603cd08258137c085e0505005c802bc17b20fe703c481fc4072e033d08f982524128a0947068d8201c085204250774401b6001a037302d580dbc0b3e036d01b5800ec23ce060b02f180f340b7e095302fd844c40b7205b1046782334119608c9046880c1c1276010102cc80e5c1336006d036181dbc185e07f503fb81fe41b1e104b04428097c12c60e29058f810b4059210df00a58054c028a015d08df8308c0baa07c702e6817640faa05df02f381fac11f609a70201835c41446101305ce806541722095106988287407e6035301a580d540662043b04ad8257412ae085f071a812ac0eaa106f021a8169c0b5205a102e8816dc0c1205c302f583ad418ba000f02098113c089a059d02e4817e40bde04e502be814640af504e582d781d540b6a05e90308817f40be607f70302817c40c1e07fb02c6843ec0b75042d84b181fdc12a6058507cc80b9c07f6039f03fd40b260d8608cb0464823341b1e0e29058f81fe412c6113103b781fdc04be010103fa8412c185e030704a980f341276039704cd82344119e036d01b980dbc06d6042d025881e0c172e038103aa83ab40faa04e5020f81f1c059208fb06b8825441a62034b071a8440c0a36051903f5838dc0ff504e583fc81fd409ce07b704c7826441bd20f3c8216c1b0c119608c904668363c1c520b1f03fa8412c0ff2099b049d80c1c11a208cf00d1806a4032a07b703f58137c083e07c7047d8100c1ae2034b08f481d5418ba11c0820fc221420960e61040c83b1a00db030704a980f3412760397008082344119608cd04678003406da037301b780dac007611e70898801b40dea06f1036e81bcc12c6104b017c8067404be041f00a680564028e014108b381b940dce06e903768100c11f609a706988404c17e209510896838d40a961003037b815f41a11041f81b7801b40d2208cb04648233411a2036d01b581b84119e06d9085683854163e003b089881b74001a06f3012f806740de202f900808412c23ce06f504b180c1c12a603cd049d80e5c13360373019181b6c20de087f0880836dc0dce08fb04d382544083e04df06b880d2c0662042f005b802bc1bd606f7080e847cc044606e90376810b4188a0d31022d8103c1b720255027c843b2083f06f503738269c0de206f3017c8139c1326099106a3837a41b7206f700f58088c1acd032384668232c0d220b1d0709844c40dba06f3012f806740de202f900808412c0dea0963037081b64060e095301e6824ec072e08d1046782e5c06f606df005783eb417a602a1014f80a540dce0c4504e8807ac1a4609a700dc806dc20860b27037b809c4059a01d9005182cc4010e0c190573401b6060e095301e6824ec072e010104688232c119a08cf000680dcc06d6003b08f3844c400da015707508053c0286014900ad81dc40ffa07ff027281f5c0f92019d012f8258c11f609a70201835c412a2044b05f8834c407e60ccd01a982e04225a07ed021a8113c089a00c101748400a0183080102be815d200db010101838254c079a093b01cb8266c11a208c9046582334119e000d01b680dac007611e700608258c00da06c7072f81ff41c520b1f0191840340b0a02e901fd82004073f03e101ed841ba0647006d03638232c119208cd04688233c1cbe0e29058f80404001a07fd089980f3423ce003b00608258c170e113103b8801dc060e0953049d80e5c1336036d01b980dbc06d60323026f80e7c172e038103ab821f4001e10cb03e4823ec134e0d7104a880d2c083e0db90657807ac1282029f071a8314c1f5a051f08814107e119e08cb05c08217c0f9209a7047d81d5c0ffa096304668410c1436055f0400826940a1210fb04d48440a073f07fd089980f3412c60b8704688232c073d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x36d01b5837a406e6036f0442823640592025f027f80cf407ae03b301e283dac1f5a07bf072180a341a7904ff8442823640592025f06db82dcc09fe0db90791807ac21ca0505882b80a7c136504ff84b18351c0aba0da101f781efc0ef20f6b01d940c7e110a104b00458258c00da000d01b680dcc06de036b001d8479c079a1131049b80e3c1336) (ReplayFast.packedGroup 1 0x50d87b583eb4085e074b014f800e41f3905058442823640592025f027f83ccc21ca050507ce413fe0f7e077907b581d2a0767))))
def a5 : List (Nat × Nat) := [(54,0xf007003501820a9050826410a028), (69,0x7e03c01c00d406082a414209904001c40c2028), (96,0xfd07d03c01dc0de06082f80fc070), (354,0xfe07d83c81d40da05d01fc0ee05f), (356,0x7c038019009004381e00d005502800c0040011), (399,0x7803a41c00d406082a414e0a104c82281000710308140050011), (401,0x1f00f0070030415e0a904f027013209004281f00c205502800a0040010), (421,0x5e416807401c00d4064014), (425,0x7f03e01e00e006402a414e09c049024011408704202000e206803201840b005502800d4040011), (426,0x1900b4049024011408403401600aa05001a00c0040011), (463,0x1fe0e6061030417e0a9053828813c09c049022810c007), (473,0x3f41f00f607a03c01dc0ec07483801a80c806103041700b005782a814c0a2050826412408c045021010007c03881a00c205802a814006a011), (506,0x7e83e01e00e607003501920c105a02b814e09e04e024812008a04202000f807803881a00c205802a8140040011), (521,0x2bf03f41f00f007483981c00c805e024c12008a04202000f807103401840b005502800d4040011), (527,0x3c01d20c905482401000710268080022007), (534,0x3f41f00e607003081820b8054829c14409e04e024811408604081c40c0007), (538,0xfd07c03b41d20c905a02a414e08404001e40e205802a8140098030), (541,0x1f00f005a02000f207403881a00b005001a80c0032014), (550,0xf807802d010007903881a00b005502800d4060019), (551,0x1fc0f807803981c00d6068033418c0b6057023810007903881a00c205802a814006a020), (626,0x3f41f00f007603981c00d6068033418c0c105b02c015c09e04e026412408e04502000f807903881a00c205802a814006a020), (628,0x3f41f00f007483801a80c105a02b81520a704f0270132092048022810e08404001f00e206102a8140040011), (631,0x3f81e00e6066832418c0b4057023810007903881a00c204e01b80d0060026), (632,0x3fc1fa0ec07003501820bc04f027012409004502000f807903081600aa0500180080022005), (639,0x1fc0f8078032016c0ae04001e40e807103401600a0048), (642,0xfe07e83e01e00ec07483801a80c806102d815c0a204e024812008c045021010007103401840b005502800d4040011), (646,0x3f41f00f007603a41c00d406403081680ae049024011808a04202000fe07903a01c40d006102c01540a003801b80d4060020)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xefb022d83ed4086e048b083c8130a0b9b025f0057809c40b56028b03a680a7c1aa609d102458172e03a6075280ecc235c18660af105778097c21ca10570138802bc0b56028b034e81c64161e029f05908274403d60e2900ec806dc18a90527812f80c2c110a08d903548262c1cba104d02848122c1c520de9078f838ec04de01d304e880a7c051600af073d80dd407020f11077d8088c1d1e100f075c412c6079a0953018f803ac0616039304a4829dc1396008b04b1800ec06da000d00368164c06d611e7089881b2c0e7207a503d381c4c15be0a6704e0834ec101a0d0f071482c84007205270227c1b2c1642082b03ac83b3c11d20385078e80c2c110a0805083a8032404460bd902458349421ea0f9a81fac0f3412a6031f007580c2c0726093d042c8250c12920aaf053b822141396008b04b1800ec06da000d00368164c06e6036f01b58479c226203f5012f81134096208d501be80e0c06ee08e5047080e1411d209c1068d82f640856104306dc83c8c03d60fc5082b410ae04be088506db838e4089e045b021583acc015e0fad021780a7c007209d108728074c0a8f0b6f03e9412c6110a044d012f836dc061603cd02a383ae412020903034a81c1408ee0bdb024583c7c23e60ecd02e683c441d160edf07d580f24015e04b102e5810ba0793057d04b1839ec06fe03db05dc82634079209a902b24173604be096301ba8312c1cf6088f005b812c4170a05cb801c82c8a07eb0a7704a98272c0f4e071307678299c070603f48075c221400da000d01b980dbc00761131007581bfc0d420773064481d941c52021102e4c3b44164100eb84428254c079a031f04e58022c12c6003b01b68003400da059301b980dbc06d611e70898803ac1cb60a7701c98252410b2093d02ca8235411ae037701be80e140b46025f010881abc0e46078d03bc82c240e9600af077d81ec40b5607bf04ec837a42086050906dc8170c1e460c3b07494170e0afa096301e9834220b57027100648088c051602a10148829920b4706cb039c81e9415be07bb069d828dc0b2f080d079f416561d9e02110796403ae110a031f00458258c079a003b01b68003400da059301b980dbc06d611e704a9844c41b6e00eb071880c34060a0e59081b83dcc2082025f00dc8269c022600ef00b98351c085e083304a3802dc015e002501ca839ec0482037506f5831140a8b0f11027fc088c1d9900eb8442836dc12a609cb04b1829dc07260aaf04a48250c10b2093d02a28235405920b73012f803ac13b20de903a480d4e17d205088075c22140592025f01be80ddc11aa0353027f803ac117a0b4d011c41516110a0db7079683ae41e660595034a81c1408ee0a2d02a282c8a0b2b0885079683ccc1d9e025f07c2836dc11b20965039081aa413160ef10284807ac222e0de9012a80a7c1d9a0c45011c8314c13a6021d045e8120a0b27113108e5846f2063f008b04b1801b4001a037301b7800ec12a61131082580c7c11a606a3036681a4c2376025f044280d5c0d6a09a7074e824f40b23058d084d83c8c206e01eb07cf820641d19058d835a8269c0d2606ad0469823ac1e5a0f33051683e7c0a8b0ad106a340c7e2096008b04b1801b4001a036d01b980dbc06d6003b04a980f342262031f07e4844140dc606d9034881b840dba06d705b581bcc175211bd08568097c1c2a0b21042a800e40a0a039704a48251c127a054502c6821ac1106087f05c281b6c01720c4b05ec81bdc23e606ec82c6c1b740de6025f04b181134085e0bd9005b802bc0dda06df08f98279a0a8b06e30372828b4228201b900d98351c0dcd0505837981b7406ee037d036d81b7c10fe03b38057810ba063f104b0045801b4001a036d01b980dbc06d6003b04a980f3422620885018f80ecc0df608d5048081a540e0a06ff0389811dc2376025f0226836dc22420709015080a7c051a09a70622808e413a201eb043b806e41d7a0025001382c8c061a0007009b80e5c17b60707076f8251c084a0a1c81d9c0c7c110a104b00458258c00da000d01b680dcc06de036b001d8479c12a603cd089883914237a039706db824d41292094704a1824f4076604db02a281a840ee60c8908aa838a41642082b0282813c4002f07430442836dc0ece0777080e8088c0ed20c4502088116c04820255001382744002e0a35083c414160ece077304b180db406d6050503bb827641bd203e103a48275c0aeb0dc505fb414160ece036d01b980dac203a0769018c8116c146a1013028281db20a8b04db08258221406e603cd01b683914237a0db704b180dbc06d6095304e08151404be044d02a382f640aae057504ec837a42086050906dc826b41e460e9902c2c1d240af703d304eb415d611ae025f0825822141b6e03cd071c815d40eba10e503f983a2c00720f2303ee810bc0372045b00578286c2026078b021c80cf4079e113882bac407423e607d303a98116c1ed6101303c080cf4079e0c35078d4155e04be0db704b18254c079a03b502a88410c18960db9021f4154604be03cd0872800e4085e00af03c580f5c1d82054b87698334a076b101d08f981f140fa60319022d837242026078101e883dac0769054786db823641d7206a904c583bac209a0509022d838a41bd20edf07a6838ea0a8b088501b9836dc12c6036d01b780dac0d96073903d281e9c1d9e0adf069d820341a1e0e290590820ac0a1a051f0293c37a42086026906dc845420a3f07590442836dc0f960805080e8088c0fb20c4502088090413fa10808286c1f2c12c6050d0402827640e920de901f08275c0a37026905fb414360f96101d03ec80c6408b60a35080981fbc0a0b03d100e980edc13a204f506b340ece063e095301e68412c001a0e4501cb824f41286094704a4824d42262003b01b6801b4237a0885004580dcc06de11e70273833ec06aa037301b782214130a08d901648265c06da036b012f82e7c1bd203b3028280cf407de03c5005781434085e0039087240fbe12c603ef028cc0f3c13c1050d812f802bc0a19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf1f0457809bc03a609d107d380954018a00cf04e9838920bb700af0038816aa0baf088500398003c1426023b0433821dc00fe0085075e40de60e0a08d5012f80c2c12c603cd01bc80dd41cf600af02eb83b340afa0bb9062581584111e0db908ab4175e11aa0271014580a7c13a20bc700e98075c1d72070d076f8149e08b60b7680ecc097c0616088504b18149c06fa038301bb82384070a08e900ec815f413b20de90821814241b7209a904d683c8c03d61057014f802bc05160271013a815ec1246074904b683a6417a205790807808a40ea501d9812f8221403b20f2300dc806cc0ba205cd03e781d741aa60a1b077d8122c0fba045b07da810dc20ee04c282e8c22140ef6074507598354c1436) (ReplayFast.packedGroup 0 0x316131a))))
def a6 : List (Nat × Nat) := [(11,0x3f81e00e607003241680ae053026412008804382000e206803081600aa05001a008002200c), (98,0x1fc0f007503981c80e006b030815c0a2043021010007f03c81c40cc06403081680aa05002100c005e026011008003800a), (117,0x3c01c00d406403041520a104c82281000710308140050011), (236,0x3f41f00f007603a01c80e006a03241820b405502a414e0a204f0270132092048023011408404001f00f207103081600aa05002400d4040011), (399,0xf007483801a80c1054828413208003881840a0028), (425,0x7f83e81f00f507203501820bc05d82d0154074), (444,0x7e83e01d80e807203801920c105a02bc1520a7051026412608404001f00f206102c01540a004801a80c0048020), (473,0x1f00f005a02000f207403881a00b005001b80d4060014), (474,0x7e83e01e00ec07003581920c105802bc1540a604f0270132092046022811008704001fc0f207403881a00c2058028013006a020), (484,0xff07e83b01d40e406103041700b2054829c14409604302100f8036), (503,0x7e83d01d80c105f82dc14209e04e024811407c), (506,0x7803801a80c1054828413208a04001c40d006102800d4050011), (533,0x3f81f00f007403981c00d906b03501920c605b02d015c099048023811008704001e40e206803081600aa05001a8098040011), (551,0xaa80fe07c03c01d00c905c02b81520a704c825011408404001e00e206102a8140028011), (600,0x7803801a80c1054828413208a04001e00e206102800d4050011), (639,0x1fc08604201c40de02f), (642,0x3e01e00b4054829c12008704001d00e206802c0140028010), (646,0x1fa0f807803b01c80e006a03241820b405802bc1540a604f0270132092046022811008704001f00f007103401840b0055028013006a020), (652,0x10007e83d01d80c105f82f016e09e04e024811407c), (653,0x7c03d41c80d405a02cc0aa035), (655,0x7f03e01e00e6070032415c09004382000f007103401840b0055028008002200c), (659,0x74035c19e0cd0648264110048), (674,0x1fc0ae04302100e206f), (675,0x1fc0d606701840be056), (677,0xbe05c02dc15209904381e40ee036), (680,0xfe07c03c01cc0d606082d015e0a904c821c10007e03c81c40d005802a814006a030), (683,0x1fa0f807803b01cc0e006b03241820b405782a81520a604f0270132092046022811008704001f00f207103401840b005502800d4060020), (698,0x7e83e01ea0e406a02d0166079), (701,0x3fc1f40c105e02ec1640aa), (706,0xff07e83e819a0c105e02c815409e04e024811407c), (710,0x1fa0f007203801a80c8048022c10808003401840b00550280130060020), (712,0x7e83c01c80e006a024011608404001d00e206803081600aa05002600c0040011), (713,0x3e01c00d405c02a413809904201640aa028), (714,0x1f00c804302100e2069), (715,0xe040c205102481140840210088014004), (721,0x7c03201840a2049024011408403c01540a00350180090040011), (725,0x3e01e00ae04001fc0f207403881600a003801b80c005e026), (737,0xff07e83e81e60cf06082ec0fc07c), (740,0xaa80c8048022810807903401540a0049018008002200a), (741,0x1ac0ae03f81840be02e), (742,0x7c03c01d00e0064831815c09904402000fe07903881840b0055028013009003701a80c004c020), (744,0x7f03c01d80e807303801b80c906302d815c09e04c824011c08c04402000f2071030814009804801b0098040011), (747,0x7802b814e09004001c40dc0500178080022007), (749,0x3e01e00ae05382000fe07903a01c40b005001b80d406002f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x385080981d5c0f0a0405013a8210c015e028b014880a4c053a0b3906a8805d4003e08630449806c4010600c707f7407860116036f03788057c029207c9001d844c40ee206c7003681b240e2207a3039b8397c1c520b21001c8215423ce07ff04b1800340ffa025f01e680db40b26036b04a9807840afa07490490808de180601f18447802dc170901e1804580dac06da000d01e6800ec00da0593072b8479c0ffe113103b881ff404be06c7036481c440f460737072f838a41642003901b781bc402be0ea100a48056c028607d700be81d5c0f9209a70208820ac10aa0a2905c780dcc12a601ef053b830b409b604df04a38404c01920785019e829a4079e03c5061a83b4c0a520c5305ec80a341a4a0d0c8064c05240ffe07c904d38050c0fae015b038881b242026084304008053c1d420771001c821540ffa025f03d081cd4015e0fad05c280a4c053a087504ed802240192114906b2805d201930fad016f8032404e209a700d88078417e20bf307ad81014045a022b051880abc169e0b5880f7c20040eae07fd03b881c440e6a07a3036481cdc06fa0383047280e140f0a10db005783eb404e200c905c280a7c05be0b8d07ad8218c1126088d00f78227c21f6084d07f7405f60f9209a704b181e8c0e6e06c90388828a40ffa113103b88254c079a0a6701bb8341c1b920319026d8137c128e094303c28404c015e0fad01e880a4c076e09db05f582fb202bf036f004581bc40d8e006d036481c440f460737072f838a41642082b001d844c40ee2003908f381ffc12c6000d03fe8097c079a036d02c980dac12a6015f080680bfc05d203fb040080f4c07b6074903c281f24015e01b3007a82eec02ea087505054057e079a003b01b780dcc00da036d00068164c0116113103b881ff40f460737036481c44145200eb03638397c1c520b21001c8215423ce07ff04b18097c171e0e5703788057c10d60881043e81d5c14ce0c4b08998200423e60b8503f6802e417b1015f81e6800ec06de0373003680db4001a05930045844c40ee207fd03d181cdc0d9207110514803ac0de206c7072f838a41642082b08f381ffc12c6025f05c78395c06d609530791806e4036607c904d38410c1002015f0664829dc14b603830472823a40f0a10db0057809c402c70b8904e84057e0e2207a3039b8397c1c5206f103fe81b1c0d9211f303f682f6401720d2508868277a01d706f1036381b240e2207a3039b8397c1c520b210415800e410aa07b9051b8001c01da087d06c481d5c19920a668045c0f340076036d0006801b40b26037301b780dac23ce095308988022c1f32015f018180be405d60773036581ce40f4a07a7038981b341cb20803039d83b3c15be06f304028270412c60811069d8221413b20c4b06f58300c07f6080d03ac81e1c12420d0f03a482edc1c5207cb0590820bc118201b30811803d410aa0039051b8356403e20d0500928168c1a4a0ea703ec8061402560bd9074a8104402ea017d03f780c7404ae026900b1841ac0ac60a57067c825c409f6056d02284022e079a003b01b68003400da059301b780dac23ce095308988022c12c600eb00ab8053402b20147086b805041f9206e3034981b640d2206e1036e81b5c16d606f305d481b940dce06e9085682c7404be09a70208838541c260b210687821540072080d00c48412c046a0237053d8083404120abf05fc810cc155e0a67052d80e0c070a0943049e81bb4080a1013036d81b7c162e0275005780a2c05220293014e8330c13b6017504318022403720081053f80f541b090189837481bcc226206dd00c4821ac10fe0b85036d802bc1b9206de80c4c1b9c134e06e9036b81a4c12c6095301e6844c403120a7701cb8136c09be094704a18404c12420277036d80f9c13b2035306f440f9e0de606dd037b80c7c0dbe033d01e78329c078a0c350769814a418a60bd90149802e413b5031f805782e1410ea0f5e813bc1bcc0dba0d6f06e480c64076e06df027a802bc040f0c77043a82e12031306e9037981b7412c6095301be80ddc11c206df036d802bc170a0875044783d7c0dee057d0878403ae0116096301e6800ec06da000d00368164c06e6036f04a9844c4063e09cb0075823b411a608f1035681a8c0d9a0693012f8221406ae06b504d383a7410b2093d01fa8396c0b2a0a7b010883bb41e4601eb07cf8095403ea01f9010383af410ee08650439808ec0872069f00398003c143e008301148088c186e0edf07668206c103a045b02be80f9c1c160b77022b83a9c1e3e099f00c482ee404ee09f6821cc0a7c03fe096301ba839ec015e0b9901458036c04e20a0481fac1a4c110a035702c8403ae12a603cd018f8272c01160963001d80db4001a006d02c980dcc06de036b08f3844c401d61105037181b640d2206e1036e81b5c16d606f3053b80e4c14ce0a5b085682c7407060385012f82524127a06db036f838541c26087f05908343c0bb60039040681bdc0a0a057d06f480834041200cf01bf8142403d6098700fc83f5c163500eb84a980f34063e09cb00458258c0076036d0006801b40b26037301b780dac23ce11310442803ac06160a7701c982abc12920943049e80fd40ec606ff035081dcc1912115505338296c1c520383047080e1411d2074303af82c841df60769021c8084409e2074303bb8088c1f72100f03b6841140ecd043983b481dcc0dfe096306db81d9c08b604ef0809827641bd2057502bd40fd6079a0953018f803ac06160393049e82164128609490557829dc110a09cb00458258c0076036d0006801b40b26037301b780dac23ce113101fa812c404be021101068082403b208d504808240c0d2a06f9038181c1408ee03790788803140afa037f0791807ac164601f500fc8432c00e6000f064183ae41df600cf076f83eac0791037f80dc83aec0ac20b9f07654033e07ce00bd01fd403161e22025f0185822141d9a0223080783ae40bae0b230791806e4036201b7050d8176c1cf6038101bf83bec1dbe045b021c82ddc0189) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11e703ff8395c079a036d02c980dac03c2087d03ab8299c2266017c80f0c479c011607ff01b781bc402be014903e48269c1d42006d072b8050c0fae041100ad8053c0d8e06c9038881e8c0e6e0e5f071482c841056003b089881dc400720855000681ff404be0a29039a80f3406da059301b58254c03c20cc90879829dc155e0a67052d810cc0fda) (ReplayFast.packedGroup 0 0x7861452))))
def a7 : List (Nat × Nat) := [(69,0x1e00e006a03041520a104c81c40c2028), (98,0x57e07f03e01e00ec07403901c00d4064830815c0a90538288132090046022810c08404001e40e206603201840b00550280120084035011008002200a), (100,0x1fc0f807803901c00d406302d013c09c04c823011008003e01c00d006102c01540a20370178080022005), (103,0x10007f83041780b805800fc06e02f), (117,0x3c01900b8054824011008403c81c00b005502800d4050020), (175,0x1e00e006a03041520a104c81840a0028), (177,0xf807002000f207603a01840bc05802a8140070020), (190,0xfd07c03c01a00cf064830415e0a904f027013208704001d00e006802c0130050014), (196,0x3f41f00f006a03401920c1054827813809904a024011008704001f00e8071034016009c04c0140090028010), (240,0x1f00f007003501a00cf06483081820a90510284132092045021010007903a01c00c205502600a0028011), (247,0x3f81f00f0070032418c0b405702a414e09c04c821c10007403801a00c20580180090040014), (248,0x3e016808003c81d00d005802080d4048014), (259,0x3e01e00b404001e40e807103701a00b003801a80c0048014), (283,0x8003fc1f00da06082f01680b004e026412408a04001e40e806802c00d4048014), (399,0x7c03c016808003f81e40e8071034016006e03501800bc048014), (447,0x8003fc1fa0f807603901a80c205e02d014407c03a01840ba055), (506,0xfd07803901c00d4048022c10808003a01c40d006102c01540a0020), (540,0xb083f41f00c105c02d015e0a9053821810808003c81d00b003c01a80c0048020)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d9026e8073c06d601c901ec80e2406a60abd03bc40d4e110a096302c0830e41b6e0a5300e480f9420da092b046780e8406a6000b01af814cc2042095081b5c2344119208cf04b18294c1952058104428188c0c3a0389070284644077a03cf01ec80d7c1246010f029982df4187e074d03e781f1419ce087b06dc828ea06a708cf0442836dc0b02096300e4840dc074203e500dc841b405ff0b8302b04073e020204d9049d80c1c110a03cd04a98258c0b020c3906db8294c19520fbf075582e5c07be010f00e781dec03da07ce8045c22140f5207ab039f81ef4011602898737800e420a5008b836781eac0e7e0f53071481ef419d20a2903d483efc12a603cd0464824ec02020eb101cb813640116075b00398003c07120289010bc1ea41d62075b000781ef40e5a0f4506818323c0212010503f881f6c091a0e0501a1814541a660481040381884044600c386b3827420117008b02fe81eac0e7e0a2904a980f341276039703de81b3c1ea60e290674839d40f9a08fb03d483ac4020208c9057c834ec101a080b057a82bcc160e0b1d071581cf40be605e9030883efc0c16113102dc816c4172e037b02de81e241736023f00348016400be0065010b837ec164a015f04038257c142e0bb7019d8123423620c4901af829d40b420049049183d8c1a4207db006181704145605c701bd816bc0baa05cf07df817740be2095301e6817ec0b3e0d4700dc825b412de097104b9817ac201202ff062f40cee0f7a07f1064780c76020e02e7802380b9a05ff08af02ec818240ba605e102f7801a41bf6060f0032816a40b8a059902d6816fc091a050b01af8180409f6004902988169418e203a301d380e940b3a05b302288163c05d3047d02f2408fe0f7a06cf0674839d40f9a08fb03d483ac404520a2b03ed80044020a0f45008a408a619d20e750442840dc208210ab00dc8044c047200ef03924022e020204d903d581cfc1452095301e6824ec072e07a90758823240d9e0f53071481ef419d20fbf01148022c0eb60073000780e24047e03d9019b8019423720c708045c1ea41d620101049d81ef41f7e095301e680f7c172e07890045801a400ca0c7106fd814e4100e035f053a80cec0fe20c8f008380b9e04fa01d304f74022e0f7a0e7503e6823ec0f520eb10045808fc145602af800881f6a04530101026c81eac0e7e0a2904a980f341276039703d483ac4119206cf07a9838a40f7a0ce907df808a40eb6106f00398003c047e02898034801941c0a07f106478041c04960b49062280d140446035f0403814e41959023f844283d140226017100f58095403ea0fa08114c1eac0e7e0a2904a980f341276039703de81b3c1ea60e290674839d40f9a08fb03d483ac4020208c9089882e5c06f607890114828ac0fb60f63002080124008e023781af808d6091a07f08114c1e2404d2025703de81b3c0f56073f07a9838a419d20e7503e6823ec0f520eb1049d8232414520fbf04a980f34011600690032837ec100e021700af8257c12460bb70114823741a8e01b904b7825c412e60fb703ed8402418be04fb02978142c2002035e8114c1ea41d6208c905d880d940fe2004b802580d22042f006903d483ac40f560af9069d8203410160af5057982c1c0f7a06cf039f83d4c1c520ce9073a81f340e7a0885043d8253415360c3901fe8092c0a720bff06818323c020a07f103ed812e42331015f88148459407f9008b881b841041f49006f844280034007611e704a980f342262049308e58066c033e019101b08473c09c604e1049d81ef4178a07b501cb8258c00d2088f0702829d400de077903d7802ac00db0d9b0124836d2001b003b08f38254c079a113101b580dbc06e6036d0006801b40b26008b039981b0c0e62079d036281c3c0f3e076f061781fd4160607f703fc839e413820a2904428343c04be09630870838a410aa003904158057c1f3202e7010b80bf407f607fb01ed840ec189603d3060081e0c0eaa0749005781f1c13f208c1007a83b2422fa07d5025e8078417b207eb013a80a240542029b011e8422c0452104302b1815e414ae09a9067c40786105608550692831ec0049015f8045830bc00da0e790870820ac0076113103b7800e410aa000d03fb8097c0fea088503cf81ccc0d8a070f051480db4138203cd02c980dcc06de036b08f38057c21be014b00a98051402ba07c703ea8104403c2104b011a829ec14ce0bf9021983a0c0eaa07eb0202802bc04ea028b014880a4c16720d51000f8333a03c307f903e38269c2262076f073c8438410aa096303fb81c3c0d8a095300f0815f42086049f011b407861cf207f50442807840eaa07c704d3844c40ede10e1042a81c3c0f3e079d039881ccc16060d0f071481b14145207f703618254c079a07fb018f83a0c0f060397019e83bdc19e20947080980f3c078a0c350769814a418a60bd901468349419d501e183e38269c2262076f0870821540f3e0733036281c3c145207f703fa8254c079a03770683837240632094704a181e0c202600af07d680f44170a02a101db821d409ea023e80afc00ec2262008b03b7801b41cf210e1001c8215423ce07f904b1800340fee025f03fa830bc110a079f039981b140e1e0a2901b682704079a059301b980dbc06d60953051b81edc02be104b053d82afc14ce0385074182524127a0755077d802bc0bb607d503fd815f413b2104306f48033c0a1209a902e18248c0e9204bd025081f1c0af200f505dd808a41b8d015f873c843841056113103b7800e412c607f7012f81fd4110a079f039981b140e1e0a2904a980f34089a042f05ec802dc015e07eb074181e0c14ee033d06f58346c0ff60421071b833b40eaa028d075f4022e001a036d01b780dac23ce095301e68022c0d92071103fe81bc40ffe096300af805240f9201e1080680bfc05d203fb0400809de07a6074880f0c022c06de06f100af8050c0fae015b00a483a840076113103b881b1c00da06c9038881e8c0e6e0e5f071482c840072000d03fe8097c03c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3cd04b18294c07be03d702c082ec406ca035d030c80d2411ae0d070533825240a660c3e8013c2114110a0db7079982dcc20ae09a70055830fc1b6a05030124807fc01ba00e3011c8311413a201eb0438821dc036e0095075e8009c010e0137003c8213c1c1d01c9844280f3412a6096302c0830e41b6e0a5307df8233c11920307049d80404072e) (ReplayFast.packedGroup 1 0x4f0a53065483efc226209e5081780f5c07be007905b98009c134e049f071881e3c1e5a056106a78299a00f3030904a9832a40c3a))))
def a8 : List (Nat × Nat) := [(6,0x7803801a80c10548284132028), (19,0x10007e83e41e00e006403041780b805802bc1520a004e0264128092045021010007c03881a00c205802a813007803501800a0040011), (37,0x6b02d813c09704902180ae007), (54,0xfd07c83c01780b80580280100071034018409a04101e00e0060020), (55,0x3e41e00e006a030415209c04c82000e206102c80d4050011), (69,0xfc07501f80f907803801900c10548280138099049022810007c03881a00c205802a80d4050011), (97,0x3c01c008003881b80d006102f01540a0020), (175,0xec06683041780b805802bc14e0a40500230114040), (228,0x3f41f20f007003201820a90500270132092045021410007c03881a00c205802a80d4050011), (240,0x554048022810805002200d406002000c8044014005), (267,0x3f01f20f007003201700b7057028013208804282000f807103401840b00550280080022008), (276,0x15501e00e0066832012008c04502000e206803081600aa050024808002200a), (282,0x1f80f906c82640f8056), (283,0x1f80f905c028013209604401f00ac018), (287,0x2aa03f01e00e006402bc14008a044021410007c03881a00c205802a8140040011), (315,0x1fe0fd066830417e09e04e024811407c), (324,0x3f01e00c8061028812408a04202000f807103401840aa04902100d4060011), (343,0x1f80ce03e004401e007), (371,0x14906b01fc0c205802b811806e007), (372,0xeb835c18e097), (383,0x8003f41d80dc05e02c015c0a4051023011407c), (398,0x14906b01fc0c205802b812406e007), (413,0x7e035819007f03e01a00c205802800dc010007), (437,0xfd07c83c01d20e607203801820b805802b814e0a40500270132092048822811008504001f00e206102c0140098011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x397019481d6c18ba0c6901c44085e23ce07ab01e68009c1f92000d088281bd419c204e303de805340076019b07a9838a40d9e095308988085c138208d905908453c01da075b043f8087c0f9a109f041883fca043f07bd037a81b3c213a0ca5046f842dc06ca0c4506bf82822042f07ab01e683f24220a06f506708137409b204e300a681ea412a608c9049d83ac411e6039701948328c0fb6001900828478c03930da903d583d4c1c5209530403815fc14e2095f00e480ea4062a11b50491825dc231901c98403836a40d9e075b0190842dc18ba093101c48144401530577004ac15cc00f309a1027b4009e001a003b08f38254c079a11310013801e40ec606ff038f81dd406d60a290654813840cea0101053b80e4c127a1172803cc00ec004e019d017c8003423ce095301e6802540df60911038a811dc195206530615838c406160211003c402560076002700ce80be41f7e000d08f380f342262021f001d8009c04be019d017c822141f7e000d08f38254c079a113100548258c0b020ca9061c828fc016e0db500ff8038c178e01eb0661806e4039209c1074c8269c1922053504e580384012a0211071840726020204e300e4402a605f2088503d481eac0e7e07bd010880a240f5207ab057c834ec101a080b057a82bcc160e06cf058e838ac0e7e0f530714828a40e7a025f07df8254c079a11310464824ec02020eb101cb813640a76053d08d88085c00b2005f0032830e418e20b2501af8257c077a092b03c48248c20de00af003a801241a4203e300438276c015200a4810bc1ef40d9e0ce9017c8067404220e7503e6823ec1192073f011f8085c0452062501c44009e001a003b08f38254c079a1131001381d8c0dfe071f03ba828a40b020ca901b581384092201010701829dc11b205010472845cc0c9a035e81b5c479c007603d500068254c22620775065480c04079a058104b1830e40dfe0c8907148294c0e3e0763051481a84110a0fbf03b280dac11b20b2101f3829dc072608e5042c846040666040d030e804da07cf076503ba81d8c110a04e3026c836841b6e0f51079981d9c037208f704d38358c0891036b889881a840dfe0c89071481d9419d2095303ba832a4060203cd02c08258c18720a53038f81d8c14520fbf0407824ec02020c6301cb8138c09b204dd00d681d9c134e010f079480f7c06d503d588988066c06c204e103b24009e1f7e000d001d8479c12a603cd001381624060202eb052080fdc100e06cf038a81eac0e7e0f5304a2831d41bf60cad0514838a40726039703de81d6c19d20c5d0271813640336038907b382154078b00390037c20ac22f50027830180034007611e701e6801bc004e06fb0488811dc078a030b024883b0a078b03cd04a981c5412c60581061c828fc19520695047f82354119a088507df81c1c00f2104b007080c24061a03a70386812341c8e05410018802d4159a0515006f803740e02000101dbc3214164503a784b18160418720a3f0529832a40d2a08d5046680dbc0dfa03a100fa8037413a20c6700e981c0423220ecc81d0c3214186e0373800782c8a06df0eab01eb81c5c0e0201d30672807b200f3070704a981c54195203cd04b18294c01a60581061c828fc0d2a08d50466822141f7e0079018480c341e66104105918340c191e08230386831ac091a00b50723401e60e2a088501e68254c12c60581061c836dc0e1209a7051f832a411fe0fbf0615803840c3a007905664009e00de0fbf0006800ec23ce03cd08988009c043f030b02708124414ee010104e08038406ce0085847283a02004f006f044283efc001a003b08f38254c079a113100138412c1396010104e08022c12c6058106548294c187200e1071880c24061a0305051483cec1d3e0eb9082682624134e0e29004280e54128e0ad706dc8127c03d60bff06008095403ea0f11076680094044601b7843b808ea010b0e9f075c8269c12a60581051f8258c14a6088501c5844b412a2083306658090403ea0085006e807ac1b6a01b90055840f41e260ecd01ba80e0411460f108070c0f3412a6096302c0830e4147e0a5306548040422620a7701c98252410b20137001882b34016a01ff00718023c03d6050308324022e0202095301e68272c0f5207ab03de83a041cde0a29052d821540072082b0003803b414ee0789059b8239406ca03670032802b4091a0055002181fc2004f006f044283efc001a003b08f38178c12a603cd08988022c12c60581061c836dc039209c1001380254137e0a7d04de81c6c0e4e103700128269c03720241081e83114012f022303a04025623ce003b0006801bc226201c904e08009c110a03cd04a98258c0b020c3906db832a414a600d3051f83efc012a0e3103c781abc0e46078d03d783cb40e96036f053b80e4c1e0208e501c28216401560c6701b280d9c049201ff00708038c0062048d011c8311413a201eb069183f5c1aa2009703da822f4043e01b7012b8021c03ab01d5071240dbe134e03cd04a98258c0b020c39051f8136406de033501b280d9c159a053300ff83d0a06df096302c0830e4147e0a530700847c40a660db901ae807ac06db01ff05664025623ce003b0006801bc226201c904e08009c110a03cd04a98258c0b020c3906db8294c1f7e0095018480c34060a0a2905b983ccc206e0edb078882614134e01b9071483b74207a0c61049783ad2012b1131001d8479c001a006f00e482704110a03cd04a98258c0b020c3906db8294c19520095030e80d9406ba092b01a9838040a661177053b40d4e129209a701cb8073e11ca0eb8804ac44c4007611e70006801bc039209c1044280f3412a6096302c0830e41b6e0a5307df82dcc1e6609a7004a829dc07260aaf049e846141b7210370005804de22ee0364804ac258c0b020c39051f8294c19520885003c836d4159a00ab01b280d7420ae092b02998146200f308850124807fc01ba023900f5821dc0372002506488002c0a66035c8013c0724110a03cd04a98258c0b020c3906db828fc004d) (ReplayFast.packedGroup 2 0x119f027181364047e02290372408fe11a208f3064f80ca41946092f0087811c20453019b049d823441192080f04a981b640d2206e1010f842b4021e0e1503738318c1b3600e7080c4087e07be03d908524085e079a0027088283f24001a11e704a981b3c0f560f53037a838a419c204d9010b81624060202eb01fb8325c100e094504a580f8407b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8e8144c138c0602088301be804dc06ee08e5036f8019c0db603670633836dc0a6601ff07a181b9a04530953065480c04110603cd04b18294c220a0fc9049d80404072e) (ReplayFast.packedGroup 0 0x6d700b506da8092403fe00e3011c807ac10f60871018ac06e41b3e))))
def a9 : List (Nat × Nat) := [(19,0xf907803801a80c1054827013208a0388184050011), (55,0x3200d005802a814009202400a0044010005), (60,0x3ec1e00ef073033815c06e), (66,0xfc053825c10807c), (69,0x1f80f907403201820a9050026412809204501f00c205802a80d4050011), (74,0x8003fc1f60f607803981bc0ce05f02b80fc06e), (75,0xfe05181c40de02f), (84,0x4001fe0f607803981bc0ce05f02b80fc06e), (112,0x3f41f20e807003041520a004c825011008003e01840b005502800d4050011), (155,0xbf05c029c14009904a0220108018), (219,0xb803c0100071037014006000d), (228,0x1f80f907803981c80ce06082a414e0a20500270132092048823c11408603f01f00e200e), (231,0xcc053825c10804c), (234,0x7203501980c806102f81680ae04201d008803800a), (267,0x7e03e41e00e006a03201820a904e026412408a038818406a028), (271,0x1cc0c105f82a414e0a204f824010c010), (276,0x3f41f20f007003201820a9050027013209204502140f80710308154050010), (287,0xfd07c83c01cc0e0064030417e0b0052028814009c049024411408804281f00a0010), (324,0x3f41f20f0074838017e0bc05c02a414e0a004c825012008804382100f807103081600aa05002080f006a010), (394,0x9a04001fa0f907602f016807c03081740aa03c01c00d4048014), (425,0x1fa0ed05c02c01520970440210098028), (437,0x10007e83e41e00e005e02e01680b005002000f807103401840b005502801040780350180080032014), (438,0xb084001820bc05c02c014008001e00d4032011), (439,0x1fa0e006082fc1700b00578280126080030815c0aa05002080d4060020), (441,0x57e045021810802f008803c014004), (464,0xafc110048022810c084028012406002f0100044014008), (467,0xafc0fd07c83801820b80580280132093048022810006102b81540a004901a80c0022008), (475,0x57e088024011408604201400920300100044014006), (482,0x3200d005802a81400920350120044010005), (490,0xf907003501820a904e02640f806102c8154068028), (499,0x4001f20f007483801a80c805e02d015208704202000f807103081600aa05001a0080022005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbb03b38093404aa07690417806cc024e01f302208074c03b60497023981db200bf104b04cd80f3412a60307049d811ec09be019104688233c02ae088500d08097c00be0069005b836dc085e0285085d80cc40542029f0069835c4188a09d108e880b340f9d005f80ab8412c110a099b01e68254c060e093b023d8137c032201a102268097c11a208c904678258c1bda03fd025d8017c11f608db01b282ec4077a092b01a483ffc1c720389004e802bc11820a42802fc055c2096088504cd80f3412a60307049d811ec09be019100d0811342412104b04cd80f3412a60307049d811ec09be019100d08055c110a044d025d8258c07fa0ded012f82344119208cf046e80cc4085e00af027a80f3c07020c9b01de80f6407ba035f0491810a4108a051100d9836dc1b360059002f8090c04a2025501508416c02ea017b00f98314c112e00f300c38230c0fe607530397809b41fae0cab0712414461c7204fb84d3837f209eb0f13071483c2a097703cd04b18254c07fa0ded01fb8097c12760307046882324119e088501ba80e6c07be0bff05be812ec12a208fb046d80d941762034907ff844941f5a04bd81508366a09770845012f8055c110a087b04d3833e40ab60ab7011c802bc049a0255015081dec0f160ced0417806cc0f020fb70093807cc08e604bb03be81104092d01a184648203c119e096300ab8221412a603cd0365836441c520c6300d0801a41b6e07cb047d8100c097a0759020783174100a0c1301c4412f6110a006906db81f2c134e015704a983aac06ea080503c3807b4203a01ff03ec8375403d501a1840781b2c1b220e290631824ec060e08c904b18055c110a095301e6837b407fa0805020780f5c07be01a103c3823ec11b607cb0258c36dc00ca036505d884002081f06cb04428254c0eb202c7862e8003c04460ba3083e4068612c60157044282ffc0746039b01d28254410f609a7011c81f2c049a02550417806cc024e01f307db8074c03b607d903f78103c215d0191849d80c1c11a208c904078233c12c6015704428254c079a019d00cf80644034207730365836440fde035d01af838a4174a033901a38236c18c60e870837801d41d56080504ee812c400d200ab00f68092403fe00e5062282744058e00a08258c258c07ee03fd05ff80f4407360b7d05db8254410f60cf902ac808e4115e04730123813ec0a3a11da823dc266c12c604e705648263c13260991023d81234101e096300ab82214097a04f10350832240eca0e2906748318c1f1e0767047d8254410be112d08e880ff40eee00690794840740c46076905158311c08be07430604812c209e3025f02268310411b6033104a8810bc225a00b701fe412f6091a080f04b18055c110a06cb06c881eec1c520ce90631839d40f9608fb04a88217c225a11d101fe8201400d20f29080e8188c0fb20a2b06238117c0eb20e3d0258c36e418b2008300fcc07e403d5048d80cd806740f75022980ab82214004e000d001d8479c12a603cd089881dd4100607a903d581cfc05f2019d012f828a4045209c10740839bc007203d505f281fc4091a104b053d82afc14b60a6707f382394070a094503ad802bc04ea0365089d802f4095f004305c6412360eea0803012f81134085e036500578115e067a078881eac0be4110a07bd01088414a045311e7039f81eac1452003b00138200c033a02f9089881dd402ae088500068254c079a093b00808412c089a022901ea844ec1296120901e68254c23ce0027040180be4001a1131001d804042096022901ea844ec02ae088500ce81dd4089a07a90758824ec0e7e07ab05148097c11ba03310217802bc0f120b97064d81fc408ae048d00d98366c04a202550150805ec03e601870629412360f9a045b01f54115e0eb6000f00ab81f6c216e0d7900e88112e02160dc081f5c252c129a0315818a8111a07ab077504018097c033a02f9039f81eac02ae08850034802dc1b6e042f03e680cc41ae102298898800ec004e015708f38200c05f2088500ce81dd40202104b0226816a40be6073f03d5828a412a603cd049d80e5c133607a90758823240b3206cf058e838ac04be05fd02f4818441ea60e2902ee81814001a05ad0305817c40bc605bf02fd816e40b6205cf03de8139c18820ce904bf8263c132608db019883e3c0b8e05a10217817540f9a00b7005781714227605bb03c48257c172e038102da81d6c0b5e000f02cd8085c0b4e035f024a80dbc0bb207db050e80d140372059f0396808a40bd604af048b825b412de097104b9817bc0bc205d30304802340b6e03d50638832b4077e03dd03078201c0c0205c1050b838dc1fd503d581f58162c0a4210f88046c02340771036f80828370c1af10345822f82874062b044b00dc830c2045307cd03d481eac15f20d3b04068202c15ea0af3058381cfc0e7a072d06a38016400be01b9059283484095d021783de80d1406860eb703f84009e001a003b08f38254c079a1131001383f24220a02170466823540dae06ff038a83b0c185611cf08ac8258c0b020ca9052981234147e088301808019c0e1a036b01b78412c14ee0aaf019480c9c064a0b6d06d44085e079a0027088283f24001a003b08f38254c2262021702708124423460101053b8270406ce035d047283a0422b6064d06544085e079a0027088283f24001a003b08f38254c22620217036e81dd40d420c8901ea8468c12c6058106548294c04520e290271845541642031501cb82524128e032901878237c1c021181029983662062b115501808220c0eea06dd0472823842302109d019981d9c23f60db6810bc0f34004e110507e480034007611e704a9844c4042e096302c0832a414a60a3f044180c04045211cf04e0811f408ae0a7701c9804dc1292085900188019c016a0db500ff8038c062a01ea822bc254c079a0581051f832a412c61131027180dac08ad047d88d78456208af03cd04a98258c14a6058101ae804dc06ca053301cb824ac07f70949070040dae0602088300188019c06d5) (ReplayFast.packedGroup 2 0x7690143832f414561090804ec203c0d420c8907148318c12c6015704428254c079a0ded03bb80274058e0742804ec254c12c603cd06f681ddc07fa03f7040781a8419120e290631824ec060e08d104648233c110a037501cd80f7c17fe03e303af82df404e2009d04a8823ec11b604b103b340276108a077700ab8221410f609a7067c8156c0472))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdb703b38269c11f60951042f806840e860c7d062e8003c1826074303bb83024044600830121831120343006903b98055c110a0953075580dd40eee075f080e802c404e2) (ReplayFast.packedGroup 0 0x17e0322005f035081dcc19120e2906318027400d2))))
def a10 : List (Nat × Nat) := [(19,0x7c83c01c00d406082a413809904501c40c2028), (47,0x1fa0f807803a41cc0e407003501920c105e02e01680b0054829c1480a004e026412408a044021810a08003881a00c205502800c0022004), (70,0x7902e81680b30510248076035), (252,0x97838010006102e01600a0020), (267,0x1f80c805b826412e08603e01a00c20500130038010007), (276,0x1f80f007003501820a904e026412408a0388184050011), (394,0x7e03b01c00d4068033418809c04601840aa04c), (418,0xfc07603801a80cf066831013809104601840aa04c), (437,0x10007e83e41e00e005e02e01680b005001f00e206803081600aa05002080f006a019), (439,0xf006402000e206802c014009e0490178044010007), (490,0x3f01e00c803e01e40e206102a8050022005), (501,0x3f01c00d406803341880bd04e01840aa04c), (509,0x4001fa0f405f82f014a09e04e024811407c), (519,0x15501f00f006082f01700ae054829c14008a04001fc0f00710340140022007), (549,0x17106701b80bc057028013c01c007), (555,0x1f809904b821c0f8036), (573,0xfd07c03c01d20e006a03201820b805a02c014e0a40500270132092045022010a07103401840aa011), (574,0x1900b0051028011008403881840a2010), (582,0xf806401840b2055), (599,0xf805b02000f207603a01600ae03e01c00dc04c019), (606,0xbc83c0100071034018409a030), (632,0x7c03c01d80ea07003501900c105e02e01680b00538290140099045022010a08003c81c40d005802a814006a030), (634,0x39816c0ae054829c14409c049022810c036), (637,0x1fa0d0066831017409e049023011404c), (648,0xfe07e83e01e00d606a03401880ba057027812408c04502000f207403881a00a004c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95301e6844c404520963004e8017c239e001704e5805cc129209470056802cc1c620309018580c34060a0e5b051483e3c22aa096504b483ae40892025f024f836e4206e00690526837b417fe0ecd078883dac1ba60e7a8059c02b402e6093d042c8250c128e094904a980f34002e09cb0006800ec00be11cf0013808a412c6009d00ab8479c22620a7702108058c0ec606a106448455414b60a6707148204411ca038503af8318c228a082b02728460406ce03650245834940166076d013a8010c00aa01f7014782cdc03d6017101454058e079a095304b18027402ae09c1012f80a1c042204f901bb80df411ca0be501b280194006200b900b18148423a20ded01f28187403b1052183c5843940fe602750021800140516051f81478015202c7025f00ab822140a3e01d301378058a0a3f075302ed81e0209f3096304a980f3411b2115b04c28262c09160509078f8113c1fa20381025c813a620ba11d0825cc3c4402ae088507668074c04de10828227c258c12a603cd075580dd406f60ecd073d809f4015e09dd05c68010c149203648210c0f3412a60963004e8055c110a04e90108816540eca0f0101bb823941382025f03a580d941d5e05db001881efc23a2057d06f68034c03230a3f08fe402b602e6085904a980f34002e09cb0006800ec00be11cf0013808a412c6009d00ab844c40ee606cb039c81e940f4e0e59056f83b3c13820a5b0533829dc1a7608e501c281e1c101a0365068780194006200ad07148349403220be5022781fbc0afa0043051f82b1c04db00df002a406460d960ecf040881e9c0f4a0739056f834ec101a0d0f07148318c10560d25001881d64110a07bb02d1803b40c3a0ded01fe82014019a022307cd405ce12a603cd000b8272c001a003b002f8473c004e022904b18027402ae088508f3844c4072603950531838c40612030b0186839641cb60a2908aa826041316025f02848064400d200b7081b810bc02e60d4280c8c396406160e31018683e3c1d7209a708988455404be096904b382624130a0e5b01848258c110a095301e6829341bda106708968417c12a20375077080f3c07b20833076a838dc04460923075a83b7c1e3e04f9025c81142002f000d001d8017c239e03cd04a98009c04520963004e8221423ce11310825839140322093504a48251c127a038d0136813a409b6042103508322422aa0e2904088318c105604e5028f801a41b6e0767005f812ec0e8608850034836dc0ece015703bb83024002e0223030e81482017f006903b18258c013a0157044283aac0eee101d03b480c6419e20a3503af81db4017e107e828fc1a8410220c8907148318c1056094704a48258c013a015706f680ff40eee051f03b3810dc0e86022300688148400ca052f880e8005c0a530ca503b4414860eee036501ae82ec4067a0429021281db40ebe0bf10812410de0ec6093504b1832cc1ade03df01f180f440ebe0b7d021b4147e110a0db702398019403a60bb103b6410de0eee027104a3825240ece0caf050d83344086e0dc503b483eb40a2302df065f41396007a03328210c0f3412a60963004e8412c1c8a026d02748136c071a094304a38252402ae088504e08097c089a036501ae82ec408420429021281464067a0335046f8063c00d200b706db8155c09ca042f001c83a62031f03cd04a98258c0a32025f04a382524013a01570442837b407fa051f0288823041b360473055b80a8420f200af0629841ec031e07808288c38e40a220bf1083c8248403e604c3012a80a7c188a0fad082881e2a0a3f025f00ab822140aa203d1028f8230408e60ab700e9802bc0f01051f812f814741d32077b001c80eca0a3b094704a4837f20a33025f049a8027402ae08d9078f814341182047308b68074c0a2b0ded076641436128e0949078183ae209d301570442806840d420c8903b2845541c52081106318414c062f002f0163c00f41881026d81c6824f41286094704a4824d420960e4501e68254c12c6009d00ab822140ee606cb039c81e940f4e0adf0767827041a76081104068343c1c520c63001c820ac04da04db05f281fbc058e006906db81f2c062e0497025dc4744096303d301f281d22092f088506db81f2c02ae0805028f8407408f70ca503ec40c5e0ee60963004e81434066a031701b380b2608420a448163c258c013a015706f680ff4100a01d3023980b1c0eb200d101118311404aa02dd04e880b3c00ca027d01b280cf40f0d02c784b1802740d96081103d381e940e720935056f834ec101a0d0f07148318c0ee6003901368250c128e094906b780f7c058e006501ae810a4084a02c88239c055c110a02cd80d9827c41b3502c984a3825240f96049f022340b1e0ee601570442836dc0a19026d84428414c0f75019188258009c1c8a000d001d8017c239e03cd04a9808a412c6009d00ab8221422620397049b8064404da028703b181a841912115507148204418d20d0701be82394070a0c6303a181d7c230211450199836dc06ce036503b38122c085200b30692835f40eda0bc90146831ba050f0963004e8055c110a09c10226804dc06ca0bb108e880ff411ca0f1f0766801a423e5026d80c88412c004e0e4504a980f34072e005f0006808a412c6009d00ab82214007611e7089881dcc1d9e09c1068382394070a0be501b2841d400ca11d106f680f940c3a04e880c8c412c004e0e4504a980f34072e099b049b800340076005f08e7808a412c6009d00ab82214226204e7056482604131e08d904088341c11ca01910034809b4034206a1064481d941c520c6308c08414a04db07730164827040c3a0c4080c8c2044013a01570442837b407fa112d04a880644034206a1064481d940e86077707148088c1e9e0c6280d0c2704089a0c4080c8c20cc0ee607bb04e083fc41d5e08f701644017e079a095300068009c04520963004e800ec22620307049d8040400be0396804ec3e64060603f6802fc0f3412a60307049d8412c08f604df04cd82324101e096300ab8221400bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x309018580c341cb600b3037e803141d9a11d102be837b401a60c3900b1c02dc217500c580ab8221404460ba3062283d3c06e60dd68059c233411aa0901048181a540e0a071300598097c110a0953075580dd40e2e07010138802bc197a0f89043b844bc164500b3812f822142242111d015080a34053200ed011c8340c164600ad843b8426200bf11e7038a8258c0e2602f9001d844c40dfe025f000682334239e0705038181be40d2a08d5037d8055c110a095301e683b0c185600650018811342096021101068082414f6059501c982abc09160949042c824f40e1a0379002f847440afa0ded006980f6c147e11fd03804017e00ca02f900ab8254c079a00c5030d812e2002f01570013800340076) (ReplayFast.packedGroup 0 0x2fc017c1c62))))
def a11 : List (Nat × Nat) := [(11,0xf007003501820a904e026412408a0388184050011), (47,0x57e07e83e01e00e006a03041780b805802a4140099049822810c08404001e40e807103081600aa05001a80a002200a), (78,0x1f00e006082f01700b005002040e2061), (86,0x11004801b40a00470180044010007), (95,0x3f41f00f007003241820b805a02c015e0a60510280132092045022010e07903881a00c205802a8104068011), (177,0xf807802000f207403881a00b005002080f806a020), (199,0x3f41f00f007303801ac0d406803181880c105b02d01520a50500278132092047022810807903881a00c205802a810006a011), (200,0x8003041700b4058028010007402080f806e0350180090040014), (208,0x1f00f007003501900b805a0280138099049022010808003c81c40d005802a814006a030), (310,0xa0816007002000c8058028008), (323,0x7e83e01e00e006a03041700b4058029c14009c04c824811008403c81c40d006102c015406a011), (355,0xf807003501900b8050026411005802a806002a005), (356,0x7483641920a604b0238110087), (358,0x78038010007103401840bc05802a814009a030), (395,0x7c03801a80c805c028013208802c015402a005), (539,0x7f03f41f00e607203241820bf05a02c015e0a50500270132092045021c10007c03c81c40d006102c0130080034), (551,0x3f41f00c105782a414e0a004c8250114088043021010007903a01600ae035), (569,0x3c01c008003881a00c205e02c015409a011), (573,0xf806682c0140091044021c0f004e), (587,0xfe07c03c01cc0e006482c015c0a0044021c10007803881a00c205802a808002200c), (600,0xff07e83341820bf04e024811407c), (604,0xfe07803041780b805802b814008604202000f2071030815c04c011), (605,0x3fc1fa0cd06082e01600a004e024811407c), (626,0x6a02d013809504902100aa005), (628,0x7f83f41e80ec06082e01600a004e024811407c), (646,0x1a00c3052821810804c), (648,0x17907f02000fe076038818409e03e), (650,0xc105e02e01600a004302100fc040), (652,0x3e01e00e006b03401820bc05c02c014a0a0049022810c08403c81c40d006102c015406a011), (654,0x1fa0d006683101740a504f024811404c), (655,0xbc816007002000c8058028008), (660,0xcd05a02c0140091044021c09c034), (663,0x1fc0f0073038019a0c905a02c015c0a6050026411008704001fc0e206803081600aa05001a008002200c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17088283f24226209c1012f813e402b2014700a084564229a0be5037a81bb412c601890825829ec008611ac80c4c1ba4082211e7037a8258c0dc20691036c8204412a6000d01e68441421aa003b012f83f240a4206db002180624072d004384a980f3411ca037d01c280d940dbe00b90021809d4171a05358065802f407f905218374810440dc20691036c8479c0dea081104a980034079a1105086a83f24007603770683806261ef208590856806241c2a0520827cc00ec0012025f089880f3412a611e700068009c00c2005104e0800bc239e0017088283f2409f2104b0108829ec0a620535043f846b41e21053588f380034004e03cd000b83f24220a0953003080144007611cf0004800bc226209c1012f813e420960211053d814c4072609450557814d411ae0be5047280df4070a11a508d68338406ca00af02d581bd40dda06f70021809d423a20ded006982e320a6b0b6b046c83c4422b60327086a8122c08c208c100d981e6c144a0ede8298c0f3414ce037703d583974089e0523824583c7a09f3025f01e6844141f92095308988148c14ee02298226808a409f1044d824a811320a4703cd0882844c409ee0523043f812541e2206db01ae80d9411be042904f64148e04be03cd088283f2412a61131022680d7406ca0429027c80e5c128e0327037181b640d2206e105b582044067a0335036f842b4015e0e1502178148600720c62827cc2ec406ca0137047283a0411b20f1f0788847441c6e07ac827bc097c079a110507e48254c226203730441821fc092a035d01b282ec40452042901cb82514128e094306f680ff4064e06f701f182dac0dda01d3013782fcc11be049f811280ec2092b086b04348097c0843003101cec02e417090373826d8097c079a110507e48254c2262044d01ae80d9417620429011480e5c128e0943019381bd416d606ed07558154411be0e37067680c8e076202a10147c08941889022981e682ec406ca08e507408113c1e3d002f800480034007603cd04a98479c004e006100288473c002e110507e4844c408fa01a100b081a841912076508aa846a41c520811043f8318c09ca00ed0620800bc1afe011300fbc092c03b3023900e8c21c410ee0d8880d0c412c04220a7b02ca82abc182206e480b0c2704188200b900188097c034200c58434821ac170900098006800ec079a095308f38009c00c2005108e78005c220a0fc9089881dcc0d96073903d281e9c15be06f30767827041a760ce108a782044229a080d082581d641a1e087f07148318c10aa0039000482f041b2a0be503ec83f3c0f96101703f7400260f760c410004803b402260d89003fc092c1ac10061817c8027400b709630401401460202104b01e68005c220a0953049d80e5c11a208c907e48009c001a003b08f3844c400b6019d003f8031400a206dd03508322411e60c9f05e0836541c52032900ac81da40ece101f00d9836a41f6e11d103bb40146226211e7001d80034004e001701e683f24220a010104a9824ec072e104b002d801fc018a096304cd823441192005100308053402b2014700a08327c0dce06e9036d84294134e08fb0201821fc0702095106988333410be112d0376847440dee022305d18074c04de0b788030c258c033a104b04688254c079a00610441821fc1bda06db03ae82f041b2a074f03a6806cc1f6d006184b18266c209608c904a980f3402c210a50030805ce07b611d080b0c412c089a025f04cd823441192095301e68327c17820d95021483f3c2362035f0150810bc1f5a00b7027a80ef407f9006182268097c11a206db037b805cc1c6e0c9b037640146007603cd04a98479c001a0027000b83f24220a093b01cb804042096005b012f844c400fe00c504b18067411a2080f075580dd406f6005100a680564028e0141064f81b9c0dd206d9034881b840dee06df04d3823ec08060d710138802bc13ba0fad00af80fcc199a0bf1019882e34052a0297014e8220c03da08410376805ec0146006100238058402e30087071140146079a0953089883f24220a0101049d80e5c2096005b006283aac04be096300ce805c410d2086b044180ff4074603df01f1837e4079a110504a9824ec072e037b01ba8097c033a08d1040783f24226206d9034881b840dee06df0191842b404e200af070a82e34170a0c63002880cc40092036480b8c0dd41276095301e6805c402e608f307fa80ca202e708d1037b81b7c04e200af0217832f4066208c10869405c610f6094f08b682adc07fa00af01d180ca40dbd00c580ce8412c127608d104648254c079a0775037a8097c11e60c9f019482f041b2a0159021481f6c0f9a11b10460845b42276094d002f81d6c10fe0a47022680d7a00ff03cd04a98479c0076000d00138005c1f921105049d80e5c0202104b002d8266c11a208c908988467c159204e704bf8263c1326007f04b1803140dba08f30194825441946085f01ce82fd40642091501cc40316033a093b04a980f3404be04f10441821fc1bda03fd08968254411e608fb046d81b940db610a1062080dd406f603e30059c01442179007f80ce824ec11a208c904a980f340eea06cf03d483d4c0dea0eb103de8097c1c5208f30194834441946033103ed80064020a0ab506d48017c0eb60321085b821fc18ba0a47048b8245412620c45027b8113409e2042f01c480d7c04860245012780a8410f200af024a801fc027211df06298218403a208070291802440ae2047f0650843140aa9005f83ba80dd4073a078904a8802bc10f20b850434810ba00b708d104648203c0d96073903d28200c15be06f306c882c7412c60d3b04798327c06520e2907158203402b20ca3063181f6400320da908e880ff4100a0cc501108075c1e9a0247012780b74027600d7006a8016c00c20067009c80b44164a0825041380414021608a706ba81eec0fde088905d2802940f0d0017801380034007611e704a980f3422620157000b81bec122208cd046a81a540dfe0713038a811dc239e025f017c8258c00bd) (ReplayFast.packedGroup 3 0x146195e11f90754400be110a08d1046781b3c0f520f53075881ef41c520ce907d04009e0b020564800bc124c033e0c488004c0034007611e704a980f3422620027000b83f24220a0061000482444119a08d5047f81b5c0dfe0713038a83b0c185611cf08ac8097c089a104b053d81654155e048b019380ca40e1a0461022782dc2001303cd04a98479c001a002700308005c220a0fc9001d844c400a2002f000481d8c0dba06a106448468c22aa11a905e0836541c52104b040884534229e087f03b483f3c0ece0c63012682304036608310021c03d4180d0009801780024001a003b01e68254c23ce0027003080144239e))
def a12 : List (Nat × Nat) := [(4,0x3c01c00d406082a413809904501c40c2028), (11,0xf906282e014009904281840b2055), (19,0x7e83e81f20f4076030417807c), (23,0x1700a404401f80f0064024811408504001f00e206802a8140040011), (33,0x14c06601b00b80550278134018005), (40,0x3f41c80dd06a032018a0c205e02e81480a004f0274132092045022010a055), (45,0xf806082f40f8078), (47,0xfc07c03c01d80b405802bc1520a7052023c11808003e01e40e807103401600a0014), (48,0x1f00e006082e01600a004081f00e2061), (63,0xa483c0100071034014006000d), (89,0x1fc0f805b026412008003c81d00b003e0130084032010), (98,0x3e016808003c81d00d005801c00d4062014), (176,0xf807803801a80c805c02d014009c04c824811008404001e40e206802c01540a0035), (184,0x16808403701a80cc04401e00e002800c004), (185,0x3fc1fa0c105c02dc1600a0), (208,0xf806402e01600a9050022010807903881a4050010), (232,0x19006d03401600a00490220050010005), (236,0x2e00f006402000e206802c01400920440180050010005), (251,0x2920f006402000e206802c01400920440180050010005), (276,0x1f00f006082e01680b0054829c1440a004c825012408a044021010007c03c81d00e206802c01540a0035), (327,0xb803c01de08003f81c40d0050), (401,0x17907802c015e0aa053023810007f03881a00a002e), (441,0x7c03c01d20c906082bc1520a004c825011408404001f00f207103401600aa05001a80c0050010), (462,0x7c02d010007903a01a00b003c01a8090032014), (528,0x7c02d010007903a01a00b005501e00d4048019), (550,0x7c03c016808003c81c40d005802a814006a019), (586,0x1f00b404001e40d005802a80d4062019), (591,0xb005782a814c08e03f81c40de02e), (635,0x7c03c01d20c906082bc1520a004c825011408404001f00f207103401840b005502800d4050010), (657,0x1b20c904c8218108056), (664,0x3e01d00c906082bc1520a70510280132094049022811008404001f00f207402c012006a028), (666,0x6082f01700b005000fc06e02f)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3908d883d9c04fa0e988139c14ec195e07cb012f81134085e0365005780cf40ef50229882580f3412a60961007b8242404e608e507678097c04510273882582214079a095304b0803dc06ca0367001880194089a04290212814ec1b6e07cb0155812a404cf08fd02234076e031203e7082582214001a003b00178473c079a095300048258401ee090908f3844c4007e09270492810d4072e026706e6811cc1b6e02a10034837b40ada0ecf046c82d7418a6096b04b38428c03b601d3013980d341e61056d80068254c0012096101e68221401ee003b00178473c20960db70034837b407fa006506e680a8404a202410239820bc0366003f00c48136c07ce09090483824342262081102b182dbc092e025f062983eb402ea017b02a880ecc112e00e7007a8061c069a0781035f81cbc0fa60ee3070882f2c00510551812f83eb412a603cd06f6832cc0aa20ced03c04125e100a01d303f74099e1292052101e68254c12c200f704428412c0a760949026d8137c1212090704868236404ce055b02b28125c00d204f9016a415960916027d03e281f2c0e9a07cf012f838da0ab7057d06f84125e11b2088501e68254c01ee03fd06f680ecc0eb20805016a8034400ca0453855d80fa20767025f0226810bc157600af01f481e2c01a20744816ac23640d96073903d282b7c092e0d3b04158165a04fb042902128147204cf03cd04a98258401ee08850825814ec120e090f07558099c00d204f9022981f2a04cf104b044280f3412a60961007b832cc04ce07cb01d981dea04cf03cd04b08254c07fa03e30659803dc110a104b029d83aac12860949026d8241c121e0a1b02ad8016400ca056301338097c0aa2042f005781e0419da01d30137838dc05420bf30662808940a9a077c8133c216412860909048381b2c0e7207a5056f81e1c100a07ef058e82bdc03a6027d071582b84165a0ae3057482d8404ce02d50167832fc0446022503ec81536063203b0816ac0b7405aa009906b94099e09b604df08258099c04d20b1506688268c1c6a054d04e780b74188a09d3010e82c620ac7033f024580d7a0ab70453012f810bc015e078b08f983d340f02077d02aac0c64146904538402814f41e9a0411018c8116c146a07ef00e9827440986025501478114a0a770803089d813e604be00b70217410d6001209250493800ec007e018901f38412c110a000d00178473c079a095304b0803dc120e090d08f3844c4071a00b1021a83b3c04be044d0217802dc015e0ded073d82e5c07020ba5025c83c7a086b038d026f8412c110a03cd04a9803dc06ee08e501be80e64134e02ab0239836dc00d2006501fe837b406be03e9083d8122c01a200cd00e982f5207330951042f80e641702098702af80c4604d205088155c269c086a07ca8058c254c10060fe7089d8097c0162042e80c4c0f9c209608850006800ec005e11cf01e68254c00120961007b82424107e090704868479c22620f5505648113c09f2053901cb8252412860859049e8139c1156098304c2833ec132e0557015583abc06d20c4106db832bc031102ab84848236410220961007b8113c120e090d0487800fc124e055f05c98154c0556053b0188818e407fa062f01f480cf40c5a03c7031580ee20a77081104428258401ee08c100d9820bc1b9a0db705448093400d203fd029d841ec19be0125015280a9c0d5e07230717414ee121209070486819c407d2033d033780f1c0cda03b88188c221401f6105503d7403ee230a0d47035781c8c0f1a07bf020580a94054e00fd007d838820557090f04868154c121208d904b0820fc0556053b018881554076102ab8442823040366082f06e6811cc1b6e0a8901268212c1142006906598156420a600e7055384394025202ab015382b641052012380918393a0a770885029d801a4196605590829846141d31055983dd81de40767025f01d94155e04d20b9e82aac2434121e062902a9414f6100a0f4d03ec414ee110a05a305b98097c230a042f005b802bc19660778829cc2b24071a099b027382604131e08d904a880ddc14d904f984428242411ea08fd049283abc1b6e0b7281f3c00340076002f08e780f3412a6000904b0803dc121211e708988138409f2077503508322422aa0581071482044187203e70631413e609ba04e1026c8412c110a000d001d800bc239e03cd04a98002412c200f70484820fc120e090d08f3844c408460397049a82524128e0943042c8113c0b020ca9061c828fc06d60db7027c80da403720caf03d783d441d3104f986548258414a600d302c0828fc121209070486800fc124e0c910281814cc23fa035f027c8148615ae0790827cc32a401a60581046c8344c16ce0ba1046f80fa40762077b03bc8189c2309042381e68254c12c200f70484824dc0846044f02c0832a414a60a3f01b5804da089f07a903d5839bc0072019e8211c24dc110a03cd04a98258401ee0909048382434007e092704928067c0b020ca90529830e401a60db701008259412d207910181c269c08910201849b823641a26037701be80fa2033f088503d481eac0f7a10530737400be079a095300068002412c200f70484800ec23ce11310183824ec0202032d01cb8266c00a2002e807bc0c0c2165002f818380cb4127608f905d58264c107e096101b4823441212090704868254c079a002f03ba832bc0ece0bad007b81384084a042303b983124033e01f5864f81b72033f0065074840146127608d104678055c02b2014708cf8327c21a5002f818380cb4127608f905d58264c2096096104a980f34005e005102708109408460c49064f8067c089a06f28028c0cb411f20bab041f80da411a2090904838243400a208d1037a81ef41e2e0c9e8017c0c1c065a093b047c82eac1326104b04688233c121203cd0442800bc09ce0d71021283124033e006506db80626089a07ca8017c0c1c065a093b047c82eac1326083f04b080da40372104b046882424120e090d04a980f34212604e1000b807ac04aa01f5010080144005d) (ReplayFast.packedGroup 3 0x253012a80a84031601f300b683eb20a330c45066280894086b0c5103b440c5e0eee0f4d03b48104406320a3503b68074c13a204c3012a80a3c18a102ab818b8076a04531155040881a8412120c8907148318c0ec6104b044280f3412a60961007b82434071a0377047280df4070a118103af8076c228a0db703b380aac095208fd050d82a8c12a101db84428414c0ec9018f849a83b920313018901f38412c001a003b00178473c079a095300048258401ee0909041f8241c121a11e708988076c0452039704a380da4031e0ecf022680d7417620429028c4063e09b6104b044280f3412a600f701a6811cc1b6e00690032844ec1bda036501ae82ec411ce033d046f810a4084a018f024b40d3604e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x767013e802fc0e860ba300b6801a400ca045301fe405b60a5e0776805fc1ddc0ee600f7005f832cc0ebe0271018b801940ac6035f03b68239c068208df00e98130c0a32) (ReplayFast.packedGroup 0 0x5fc254c01ee))))
def a13 : List (Nat × Nat) := [(23,0x3c01c00d406082a413208a04281c40c2028), (40,0xb805802a4140094049022811008503881840a2028), (88,0x1f80f807803801820bc05c02d01520a7050021010007c03881a00b005502800d4060014), (95,0x7f03f41f00f007483981c00da06483041780ba05c02d01520a6052828814009e04c824811408804381fc0e206803081600aa05002600d002200c), (123,0x6082f01700b005002040e2061), (125,0x7f03ec1e00ec07203801b80d4066832018409004602100f606602a8140098006), (145,0x3340d405a027013409604201d007803800a), (196,0x7803a41c00d406082a414409904502200e206102800d4050011), (199,0x1700b0054828c110028), (207,0x3f01e00c8051024811408404001f00e20680308154028011), (237,0x78032016808003881a00c205501a0050022005), (250,0x6802d01600a00440214068010), (256,0x10007e83e41cc0dc06102fc1780ba054829c13c09204502100f803e), (276,0x3f41f00f007483801820b4054829c1440a004e826411408804201c40c205802a8140068011), (307,0x3b01b80d0066831013a04c), (313,0xf807803801ba0c105e02e81700b4058028013c09904a024811408804382000f807103401600aa05002600d4060014), (318,0x3f41d20d906683241740a504f024811404c), (341,0x3e01e00e006a03201700b4050026411008003881a00c205802a80d0022005), (362,0x7f03e01e00e607003241840b00570288140092045022010808003c01c40d006102c0154040011), (385,0x3f41b80cd065031011804c), (392,0x7c03d41e40e406a02d00aa035), (422,0x7c03c01d20e006e83241820bc05d02e01680b0052828013c09904a0248114088043821010007c03881a00b0055028013006a030), (460,0x1fa0f807603901b80d405e02e81680b0057029014408c04501f00aa035), (473,0x7f03e01e00d805f82e81680ae054828013c099044021c10007903881a00b005502800d4060014), (499,0x3e41e00e907003501820a904c82281100710308140050011), (529,0x7c83c01cc0e006403041680a9053828013a099045022010807c03881a00c205802a814006a011), (538,0x77037819a0c605a023809c034), (551,0x3f01e00c8051024811408404001f00e2068030815406a011), (587,0x1fc0f806b01e00c205f), (636,0x1f00f005a02000f207103401600aa05002080d4060014), (656,0xec06e030c11804c), (668,0x3e01e00e906402f01740b0054829c1440920460228108068), (670,0xfe07c03c01c00ce04001e00e206803081540a0020), (678,0x77033c1600af055029810e02e), (680,0x5e01f00f007303581820bc05a02bc1520a004c821c10007903881a00b0055028010006a030), (682,0x6b833c1920af0530264110087), (683,0x3e01ea0e706a02d00aa035), (684,0x3e01e00c805b02d010007103401600aa05002400d4060014), (685,0x3fc1fa0ec07303901b80c206082f014407c), (689,0x6b83241700a004c822010e018), (690,0xfe07e83e01e00e906c83241740ae052827813209204502000e206802a8140098035)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e5047080e1411d2075f063184604016207730079808440eca114500c5807ee0ece01eb8460840420317076503a181dd40ec6096102548354c0ab611428079c1d0c0eea076304428258401ee090900ed845141b6e076702548156c0eee00d187d7813ba016303cd08aa82394102206a10484832241c520c6308c081d0c070a077503b180624110a095304b0803dc120e090d08b98160419520a5308bf81034017a0201030e8249c06c9008b800482424005e03cd04a98063c017e0a7700c480e4c127a085904a482abc110a000d001d8473c12c200f704838243423ce1131005880344102208d701bb8239406fa008b01078062c118201b30417807ac124e0caf01b2800c400ca09e307a38095403f60203010280a7c1bb2108b00928049c152e08b30079820a4117201ff012f802e402f609db01458230c10a60e2e80ffc1ce41c3e021480f5c2584107e090704868254c06d2055b001f809cc07fa00690447807ac03f601ff011480a9604be0283805b8023a0453088f078e8319c0eb1018b80c58238411ca0377048480624110a03cd04a98258401ee090704868243c045201b90493832bc06ca07cb074c81d3400ca025f079283c8c002a032b012bc11840f810229847480e1411c2037d01bb8235c110a03cd04a9803dc0ab6022901088095c00d203fd0139c0fa4019a09e903c54095e04be0885012b802bc0b9a075d03e78354c091607f306b4809d40516029f069683ed40fb9025787ed82a1c0ba10229847480e1406fa037701e68254c01ee075903e58201420ea0ba302458158c07d20d53032680ff2041f0953040181ea41fce0e6f089d81d6c04be0039003480836111e020b805e847f20317037d01bb8235c1212018901e68254c12c200f7048382434022e018b00d98082c0afa055b061c828fc124e01eb01b6831020417088504a98258401ee020b04428258401ee0907048681d64100a07bb05d18088c07d209cd07a44062e022e018900c5832bc0f96021103d74062e022e0377046b8221412a600f702ad8062c0417025f010883c040e9605db03df4062e06fa0377046b8221412a600f7078e81d640f96080503dd846141746022305168329407d2044903ec80ff4002a01d7031883ea4027501178401808440f79008b81e6802fc14ee00d104748239406ee08d70408802c412a60393049e8216412920aaf04428063c001a003b00178473c00120961007b8242423ce020903d4839bc1056008b001c8124406be10f5003280014166a09e301144022e23ce00090484800bc0f520e6f041583d4c1c52075b039e81b3c110a000d001d8473c079a095304b0803dc011607bd00c5800fc041e020b0003803b4118201b3064c82cd416820b3f009482ccc04760d5508c4807cc022e08b9012b83f0c1f190209848480f3412a6018f053b8062412c209070486803840b020ca905298249c01a6020080c5c2214001a003b00178473c079a095300048258401ee090908f381ea401160fe703de839bc0eb607cd001f8249c145a00070076820ac143a0b3b05a182ccc0fb60f97064580486019603fc8068c02c400120909001780f3412a6018f005f829dc03120393049e82524155e08850006800ec239e0961007b8241c121a11e7089883a0411b20989039081aa4131609690155823040366082f006883b3c0b2a025f0108808340412050908ad8122c1e3e115f074780484124e053107888442414760c1305ae404861d020f8504a482434121e0b93066882d740aa601d3015380aa4054a01f305aa8080c024201268068c0024121a09070484800bc079a00bf05578254c0726094908f383a04031e08d90155820bc007601b3046081c841f0a00b1042c82214001a11cf04b0803dc226200e102c0800fc124e0c39051f8157403d60503012a807ec040a0b4b06ec8023c0122017b00ba822ec1166028304638039c01e60dba8058c0f3412a600bf01c9824f412920aaf053b82214031e000d001d800bc239e000904b0803dc1212090704868479c226200d100c580e0c06ee037d01c2802c41b9a047306db80a8400d2006501fe837b40ac603e9083a8097c18a60fad016581e2a0163090d04838242412c200d101c182394110a03cd04a9803dc01620927013980d92016303cd04848258412a600f7044282434120e00d101c18235c016208e901c28238406fa08e501bb80624107e036902ad800fc05aa0069003280ff40ac603e9083a8097c085e00af03c582e8c0e8902d5846b80b5404be044d02b180d7c08560a87071c402c60f520e6f001c802c207070189044280f3412a600f7074083b3c11b2025f01558230408e6116d055b80ff420ce00af085180c5e077a0e7a8155c1484195e0eb880c5c0f3414ee088504a98063c12c200f70484844c40922018b046b8239411d2035f0032836dc045205810654828fc06d50229836781ea41ea60e6f03e6838a421ea0d53030f80782031703cd04a980e4c12920aaf04428063c12c200f7048483a0411b200e102c08249c18720db702904034612120189044280f3412a60961007b8241c121a042300c580ddc06fa022900d9837341b6e0251003483abc07fa0ded001f80fa40ab2105300738439402ea00d1012f81d6204530961007b8062c110a0909041f8241c121a0229062080da404e700310139408a611ae090904b0803dc089e0885048382434007e092702ac8156c145a1053087283a64143a0229003480ff407d200cd8068803340e890229829e83d3404be077d02ed81d3a03170885048483b3c11b20e7d012f811341882003f04938148403660dcd0073828020313098501c182362017f088501e68254c031e000d001d800bc239e000904b0803dc1212090704868243c23ce1131082580f9c0312076303ba81a841912115507148204418c6022901cb82524127a02ab026d802fc0afa055b061c832bc02db0db703b3402fe2096088501e68254c01ee0777005f811cc1b6e01d300328158c0ed900bf83bb8136c102206a10644838a418c6082b082580f34017d) (ReplayFast.packedGroup 3 0x62e15660329015580c9403660edf07db82d741d560c0c8058c412c079a095304b0803dc016208e50470802fc031606f3012f81134228e050480c5c0ddc12a608e1005f81b6c06fa06df037a8235c1336096104848241c121a03cd05e18160414a6088f0144802f401e709270100402fe11ea03288058c266c071a104b01e68254c12c200f7048482dac1d0208d9056082acc06520989019283b7c200a095104d383ae408e201b30270810a41f6e0ecf08d88419c110604f88045c0f3412a6018f0006800ec005e11cf00048258401ee090908f3844c4110a00bf053b80e4c12920859049e806240116076303508322422aa0aa90533838a41022))
def a14 : List (Nat × Nat) := [(69,0xf007003501820a904c82281100710308140050011), (88,0x1e00e907003041680a9053828814009d04c822811008403e01c40c205802a814006a010), (95,0x2c014009d0488238110010), (102,0xbf05b02b80fe03f), (104,0xfe078039819a0c906302d015c08e04001fc0f2071034018406e03401800bc04c011), (121,0x2000fd07c83981840bf05e02e81520a704f027412a09204502100f803e), (139,0x1f80f806401f00e2069), (144,0xc105e02e01600a002000fc06e02f), (182,0xf0070033016808003881a00c205802a80d0060020), (196,0x39c1520a70510248114084), (197,0xfd07803b01c00c306082e81700b0054828013c09d04c824812208c045022010c08404001c40d006102c01540a0010), (245,0x38019808003c81c40c20550280134040005), (253,0x70033016808003c81c40c205502800d0040005), (260,0x1fa0f907403801840c1054828013a099045022010808003e01840b005502800d4050011), (261,0x5a02000e804101e00dc06a0300178090040014), (262,0x2d010007402080dc06a0300178090040014), (276,0xa003e015c0a9053821010007802080d4060020), (299,0x1a20cc064824409c04c), (313,0x1fc0bf05d02d815c09e), (321,0x13405a01e40e804101e00d4048014), (338,0x13405a01e40aa04101e00d4048014), (341,0x3f41d80c305d027812408c045021810804c), (395,0x17e0a704b8218108036)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4df021481b042182032b01fa801a41bda0cb3036a838dc0d3d002f84a980034001211a700ab82214079a11e703688258c01ee1131001d8232c12160697035182704239e08d30475823b40b020ca900708424c147e104b0270813741b6e036b02c681ad406ca0bb101958117c21820edf08c883d340da900098006800ec23ce095301e6844c40012090f04868241c107e090904b0800bc239e006700ab8053402b20147086b805041f920ab3037381ba422b2047d037a81b8c0dba04a904d3823f4143a0411020080da4007e008b0094829dc16ee11ad05338062411c2055b0099c41e409860fb48094c1b740de6025f037181bd4079a0953007b8412c09b6042502ad81bdc025206db01cc821fc04460859018f81b7c174200b90103404a60dee06f303748104412a603cd01bb80c641b920a35036f81bb413ba0fad01388074c05be02cf0048c130c153d008b80ab811f409c211a08033c00340076002f08e780f3412a6000904b0803dc121211e70033838c40612030b018680c14220a0e8100458272c14520981003d83a7c1cea0a41072d4022e060a030d018580c241212104b0722839d409ba007b875c812a4134e08fd08c24019e001a003b00178473c079a095300048258401ee090908f3844c4031e008b003381d8c0d420c8908d184554235206dd07148412c102208f5055980ca4229e0ca301898318c18d208e304708237c0ed20949049e8089c188a024b01268024400f60d9503b38047e118200bd80d9801f601ea101a803dc258401ee076901138311405ba025501268092c04861155040881a8412120c8907148318c0ec60765027382b2408e20da100768260c132e0113008c820540206007b0460806cc13ea01330094401ee0eea04a903b981da412c200f7080a81d8c121e04490540804cc03e6007b02be82e4c1b8a037e803dc1da40266011f03b68089c10fe071d03b18258401ee090904838243c0eee04c105d1832fc08fe007b003e80b4404e2026b023a83ce410b6068f081f40246102206a10484832241c520c6303ba8258412a603cd026c8138414a607650238803b40952011306bf8081200cf008b01e68254c031e000d001d800bc239e000904b0803dc121211e708988024414ee039305578062412920859049e802f402f608d708d68469406ee08e50670821fc0dea06f3012f8176c0dee057d06f68156c019e0a3f049380d940062006708fe405ee079a095304b0803dc12120907048682dac1d0208d900c583b3c0b2a0ab3019480c940556025f010883b7c118201b308ad8122c1e3e115f0441821fc22c100bd81e68254c0726093d042c825241212018f053b80624155e0961007b8241c121a1131007d8235c235a11a501bb8239406fa0ce1043f81bd41786058105298223c017a020101398249c177203650013800c400ce050308fe403ee12c2095301e682dac1d020ab3019480c9414a600b181d183b7c1b52001b800d83c420123008b01e68254c031e000d001d800bc239e000904b0803dc1212090704868243c23ce11310825802c4072e094904a382164127a018b046b807fc041e0203007d821ac1106087f05678125407fa0ded036d81d7404be0273055980ca41946033d05d080f740e9e0365021483edc03ae02210662800fc124e04e7056481d2c08e201b3012280b741aa2009104cb8155c1b4202d101e38085419a100fb81e68254c12120961007b8412c1292094700c58235c041e093d04838243401f602370460806cc1b360251012a80a8403e60289012f8113418a6116d02b180ff41bda0273019e82e8406ca0429001f8249c15aa017b00c381bb2051304db046b825841212095301e681bcc156603290651810a411be07d901b382b64124e055b0402408de079a0953048482584209608d701078241c121a013b011b8249c06990237826d8235c127a094704a48412c12c20909041f8241c121a095301e680da40ab6003f02b2813e4076603fc809dc454c0de500fb81e68254c12120961007b8412c1292094700c58235c041e0811049e802c4120e090d04878139c159208ab04c182664132e0557009d8097c089a0c41001f8249c09f2042f05c98334407fa00af02a9809cc067a0a6901e380ee401f601b306cd8094404aa02a100ba807cc18a600e7060e403ee046e09090487803ec042a100b0559408de0cd2040a810ac11240cd60a80807dc03ec0dcd013b849e8412c09ce099704cc8260c159208d704088251c12920909048382434121e06cb039c81e9415be06f303ac81eec1a760ab3019483684101a08df065180c4c1a1e07d90238838a4044e04a906318311417260cd100768092c049e080502a9804641f6e01d70081806cc0982013b03f78112408fe068f023a4080e03fe11e7001d800340012002f08e780f3412a6018f00458412c226200b101cb82524128e018b046b8216412c200f70484829ac0de6025f02268080c10d60883043f80ff4158a00af05c2800fc09ee0c408101c00ec001a002f08e78412c226201ff01e68254c00120961007b8022c1212018f08f3802c4072e094904a38062c11ae0a6b03798113404be020f075581bdc0406037302b1800fc0dda04f90217838dc07fa00af05624083e100607a90737844ec04be00b7001c8220c085d01ff88f3800ec001a000900178473c079a095300c78022c20961131005880e5c1292094700c58235c127a0961007b82424120e090d026c8138403fe058106548294c147e088301b58080c040a092706b680d940a66033d001382ee404e50205846b82584120e090d06488156c0a660a9301394080e11ae093d04a382524079a095304b0803dc12120a6b075581a440dca06f7058e8384c040601b300738366c1f6e024b012a81ba4023209f5020c80c6403a60bd705224080e1c1204a908c2407fe11ae03cd04a98063c0d9e07a907a981bd40f7a0e6f071480ca4229e00ed046f8328c0fb610b706228092c0226011906bf8040c046d018b81e68254c12c200f704848241c121a0b6b07408062c11b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x699034b83cbc1c560be7057182ba412c606ad035582474123e095301ba80dec1d5606a7036a82774015e0271014580a84052a09d3005180224010e0cb5058882034160a1095054c82bac10120ae50580820dc10760bbc8033c1a8c119608d307678097c12a611a700ab80f3412c600f7048581a5c138208eb04768412c089a016101b280d741762) (ReplayFast.packedGroup 1 0xa3c122c1b9d014188d38258c0d4608cb08e8815f41bda00d301ed804dc18720a3f0353804a6006211fc8051c232c11a60ecf04858244c0d36))))
def a15 : List (Nat × Nat) := [(4,0x1e00e006a030415209904501c40c2028), (13,0x15c08f043021009e00f), (23,0x3e41e00e006a030415209904401c40c2028), (51,0xfd07c03c01d20e006a03041680a9050026411608803881840b0055), (61,0x1fa0f007203801a80c804e824010c08402a8140098049), (62,0xa603300d805c02a814009a005), (69,0xf907602c01520a2050026411808804201c40c2051), (72,0xfe07003681ac0d0067831815e09e04701bc0bc04e), (81,0x1fa0f807803041700af054829c14008b04001d00e206902c014006a030), (88,0x33817e0a7047822810c084), (94,0xa603300d806102a814009a005), (125,0x3e41820a9053828814009d04c823011408804302100f8010), (143,0xa603300e206102a814009a005), (148,0xb404001d00aa04101f00f006e0350180090040019), (153,0x1fc0f007303801b40d6068033c19a0c906302b813c08e038818409c02f), (157,0x7c03241600a004401e0098010), (160,0x1fe0fd06082e01680b0053828013209404582201000740308154060024), (163,0x6b83241700b70500264128088), (258,0x1fa0f907603a41cc0e406e030417e0ae051028013a099044021c0f8018), (266,0x1f60ec07503701b40cd062030816608c04501ec098033)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x737072f838a40d920b21042a800e403fe07fd00a68097c226601f106f682004040604db026f828a401020c2d010781d5c002a07c900d9805ec01ea10c703c24005612c60771036381c440f460737072f838a40d920b21042a800e40ffa014d012f807c41bda080105d1821f4128e0949041580ff41cae005903c280cf407b2017b01e7809f41a5200650692802e413be0b3901468005401fb046506c1401661002077103fe8097c0d8e071103d181cdc1cbe0e29036482c8400720855072b802bc1f5a0b85014680a4c10ea089304468276c01120059007e80054194a046503eb82fc4175d0059840081ff404e2025f07d681b1c0e2207a3039b8397c1c5206c90590820ac00720855072b81e840e6a10c7059c82d3c03620d2502b181fb423e601d3002c82fcc045a0159811583892002b087d041581ff401fa08170012800a400ca001502b181f5c0fda045b05f880562041f06c7038881e8c0e6e0e5f071481b241642082b03b882154007207fd04b18053404be01f1065981e14015e0fad05c280a6c10ea020f07c981f22041f077103fe8097c12c6014d036381c440f460737072f838a40d920b21001c8215403e20cb303c2802bc170a088d044980ff407be0ded072b808bc1cae0947011b83aac1002077103fe8097c0d8e071103d181cdc1cbe0e29036482c840072085504b182774015e0b8504358223c07fa03df01e88083a046f04650646408be0ffa025f07d680b7c10020271038881cd40f4606c9039b80eac075a0a3503f6847cc03a60159002c82ecc03620fef03eb8243c08220223826183142041f07110364832bc0ffa025f07d680a341002027104a18251c129206c703d181cdc1cbe0e290590820ac00720855072b8088c218e0b3900d98349404fa0563069481fb411be01d301074088e1002082b03fe803d401fa0817050e800a40fae031b00eb8083e07620d2b05f9402060d8e071103d181cdc1cbe0e29036482c841056077103fe8097c079a095300a6800e410aa0e5703d081cd406ee08e501be80e1411d2075703c2821f4015e0fad05c280a7c0522029304318223c1126088d04ed80ff41bda008900658200421b6008300408274403e6001d0424808b4045601b1059c803e601f20e248101c002403fe07fd0899800ec22620771012f80f3412a6000d08f381ffc12c6014d036381c440f460737072f838a40d9200670590800e410aa0e5708e7828a40f720ac900768051c0de2114f03ab8080c185a094904a3824f406520327027380c3c11c608df065180c4c1306099702ab81f5c08e2020f03c280f1c19a6095501dc80f7407b60caf04008334403ae022f05bd82fcc04de07ed023f825ec1a6e04748107c1d5c0ee207fd012f8431c015e0fad075d82e140522080104358338a040706f103fe80df411c20785084e8431c036607c880ffc00240d8e071103d181cdc1cbe0e2903648019c16420e5705148479c0ffe113103b8800340076095301e6832a403fe0d1d053b80e4c14ce078500c4823a41292093d03ab802ac040e020308b781ee2040f071103d181b240e6e0ce103784080e0d8e071103d181cdc1cbe0e29036482c8401da095301e681dc40ffe0581051f832a400720855072b8258c10560007059e82d0c166a0cc30861833d41e960bb90013407fe23ce000903ff816040076113103b881b1c0e2207a3039b8397c1c5206c9003382c8400720855072b80034239e096305148254c079a04e1027181ee401da0147037880474185a0c690472802fc213a09c10803814cc06cd011d82c0828fc12c60a53065482524128e0329019380c3c11be0ca302388062c0a06053301af80d9c016a0d7f0561804740225018b82c08258c030f0c91025483802028f082b00038362200cf11e7000481ffc12c6071103d181cdc1cbe0e290364828a4226207710363800340076095301e6823241276010106168266c00ce07fd00ce82e1c2266014d00a381bc411e60329065181f5c203e0da901fe84744016e080101428075c053e01f300dc806cc0f920d9504d38139c12a2099107ec4051e079a095303ff8258c029a07fd089982e1c033a099b038881e8c0e6e0e5f071481b240d8e080f0631824ec11920a2900a38011c0eae007301c4830540e2207a3039b8397c1c5206c903638203c18c607570007821f412c6014d03fe82e1c033a0ba300bd81f24134e08fb04a88217c01060291067680a140fda00b905d2405ee0ffa01b300ac81fb4174a0065005c82f4a02b3019d06768055e03a60b648023c1ff412c60737038881b240f460a2904a980f3406ea037b075581e14100209dd0057809c4171a0ba700208011c19b60d2880a3c1ff42266099b027382b24131e099100a34053621ba07fc80a3c1b240d8e071103d181cdc1cbe0e2903dc833a40ffa019d04078318c127607ff04b18254c028e0757043e8003c00e6014d04a8823cc11f60a3280a6c1d5c10fa07ff04b181b240e6e0953042f82e04225a0d1901fe82004111e00b700348335c1f2200da80a3c1ee40ffa096304a980dd406f60eab03c28200413ba00af07d6809c405320b8d00a0c20940229006784cd81c440f460737072f838a40d9206c704078318c127608c903ff8258c1452095301e68160419520a5302708138c09ba07b908fc800bc021e07c90033808fc0de1006783dc8066c12c6071103d181cdc1cbe0e29036381b2419d20c39044083a14035a000f07a583aac0ead002f839b80f7c07b2111903ab40026001a003b08f38254c079a113100048232c11a606a303688473c12c600f70017838c40612030b01868441421ae03bb0442801a4148203fd06f6839641cb606d5012f83e3c0d6a09a7074e80e2c00ce069f05d18088c188a0f4f06eb8003c1f3d00678477823b407ae06a707b580c8c1f59002f81e68254c001a11e7000481b4412c600f70898800ec1196090b034b81a8c138211cf04698469c110a0157001783b3c04be0067053b80e4c050e085902ca8028c0d3e0141036a8176c0d4e0381025c8051c0d81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb3902ad8433405150015801d844c40012077100ff81ff404be03cd04a98003423ce07ff04b1805340d8e071103d181cdc1cbe0e2903648019c16420039042a8473c145211330101807c41bda0801000a81bc417820d9503eb81f2403ae01b3007a844fc03e5001580048003412a611e703ff8258c079a113103b8800ec00ce11cf036381c440f46) (ReplayFast.packedGroup 1 0x761166022b0424806c4003a0e25045882ce200b306c7038881e8c0e6e0e5f071481b241642082b03fe81ffc12c600ed08c48001c0372))))
def a16 : List (Nat × Nat) := [(4,0xf007003501820a904c81c40c2028), (10,0x1e00e907003501820a904c81840a0028), (14,0x2f208403f81c80de06903081740aa04201d00bc04802201080700280110078030014005), (23,0xf0073030417e0a704f82180e0007), (35,0x7e83e01e00c906082bc1520a70500264100074038016006a007), (44,0xf807803b01cc0e406a030410808003e01d00e006102c015409203801b8090028011), (51,0x1e00e006a030415209904281840a0028), (64,0x7c03c01cc0e006483041780b4054829c14009904201c00d006102c01540a0011), (124,0x7203501980b4055022810807402200f0070014005), (126,0x2200cd06482c014009104602200a00300100044018008), (142,0x15501fa0f907803a41c00c806103041700b405802941440a004c824812208a044021c0f806802c014009204401a809002000a), (160,0x14806401a00b0050024805c010007), (163,0x19006802c01400920440120050022005), (166,0x3e01e00e006082f01700b005002040e0061), (171,0x17907002000fe06102e01600ae050), (172,0x7f03901bc0cc06402d010807402f011007803800a), (195,0x10007e83e41e80ec066830417e0bc04f024811407c), (197,0x3f41f20f407603341820bf04f024811407c), (255,0x1f20f007003501820a904c81840a0028), (259,0xf007402e01520a004401c0050010), (273,0x7f03b81c00da06b033c19a0c604f02380bc04e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x108a80a7c0f3412a607f503fb841242262076f012f81ccc0e1e06c503cf828a4089a01f102b1837b40fd607fb0676838dc05420755062280ddc1a0e022101128250c0a9a07d480a4c0f3412a607f504b181fdc2092113103b78097c0e1e079f03ce81cc40e660b030687838a40d8a0a2903618203c1192093b00808318c072e104b026d803d4029206ef05e08365411e607d503e380ca4003208c106d4845b407f9014983fa8412c079a095303fb841240ede025f039981c3c0d8a079f0514822140292048b03f58053c09f2116d0198823041ae207c680a7c1fd4110a104b049d8254c0fee10490362837b40ff60ced071b80a840eaa0d7706b981f1c10f608fb00af405260ede11b103fb8097c0fea044d0217813e406be00af008ec0ff4077a0782807ac1c3c0f3e079d039881ccc16060d0f071481b140d86080f0631823240fee025f04b1828a412a603cd00d48069c032a10a701ae81fac06720347019682e94085a07830837801d4015e0eab03fd826cc04e209dd05c54032e0e66070f036281e7c1452095301e6832a409c204910080829dc072608d90472824f406be064d08b84005623ce000903fc8258c0e66070f036281e7c145207f5089881dbc001a003b04a980f340f6e0015037783384209600f503fb82b24019608d906d08453c0eaa087f008e82524128e093d01c682a2c065204e7046f8328c1306099702ab811c42092076f036181c3c0f3e079d039881ccc16060d0f071481b1416420039042a81edc0fee01a3012f81fe412c607f500f8810bc02c20ded00578243c121a04a903c18157c078e055301dc8050e0cda0214808ec00240d8a079f039981c3c019608d903db800ec01ea07f700d181fd4001a0a29000a80f340dde0ce108258479c0ff20963089881dbc12a6039706348266c141e109d005f8139c0f8e016104c880bf41fc900cb800481edc007600f503fb8068c0fea06c503cf81ccc001a070f051480054079a06ef06708412c1592079d039882c0c1a1e0e2908f381fe412c6113103b781b0c12a6080f0464824ec11e60c6301cb80ca413360ca3027381f54131e00190065836a4110603fc807ac00240fea06c503cf81ccc001a070f051480054079a06ef06708412c0f6e079d039882c0c1a1e0e2908f381fe412c6113103b781b0c0076095305298136409ba00f508e78236416420855001c803b4023a0397063480ca4017e083304e08362402430d7f009b403d6079a095304b18294c1452093b08fc808fa002b000903db81c3c0f3e079d039881ccc16060d0f07148479c0ff209630362828a40fea113103b781b0c001a003b04a980f34110a0ce9000a8040414ee0393053382364164200c9074180624070a0949042c824f40eaa00390076820ac04220b3b059e82ccc0fee05810654828fc01560cc301348009c177207fb07a58228a002b000903fa822140f6e070f03cf81e740e62073305818343c1c5211e703fc8258c0d8a0a29089881dbc0d86000d001d8254c079a104b0064824ec072e099b000a81fdc159204e700d18263c0197104902784005600120733038781b140f3e0a2904a980f340076000d0361844c40ede079d039882c0c1a1e0e2903db81fd4209600c9049d80e5c133604dd000a40326239e009b85908024610aa0089801c8016601da0146800ac479c001207f9000680f3412a609630529832a40d8a06c3038781e7c0f3a0731039982c0c1a1e0e2903db833a4145207f5001d8203c1192093b08fc8318c072e001500168043c0f8e0e7507a583aac2322106e8016c1ccc07be03d9088c81d52002b070f03cf81e740e62073305818343c1c5206c503618203c18c6093b046481fe412a60ca902c081fd4110a0963051480f340926019300d281fac1c0a0a750087841bc0f8e0eab0817823041e960b7d011c8339c049a04a1055340026001a003b08f38254c079a1131000481cdc0d9206c703d18397c0e22077103ff828a41c520963000a801640ffa014d00ce8097c003a008100a78052402b6002d03e4832c402020d1d053b80e4c14ce07ed072b82c840f0a03850474821640eae0275001c820ac015e0433043e80a2c080a0291014982ce41986001f04318223c024200828040c1bc408d20c9f0193827b41cae006784a3831a2005b09530006800240e6e0711036481e8c14520015000e8137c00b207fd0899800ec22620771012f80674079a11e703ff8258c029a0e5f071481b1c029e014300a48056c005a07d703e48019c1cae0b210208821540072082b00f880ff41bda08010040830b41ef20947004481d5c1746009103c280cf4079e051d013e810141a520d25005c82ce413bd009183ab821f4028607d7020883de40ee20039042a800b40ffa025f00ce81c440d9200af07d680324170a029101498243410c609db01398026c1dc600828044c1f5c08220737038881b240f460a2907bc8254c12c603cd06f68200407fa014d03fe832cc07c6017d018c81e14121e0a35013881fb403a6009105f9402060ffe09a7026f81ff422660771012f806740d92073701c680ddc0eae087d00f782434095208fd01cc4019e0f9209a7089881dc40ffa025f00ce80f3412a6096300a681cdc0e2206c903d1828a4127608fb0201834c4185a095105f882dd4225a07ed08e88400c1001001d875081ee4003a06f0802cc1cdc0e2206c903d1828a412a603cd07df81bc4040e04e103dc800761fda0151066c4005623ce000903ff8258c0e2207a3039b8397c1c5206c90514844c40ee206c70006800ec12a603cd00338473c1cae0b21042a800e403fe07fd00a68097c002a0d1d053b80e4c14ce020703c28062411ca0385047482524127a07570057801640f720081000e809c4100211d102be837b407a603e502ad830e4195e10c8800ec1d5c10fa077103fe81e14015e06c7038881e8c0e6e0e5f071481b241642082b012f805340072085503d081cd40516029f014880a4c198609db04318223c1126088d004480ff41bda00cb04008436c16f2008300f98007413a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ef050881f52002b0009038781e7c0f3a0731039982c0c1a1e0e2908f381fe412c606c5051481fd42262076f0361800340076095301e680054019607f7012f84124029211cf046c82c8410aa003900a78412c14f60abf053383a0c03120949049e81d5410fe05db03fd847440afa03d301f28156c147e0caf06a881f1c025a015b8460805461062) (ReplayFast.packedGroup 0 0xa7c31dc0293021d010c82d4a027f079f038781b140e6607b7086f804fc02aa))))
def a17 : List (Nat × Nat) := [(4,0x7803801a80c105482640c2028), (10,0x7803801a80c105482640a0028), (14,0x7803201600a004401c00c2051), (22,0xe6070030417e0a704f82180c0007), (44,0x19006802c01540a00490120050022005), (51,0x2e01600a9047823410e028), (64,0x3c01920b805802a41400880380144050010), (68,0x19006802c01540a004901a8090022005), (72,0xc803401600aa05002480d4022005), (77,0x2aa032011408403401600aa05002480d402200a), (100,0xaa80e006a03201820a9050026411408403401540a004901a80a002200a), (101,0x7e83e41c00d406483041520a004c81800aa028), (122,0xfd07c03981c00c906082a414e0a004c82140e206803001640aa035), (142,0x3801820bc05c02c014e0a004b8180080036), (144,0x55405f82e014e0a004c82501140880420124014009), (159,0x7003201600a004401c40c0051), (161,0xfb07603a81b80da06683101840b304602280f6033), (164,0xa281fc0e40710378190084022), (167,0x14507c03c010007f03c81d00e407103601a00c805802100e0060022), (168,0xa6037419806c02a814009a005), (173,0xa6037419807102a814009a005)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96104af805bc192e015d0434821f40eae037501f081e1410020d51017280ae421fd016f83dc8066c0d8e037107618397c1c520ce900a580bdc0ca2065f033b834a40c7e0f6303eb834fc08ba0ed9049180ce41252033703f683d840f0a0389064781a0c09e602d907f18200202bb07ff03dc8066c0d8e03cd01b88123c1d860e5f0714833a40296058704a98325c005e0923008d80b9402a7080106e880f8420dd014b83dc83c1c0f91011b824c8046c028b0d3f08154046e0f72019b03ff81f5c0022010506d4804541a3e011b015e800a4027b087706274044e119606c701e680dc4091e0ec304688397c1c5207b906748203c18c6019b04648161c12a60aa101ff830e411020651031a8197c1b160d2906f080cb40c7e03bd03e483d8c071207d701e8840bc074603a5007fc34fc1bcd000d81e68254c000a018f049d80e5c020204d9026e801cc226204e300048203c11960371024783b0c001a011300da803fc0d420c89036e81d941c520fcb00cd8318c0ece00e70823834bc22260c4c8089c44c4000a03cd04a98063c0202093b01cb8136409ba007300068138c001208d104648232c06e2048f076181ea41f9a0eb1037a8066c1f9608f3064f80ca40f9a0f7502318039c1a2207db069780cb400320105009e8477c039100ff81e68123c06e211b104a98063c1276039700808136409ba00730271823240b0e11310131835ec003e02bf08e9821b41106087f05508325c22d6094b07e58327c06520463049780e8c177e00ef87e381d3200e708d104648232c06e2048f07618161c12c60daf01ff819440d1a065f06c580d7c065a092b01de80e2407a2102f0020c270c1a99000d84428138c09b204dd000482344101e08cb01e680dc4091e0ec302c3800340eea06a1064481d94036a0c4d045f80bcc1c52019b012580b0418c60ce906d28044c022a0c8f03b3803bc020a010905af81db411f60d1103b480cb408ba04d7024c8010410f2095f01598248c02de0339056d401060b0e037104a980f3415420c39031a842aa001b088502718136409ba0009046882324119603cd01b88123c1d86058704a98003412c2001f03d483ac40082030101758325c100e0dd101f0831cc20dd004182718136409ba000904428007c0f7a019b03d483ac40006000d04af825841296094d04648232c079a0371024783b0c12a60e7503e6801cc0082065b033180d7c0c86092b07b18248c01070ed903ed401ce0f9a07bd000180dc4091e0ec302c380fe418e20651031a84104022a0c8f008281fc40fb60a7500634010609c60885000f81ef4033607a907588000c1cea07cd026e8136411a208c904658123c0b0e03cd00208150c04d2050704d58020c0eb6007301b780e240fb603d90063c117418f1008383de8066c0006037101ba80dec07c20bff03c48201c0932033b02598135c08ba07db055a83d8c068e04888020c1f340f7a019b03d483ac4000604d9027182344119208cb02478161c06e203cd01df81e2400ea038901f082ffc100e0499019d812cc0a1604d7062f81174087a07db022483d8c00820c48800fc41841899000d84a980f340b0e0371051f82214127608c90247803dc154203ff061c819440cbe00d306c580d7c11b603bd01c480e6c12a2087b011c80924058200db06bd802ac0f110009846882324101e08cb01e680dc4091e0ec302c38254c0fc606bb03b581ecc001206eb07e5823cc193e032907ba8118c1a2207d108db80cb407fe03f904b18220c06020651034481854213e035f0127818fc125210a90190838a406ea03a9063180d2423c2010508ef400260f6606bb03f1824ec11a208c9046580f3406e2048f07618161c12a6000904b1836bc14a611f9007b830e40d1a063508fb842a4021e0e29085881f0a001307e304428254c079a058701b8828fc11a208c904078232c091e07e70626822fc05e6024701248092c0582000900068007c0076025b06d8400ee0fce0c6d015980734037601bd08ce4007e12c2095301e68161c06e20a3f024783b0c003e0069032880fb406be063f01e181dfc232e01ed063381fa4147a0bb50494813ac19dd001f83d981aec192e11f701df842a40efe119708ca838a406f603e303f48318c19d2027f008a80056104a11da8006c1f9c12a603cd02c380dc4147e07b302478065c03560e8900f38078c0fbe035f015983814068e026503bf8465c23ae054301bd81fa40a2e01ed064b80f8c23b5000984a980f340b0e0371051f8123c154203ff061c82b342326035f01de81dfa000b095301e6844c423ce003b0006800240e6606c3039881e740d8a070f03cf81dbc0fea0b0303fc828a41a1e0963071480054027e00cb03fb8097c209200ff08e78236416420855001c80584110a015300a2805741056014b000281f5416ee07c7053b8299c082207eb074180e140eaa0433013a802bc080a028b014880a4c053a0b3906a8805d402f2001f04318224c111a04ab044d8072c010600c7071340586027e06ef0867811a400ce0a8a8002c254c12c603cd089881dbc0fea07f7082481b0c0e1e079f03ce81cc40e660b030687838a40d8a0b21042a8097c0072104b00f8837b40ff603fd046c828a4027e088500a2805741056014b03ea81f1c0822016101cb83de41286017b03aa80c7c0f0603cf028e809f4080a0ba1005c8277c000a0b3880bdc1dbc0fee01f103fa832cc06320783005783eb4063e0b85015080ec410ea0d9c80b0c1dbc0d86070f03cf81e740e62073305818343c1c5206c505908215411b207f703fa83a0c06ee031f03aa403fe0076000d00048479c0ff2095303fa81ccc0e1e06c503cf828a4002a013f006580f342262093b008080e5c01fe015583778053e08d20c9e807fc1dbc0fea0953039981c3c0d8a079f0514804fc209604db007a824ec101e03cd04b181fdc2092025f03ce81cc4110a015300a280574029607d503e38269c11f6040306b88111c09560951069880cc41c6a112d045780ff423a200b700f881fec1fc20871042b8053c01fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x981e68001406e2048f07618254c031e113104658203c11a2093b008080e5c09c604d9026e8002400e6000d03638397c0ee207ff03dc838a42362026300cd8318c022606f107e581f2401ce0ab900aec060c1a5d011384078232c0d8e03cd01b88123c1d8608d1072f838a418c607ff00da81dc404c611b104a98161c147e08c90089825341296) (ReplayFast.packedGroup 1 0x17983d583a040336019f07378239403d20ef50799405be079a0371024783b0c0d7a076b07268239406be03670328800cc022703330006c25841541))))
def a18 : List (Nat × Nat) := [(2,0x3c01c00d406082a4132028), (4,0x7c83c01a80c806082a413208804281840a0028), (6,0x3e41c20c1054828013a040), (10,0x13605b01d808e03e01b80d404c007), (15,0x1f80f003e81c40d006102a814006a030), (29,0x5f02900fc07083501900c105e821410007403601a00c205802a0140078011), (32,0x4001fa0f907303901c20db06102f01740a204f024811407c), (57,0x1fa0f907303901c20c105c02c014e0a204c822010a061), (65,0xfc07603841b60cd04601f009c04c), (99,0x3b01c20cf06682e813c09c049023011404c), (119,0x14c06602b80fa055028012405c00c), (127,0x3b81c20db067833417409c049023811404e), (137,0x7c83841a80c105a02a41400950490210080014), (141,0x10007e03c01c20db06c03341900bf05d02c014e0a004e024811408804302000e006803081540a00350180044010007), (158,0xbe03f010007d030815406a00d), (162,0x4001c20dc06c033c19a0ba050027012408a), (165,0x1e00cc06401f40e006802c0154022008), (167,0x6482c014009104402140a2010), (169,0x3c01cc0e1061030417e0a9053828813c09c04c824811408603f01c0080007), (170,0xe006482c014008804281800a2010), (174,0xaa83200d00580280124088007), (176,0x7002e01600a9050022010e0710300144050010), (183,0x7c83841a80c105a02a414e09904402100c2054), (188,0x3f01e00e106c03201700a7051026412408a04201f00e206803081540a004902100c0028011)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88506bd82254057600b9026780fdc187203ff01148067e01a600b7805b8036a017308950131806d42362035f077a8309400ca00b902d140676091a088501b88065412c6058306d7803dc187203ff0328818d401a60c2b00cb8058c0d46035480cbc1b2c0e7207a503d382b7c0f760d3b0799820341a1e0e29036682c8202c7025f00b140656110a0195035181bfc0d420c8908aa81d940ee6077507148204405f20a9d081c8318a032b0885000f83a041ece0803001c80f5202fb088501b881cac0f2a06bb035e81dac0f660e4d03f28204405f20e890108802bc0fce096302c1836bc187203ff051f818d4016e00d3085d8036c04920297006e8311404720c530642822d41de500af83f28084406e208bf012d82a740076116d0150802bc0172077f06e882e840fd20113872883d72001b000901e68254c031e000501b8844c4119a08cb0407823441276010101cb8266c001a06c7072f81dc40fc607b903fe838a4091a0213063182b2409ce097f04c78264c1322017d03ff80bc4022606f107e581f241562011b807383c9c189d011383fe81ffc05e2080f046581b1c119a08d1072f838a418c607e3012f812340f72093b046480dc412a603cd06748052c11f60d11019680cc41e1a0da700778044c00d20635005b83ddc1559011383ff8052c036a07b9000c8257c192e002f04918046c1db210ff03eb80af402130105008a403be09a204cd02234006622ca0a588006c254c079a093b01cb80404133608d104078232c119a000900c78001406e21131082582b2409ce097f04c78264c1322017d000681dd40ed606a1064481d940ee601b50246838a404b20c63000c81b741f9608f303b38344401ce03310875834ba0033080f046581a84119a0c8907148318c091a02f303b981d94110a0fbb067483a5c1eca024b07b88323c022a075f03b381db4020a01090769823ec1b4e034305af81202001b03cd04a98001406e2000900808412c1592093b01cb8266c09ce097f04c78264402fa099304688232c119a018f0898800340226048d000c8220c0602001f037a8200c11e61163027c4006612a603cd049d80e5c119208cb01b8803bc0f520eb1037a823cc193e03290231813440fb60c97000c836a201df010108258254c079a093b01cb82344119608cd00c780dc42262026306bd8007c057e086d043f8065412960d1101988474c22d60fcb064f80ca409a20c9701d1803bc0e950195813180dc407ee0a5902678134423620c9f00c1c474c15890113846481bac0fca07e704798327c065202f90744822fc04b604630268845b4236e0c968006c0f3412a6000501b8800240202104b0564824ec072e099b0273825fc131e099100be8044c0019017d84658233412c6058306d781a34187e0a7901ff815740d1609590252830040aa501138246822140202095301e6824ec072e099b08258139c1326098f046480dc42262001f07b481ef410060003017c8097c089a0f7103e6823ec1b4e035f08d8810bc015e078905cb80e04042e000f800781d6a001b088500808254c079a093b01cb8266c0012104b027382644131e08c9046582334000a037103f280be41d12000d005b800ec0fce096303f38160c07fe055d08fb80216094a0e00801dc22fc2269000d800481f941d1202f90442804042096095301e6824ec072e080f000280dc41b5e07e7045f82a74112a025b055b8090c049602c1001d831b4015e0c9303bf806f4172e038108cd40026079a095300c78001406e21131024783b0c00120085036481b1c0f460e5f03b881f8c0f720e570714846c40336081106318215401da000d04728237c14ee0c2d02718251c028e00e5819481bc2001b048f01b880f341a520367032880034171d0085800480014091e03cd04a98063c06e2113100728021414ee039704a482514128e094305508194406be011308aa8303c0db9011384a980dc4079a048f05508194406be00fb06c583b0c0c76033304938220c0b0e03ff026e8136409c601130346815740ac20503027e8065c06e20aa103458254c079a0587051f8123c0ca2035f007d8362c1d86063b01998249c121a090f08d3823641cfa0b6b00ca8148403360fcb0055806cc02df00e705dd4044e003e06f5060783a0201f711a707268303c0dd5008584a98001406e211a701e68123c1d86113100b7802140d420c8908aa81b741c52081104728238418c60367005f81392010b11310002805bc091e058701e68254c031e0371007d805f4010900fb80b78254c06e211a701e68123c1d860daf0346819441b16035f04e082394158200fa8042c0f3402de048f01b8846c41d860587004282a84192e096104e080d9c11ca03bd0740839ec04c611d306bd4021606e2088303288007c010a035e8072c0024079a000501b88123c1d86095300c7844c401ca0a7701cb8138c09b204dd04a48251412860859007b82a840ca20d8b031d80ccc1216011300c181a84191201db07494060e0ca20d8b04938242c121a090f031d80dc4091e035f02c380ffc01a60c39007b822141d860a3f00c181a340aba05610281813f40d1611fd00ca8065e11ae08df010282d9c0cce03b080cac23641cf6098908c88154a03070885000f8067a0227065106c580dc4091e0ec3031d80ccc124e090b02c380ffc01a60c39007b822140ed60e4d051f82a4c0efe00ab08fe8036c0d0a024907dd815740fcd00e5800480f34000a0371024783b0c2262016f007281a8c0d420c8908aa838a4102208e5063180d7c06ce118103288044a01cb113100028002402de088501e680dc4091e0ec302c38254c031e0a3f00c18258c1b5e00f701ff830e40ca20689032f8034c1b16035f04e0818fc11ca092b01de80d24121604a5046c839ec0cfa096b04b3802ac1b6a02490072802840d0e054102438138c098e0d9b073f4060e079a113100028002402de048f01b8846c41d86058704a98063c02f2017d882580e4c128a093d055081a240a7e05410134805ee1352050680bcc2214003e07a903de81b4402f1) (ReplayFast.packedGroup 3 0x1ab81cb839c4128a03f7052c8133c09a20c1f0562406a62356115c80cec1bcc0f760fcb07ea405f612a6000501b8802e4234e000d000480f342262076b03d9839340dd607e507e58453c05f20e89010881f0c0ea208c1043f802bc0fce096302c1836bc0ca2116d0130805f4072e094904a38157409960a8a80bec239411c2035f0264832520173000d000480f3412a6018f000280dc42262088500be8067420960595053b80e4c11aa08d3046b82394128a0859007b8068c0172058306d7830e407fe0a3f0328818d401a6036502d1818ec0422025f00d3c47f41e0100b980d18165411ca0377046b8234c11aa00b9008b4068e0eca021103b9402e6117e03cd04a980dc401ee))
def a19 : List (Nat × Nat) := [(4,0x3e41e00d4064030415209904401840a0028), (6,0x3c01a80c806082a413208804281840a0028), (7,0x1f80ae03e004401e007), (12,0x7603a81c20c105e02e01600a70520230114040), (29,0x7c03c010007d03c81c40d005802800e006a030), (66,0x8003f41e80ec070837417e0bc04f024811407c), (87,0xf807803841a80c104c822010e08003e81c40b0054028012406a030), (91,0x14004001e408203e01e00d4060020), (92,0x7803501900c105482641100710308140050011), (114,0x7802c014008e04602200e0010), (119,0x8083b01c20cd06202300c204c), (125,0xd4058028012e08c04402100a8010), (132,0x14806401a00b00500278124010007), (137,0xbc03e01c20d904c82000fe07903a01a00a8049), (141,0x1f80c804001f40d806803081600aa050026812406a007), (177,0xf807802000f207103401600aa05002080f806a020), (183,0x1a80cc05a01d00b805802a814009a04901e00e006a014), (188,0x3f01e00e106c03201700a7051026412408403881a00c205502800d4028011), (189,0x3f01ee0f50720350168074), (190,0x7803501900c1054826411007103081500a0028), (193,0xbe83c01820bf05a02400fa07403881a00c205001a80b8028010), (202,0x7e03e01e00c805a02100e206803081540a0011), (203,0x1f00c8051024812008403c01a00b005502800c0040011), (206,0x14c07c03841a80c8054828011007d03c014002000c), (207,0x2800c105f82000f204101e00d4060020), (209,0x1f00c805a01c40d2034), (211,0x6402d01520a704202000e804802080f80780350180090040014), (212,0xa603201600a9053828011008403601700aa05001b00b802000c), (213,0x7c03c01c20c806082e01600a905302881400990490228110079038818408003601700a0030010)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df00088041401ab0dc1062240176119608850761822fc04c60a9d012580b04056601c500df8349c09aa09330491812cc12ea00230224838240d6607af03e081f141c5201930081833a402290023846483b0c11ba0c4901b38013c1b650013826c8138c11a208c9046582214079a048f01b883b0c0b0e0afd03ca81dac0fce0af3045f82c1c002602ef054e8091c0492024b01608324c004606370029819fc12c2095f0015c035409a9002383d981aec0b0e0aa1064b8258412be11f708548248c1c52049d06748330409aa07d1025980086136e07de8009c254c079a058701b8828fc0fce07b3035d8136409c608d104648232c110a048f07618004c05ea0a9d01238092400a6094b04b08257c024a061d03118362c193a0331030c805140f86002b002e8008c00420f15071482c7c168a010503e8806061a7e017d82318134a0057082f012081aec119208cb072583c541c520b1f0674800ac02eb0d8300088118c0fa1014585138119c024f092d06ee4049612be096104428138c0fce095301e68161c06e20a3f000980bd4153a02c10126809040f2a0afd057982c1c117e07b3035d8123c1d8600d502698289c09aa07c302378071c105e01270159812b408820a5f048b825cc0a8610a9071482c7c19d21031075e800a40ea20063040f80dd42012035f01a4803760a160c5e806ac221405ea0a9d016e80924079a0371076181aec163a0e2b0395829bc1a7e07e903e88088403be00dd006a8015c00ba0063016882c9406be02a304968356a01bb088500f681dfc06ea0381075681d4200a703cd024780dc41d8608cb035d82c741c560795046882bf415e60b0704a98161c147e072b046480ffc159a00d308fb8362c06be032d01de842a40efe11970714802ac2326102f01bd82c7c00ae005d002482c94007f00a50012c021c1a41001383f38136406e203cd000980b8c0fd20dd108ca4004e0d7607b301e68123c06e20ec3026c8161c192e11f705508258421520e29067482c7c12be092304dc81f9c117e04e3044282a740482024b012780b04004a07c304178004c08c607d100828321c0022002b002983274077a077f003a801241689001383e1820bc091e058701b8826e40fce07b3026c80f34206a046f06a28131412e60971024e800a40ea202b3000980044104603a508048297c08a20c5f02a18142c0835002584dc8289c08ba04b5025b81f440fd201050008847720013000501b88254c079a1131000480c1c1c62030508828395c1ce6115500cd800941cb20e5b017c8065412c6058306d7830e407fe00d300b14009600120e31018380c141ce6019b072b80f34220a0885089884554061a0309000280dc412a6058702478009412c60daf0529803dc1872065103448391c007e069b04758244c121608f103568270406c6063f00348412c0a82053f04d480f04147a05010353843040daa0a2d0289807b419ee00dd005c836040d690069872b822141ce60e7507b984104094609a70719400fe079a000501b88123c12a600090012836bc0ca20e4703448161c220a0963061c8294c22620307018284554147e0e570442839cc061a03090718800fc209609cb02a0814fc145209a904b2825a400d2039504a48251c017207910460806cc01d700e706d5402e6094606770224401a6130a0daf03438034c12c600f7032f80efc1cf60389005583aac074603a5006d83b340a4a02d707c1832fc149d003f81e68001406e2048f04a980024004a0daf03288391c0d12058708828258c1872030701828395c01ee0a530346838c41ce6019b0442844c422aa030d0184839d41ee61041052e8128c134e011504ac800fc00d20935049c82794137a071b04a883b5411fa01450394401a606e2095301e6836bc0ce6068d04b18161c0aba048f03288391c060a0e310183828a41dfa0e7f04b581484020604c704a383c7c072a006582958121a007f0305018680c24060e093701c7828a40a82052101df815a410660e7b07668332c007300dd00f640096000a048f02c380c1c060a0e5701e684414110a113108aa839cc061a030907188254c1d0208bf01798007c04c60d7b082580844058202e1015c80adc057e09cb02a0814fc04760f3504d48141c12fa0981049e82654072a00250514823b41d3a0039003481a0c07da0f41067781a7a007308f104768161c1cae037101e68325c230e06a7085f80f8407c603a5036a809fc1b260525035c83e0c0063045d022a4009612a603cd08aa80dc40b0e0a3f0247822141c8e0651001880194230e002503808003610de0d508004c001406e2095301e6844c4031e00090006800fc0d9206c703d18397c0e22077103f181ee40ffa0e2902468097c16420855001c803b4017206f107e581f240366083100ba80604030a0fc7009281ffc10ea028306d7402e60fc606c7036481c440f46095300c78397c1c520b21001c8215404be07b908c480794036a00eb03ff818d41b5d003f800680024000a037104a980f340172003f0825806840b2a0a770557830440de5003f8004805f4091a0953000280dc4017211a7000680f34031e113100ce8258c1b5e00f7044181944185601b9001f81a841912115503b281b741c520fcb0590842d40ece08c100d9820c41b2e0d40801fc001406e2095301e6836bc0ca2088304b18160c07fe00f70346844c404be04f908b6800fc2362087b009b81324072e055d02b0824f41b4501b9836581ce40f4a07a7056f81bcc0f760d3b07e5820341fe207cb0687820c41d25019d8004805f4091a0953000280dc4017211a7000680f342262019d037f81a841912076503b981dd4235206dd071480be4036308bf00d5c21fc1f960239082381d9a033b000900be812340172000d000280dc4079a019d03de81bd41d020f67040183f2c229e0039007680be404be07cd03ad823040366087f0501406760012017d02468254c000a0371005c8469c001a03cd00c7844c4036a08bf01798007c04c60d7b04368220c10fe02c3015f8067422d20fad0615806a40355) (ReplayFast.packedGroup 2 0x88b003582a0c1d7a0851070e4066e0f9e0e090359806561ba203e10714841c2024b08c9046583b0c144e0a6f069f824cc0da60e3b03df81f7412460e290721826e409660975024c82c7c08ce002303f9800440892019306ef40176119608850761801740f520eb103de80454144e04d503e6823041b9a01c107734045614de0d3f040381f6c0442))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x19b00358448c0f7e06af00ca401ae105e08bf04428039c1556024d00c2804ac057e023d00bb82ae4056a08b7044c80594118a01a507068059c056202ad041a820e4107a) (ReplayFast.packedGroup 0 0x1ae095a0845048b825cc12de))))
def a20 : List (Nat × Nat) := [(4,0xf006a03201820a904c81840a0028), (6,0x9a02d00e803c01b80d402800d), (9,0x7e03e41e00e907083501900c105a02a414e0a204c822010a07103001500a0011), (16,0x5201ac0d406401e40d0054028013c092008), (17,0x3601ac0c505f82e014e0a004f0264110085), (18,0x6602d3836c14403701a80cc04401e), (21,0x19802000f007083701b00d406082e81520a70510280138099048022811007d03881a00c0054028010406a011), (24,0x7703841bc0cf066832811c04e), (28,0x8882000fe04101b80d4060020), (31,0xcc05a709b036c16c0a201f00e006e035013008803c016), (41,0x14009b03e41cc0e106a03041780a9053828813208804282000fa05402080d4060011), (46,0x2000fc07803b01c20d806402fc1740b80538280138099046022010a08003881a00c005502800f006a011), (50,0xf907a83a41bc0d806b834818c056), (52,0x1fa0f007083501940c8048023010c08404001a00b00500248080022008), (53,0x7e03c01cc0e106e83501980c8061030417e0a9053828814009c04c824812008a04302140fc07d03a01c40d006002e01540a004001e0050022004), (92,0x1fa0ec07083341940c406082300c2041), (106,0x3c019c08003881b80d005e028013c08c00e), (110,0x7c83dc1d40e906b83081520a2), (117,0x6602400d805c02a814009a0490180080022008), (138,0x7e03c01c20df05d027012408a04001f00e20680280124022007), (146,0x4001d80e106c03341900bf05d02e014e0a004e026411808804281f80d006002a8140060011), (147,0x8003841be0d806802e814009c04b8248114060), (162,0x8003841b00cd05d02801380970490244114060), (186,0x11007083501600a0048823011005402800c00400110078030010007), (190,0x8003841bc0d80678280122060), (192,0x4001c20d806782e814009c0490244114060), (205,0x1cc0e106603081820bf054829c14409e04e026412408a04301f8098040), (213,0x15501e00e106402d01520a0048822811008003e81c40d806802c01540a004901a00bc02000a), (216,0xaa80f007083201680a9050024411408804001f40e206802c01540a004901a00bc02000a)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x701af83e1c158d0093800280dc41542113100048000c0026088501e68123c1d86095300c78036c07260859049e8038c1216009303508322422aa076507148239416420ce901af803b410561181030e8018c1441009381e68254c0026037105508038c154a090b041f8036c1122048f07618161c236202630049805a411ca035f0566805de016a0c5a80b4c39f411b2021104c5805960a0e053e8049c0f34091e0371076180624117e0885054e80904048a0249012580b04012500e384488123c06e20ec3009c8038c022a008f84488123c06e20ec308d88098c1382008f005a8362a01b70371055082244117e0013044280f34091e0ec304a98138c09b20a9d0120809140492024b0160804e4107e090b05528024c0d420c8908aa81d941c5208e505908352c06bd009381b882a8411220a2f02c380f3412a603ff00698123c1d8611b1013182b340566035f00e2806fc11ca03bd04e383ae41cfa08d9073d83f4408ce07210354802ac07c2009306618036c1d9a005707be404e6091e0371076180124022b06a10644845541c5208e501b3813940d460b208024c123c06e20ec302c382b3413820d8a8009c2214079a048f01b883b0c0b0e0953035e81dac1c9a07e7047280e1406ee08bf01af80d9c0ea20033019982584124e0aa10565833040c3a0063050f81f42000703cd00028123c06e20ec304a98063c0b0e000908988232c119208d1049d80404072e04e3026c813740006096306d78294c002600d700988012405f602ed008a8126c17fe0c01008381d740da60e3b04e1838a4079e0f08808ac135419ce0c810499847ba00930963009880454009207648098c12941971004981e680dc4091e11b104a98161c147e0ec3046581abc163a0e2b03c6823441612072306d78258c14a600d70069824ec11920885008281ebc1b9a0e6d012380924164a0acd01af824ac077a112303bc838a4157a00ab058f80e241b6a004908178015c007d011581e680dc412a60daf04b18294c01ae093b04688232c091e0ec302c3847e4020a0115026a843dc19cd011581b880f3412a609630529836bc119208cb04428123c1d8604a7024d82ffc020e09c301e783cdc108d010781ec824ac0712064501af404160b0e0a2704998043a01af096304648232c091e037107618161c0caa066106c580d7c065a06410029c24ac077a034901c480f4400a6102e8009c0dc4079a095304b18294c1b5e093b0468823241196048f07618161c0d76076b03d9847dc23f210a9071482c7c19d20013008781f0c00e2035f030e8018c206a0e61024d80bb4180207e88038c47dc12c603bd03bf8465c009203d1081780d2400a709c304e44004e110a037104a980f3415960a9d01238092400a5000380808136409c6095301e6824ec072e08c9046582214000a048f01b883b0c031e05870004844c4002600030350832240eca07750714822fc163e0ce9003582a7405ea02e3064b81ddc07c203db063e401ae0eca024b01268340c020a010703b482d7c1a4e0a27055381d9a00071131000280024079a095300c7804041276039700098136409c608c9046582214091e037107618161c00d6007103d483ac40f7a000301768201c01ae096104af80fb414de0a27026a81f34038204ad04b982304025a091702bb81874193a0619051e4035e07fe119101f083e8c0f11000383de81ea41d6208c9046580f34091e037107618161c00060a27006b8258412be01148001c1ef40006088502478161c06e207cd0460837341cea012d0126806940c460c9d030c82a9c1ec6063307bd4035e0b0e03cd01b88254c07fe07a9075882344119208cb02478289c01ae010b819682a3201af0933008a802ee079e03d10837401c6079a03710247846c412a60587051f82324119608850761822fc04c602f5011c80904048a024901258093c058202dd051780acc18da01c500e1806fc1a4e09c7026a801c4129a094b04b08257c002200bb081a838240d6607c1030e8188c193a0619071482c7c19d20f62805dc119c017500118465829bc11a208c903c681efc0d5e0723058481ec405460b1d05898088403be0e2b057582c9415ca0b29059582b8c164e0ae9071482c44163e0b0b000882bcc02720af5008582bfc096607b4805dc234411960ec3005d83444089209750491824b406be00b500318002c152a0ac2805dc3124080e0f7e8049c000c1a0608230014c00a4186e086f006b8023a00e302f504a980f340b0e0371051f823241196048f076180ffc159a0cb9049980d7c077a004501e880f4c071204f50038819740156075d03a78024c009b022106104011611a208c904078232c124604b307ff80d240156004900268011416b6079900ca81afc1ef9006b84a980f34000a058701b8828fc2262000900c7804041276039700098138c11960885024783b0c15420c9704a68252c12c2095f002e801ac0f520eb103de8000c017607cd0460804b402ca01c1025682a9c1372013102318340c02cf010503ed405960f7a0cc1026a81f6c14de010504038340c0462012f8125808f2025b082f000180dc4206a01c10553804ae0262012b0092c42641a0500bb83de81ea41d6200030465822141d860a270092834fc046207db00088041403be007587908340a00d703cd000280dc40012058702478254c1276039700808138c2262018f0009828fc192e0aa104a68252c12c2095f002e846c409b208d104648203c1196088507618098c05de02e30092801ac02ce007503df83744013f03e107ef401d6037e082f0131822fc06e20587064b8123c236208850761844c401ce0aab0126804bc025a0185015f808f402ee0ab9015a822dc11320165046280694114a0c9d049580ef412460195026a825cc12de0e0d0158805a4055a083d04438222c11120a8304ed8214410ae00bb070e82d5c00ea0049045a8027a032b0a6f025981fca02cf0371055082584079a0587064b8254c0f9e0c7300cd401ae06e20aa104b080f340b0e0c97046882324101e08cb081a8071400d5) (ReplayFast.packedGroup 3 0x1e1d86095300c78161c0012113100098001c01b2094504b080e4c01b609c1026c80d9c11ca0e81017a80b8c192e0ecd01de8038e1bf61108806cc2214079a048f01b883b0c12a60aa10565803640eea07a903de81b440f560e8107378239410aa0a37030e80d7a000f113100028002400060013044280f34091e037107618254c031e000704a6821e4128a094b04b080e4c09c600db04e080d9c11ca0e810049c22fc153a02c100494036e1d8601148049c3b0c04c609c1015980d9c038a01bf047283ae40a420e7d046c836841fed000788988001400120003000980f34091e037107618254c031e058705508024c0eea07a903de81b440f560e8107f3828fc1cde08e50055803b41056))
def a21 : List (Nat × Nat) := [(1,0xf907803501900c105482641100850388140050011), (3,0x3f01f20f007083601a80c806082e01520a705002641100840388140050011), (8,0x29c0e106f83381900ba051027012408503e81ec0e205a0280120038011), (20,0x4d02200c105a02400e805002080f006a03000a004401c008), (34,0x4d01c20df05d02d81680a204f027012e09204281f40f607402080f006a01c), (36,0x2800f907083501820bc05c02d016009c04c822010808002a80f006a011), (38,0x5f81fc08003f81c40bc04f02080dc066027), (41,0x8003f41cc0e106c030417e0bc05c029c1440a004e025c12408a043018004c016), (53,0x17108003841b00c805a02800fa06c03401800aa05001a0044010007), (56,0x4001fa0e607083601a80c105f82e014e0a004e025c12408a04301800a8007), (58,0x6703200dc06802f01540a004f024811801c008), (71,0x9a03e41c20d406082e016809c04c822010807d02a810406a024), (73,0x1f80f007603a41b00d406402e01680a70510280138099046022010808003e81c40d005502800f006a030), (79,0x3fc1cc0c806082fc16c0a9053828810c048), (93,0x1cc0c206082fc1760a9053828813c09c049022810c007), (107,0x3f41f20e6070830417e0b8053828813208804281f40c0041), (109,0x6c03501700b4053828013809904402100aa034), (113,0x3fc1f20e606082e016c0a70500218108040), (130,0x3f41f20e6070836019a0c105f82c01480a004e02140f8060), (131,0x1cc0d806082fc1700ae053828814009f04c822010c041), (133,0x38419a0bc0500274132085), (146,0x148088032012006802a81400920300088030010007), (149,0xa6832012006802a81400920300088030010007), (150,0x1f20f007083301900c104c82400d806803001540a004d02480c0022007), (151,0xa483c00e206e03601a00a0030), (152,0x1fa0e105e0274132085), (156,0x2800f907083501820bc05c02d01600a704e02641100840400154078011), (178,0x8003f01f20f207403901b00d405c02d00f0074), (179,0x1f80ce03e012408e007), (180,0x2000fc07c83a01c80d806a03201700b4051024811408604201d00e2069), (187,0x14105a01d008203c01a8090032014), (202,0xe106f836c17409c04902280fc056)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xdaf04b18294c01a60003024783b0c031e05870004844c401da000b003180d7c06ce0035030e80ccc121a0907048581294124a0189081a80804134e064f07c04018e05da095304b18294c11ca03bd07668378c1d5611088005c44c4079a0953000280024031e00030003803b40066037106d78258c14a600d3024783b0c0b0e00b5048782434120e090b02528062409aa020104c48262c11ae000b01c982abc129202ab02b0815ac00af0553031c819e42069000b81e6800cc000a03710247844c412a6018f00018001c12c60daf005a8242c1d860a53006982434120e05870004803b4094a0189010081d8c23620a3f04c4844b40f1e0969046b81aa40e420813066081e4c09aa083f04428138c071a000b01de839ec22120a510524802ac1d5603490766811e404420c4501228091c0492024d0050802941eda0acd00f6809e404f6008702a18362c00ae050304928354412a2087104378215c134e0353007383e2a0017037101af80d9c0c3a006300d28002c124a0068805ac123c06e20ec302c38036c01b20a3f08d88270411ca013906c58372c1cfa0055806f802d4034a000b0027c013c00a900ed81b8836bc091e0ec308ec819541b16035f031e823940666090b02528249411b21035001ec269c0cf60f808019c001406e2095301e68001c1b5e096305298034c00060885024783b0c031e05870004844c40f2e06bd03d9800cc14ee039702718136412920859001e803b405da07e906f28344a01db079704b18123c0b0e0371007681294198204d506738344c0aba07d103f4827fc044201df02a780466138a0c448076c1af41c9a076b03cb8123c06e20ec3006c80cd423e2001302518362c1b9607c3030e83dba01b30ec30569400f60b0e037103b5828fc0d7a0e4d04b18294c1b5e048f0761845d405ea0a9d032a809141b16035f0549818f406660335019f81dfc121e04a506a88330409aa050303408150c0ace0569025f400ce0d7a0e4d03b581e5c06e2095301e6836bc12c60a5300698123c1d86058700c48239406be03670019819540666090d04838129404010007800180f3412a6018f00028123c0012037108988001c14ee0397027182524128a0947042c82a8401b2008f017a800f2011f0ec303ba81ea40f7a06d103d583a0423620e6f00768051c032601a504f581fc2007b00d904428123c06e20ec3045f82a74048a024901258094c0582008f035181a8419120765071482c8419d200ed0415845e4166601a5001e8362a011f0891024780dc41d86058708d88098c011e0acd06a880acc1216035f00e2806fc1a4e04d50290823641526033f01a081de40efa078100818064c03ba0119008ac05ac031900d982c380dc407fe0885024783b0c0d7a076b072681f9c147e08bf017a808e4048a024905668362c06be0a93019f80cd40efe07df00098243c124e032f0660813541aa207d100ee8096c14be04bf02b78150a002706bd035d81e5c23aa10e88003c000c079a0005024780dc4000d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xec308ba8476411220655054e81a04206a035f01228093c0cf60521046c82a4c067e04bf0755815bc0a8605030055835440d420c8903b281d0c0ed20e290674840b20157078103bc81df40e8a0069808180156044e0d568024c136406e203cd04a98258c14a60daf024783b0c0b0e0069002a8234c11ae0035019a8353c1c0211f1052e8140c094e049b05ff83004014a0d8b030e801240d420c8903b281ddc0ece07430714840ca0093048f02c380dc4147e11b100bb80122014b09c10272802860d420087864483a4a006b0ec301af80d9c006a0332802ac123c06e20ec302c3845541cfa0a3f08d88270401b2004906c58372c00a90069832a8362c0c7a03328005c00cc000a037104a980f34000e) (ReplayFast.packedGroup 2 0x55c294c00930daf024783b0c0b0e0049048782434120e083f048581294150a0cc1026a80cbc0156056102ae815ac09fa0057046b8358c16ce00b5030e840d40c9e044903258102a016b090704878258c14a6035f010280cfc11be03b10332812fa00af0371046c8262400ae02aa8055c161c06e2048f026a833041b5e096305298034c110a))))
def a22 : List (Nat × Nat) := [(3,0xfc07c83c01a80c806082a41320880388140050011), (5,0xf907803501900c1054829c1320880388140050011), (9,0xd405a028813c09c04a8248108054), (25,0xf907803501900c1054826411007102a0140050011), (26,0x3601a80b805a028013809904b0220108055), (30,0x7e838419a0c306082300fa041), (36,0xfd07c83c01d80e907303901c20d4064030417e0bc05c02d01600aa05482981440a004c823011008404001c40d006002a8140048011), (39,0x11804c825c0b00380100064028008), (42,0x14e06701c40bc050027811805e011), (43,0xfe07e83ec1f20f207803b01c20dc06d03201820ba0510278132092046022810c0840300140082011), (49,0xfd07c83601820b8054829c14009704202040e2041), (52,0x29c0ce03881780ae050027812405e011), (67,0x2d012408a04200d0014004), (71,0x7e03601900b805a028814009904402100f806802a8140048011), (80,0x1680920450210068004), (82,0x6a02d01380950490228108055), (85,0x7e83e41e00ec07483981c80e106a03201820bc05c02d01600aa05482981440a004c823011008404001c40d006002a8140048011), (90,0x1fc0fd07c83b81d80e907303901be0dc06c03381820b805802a814c0a2050027413208804381f0082018), (108,0x3601a80b805a028013809904b0220108035), (138,0x2ac0d602f01740b005702a811808a016), (140,0x3f81e008003f81e80e206e03401780a003e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 ∧ outRef (0+i.val)/2<2310 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 ∧ outRef (64+i.val)/2<2310 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 ∧ outRef (128+i.val)/2<2310 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 ∧ outRef (192+i.val)/2<2310 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 ∧ outRef (256+i.val)/2<2310 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 ∧ outRef (320+i.val)/2<2310 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 13, outRef (384+i.val)%2≠0 ∧ outRef (384+i.val)/2<2310 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<397) : outRef i%2≠0 ∧ outRef i/2<2310 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<397 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<397 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<397 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<397 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<397 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<397 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<397 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<397 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<397 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<397 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<397 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<397 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<397 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<397 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<397 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<397 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<397 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<397 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<397 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<397 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<397 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<397 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<397 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<397 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<397 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<397 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<397 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<397 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<397 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<397 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<397 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<397 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<397 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<397 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<397 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<397 → wantedMask (newAt (2240+i.val))=get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 6, newAt (2304+i.val)<397 → wantedMask (newAt (2304+i.val))=get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2310) : newAt i<397 → wantedMask (newAt i)=get4 s23 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := (routeNew i hi).2
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
