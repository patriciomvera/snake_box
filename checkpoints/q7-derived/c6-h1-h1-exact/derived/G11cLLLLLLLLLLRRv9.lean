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
  let v : Nat := (if page < 6 then (if page < 3 then (if page < 1 then 0x4ac004ab004aa004a9004a8004a7004a6004a5004a4004a3004a1004a00048700419003aa0037f003240031700316002ff002f3002e8002e0002d0002cf0029e002920028a002650025f0024e0023c0023b0022b0022600205001fb001fa001f7001f4001ee001cb001bb001b50019d001660015b001570014e0013400127001210011d000d4000ca000aa000a9000a60009f0009d0008e0008b0006100055 else (if page < 2 then 0x67d006700066a00663006600065400651006450063b00630006150061200611005fd005ee005b0005af005ae005ad005ac005ab005aa005a9005a8005a7005a6005a5005a4005a3005a2005a1005a00059e0059d005860058500582005780056300562005570054a0054900546005430053a005390052e0051c0051a00514004f7004f6004f5004f4004f3004f2004f1004f0004ef004ed004af004ae004ad else 0x9210090800906008e3008e1008e0008de008b9008b4008b000874008590084e00848008040080100800007d8007d7007c9007c8007c4007bc007bb007ba007b9007ae007a30079f0078e0078900788007850077a007780076b007680074a0074900748007430073b0073a0073900735007320072c0072b00728007080070500704006f8006eb006e8006e6006e5006e0006dd006dc006cf006bc006810067e)) else (if page < 4 then 0xd2d00d2c00d2700d2000d0300d0000ce900cdd00ca600ca300c9200c8e00c7300c5700c5600c5400c4e00c0500c0400c0300bfd00bd300bd200bd000bc700b7d00b7400b4200abf00abc00aba00a9b00a8d00a8c00a8700a8600a8500a8400a8300a8200a8100a7300a6d00a6100a5f00a4a00a4900a2000a1500a1200a09009e3009df009dc009d0009cf009c4009a00099e0099a00999009790096f00939 else (if page < 5 then 0x11f8011f7011f6011f5011f4011ef011e7011e6011e50116401163011620115e0115a01159011580115600fa800fa700fa600fa500fa400fa300f9600f9500f9400ea700ea500dfa00dc600dc100d7600d7100d6f00d6e00d6c00d6a00d6600d6400d6300d6200d6000d5e00d5d00d5c00d5a00d5700d5600d5500d5300d5200d5000d4d00d4b00d4800d4700d4600d4300d4100d3d00d3c00d3b00d3200d30 else 0x18040180301800017fd017fa017f9017f6017f3017f0017ef017ec017e9017e6017e5017df017db017d8017d7017d4017d1017d0017cd017ca017c7017c6017c0017bd0179701342013410133e0133c0133a013340133301332013160131501312013100130f0130e0130d0130c0130b0130a013060130401303013020130101300012ff012fb012fa012f9012e8012e7012e6012e2012de012dd012dc011f9))) else (if page < 9 then (if page < 7 then 0x18b5018b2018b1018a8018a5018a10189e0189d0189a018970189601893018900188f0188c01889018880188501882018810187801875018720186e0186d0186a018690186601863018620185f0185c0185b018520184f0184c01848018450184401841018400183d0183c018390183601833018300182f0182c018290182601823018220181f0181e0181b0181a0181701814018110180e0180d0180a01807 else (if page < 8 then 0x19590195601955019520194f0194e0194c0194b019480194701945019420193f0193c0193b01935019310192e0192d0192a01929019230191f0191c0191b01918019150191401911019100190d0190c01909019060190301900018ff018fc018f9018f6018f3018f2018ef018ec018e9018e6018e5018e2018df018de018db018d8018d5018d4018ce018ca018c7018c6018c3018c0018bf018bc018b9018b8 else 0x19dd019dc019d9019d7019d5019d4019d3019d2019cd019c8019c4019c3019c2019bf019bd019bb019ba019b9019b8019b3019af019ae019ad019aa019a8019a6019a5019a4019a00199f0199e0199b01999019970199601995019940198f0198b0198a0198901986019840198301982019810197d0197c0197b0197801976019740197301972019710196e0196b0196a019670196401963019600195d0195c)) else (if page < 11 then (if page < 10 then 0x1a6301a6201a6101a5c01a5801a5701a5601a5301a5101a4f01a4e01a4d01a4c01a4701a4301a4201a4101a3e01a3c01a3a01a3901a3801a3701a3201a2e01a2d01a2c01a2901a2701a2501a2401a2301a2201a1d01a1901a1801a1701a1401a1201a1001a0f01a0e01a0d01a0901a0501a0401a0301a01019ff019fd019fc019fb019fa019f5019f1019f0019ef019ec019ea019e8019e7019e6019e5019de else 0x1bd301bd201bd001bb901d6901d6501bb301ba401ba001b9d01ce401ce301ce101b9701b9101b8e01b8901b8501b7d01b7801b7701d6401b7401b7301b6e01b6801b6501b4d01b4601b4401b3901b3701b3601f2101b1701b1601b1401b1101f2001ae301add01adc01ad701ad201ad001acd01ac801ac501ac001abb01ab901ab301a9a01a9801a7c01a7701a7601a7101a6d01a6c01a6b01a6801a6601a64) else (if page < 12 then 0x1cc801cbd01ed401ed101ed001cb801ecb01cb701ebd01eb001f5401c9601e9601c8601c8201c7f01da101e7901f5001c6801e6401e5c01e5a01c4b01d9401f0701f4f01c3201dc601c2301f4e01f4d01c1301f4c01d8301ddf01c0101cfa01f3801f3701f3601f3501f3401f3301f3201f3101f3001f2f01f2e01f2d01f2c01f2b01f2a01f2901f2801f2701f2601cf001bf901bf701bde01cef01bdb01bd8 else 0x22130221202211022100220f0220e0220d0220c0220b0220a01fe401fe0021ce020dc01fda01fd801fd6021f7020ae020ad01fca01fc701fc6020d801fc301fc201fc001fbf01fbe01fbd01fba01fb801fb6021ab01cd501cce01ccd))))
  (v >>> (20*(i%64))) &&& 1048575
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0xee21dbc3b487670ec21d7c3ab874b0e822a0456a8a8314fe29f453c870b0e121c1c38287030e021bfc37e86fb0df21bdc37a86f30de21bbc37686eb0dd21b9c37286e30dc21b7c36e86db0d5e1ab435586a90d4e1a9435186a10d3e1a7434c86970d2a1a4c348868f0d1a1a2c34486870d0a1a0c340867f else (if page < 2 then 0x10ea21cc438886f10da21ac433886510c6217c42e885b10b2215c42a885310a2213c4268845108620f441d8835106620c441388251046206440b88151022203c4068809100e201440187ed0fca1f743ed87d50fa61f343e587c50f861ef43dd87b50f4a1e8c3cc87970f221e3c3c487870f021dfc3bc8777 else 0x12b2254c4a78947127e24e448f891d14f6244c488890f121a242c4848907120a240c47f88fd11f623dc47a88ef11da239c47288e311c2237c46e88db11b2235c46a88cd1196232446388c51186230445f88bd117622e445b88b1115e22b445188a1113e2254449888b1112221c441888110fe21ec43c8877)) else (if page < 4 then 0xd6a1acc358867b0cf219dc33a86730ce219bc336866b0cd2199c33286630cc2197c32e865b0cb2194c328864f0c9a192c53b8a7514ce29945318a6114be297452b8a55146e28d45198a2f143628645068a0b140627fc4fa89f313ae274c4e889c9138626fc4da89b3135a269c4d0899f130625ec4bc895d else (if page < 5 then 0x15f62bd45788ae515ba2ac45558aa915422a245398a6b14d2296c52c8a3b147228c450f8a1d141e28044f589e713ca277c4ee89a9132e264c4c6897112da258c4a4893b125a24ac5658ab90d8a2c0c57c8ab50e261c44387870d0db21b5c36a86d30da21b3c36686cb0d921b1c36186c10d7e1af435d86b9 else 0x2c545898b0d16162c145808afd)))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x51c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147 else 0x51c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147) else (if page < 3 then 0x51c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147 else (if page < 4 then 0x51c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147 else 0x51c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147))) else (if page < 8 then (if page < 6 then 0x51c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147 else (if page < 7 then 0x51c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147 else 0x51c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147)) else (if page < 9 then 0x51c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147 else (if page < 10 then 0x51c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147 else 0x51c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x51c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147 else (if page < 13 then 0x14703f00fb03e80f903e00f703d80f503d00f303c80f103c00ef03b80ed03b00eb051c14703a80e903a00e70398147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147 else 0xa802900a0027009802500900230088021008001f007801d007001b0068019006010f043810d043010b0428109042010704181170414104040c1020404100051c0ff03f80fd005c0160054014004c0120044010003c00e051c00d003000b00280090020007001800500100030008001)) else (if page < 15 then 0x108147051c0410100147051c03f00f8147051c03d00f0147051c03b00e8147051c14700e4147051c147051c14700e0147051c147051c037051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147051c147044c112044411000c002f00b802d00b002b else (if page < 16 then 0x51c147051c147051c147051c147051c058051c147051c057051c147051c0560154147051c054014c147051c0520144147051c050013c147051c04e0134147051c04c051c147051c147051c147051c04b0128147051c147051c0490120147051c0470118147051c0450110147051c043 else 0x20c1470208081020007f01f807d01f007b01e814701e407801dc14701d807501d007301c807101c006f01b806d051c147051c06c01ac147051c06a01a4147051c068019c066051c147051c1470194064018c147051c147051c0620184060051c05f017805d051c05c016c05a0164147))) else (if page < 20 then (if page < 18 then 0x2b40ac02ac14702a80a9051c14702a00a7051c14702980a502900a302880a1028009f027809d051c147051c09c026c09a0264098025c0960254094024c0920244147051c090023c08e051c147051c147023408c022c147051c147051c08a0224147051c147022008702181470214084 else (if page < 19 then 0x51c14703080c1051c147051c120051c11f051c147051c1470478147051c0c0051c0bf051c14702f814702f4147051c11d02f0147051c14702ec14704700ba051c147051c147051c11b0468147051c147051c14702e40b8051c147051c14702d80b502d00b302c80b102c00af02b8147 else 0x348147051c147051c0d10340147051c14704a414704a0127051c1470498125051c147033c14703380cd051c147051c0cc051c147032c1470328147051c147051c0c90320147051c0c7051c1240318147051c0c50310147051c147048c1470488147051c121051c147051c147030c147)) else (if page < 21 then 0xcc03202dc03103940e404d4147051c14704d0133038c0e203840e0037c0de04c813103740dc051c147051c147051c147051c147051c147051c14704c012f036c0da036412e0360147051c147051c147051c14704b412c035c0d6051c147051c14704ac0d50350147051c147034c12a else (if page < 22 then 0x51c14004fc115051c13e051c13d051c147051c147051c13c051c147051c13b051c147051c035051c147051c1470464147051c147051c147051c147051c118051c114051c13a051c14704e4138051c147051c137051c147051c147051c147051c147051c147051c136051c14700d0036 else 0x1460514147051c144050c147051c1420458141)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 6 then (if page < 3 then (if page < 1 then (0xa98516a613fa984f6a6133a984c6a612ba9849ea6125a9846ea6117a9843ea610da8845f081740a204da3845e8a1179f845ff80fc06e02ffc06e02f00fcf422ff407a035016fd01e80ec06b3b09ace817407a01f00f00760320154e817407a01f00f007603200d4dc26b3603b00f8070037019009802d6e07701b809e6807401e00e006a0320120052680b403a00f00700350120052d406a03300accc22f3308af603701a80ce6211597847e5c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700f806002f013003b780bc04e00fde02f015809eb40da02d012d681b405a02bad01680ac04bac07602f015c9c22f26053019806c028013808800d9c06e02f013c9422b20050018008002100f00700211f088c7813c03e010007c03401600747813c05e01f008003e01600746c22f1a04d016807401c00d804801517087c5c21b1604b015806c01e00b804800d15086c5012805401a007002a012002440120030010004401c00c004440120050018008002200e0065e01f008803e8813402200d,0xc480c320c1c0c060bf00bda0bc40bae0b980b820b6c0b560b400b2a0afc0ae60ad00aba0a8c0a5f0a490a1b09ed09d70973090f08f9089508660802079e076f075907430716070006ea0686062205be059005620533050404d504a70491042d03ff03e90385036f030b02a70291022d02170201019d0187012300bf005b002e0000) else (if page < 2 then (0xb7854ede117b703b80fc07003781a80cc04efe06f03380bff81bc0d602fb6858eda153b6845fe81b409a02dfa06d03580b6d2163b48566d2153b403a00e00690330190090028f20690338126c615fb18576c6159b1854ec6151b1852ec6147b18516c613fb184f6c6133b184c6c612bb1849ec6125b1846ec6117b1843ec610db084d6c212fb0847ec00e004001840bc05c02c0082be159af854ebe117fe05f027807ff817c0ae01ffe05f02d807ff81840be01fae8566ba153ae845fe81840ba04dfa06102e8157e81840ba05bac854eb2151ac851eb2145ac84ceb212bac849eb210fac8436b00d803c01800b205602a0122a6151a9852ea6147,0x7d807c207ac0748071a06ec06d606c006aa067c064e06380622060c05a8057a0564054e05380522050c04f604e004ca04b4049e04880472045c04460430041a040403ee03d803c203ac03960332031c030602f002c20294026602380222020c01f601c8019a016c01560140012a011400fe00e800d200bc00a60042002c00160000) else (0x7282d415a0a5be050027c134096047007b7817c0a004f826812c01ebc05002741340940460073701780a004e826812801cdc05e028013a09a0460073701780a004e825011801cda05d0278136092045006b6c17609d04ddd827c13a09bdf067827c11fba0cd04e82373415a09d046d6827412208dc0858f02159c0854efe17dbf85e6fe137bf84d6fe11fbf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03efe07b03b81befa179be8586fa111be03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03a01b00b803cfa07b02e80f7e81ec0da05dbd858ef6153fe07d03d80eff81f40f605bfe07d03d81aef2161bc84eef2137bc84d6f211fbc8446f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f804001e40e806802c00e2ee163bb8566ee153bb845ff81dc0ce037f207703380dff81e40ee037fe07903b815eea163ba8566ea153ba845fe81e40ea035b7858ede159,0xc030bd40b7e0b280ad20a7c0a2609d0097a094b091c08ed08be088f0860084a0834081e080807f207dc07c607b0074c06e80684062005f205dc05c605b0054c04e8048404560428041203fc03ce03a00372035c03460330031a030402ee028a022601c201ac01960180016a013c010e00e000b2009c00860070005a002c00160000))) else (if page < 4 then (0x2020fd0788306020fd0788386020ff0788306020ff07e83c6000fd07d03d01d80bc03e7e83e81e80ec06e02f00f9fc0fc07d83c81d40da03d7f83f41f60bbfc07c03d41e40e406a01d3e01ea0f207203501680748003c41dc0ec07402c00e10007883b01d00d005801c3f81de0ea073033815c06ef1076833415bfa0f107682b7c41da0e5056f883b41d60ad8003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00304041c20dd06cfe83741aa09ddd06a833413bfa0e106e8277841ba0db04ef883841a20cff1077834419fd80dc068033419408c0266082f81780b805802800810006082f81780b00500102000c105e02e01600a00204041fe0c105fff82fc1760b7bf05d82dc13ffe0c105f82df0417e0b704fe082fc16e0afff06082fc177820bf05d827f0417e0bb057e082fc1760b7c105e82b413b7a0bb0568276f81780bb05902a813403afa05f02f01760b204d00ebec17e0bb059df82ec16609bbf05b825c06f7e0b705980defc16e0b3053fa02f01700b50590290129e40ba05b02d01660a20495d82dc166033bb05b82d4167e20b10568247c41820b1056f882c415e0adec05e02c015a0aa0520233b01780b005682a814802cec05e02c015a0a404600b3b415a08d016d882b415608dea05d02b81560a204500ab9816c0ae054029c144026,0xf760f460f160ee60eb60e5f0e090db30d840d2e0cd80c810c2a0bd40ba50b760b470b180ac10a6a0a1309e309b409850956092708f808c90873081d07c6076f073f071006e106b206830654062505f605c705980569053a04e4048e045f0430040103d203a3034d02f702c80299026a023b020c01b60160010a00db00ac00560000) else (if page < 5 then (0x7f02a00fc028011fe02a014607c0147e02a00f8028011fc02a01460780147c02a00f0028011f002a01460600146002a01460400146002a0080028011dd02a014603a0147f02a013c07e014007bf015009e03e00a003df00a804f01e005001ee005402780c002800f6002a013c040014007ae815009e01d00a003d6c0a804f00d805001eae054027805c02800f7f02a012607e0147f02a00fc028009fe02a012607c0147e02a00f8028009fc02a01260780147c02a00f0028009e002a01260400146002a0080028009dd02a012603a0146002a01200400140042d815009001b00a00216a0b305680d406602db705a827c06e03500fd982b413e033016807f82040da82d3660b2d980cb5a02cd480a33a01cff03ffe81f7ec0f7ea075f1038f781bfb40dbd2069e1030ef817f740bbb2059d702be88146fc07f72039ab015d3809e9404b3601b9500ac680362c017120098083c41c20c18083e41e20c1,0xadf0aa30a670a2b09ef09b30977093b08ff08c3087a083107e8079f0756070d06c4067b063f060305c7058b054f051304d7049b045f041603cd0384033b02f202dc02c602b0029a0284026e02580243022e0219020401ef01da01c501b0019b01860171015c01470132011d010800f300de00c900b4009f008a0075006000300000) else (0x235d19f59c9ce467009e3751aa0258dd466c6aa336b313988cc012c83a39c03f20e8c78e7463d63271918c01f905472807641518b1ca8c5ac44e2231003b2828c18f945880463e51735709b845c004634d15600b8d3459d5926c916400b8c145c80263051631728b1ab04d822c00132568ab8b3455f40396ff03f015007e03e00a3f81f00a803f01e0051fc0a803f01cc051f80a803e01cc051f00a803c01cc051fc0e005401f80c0028fc07002a00f80600147c038015007803000a3f81800a803f0100051f80c005401f0080028c005401cc080028e006002a00c004001467030015004e02000a3301800a80260100051900c00540120080028fe05d02a00fc03a0147e02e815007c01d00a3e01740a803c00e8051c00ba0540180074028cc05d02a009803a0146402e815004801d00a3001740a802000e8051fc0b605401f806c028fc05b02a00f80360147c02d815007801b00a38016c0a803000d80519c0b6054013806c028cc05b02a00980360147f02b815007e01700a3f015c0a803e00b8051f00ae05401e005c028e005702a00c002e0146002b815004001700a2e815c0a801d00b80516c0ae05400d805c028fe054028c0fc028,0xdc20da90d760d500d370d1e0ceb0cc50cac0c930c600c3a0c210c080bd50bbc0b960b7d0b4a0b240b0b0ad80ab20a990a800a4d0a340a1b0a0309ba0971093508f908bd0874082b07e207990750071406cb0682063905f005a7055e051504cc0483043a03f103a8035f031602cd0284023b01f201a90160011700ce0085003c0000)))) else (if page < 9 then (if page < 7 then (0x49aa4ac10b26a92db2c51624b010b25e92b92d495c8aa3e40e322e8f9038d8c286123007191948781be46522f62ca1648b01be46521a06d91948ad8a285122806d917485819e45d21f61ca0e487019e455216065915486d86283121806598b485c87a42e4352171fe8c702fd83281920c05f8fd4628176c1140890402ec83a3ec0af20e8ffafe4ff23f80af20a8fb02ac82a3f6bf13f88fc02acbda3ee3fd1f71fa8fb91945c81464651f35f09f847c014637d18e03fae64f3239807f1ba8c501ed7227911c803d95f46780de57d1ce03795f46fc73a37eb793bc8de01bcaea33406b2ba8e501acaea3763951bb5b89dc46e00d634d19e02fad64eb235805f1a68cd016d6a27511a802d8d745980ae35516602b8d7469c6aa34eb493a48d2015c6fa35c04f1be8cf,0x93f0919090008cd08b4089b0875084f081c07f607dd07aa0784076b0738071206f906c606a006870654063b0622060905e305b0058a05570531051804e504bf04a60473045a04410428040203e903b60390035d0337030402de02b8029f02860253022d020701ee01d501a2017c0149012300f000ca00a4008b0072003f00190000) else (if page < 8 then (0x134e95f07bcd3a67ee7953c99e07bcd2a5741eb34a99db9c54e26701eb326977077dcb2a5932c0ef9934ba83b6e51528994076ccba62c1d732a98b075ccba64e655327724a924c903ae64d317352949070cd4a626e21510988070cbda50c1b7704a824c1036e60d2f732e937067ccba5dedd94ec976067ccaa4d419b32a975b7453a25d019b2c695f05fdb329992cc0bf9634ae82f6d914c896405ecb3a50c1772ca94305dcb3a58e5952c76c4a624b102ee67d1be0b796746f82de67d2bf2ce95fb5e52f257816f33a8dd05acb2a37416b33a95d9654aedae29712b80b59894a08286625293690a484a4028660d2c609b9834a1cb1a50ed0948494204dca4a5065dd25e08f97749bd9b28d926c08f97549682365d526b668a3449a02364dd256087937497d9728b925c087,0x9590933091a08e708c108a80875084f081c07f607c3079d0777075e0745071206f906d306ba06870661062e061505ef05d605a3057d05640531050b04d804b2047f04590433041a040103ce03a8038203690350031d02f702d102b8029f026c0246022d01fa01d401bb01a2016f01560130011700e400be00a50072004c00330000) else (0x3dd5b0beeac85e75642fc2b5d7e158ebd0ac75c8563ac1d1ee8e746ba31d019b922c6d064e48b1bc193f22f71f716c8fb8b2479c5923f22d71f91638f48b1c72458e30707b839c1ae0c70064e3bb1c418feeef6ff6f6bbfb7b1df9bd8efeeed6ff77637f3bb1bf1dd8dfee2f6ff6f6b8fb7b1c79bd8e3ee2d6ff71637f38b1bf1c58df06e7b739b9adcc6e063e3ab1c418beeaf6df6d6bafb6b1d79b58ebeead6df75636f3ab1b71d58dbee2f6df6d6b8fb6b1c79b58e3ee2d6df71636f38b1b71c58db06c7b639b1ad8c6c062cd2a62420334e989080dd42aa13501019a94cf83fe6a534f74caa64d303fe6a533a0fd9a94d2dd22a913480fd,0x7ca07b10798077f0766074d0734071b06cd06a706810668064f0636061d060405eb05d205b9056b0545052c051304fa04e104c804af0496047d0464044b04320419040003e703ce03b5036703410328030f02f602dd02c402ab0292027902600247022e021501fc01e301ca01b10163013d011700e400be00a50072004c00330000))) else (if page < 11 then (if page < 10 then (0x1d52ca7ca9653c299f4cea66d332981ff952c8507efd4be97e95b53f4aca9ea5654fd4b697ea594bd52ca5ca9652c291f48ea46d232901fb952c9107cfd4be87e85b53f42ca9ea1654fd4b687ea5943d52ca1ca9650c281f40ea06d032801f3942c71074fd0be47e45b43f22ca1e91650fd0b647e85923d42c91ca1648c241f20e906c832401d394ec7706ffd3be1fe1db4ff0eca7e87653fd3b61fe9d90fd4ec87ca7643c219f0ce866c332181bf94ac7506efd2be17e15b4bf0aca5e85652fd2b617e9590bd4ac85ca5642c211f08e846c232101bb90ec6f067fc3bddfdddb0feeec87e77643fc3b5dfe1d8efd0ec77c8763bc1d9eece766bb31d819ff0af75,0x80107e807cf0781075b07420729071006f706de06c506ac06930645061f060605ed05d405bb05a2058905700557050904e304ca04b10498047f0466044d0434041b03cd03a7038e0375035c0343032a031102f802df0291026b025202390220020701ee01d501bc01a30155012f011600fd00e400cb00b200990080006700190000) else (0xdd06d826fec1ba0dbdf06e836fd41ba0d5f206d03581a8092d5049ed8357e41820b9c105c82d7041720b7b3051d5828e94147820a104eec02e014009604a0222e411372095b904bdb827c12faa09d04ada827412b66093cb04d822eac13608bab046822f24112085c9044821f980cf781ac057ec0de06bd2067013f7034819f781a40cf6203901a80cc0640117902c8127c81840b3e40b2055f205902bd480e405a02b0150025e4072035e406e035cc04784042011c202100fc201f008d9004d900ac2015b8057700f805ea80d402b9804e700b801e7007801f295942101ca76508406150fa875436a1950101ca964383ffea5f4ff4eda9fa7654f53b2a7ea5b4ff52ca7,0x82007fe07dc07ba0798075c07470732071006ee06cc06b706a2068d066b0622060d05f805e305c1059f057d056805460524050204e004be04aa0489046804470426040503bb039a03790358033702ed02cc02ac02990278025702370223020f01fc01ea01ca01a90196017601560130010a00bc0096007d0064004b003200190000)) else (if page < 12 then (0x17807c02000fa079034016006be20cd0580274122088f805a02000f207403400f007003501200878419a0bc05a82b413a01cf107703a019a0c905802b40e1820bc05b82bc15a0a00204001820bc05d82bc15a0a00205f010007f03e81d00d803b01ad801c008003f81840b005000ff1036a0f107083041700b0056e602b01380900468032f00f804001e40ec07403080e3701820bb050027412808c00e6e030417609f04e8250039b80c1056827413408c00e6cc076035f207083681b2092b0038010007d030817809e04dfc07c03d41e40c5d980dc06b3c080030816009e04901f008003e0160075e01f008003f81e40d005801c00de20090027812406002000f8046fc08003f81d80dc05e01df1436a0ad016f103801b20ce02b405b8a0b40540294145bb0d5fb307002ec1500600146cc1760b7e206d43500ad016db02d01660a20196602cc15004c01d00d8066028f406082d414609d04a51024811408604244012005902800c002200ee207003681b20d40673e01d00b005181e005132690bb8a545262a60d1f76f4a7a4bd4a4a306d0148094092f455c96a2aeca945492a98b487cc5a436c2941490a97b47fcbda3f6be93f48fa941458d6027011812568b3aaa4d522abd41e7f60eb055f783ac157ea0e9072f903a81cc0e40517583976c19609b,0xf210ebd0e740dea0d940d310cdb0c770c130baf0b4b0b020a9e0a3b09e5098f096c093008cc0890086d07e30772070e06b70687063d060105e9059f057c053f050304a00457041b03c4037a0331031802f202d902b3029a0274025b0242021c020301ea01c401ab0192016c0153012d011400ee00d900b700950073003700220000) else (0x15304a015006801c00a80480096304a015006801c00a8048009530440120050010004801800963044012005001000480180095901100480140060024840440120050018009170110048014006002454044012005001800953011004801400600258c0440120050018009b68d620d402a65e31a82e8075790b720a805100a0045cb8e060e607201980c9d00e2a0ea07301a80cdcb0e2e0e603371637683900c9640124012ed474107901cbab83c80e5c40e006d03581a80ce76b07f01fbb583f00f9d58e5fc50ddbc08db7ac0d13ab8d0fa20cbfa18cbb970c6b8d0c1b830bcb6e0b23dac1f0078e206d4350036e206d43500b6,0x795073106cd0669060505bb0571052704dd04930449041703e50399034d030102cf029d02780246022101d701b2018d0175015d0145012d011500fd00e500cd00b5009d0085006000300000)))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<805 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Right) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Tail) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedAll : ∀ j : Fin 805, refAt j.val<8724 ∧ rawSeed j.val=rootMask (refAt j.val) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Right,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<805) : refAt i<8724 ∧ rawSeed i=rootMask (refAt i) := by
  exact seedAll ⟨i,hi⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedOk (f : Nat → Bool) (h : ∀ j<8724, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<805) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8724, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<805
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3fa8479c0fec081508f181fd80ff211df081f01fa423b6112e03f48475c0fd4080908e981fa80fda11cf088501f8423960f9e03f08471c1e6c07e108e183a980fc211bf087d01f6423760f8e03ec846dc1e7407d908d983aa80fb211af07bf01ed423560f7203da8469c0f6c082108d181ed8103a119f03db01ee42336111e03c48465c20bc078908c9845980f12118f08a701e242316112203c08461c2084078108c1845a80f02117f089901e0422f6115603b6845dc2274076d08b983ca80eda116f088d01db422d6076e03b88459c0edc077508b1841f80eb2115f07fb01d6422b6105203ac8455c0eb4078d08a981d680ffa114f03ad01d742296075a03b08451c20dc074508a183f980e8a113f081b01d142276074603c2844dc0e8c07f1089981d180e92112f03a301d3422560f2603948449c1d240729089181ca80ef2111f039501df42236072a03968445c1f440719088983c580e32110f073f01c642216071a03d28441c1f24070d088183c180e1a10ff073d01c3421f6070e03cc843dc1f6406e1087983be80dc210ef077501b8421d610d203708439c218406e10871842380dc210df084901b5421b60ef6036a8435c1ccc06d5086981b580db210cf084b01b2421960ee603648431c1cd406c9086181b280d9a10bf084101a7421760fce034e842dc1dac069d0859839380d3a10af083901a5421560fbe034a8429c1d8c06950851839480d2a109f07ad0199421360fae03328425c0ccc06e90849819980dca108f0333019a421161056032e8421c1fa4065d0841819780bca107f032f0193420f6103a032a841dc1f8406550839819580baa106f032b018e420d6102603208419c1fac0641083183fb80c82105f032101d9420b6064203b48415c0c8406450829819080c92104f080b018b420960fc603168411c1fbc062d0821818b80ea2103f031701d542076062e0318840dc0c5c0635081983ad80c4a102f07ff0189420560ff203128409c0c4c0605081183ae80c3a101f08010187420360fe2030e8405c0c3c05f5080983fe80c12100f07f50182420160eb203048401c1c7406090801818280c1a0fff0305018441ff605fa031483fdc0bf4065107f9817e80bfa0fef02fd018041fd605ea031083f9c0bd4063d07f1817a80bda0fdf02f5017c41fb60eda02ec83f5c0bb4066107e9817680bba0fcf02ed017841f960eca02e483f1c0b94065907e1817280b9a0fbf02e5017441f760f6602dc83edc1eac05b907d9816e80cda0faf02dd016f41f560f4203ce83e9c1e34079d07d181e780e3a0f9f03cf01e841f360f3e03c883e5c1e14079107c981e480e220f8f03c901e541f16073a07b683e1c0e740f5d07c181ce80f7a0f7f039d01cf41ef60f4e05a883ddc1ec40b5107b981d0816a20f6f05a901c941ed60f52059283d9c0b540b2507b182c980b8a0f5f059302d541eb6059e02e083d5c0b3c05a107a9816780b4a0f4f02cf02ca41e9607c6074c83d1c0f8c0e5507a181f180fca0f3f03e301f741e7607c603e483cdc0f8c07cd079981eb81d0a0f2f03d7038f41e5607ae039a83c9c0f5c0731079181c081cda0f1f0381038a41e360702039083c5c0e040705078981bd81ce20f0f037b038b41e1606f6038a83c1c0dec06f9078181af81d420eff035f039741df606be036e83bdc0d7c06c1077981ac81d3a0eef0359039841dd606b2036883b9c0d6406b5077181a281d1a0edf0345039141db6068a035083b5c0d14068d0769819f81d120ecf033f039241d96067e034c83b1c0cfc06810761816b81cea0ebf02d7038d41d7605ae030a83adc0b5c06190759816b80b620eaf072d02d841d5607d205b083a9c0fac0b61075182d8816820e9f05b102cf41d360b6203e083a5c1c840b59074981ec816b20e8f05ad02cd41d160b5a059883a1c16b407a90741838c8168a0e7f038502d141cf606fe05a2839dc168c0b21073982d180dda0e6f05a301bc41cd606ba059c8399c0d8c0b39073182ce80d4a0e5f059d01aa41cb60b3a03568395c16740b65072981a18165a0e4f034902cb41c960b2e03388391c165c0675072182cb80cf20e3f059702d741c7605b6058e838dc163c0595071982c780b320e2f058f02d241c560b1e05a68389c1adc0a790711832a814f20e1f0647029e41c360c86053c8385c19f40a790709831b814f20e0f053d00b141c160a7a01388381c14f402390701829e804320dff053d008141bf60a7a00f4837dc14f401d506f9829e803820def053d006f41bd60a7a00d88379c14f401ad06f1829e803520ddf053d006941bb60a7a00d08375c14f4019d06e9829e803320dcf053d006541b960a7a00c88371c14f4018d06e1829e803120dbf053d006141b760a7a00be836dc14f4017906d9804381a6a0daf0087032041b56010e00968369c021c012106d18043802220d9f0087005241b36010e00b28365c021c020106c98043805820d8f0087004a41b16010e010a8361c021c011906c18043803a20d7f0087004541af6010e0092835dc021c023506b980438023a0d6f0087006e41ad60cae05328359c19240a6506b18322814ca0d5f0639029941ab60a66015e8355c14cc026d06a98299804620d4f0533008441a960a6600fe8351c14cc01e506a182998039a0d3f0533005841a760a6600a2834dc14cc013106998299802120d2f0533004141a560a6600808349c14cc00fd06918299801f20d1f0533003d41a360a6600788345c14cc00ed06898299801d20d0f0533003941a160a6600708341c14cc00dd06818299801aa0cff05330034419f60a6600da833dc00740c7d06798006818f20cef000d0007419d6001a00408339c003400b1067180068017a0cdf000d0033419b6001a00a08335c0034015d06698006803c20ccf000d007e41996001a00628331c0034020d06618006800920cbf000d000841976001a0060832dc00340029065980068045a0caf000d003641956001a00c08329c00240c75065180048002a0c9f0009000f419360012003a8325c0024007d) (ReplayFast.packedGroup 3 0x94984948116a128f091b022d4251608b6043484a1c116c08b10941822d81342127f045b020e424f608b6045c849dc116c08810939822d8117a126f045b020f424d608b604428499c116c08c10931821b81252125f04370236424b6086e044a8495c10dc08750929821b810e2124f0437022442496086e043c8491c10dc089909218209811ba123f041302134247608260416848dc104c08290919820981092122f0413020c42456082604288489c23cc08190911847581032121f07c10206424361202040c8485c23e408190909846781032120f08d1020342416115204068481c23c4080d090182038102211ff08d30200423f611360400847dc23a4080108f982008100a11ef082d01fd423d6114a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x48302444257612b6095284adc255c1299095984a2811c212af091902384255608e204a884a9c11c4085909518238811ca129f0471023a4253608e2042e84a5c11c408ed) (ReplayFast.packedGroup 0 0x9698241812f212cf04830242425960906045084b1c120c090d096182418114a12bf))))
def a0 : List (Nat × Nat) := [(805,0x9982500a803400e0054024004), (806,0x9882500a803400e0054024004), (807,0x9282500a803400e0054024004), (808,0x8682500a803400e0054024004), (809,0x12805401a0088038015009002800c004), (812,0xbb82580ac03600f005c024006), (813,0x8d82580ac03600f005c024006), (814,0xa282580ac03600f005c024006), (815,0x8782580ac03600f005c024006), (816,0x9382580ac03600f005c024006), (817,0xba82580ac03600f005c024006), (818,0xa382580ac03600f005c024006), (819,0xb782580ac03600f005c024006), (820,0xb682580ac03600f005c024006), (821,0xaf82580ac03600f005c024006), (822,0xae82580ac03600f005c024006), (823,0xa882580ac03600f005c024006), (824,0x9f82580ac03600f005c024006), (825,0x9e82580ac03600f005c024006), (826,0x9982580ac03600f005c024006), (827,0x8682580ac03600f005c024006), (828,0x12c05601b008803c017009002800c004), (829,0x5001800800220108078038012008002800c004), (831,0x21a07202d01580a8012), (832,0x21e07202d01580a8012), (833,0x23607202d01580a8012), (834,0x24a07202d01580a8012), (835,0x24e07202d01580a8012), (836,0x25607202d01580a8012), (837,0x26207202d01580a8012), (838,0x26607202d01580a8012), (839,0x27a07202d01580a8012), (840,0x27e07202d01580a8012), (841,0x28a07202d01580a8012), (842,0x28e07202d01580a8012), (843,0x29607202d01580a8012), (844,0x2a207202d01580a8012), (846,0x2ba07202d01580a8012), (847,0x2be07202d01580a8012), (848,0x2d207202d01580a8012), (849,0x2da07202d01580a8012), (850,0x2de07202d01580a8012), (851,0x2ea07202d01580a8012), (852,0x2ee07202d01580a8012), (853,0x2f607202d01580a8012), (854,0x30207202d01580a8012), (855,0x7202d01580a8022009002800c004), (856,0x4401c80b405602a0120050012008002400c004), (857,0x12807202d01580a803400e0054024004), (858,0x12c07202d01580a803600f005c024006), (860,0x9583600f006002c81580a8048), (861,0xbb83600f006002c81580a8048), (862,0xa283600f006002c81580a8048), (863,0x8783600f006002c81580a8048), (864,0xb483600f006002c81580a8048), (865,0x9383600f006002c81580a8048), (866,0xba83600f006002c81580a8048), (867,0xa383600f006002c81580a8048), (868,0xc083600f006002c81580a8048), (869,0xb783600f006002c81580a8048), (870,0xaf83600f006002c81580a8048), (871,0xae83600f006002c81580a8048), (872,0x8683600f006002c81580a8048), (873,0x9983600f006002c81580a8048), (874,0xa883600f006002c81580a8048), (875,0x6c01e00c005902b0150090022009002800c004), (876,0x1b007803901800b405902b0150090012), (877,0x21a07203501980c8022), (878,0x21e07203501980c8022), (879,0x23607203501980c8022), (880,0x24a07203501980c8022), (881,0x24e07203501980c8022), (882,0x25607203501980c8022), (883,0x26207203501980c8022), (884,0x26607203501980c8022), (885,0x27a07203501980c8022), (886,0x27e07203501980c8022), (887,0x28a07203501980c8022), (888,0x28e07203501980c8022), (889,0x29607203501980c8022), (890,0x2a207203501980c8022), (891,0x2ba07203501980c8022), (892,0x2be07203501980c8022), (893,0x2d207203501980c8022), (894,0x2da07203501980c8022), (895,0x2de07203501980c8022), (896,0x2ea07203501980c8022), (897,0x2ee07203501980c8022), (898,0x2f607203501980c8022), (899,0x30207203501980c8022), (900,0x7203501980c8022009002800c004), (901,0x7203501980c805a02b0150044012), (902,0x4401c80d40660320120050022008002400c004), (903,0x4a01c80d4066032015006802200e0054024004), (904,0x4b01c80d4066032015806c02200f005c024006), (905,0x6c01e00e406a03301900c005902b0150090022), (928,0x5952aa94549aa), (933,0x5bd2be94f49fa), (939,0x5c52c29514a0a), (943,0xab255526c935400b), (944,0xb2a55928a936400b), (947,0xafc57d27f13f4055), (948,0xb7a57e29e93f8055), (951,0xafe57d27f93f4057), (952,0xb7a57f29e93fc057), (955,0xb0c5852831414065), (956,0xb8a5862a29418065), (959,0xb0e5852839414067), (960,0xb8a5872a2941c067), (963,0xb2c55528b1354085), (964,0xb2c59528b1454085), (967,0xb2e55528b9354087), (968,0xb2e59528b9454087), (971,0xb8257d2a093f40db), (972,0xb825bd2a094f40db), (977,0xb925852a494140eb), (978,0xb925c52a495140eb), (986,0xac05582701360009), (989,0x5a02b014809c0), (990,0xb405582901360009), (993,0xb4856029213800a1), (994,0xb485a029214800a1), (997,0x2dd1658a74516033411a085), (998,0x2e496e8a9253a03b41d60cd), (1001,0x2dd965ca76517033c11e087), (1002,0x2e496eca9253b03bc1d60cf), (1005,0x1570ab04dc26c0022009), (1006,0x1580ab84e026e0022009), (1010,0x2bf15889fc4e201740aa01d), (1014,0x2bf958c9fe4e3017c0ae01f), (1025,0x15a4aaa4e926a805600b), (1026,0x15a4ab24e926c805600b), (1027,0x2b495989d24e600b4056025), (1028,0x2b4959c9d24e700bc056027), (1030,0x15a8acc4ea273005a025), (1031,0x15a8ad24ea274805a02b), (1032,0x2b515649d44d900b405600b), (1034,0x15acace4eb273805e027), (1035,0x15acad24eb274805e02b), (1036,0x2b595649d64d900bc05600b), (1041,0x15b8acc4ee273006a025), (1042,0x2b715889dc4e200f406a01d), (1043,0x2b715a89dc4ea00d405a025), (1048,0x15bcace4ef273806e027), (1049,0x2b7958c9de4e300fc06e01f), (1050,0x2b795ac9de4eb00dc05e027), (1053,0x15c8ac44f2271007a01d), (1054,0x15c8adc4f2277007a035), (1057,0x15ccac64f3271807e01f), (1058,0x15ccade4f3277807e037), (1062,0x15f0ab84fc26e00a2011), (1063,0x2be15609f84d80144022009), (1064,0x1608afa50227e80ba055), (1065,0x1608afc50227f00ba055), (1066,0x1608ac450227100ba01d), (1067,0x2c115c8a044f2017407a01d), (1068,0x160cafa50327e80be057), (1069,0x160cafe50327f80be057), (1070,0x160cac650327180be01f), (1071,0x2c195cca064f3017c07e01f), (1073,0x1628b0a50a28280da065), (1074,0x1628b0c50a28300da065), (1075,0x2c515f0a144fc01c40da051), (1077,0x162cb0a50b28280de067), (1078,0x162cb0e50b28380de067), (1079,0x2c595f0a164fc01c40de051), (1080,0x1630af850c27e00e2051), (1081,0x1630b1450c28500e206d), (1082,0x1630b1650c28580e206f), (1083,0x2c61618a1850601c40da065), (1084,0x2c6161ca1850701c40de067), (1085,0x2c61570a184dc01c40a2011), (1087,0x1668b2a51a28a811a085), (1088,0x1668b2c51a28b011a085), (1089,0x16e8b3453a28d019a08d), (1091,0x166cb2a51b28a811e087), (1092,0x166cb2e51b28b811e087), (1093,0x16ecb3653b28d819e08f), (1097,0x16f4b4253d29081b609b), (1098,0x1704b4254129081b609b), (1103,0x16b8adc52e277016a035), (1104,0x2d71598a5c4e602d406a025), (1105,0x2d715c8a5c4f202d407a035), (1110,0x16bcade52f277816e037), (1111,0x2d7959ca5e4e702dc06e027), (1112,0x2d795cca5e4f302dc07e037), (1115,0x16c4b42531290817609b), (1116,0x2e096c4a82531036c17609b), (1117,0x2d896b8a6252e02f41760b5), (1118,0x2d896bca6252f02fc1760b7), (1119,0x16c8b5c532297017a0b5), (1120,0x16c8b62532298817a0bb), (1121,0x2d915b8a644ee02f416a035), (1122,0x2d91684a6452102f417609b), (1123,0x16ccb5e533297817e0b7), (1124,0x16ccb62533298817e0bb), (1125,0x2d995bca664ef02fc16e037), (1126,0x2d99684a6652102fc17609b), (1130,0x1710b4054429001c20a1), (1131,0x1710b4854429201c20a1), (1132,0x1728b8a54a2a281da0eb), (1133,0x1728b9254a2a481da0eb), (1134,0x1728b7454a29d01da0cd), (1135,0x2e51668a9451a03b419a08d), (1136,0x172cb8a54b2a281de0eb), (1137,0x172cb9254b2a481de0eb), (1138,0x172cb7654b29d81de0cf), (1139,0x2e5966ca9651b03bc19e08f), (1142,0x1738b5c54e29701ea0b5), (1143,0x2e715b8a9c4ee03d416a035), (1146,0x173cb5e54f29781ee0b7), (1147,0x2e795bca9e4ef03dc16e037), (1149,0x1748b9c5522a701fa0f5), (1150,0x2e916b8aa452e03f41ea0b5), (1151,0x2e91710aa454404041fa0e1), (1153,0x174cb9e5532a781fe0f7), (1154,0x2e996bcaa652f03fc1ee0b7), (1155,0x2e99710aa654404041fe0e1), (1156,0x1750b885542a202020e1), (1157,0x1750ba45542a902020fd), (1158,0x1750ba65542a982020ff), (1159,0x2ea1690aa852404041c20a1), (1160,0x2ea1738aa854e04041fa0f5), (1161,0x2ea173caa854f04041fe0f7), (1162,0x20d8f757b639b1ad80c5), (1163,0x20d8f717b639b1ad80c5), (1166,0x20d8f6c738b9b1ad80c5), (1167,0x20d8f6c73ab9b1ad80c5), (1168,0x41b1ed8e6c6b632441920c5), (1169,0x20dcf777b739b9adc0c7), (1170,0x20dcf717b739b9adc0c7), (1171,0x20dcf6e73735b98ee0c7), (1173,0x20dcf6e738b9b9adc0c7), (1174,0x20dcf6e73bb9b9adc0c7), (1175,0x41b9edce6e6b732441920c7), (1176,0x41b9edce6e6b7321c19e0c7), (1177,0x20e0f917b839c1ae00c9), (1178,0x20e0f707b7b9c1ae00c9), (1179,0x20e0f707b6b9c1ae00c9), (1180,0x20e0f70748b9c1ae00c9), (1181,0x20e0f7073839bdae00c9), (1182,0x20e0f7073835c19220c9), (1183,0x20e0f7073839b5ae00c9), (1184,0x41c1ee0e706b832841d20c9), (1185,0x41c1ee0e706b831dc1920c7), (1187,0x20e106c7b83db1ce0e6c6b835b01920c5), (1188,0x20e106e7b83db9ce0e6e6b835b81920c7), (1189,0x20e8f857ba39d1ae80cd), (1190,0x20e8f747b6b9d1ae80cd), (1191,0x20e8f74742b9d1ae80cd), (1192,0x20e8f7473a35d190a0cd), (1193,0x20e8f7473a39b5ae80cd), (1194,0x41d1ee8e746ba32941ba0cd), (1196,0x41d20e0f747b839d1ce0d746b803341920c5), (1198,0x83a41b1ee8e746ba35b019a0c5), (1199,0x20ecf877bb39d9aec0cf), (1200,0x20ecf767b7b9d9aec0cf), (1201,0x20ecf76743b9d9aec0cf), (1202,0x20ecf7673b39bdaec0cf), (1203,0x20ecf7673b35d990e0cf), (1204,0x41d9eece766bb329c1be0cf)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xef0076816fc02ce05fd02f3805e40492021f00e9815fc02da052b02bb80984043600a70555802d402420147005d815040282004500998146c0e150ac182f0817640476023d02b280644035a01c700e18070404060abf055e80a8c0b8d0abf814d80aa4035d0abd829c8015c020a052d02b5815540a3206270303818c40c12060b02a48188c0c36022502b280644035a022b055d806640c660ab700db806e40c22020f0014800b404c6061502948029c156a021f004f802740b7e01e500b3805cc0bc6018d02ac815440c6a0183030b8160c0b12062f02fb8038c053d0abb829c8085c0ad6056500d68065c034601b300d88098405060529005382ae415620ab5010f8027c02ea05bf00b342ae604220180855bc14e4042e00570082808c40aaa056b00cc806dc0372019d01428098c0a5200a7055882acc02420541008782ad4155e0131007b8050c029e015c855ac08c4016a013f00a342ace0462056500d6805241556013f00b38027c0b7d0ab18053814a40a7205490296803b400560aa902a08043c0dc60aaf005a82ab4016e0023028b81454002d0aaf82a4814b40a32009d004d81c2a155b0231005a8051c01720141001a8052a15570129009780114016a020b010f805ca155300a70294814e40bd2015b009782a32154f022502b280644035a0241011b808d40ade01c700e18085c038201ff010182a2414f606010301806bc036e01b9055280a94057205b5015f81814058a02770145809a404aa0253001e81894014e051d03138181c0c6206090305818340c1e061302e482a640a7e011502a181744009601588552c08dc046a0a890300806e4036e01af0301829ec042e019100d682a8c04ae02c1013e81874058e0259013d80a9c04d602bb01468189c0c4a0111001e8029c0a3a06070318818240c16060d03078184c0b920a99029f8150c0ba2004b00ac42a8e046e023505448180c0c02019f00dc806dc035e0a7b02ab815bc0aca019100d680414150a0a9f01078066c1542022700f08077c0b0a0281013a82a5a1543018b00c4815a40426054f00c18160c03de057302ba815e402ee020d00b842a7e020a02370300806e4036e01af03018085c153602a3013380af40512003d009a8147402220a9d00908148c008e015700268014c00960a8e854ec056c0256012d002582a3a15370105011b81804037201b700d78180c14f6021702ab80644035a0539054a82a5c04ba025b016180a040c3e028f013680aa404fe0627031281474007a06070318818240c16060d03078184c0b920a9902a18150400960121009542a6605920a930315807840c510a97829c804140aca01ad0088804840292013f02f88087c013e02a100b98059a152b05390082808dc0c0201b900db806bc0c060a7b010b8089c1522025d012d80b0c0502061f0147809b40552027f0313818940a3a003d0303818c40c12060b03068183c0c2605c905498150c0a8201210025804aa152706190164818ac0c52058300bf818b40316018900138153c03050a91808282a2c0a7202370300806e4036e01af03018085c0222012100ad804ac025a012f05468029c150e0263012f8147c0086004b0547804d2151f01530028800ba151b0151005a804ea151705390290814a4150d0a8982db81884047a023b011c8091a150f023703008180c035e01b90131809b4007a011100238048402510a8580828085c046e0057002a808e40c4206010301806bc037202a3013180aa40a7205290053804440242015b009780544016a013c8541c17ac04110a8182de8155a14ff05db02c6429f60b960566853dc170c0b9d0a7982e0815aa14ef0a710271429d614de04f68539c29b40a150a7184f88138214df09ef027a429b613da05088535c294c09710a6985288140a14cf0a4f025242996149a04ee8531c292c09990a6185248136a14bf0a47023442976148a04c6852dc290c09210a598520812ca14af0a3f023f42956147a049e8529c276c09750a5184ec8142a149f09c7025342936138a04f68525c26c4099d0a4984d78138a148f099b023542916133204ce8521c261c09250a4184c2812ea147f09750240428f612e604a6851dc289c08a90a3985128122a146f0a230218428d6144204788519c28b408410a31851581112145f0a290231428b6126e04228515c24d4088d0a298499811aa144f0961022b4289612be04928511c253408650a2184a581202143f0a17021f42876142a044e850dc284c08350a198508810aa142f0925022342856124604568509c245c08450a11848a810ca141f0a0504fb42836140e09f48505c282413e50a0984fc827c2140f09fb04f74281613fa09ec8501c268c0a1d0a0184c78143a13ff097d0287427f613c2050e84fdc27340a1d09f984db8143a13ef050f0282427d60a1e04f084f9c143c09b909f182878137a13df050f0279427b60a1e050684f5c27a413bd09e984f18276a13cf09b9027d4279612d204fa84f1c262409f509e1827d813f213bf04fb025a4277609f604fe84edc13ec096d09d9827d8140213af09d504e542756139e09c684e9c26ec09cd09d184aa8139a139f097702734273609ce04e884e5c139c094109c98273813aa138f04e702514271609ce04ec84e1c2704136909c184de826c2137f09410269426f6133a04d284ddc134c0a2509b9826981442136f04d3026a426d609a604c884d9c134c09ad09b182698132a135f04d3026c426b61356099e84d5c2694133509a98497812fa134f0921025f42696127a04be84d1c12fc09c909a1825f8130a133f04bf023242676097e04c084cdc12fc08cd0999825f81312132f099504c5426561322098684c9c24c40955099184b3812aa131f04ab028642636095604ae84c5c12ac091909898255812b2130f04ab024742616095604b084c1c260412f1098184bf825d212ff0951024b425f6092e04f884bdc125c09350979824b811ea12ef0497024c425d6092e047c84b9c125c0939097184b78259212df096b04b0425b61286048284b5c249c0905) (ReplayFast.packedGroup 3 0x1d50116807b2159f055502b580664054e056d00ff8070a159b023d02aa815ac0bc205d9011d808940aca019100d6808ac04620105002b82b040aba055f02b0815b403320acb014d82b240b8e020300e2817cc034601b30141805dc02f20261010f805a40412016500c380a44049201e900778149c00060219009f8001402890acb80fd806d403890ac98563814e40446056b02aa8066400ae01050118808cc15860abd0562804fc04c2014702948029c01690ac782b2806b4043e009f00b9816fc02cd0ac58111808c40aca01ad00b6817940486017b00be805e4043e01690110805ac027e029101498051c0bb90ac3829c8088c0ad6055500cc8015c020a023102a4814b40a32056500c8806b4005a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5e1011c82b44159a029701528171215a3056500c8806b404560acf00cb82b2c053201e300ff807a403d601c300e2817cc045201cb02af8068c034a01e700bb807dc0b06) (ReplayFast.packedGroup 0 0xad582b88080403850ad3811280904046e02350553808fc0b6e0621011e808ec0bb2))))
def a1 : List (Nat × Nat) := [(1206,0x41da0e0f767b839d9ce0d766b8033c1920c7), (1208,0x83b41b9eece766bb35b819e0c7), (1212,0x2108f8474239d5b080dd), (1213,0x2108f84752ba11b080dd), (1217,0x84241d1f08e846c235d01ba0cd), (1222,0x210cf86753ba19b0c0df), (1225,0x421a0dcf867b73a19cdcd866b7037c19e0c7), (1227,0x84341d9f0ce866c335d81be0cf), (1231,0x2120f9074839c5b200e9), (1232,0x2120f90750ba41b200e9), (1235,0x42420d8f907b63a41cd8d906b603a41920c5), (1236,0x42420dcf907b73a41cdcd906b703a41920c7), (1238,0x84841c1f20e906c835c01d20c9), (1241,0x2140fa0754ba81b400f9), (1242,0x2140fa07503a45b400f9), (1247,0x42820e0fa07b83a81ce0da06b803e41d20c9), (1249,0x8504241f40ea06d036401f20e9), (1252,0x2148fa4754ba91b480fd), (1256,0x42920e8fa47ba3a91ce8da46ba03f41ba0cd), (1257,0x4292140fa47d03a91d40da46d004041fa0f9), (1259,0x8524211f48ea46d236101fa0dd), (1262,0x214cfa6754ba99b4c0ff), (1263,0x214cfa67533a1db4c0ff), (1266,0x429a0ecfa67bb3a99cecda66bb03fc1be0cf), (1267,0x429a140fa67d03a99d40da66d004041fe0f9), (1269,0x8534219f4cea66d336181fe0df), (1273,0x2150fa87543a85b50101), (1274,0x2150fa87543a95b50101), (1279,0x42a2108fa87c23aa1d08da86c204041fa0dd), (1280,0x42a210cfa87c33aa1d0cda86c304041fe0df), (1281,0x42a2120fa87c83aa1d20da86c804041f20e9), (1285,0x8544281f50ea86d436802020f9), (1286,0x8544291f50ea86d436902020fd), (1287,0x8544299f50ea86d436982020ff), (1292,0x8363dd5cd80c5), (1293,0x8363dc5cd80c5), (1294,0x8373dddcdc0c7), (1295,0x8373dc5cdc0c7), (1303,0x8383e45ce00c9), (1304,0x8383dbdce00c9), (1305,0x8383db5ce00c9), (1306,0x83a3e15ce80cd), (1307,0x83a3db5ce80cd), (1308,0x83b3e1dcec0cf), (1309,0x83b3dbdcec0cf), (1322,0x8423e95d080dd), (1323,0x8423dd5d080dd), (1324,0x8433e9dd0c0df), (1325,0x8433dddd0c0df), (1326,0x8483e85d200e9), (1327,0x8483dc5d200e9), (1328,0x8503ea5d400f9), (1329,0x8503e45d400f9), (1330,0x8523ea5d480fd), (1331,0x8523e15d480fd), (1332,0x8533ea5d4c0ff), (1333,0x8533e1dd4c0ff), (1337,0x8543e9dd50101), (1338,0x8543e95d50101), (1339,0x8543e85d50101), (1340,0x5b02d0166032), (1341,0xda86a015a02d), (1342,0x6282d01500a5), (1343,0x7e03e01ea0c5), (1344,0xf406082d414609d), (1345,0xcc056027012008d), (1346,0xe207003380fe07c03801820bf05402000fa07901e80e006a028), (1348,0xe207003681a80ce02d415a035), (1355,0x7e03e01820ba05682a013a09404001fc0fa079036018407803801b80d405001c), (1356,0x3a01bb41e20e605e02e816a0b005702b414406603200ec05e02c), (1360,0x1f80f807a83c81d80bc05d02c015c0ad052028013c09d04a01d005801c), (1364,0x1fc0f807002000fe07d03c81d80e806d03080f807001f), (1365,0x2f20e005e02d014009d04602000e806102f016007803801a809004001c), (1368,0x1fc0f807002b815a0a604f02000fe07d03c81d00da069032018407c03c01c00d806603001780b405001f), (1370,0x38010007d03a01b00c205e02e0160078020), (1372,0x1cc0b605702a014e0a2), (1375,0x7f030417e0a803f00e806c028), (1379,0x1820b305682a013a09403e81840ba03a01b00cc05001c), (1381,0x7f83c41820bc05d82c0140040), (1384,0x1f00f207883a01cc0c105a02cc15a0a804e81f008003a01b00cc05001c), (1385,0x3880f807903c41cc0c105682a013a080034819008003801a80c005001c), (1386,0x3e41e20c105e02c0140040)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x225002d814740a7205e9002481504006e003301148151c0df606ff007d803940bad0aff80d5806a402f20184857ec04140462024b014e806540aae01ab0298808cc0222005d057981474048a0527000182bd4056205f9015682bec041a0019000d8049c0242052502dc8001c00010afb80d3806a402ee022f02be807cc0b150af980ed807740bbe01ce857bc08cc002e015500938053402a20121029f8151402660537029a81c2a15eb05e900538049c002d0af3814e8099402da055b00bd8069c0352017702bd808bc03e6058a8578c0904046e023500d6806440aca0ad5056b82bb404f202bf0302809dc04aa025303128189c0c0e063103048182c0c1a060f03098172415de02a502f0817340b6e023f03008180c0ade05f5001e8071c0bda028b010b806e4037602b9054c809a4058a01150010803e4014e051d00258174402b10aef8120808dc15ba023f02db817640b8a02968576c06b403220565056a808d415ae0ad30120808dc15ce0aeb02f0816dc047e06010301815bc0bea003d00e38070c0bda021700dc806ec03fe02bb013580b1c051a053902948029c0a3a011102ea8056c024e012b00a68005c009600308575c06b403220565056a80904046e0235057482b74047e05b7011e808ec0bb205c5056880a6403c601ff00e1807140abe01a300d2805dc03ee01d501168161c03d90ae98120808dc04de024d0153807fc0386056d02b781804033205b7011e42b9e035a019102b282b54046a0ad7056980904046e01050571801540bc205cd02db808fc0c02060302b78155c15ba05f5001e8071c0bda021700dc806ec15ca025d012d80b0c050202bd013f80a3c04da061f0313814e40a3a06250303817fc0c62012b03048182c0c1a060f0309817241532011300108012a15cb02310088804d402460149009680504009e021f0106805da15c701050118808d4035a019102b282b5415ae0241011b82b6c15960add011f816dc0c42023d011d817640b8a0239014d8015c15be055f05708080c038a05f300d1806cc0506017700bc80984043e01690104805940522024900778149c0006013f00a280524000e05ff029242b8600ae0105011881594035a0295029c82b1c0bfe01490097804fc005a00ef02fd816fc016a01670053805e404c2016c856fc06b403220565056580a6c15aa01c700e18068c03660203013080a540a5200a7029c817fc025e05ef005a80194043e05bf00ba8059a15bb024102b782a24038e060100d742b6e035a019102b282b5404820237011a809bc049a0ad9011f816dc047a023b02ec806640ada01c700e1806e403760203013182afc054605290053814e40bfe012f02f7802d404320065010f816fc03ca016700e48178c0b0205530106805c215b301050118808d4035a019102b282b5415ae0241011b815bc0aae0a8900e3817b40c020603010b806e403760a8501518098c05520111054b82aa215af0241011b808540a62052f00e380a5c0c0601af02db80a940bc1) (ReplayFast.packedGroup 3 0x21700df80684037a02b70132804440a3a0527000182bd4056205f9015682c2c002e0af700938048a1617026501258149c15ea02b1015980944049e02730110802a4015600ad01578073415f20b090090808740a76053705818158c05560683000d815340a96001902dd80834002602068584c149c024e0125000c8083402ee017900eb808240ac60007010242c1e020a024b014380a74032a055700d5814c415fa0aff0106805b404ca051d002d8149c00060019000d800e4024e0b0502ff814e4160602b10156817e2160b024b01438099400060527002d80acc04e20225058080ac40bf202ad05818048400920541001b800cc04520547037d81bfc01f600e502e942c0e0a4a05b90003800021603))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16f01328147400b6052700018006402aa001b001c802dc024e0b110158814e4162602b700fc807c403ee022d05828047a16270111058742c46044601d100fe8177c02e601d901048086400090b0f811980ad40562053902f48029c016a022d00a88087c045e01f48586c064c0496018f01438155c053a01ab029880acc04e2024f011580414160e) (ReplayFast.packedGroup 0 0x2c56056a024b01438155c0356025101158083402da))))
def a2 : List (Nat × Nat) := [(1390,0xe206a03380c105e02ec16a0b00568280080035), (1394,0x3e01780ba050027412808003f81f40f207403400f807803b01c00dc06401c), (1400,0x7101e40f1073030415a0a804e82000c804001a80c005001c), (1402,0x1f009e04001fc0f207603a018407c038010007c02c00e), (1404,0x10007903841bc0d00500274124060), (1405,0xfe07e03c817c0bc05d82c814009d04d025007401c), (1406,0x3e01e40c005f02dc16a0ad054028013a09004001fc0fa07902000e806e03501800bc05001c), (1408,0xbc04b81f00b7057027810007e03c81d00e407003481900c203801b80c005e028011008003e00e), (1409,0x8802400b204d018008002200e), (1410,0x5e025c11007c03001780b705a82b815a0a804f027412008003f01e40e8070034819008003801b80c005001c), (1413,0xf807903c41800bc05c02a014009e04e825812809004001fc0f207603a017c09a04001f00e8070030014007002c00e), (1414,0x3e01e40f106002e016e0b505882b41500a004e82000fa079032010007403701a80c005001c), (1417,0xbf05e02c00f807603801800bc05402000fe07c03c810007c03801b80a004001f), (1418,0xf807903c41d80c005d82dc16a0ae05682a014009d04d824010007c03c819008003801b80c005001c)]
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
theorem newAll : ∀ j : Fin 327, wantedMask j.val=get4 s3 (outRef j.val/2) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Tail,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.c6Left,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh,Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6Fresh]
  decide +kernel

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h
  have good := allReplay (seedInit f h)
  intro i hi
  change Replay.Sat f (wantedMask i)
  have ne : wantedMask i=get4 s3 (outRef i/2) := newAll ⟨i,hi⟩
  rw [ne]
  exact good _
