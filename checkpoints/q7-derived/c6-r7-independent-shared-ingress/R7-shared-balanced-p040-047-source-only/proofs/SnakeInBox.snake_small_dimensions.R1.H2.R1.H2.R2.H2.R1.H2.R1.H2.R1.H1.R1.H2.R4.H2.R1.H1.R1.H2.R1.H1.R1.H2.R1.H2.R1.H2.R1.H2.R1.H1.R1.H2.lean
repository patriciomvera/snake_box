import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
namespace C6SharedPacket
open Replay ReplayFast
def refAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x172dac86ac05131488514157090315688fe352cd4a352445c1174475119845f25949600f603f10f74ac11088ac52b0cabe2af4abc6abca770bec303293c8e5254c966088c221256421d047011904501130b102ce07f01f607d45ba07d01f307c85b603d80f215480ee03b454c03ac0ea else 0x423025d422d08a4140146050413f416d05904f105204e10514138137413504c6bd1ae16b5c81134988583470856347ceb9215ceb71ef8c681f00c811eece6031e4f0d2e08b801dfcdd32dc4ee02decdc83ae86f13afc70f29d07002958dc31c18a673940db01bf0a5224e458116185cd) else (if page < 3 then 0x16a459f169d0a64dbd0a2175929e6c3104014b453814c90604a6d05f4a7529c4a652984a5db0b6b3448d123849e12591896c29afd6b303fb0ff0409101043610d105c4609188460517c6bf1af56bb5ae26b61acb6ac903a0cf033e0d103400d8908e09a82670995099098d090097908f else 0x457d15c529915d52c1b2a6c95b1d6c59b0e6c05af76b95adb6ad483920e884020f540549893701f2125749552521f2c7ca49807c5497936e1f1d36c494d36a4f651e41e311e31e4d3d71e491ee1e351ec4bf878f4bf51e247853bd47a07281c9c72e452114c6c71b0d6c01ada41e459e)) else (if page < 6 then (if page < 5 then 0x3b254cf3b14eca3b18ec839d4e7c3a0537639d13715680e7f4dd53734c24dea37bd3034c1d4ab55f1b306c3cd0134d0d374a314ed6b1550b2fdcc99325cc943285269325526c3294c965428ca449bcca03288b132e74baa2e70b972e911f52e6cba647e0b9a2e951f66ab89ca26cca88 else 0x5c78571600456c5b416cf5ff97fd5b38ffd403148a3fd94803fe55675209008521db386ccdb126c153ee3cf8f3a501940a6cddb356cc9b2d6c45b046b78efd3be4ef83bd4f1a53d55e93b64ee84f18ee75601b346cc5b2c6c41b036be5af16b9dadd6b45ab73a753873a78ea33a7cec7) else (if page < 7 then 0x5f799095f757da6474b3a2ced7c15ef98c95ef57c02ed57bf63198c52b6590527dc9f8281ca0063698be2608981637973025fd8d95cbc97e635d72e63589175ba96e824556e724696e624656e51a906a61ad06ad60f180260017ff60797fb60845e0177d820176d7205c7c5de607181b else (if page < 8 then 0x61b597661bd92c64b8f023c14f043ca4f1f3c919196174f266179966617d91865959176468ecc611184a610d84161198426120e483900e3e60a182c639182760a98e260958296384d913668d9236598ce60298cb60218ca654cd5f653594c5f44c26309cc3e30d17df32c4cac5f717db else 0x67357b447011c147311c6480920166e99f048019b866dd19a46619f1465d19667bd19567b99ed5d8d10d443917066d99ca42c10ae5ced0b442b57395cdd9c641a96f15bc10695bbd6ee5bb59b261fcfc73f3cfcc3f258874065012405d9833d38f4c3d2987064b597564ad8723dad930)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x4f4d3d1618d8684f9d86468113e84f99a3567fd3ea6931a024e313aa6141856613d8536135852615584e61518514d3934b4d213854e0538468f52cb4b352cf4b4d30f4c5931166fd31566f9310604131466ed2a8689d2a7689522a48ad23d48d17e75f917e349f17e65f957e267319cb else 0x5415931544551464c951764e1a1764d1a1364d9a1569fda8464814fb53f991f5409926682192269b1a0754059246819a7d63e98f963fd9e863f18fb67918fe63f59e6620d4685195464525549369254946929a484fd94115039a0e5055a106901a0c50598795041a116905a4e683d3d0) else (if page < 12 then 0x58e999558f563f665da57696564157815ee57c55f357b19926a0598157655dd576d5dc565d5a465e15a665ed5aa65f597965fd97a65f1980691997e561958d563d96a65b196f65a196e68e9a9164f1554556d559555d57255dd94268755756501a1b69e95766871a7b650da8369e5a87 else (if page < 13 then 0x66c1045669999d3d499943c219823928dad6528d4864a19132d7d9032aeca1b635494c62f08da1b6581916c57fa6cfdb416d11b456d19b476d39b4f5a116895a299a766ad9ac698da8c66a99ad6991a8e667167a59e167759d967559cd67f66799a26681680698163158b562c58ad639 else 0x47f51f347c91dc464116744f0ffc3fd0ff23c60f133568d58327cba22e78b942b54aca2a1097525d0910243c7371ca85645a21a9e59f1a9c58cda9a6a61a975671a96561d5656a195066a094eb698547e69693fe69513d54e35a3c68bd2e76889a0949359fa47659ec45e59da6711086))) else (if page < 16 then (if page < 15 then 0x22bc8ae49148ac22a88a8229cc492d488a4228864f189c61018185f417c45f01b3d60e13ed43913dc4f613cc4f138c84ef36384ee13b04eb28504ea1b204e858343c450e03c10f003bf0ef91bf0ef43bb0ee0d8c0edc3b60ed4a130ecc6c755a15665231488521548351fd27749d9266 else 0x40b4fa13e54f893e00e24388ce1a385ce153850e123840e0b3608d8135e0d7735d4d7235c4d6f35b4d663024c062fd4bf02fb4bea2f88be12f5cbc32ef4b202c78b112c2cb0a2c1cb022c00afd2be4ae92b84adf27689d827249c327049c026f49b926ac9a9268899e265498d58548b2) else (if page < 17 then 0x78843c10a0419105c0d9035c0d40ef03b40ec435c07301ca08a01fe079c1e4072c1c907180ef03600d3032c0c709d014b01d9b736d8db5f57d15ad5479427508d3274c9931b4ae52b84ad12ab4861216484120b46b51ac46911a1466d0e743950d6432d0c943090ba40dd03440cd030 else (if page < 18 then 0x477d137493d13e476d02c2b24ee32b20ac73494a502938b6d2db0a253188c6128dcb60228c85e1b906e11de07761ee07c31e1c41a10605534f24ee91f347941e4478513d04e7139929134fc86b34c486221503680d7835710e042d106c35213204bb0d4c41513384b912a84a807a01e5 else 0x5fad74362298855db57c95f0d7bb5fa17e15f657b55f817d75f5571a5c617165f096c35b056bf5ea57345c8d7175c557085bad6d55b4d6c25b016be5cb171b5c316e45b316ba5a752a4357157f2b4cad246494dc53690aa42a54af529d58253894b446352a146312a04ef1288450d142))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0x670d9c269b58d06705a6a6a01a7669b99f668ad9f3693d9f568a99f468a5a4b68699de67759fe67f5a0b68299fb6431956662d90b655598a64f98f1645991564a988960f983d60d983a61cd7d85f59824608d7d461897b860197b65e1998e5ea97a861e1871619d86161657f35fc57ec else 0x50b8a0f39a8406150162e4ae91b048d450e1164b222088a0d5e4035b3f203e8208c881121048528105052734a091af43f92828e3b2770e2664006af4b5d55655613525e146ab2e4c01420a12402a7c72c68b9a2d6565a2c6a49a90643991164419f867dda7e63958e8639d8e6675da70) else (if page < 22 then 0x16115485e48fad49247e1551c0165e28e4e5d1d4724f60e9b5d1574e0d241c54c2cedc5324b425fe144e587d1c8296c5b40e0c37f499c9d255748be3a397953d0ce110bb08411accea40d04c8b5e6943e3bbcfd0364d3da20acb862e293864b50fc656d59e9588d78b0b257934ca121a else 0x55ed49d527d49e28687a3227489b22687b31dcc7723b74dab36a93b94eed24b493112f51f56326dc9b706dbdb6d6db1b6b6da9b676d99b646d89b5e20e1467517828c0a2d6702df9553391d1d8286446e11acd9b230ce2d1fbcfb61aa4e3f3664a0e20113f5552889158d8b5b15e47f2)) else (if page < 25 then (if page < 24 then 0x4f2ce1c5ca04ff06492224de06051a551131c28de02d2c49b39097981f9cb8d16cd5f7590c94f25e85da56294d6223c88e221c88322088800e3838c00080190060017234844511183cf06502870a4028d0a481a906941a106881aa06b01ad0690086021008a02300800e744e5011c15a else 0x47143511b190cf474d448303d56310dd74620dd4ce5580c583cd85032bd97034cd002964088c22d956e235d96a136553502e3c77b5a996e108492313bb8bd15b18c8e0f8578d50305371178b405ac12ef1674bd432289d3573d78337b57ac4bb01595bd12eb1290004470c5a014b0681) else (if page < 26 then 0x500953521a910a5a782b80d1922e0b8d23748e0463167082e14fd1615e20d2f3e64f9a2ff8bcd2ff4fa503f553744416272ffcfe34b4906834d8fc24160d355a9567201f858a06754c206fc82d0bdc1af09e0fbe51759483ce0fa9148c4693e3cf903620fbb3eb1741280958809b9232 else (if page < 27 then 0x55924a4b44a8f0f8cf4d10a841129c14565518211283148e31f0d1b34ecd2b34b4d2c4254d2a34b974c5d552470d0c269026852b0fd40f107ec9f503a021803e00e404380e352d8d325decc2836b8d9027cd64c4fc521d48b469358849ff5c092c1008d6fb2cb11630d145e9429cc4e else 0x512cb891b5825a39b578e2e4535361f083321306e73f0c1663ed177163a4fb30a00fe90e11a8f6a757570610185550556134cdb750e6826d4db56fc056c597556960a0eb955006b8035323d55c4b4049d22e478b2d8449c1b8179644255d31c0c5a5554482f67f13e13ee0fb73b60efc)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0x4bb58a03b518af62b4f7b22553793de902a40a104262b969041fd082420108141110412dfd6a808e034c43b18d443b8bc143b432e5dc16b92ea12bb2ea43132e8086e08b4ca946e118426b11cb48f11c20f643da46709f1261c5751d441f05094c373c054b5514c70b3fa193a36812f0 else 0x278068506791ce00dcc4708145eb08ac2061ab11bc06256c510841b34578196472847700cc03448918a81a6c34b6240661198d13619e00fc233c0504094ed540996992e38afe3060842005504b1a782e5206d52f5bf402c36ed8b20a7533e554874854a589d5d909ce284516e62c58b3) else (if page < 31 then 0x39c0684cfc894440d1242731104030575049119490afd5620ebd6c41b1468b593834a11c8f8d0d94255550d644414c26411c49ad06c52132ae8bf326f005d05ec662059c036226004f5578b2a1d74461278c1b63f9d37459796bb26e96bc0ae91c759b020a05dd64807102515b7d89b else (if page < 32 then 0x4dec5a322fd241595c5aa594022e1a2554c2a55305596027259a8832389d52b55110ab39bd1b6270952d1ab905a5ab035620d422543cd6ad2784b26168884a5d20642082418a47996c827d02715b291b41e74958606137a553569a5dd464d030d49b526523b046c7525bf89e81d05654 else 0x2668e2165812ee5be05ed490cb511e9839c627014536b0a945a7092e26f8a6d6268a9820a58a214d014314d48271f45549349c8253cc41424c209911e7989e21bcd984ba18371dc46cd3af95a12149489448952a543ca9648453fd14586092578e13156c07b2124e0e26409ef20585ea))) else (if page < 35 then (if page < 34 then 0xe879c051c17a19fc692552c6912298d8646b949760e49c62790b965a516d805f90b627641e307209891f50b475304ca65000a15263c9fe362c2001b2974b34649a027941c119106cb31316e306353881d948785240c6e1b6161d038161e3218c1a264cbbc6484e371f54d1a2694d69 else 0x827e0ad7f05ffe8081feb7eee0bf830e07a81c20917ecdf9b7a75f067e4df977b49eb67e7df747c29f2a7e65fa67ca1f9677d5e4879a1e6d76b1e2d76f1dff72c5d22747dbe37555d3e6e91d647089d526e95ce073e1c216ea5bb22314b8512c4ae55480b8b628c60018318a41a2867e) else (if page < 36 then 0x8c5e2198c1218a88ce2fa8bf222b88a622c87d625f8942208897a29a87c22b4896e1e287e21fd8c3220785ce13f86de169896a29886562328c2e2e487aa19a86f61bf83860e689b6102876e10083f60da8bda2e58c021ee86661f2875e1cc87662ff85d22f98a4a2947efa00b7ec6087 else (if page < 37 then 0x8d9e37d90b64b3901e42c8d6240890be41b90ba43094a647f8f2641a8ce646e9532350903e3eb8d364f791123558f1a543915e3f291c63b193823a093524ee8d664cc8cc653c951247490763a88f3a4d394924b58ce23a3931e53292024e5912e3d98d1a31b868e11187163278bde21e else 0x953634c8d0e43190ca4639196365902e433902a47e90324d5908a47b91f647c))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x21501910c706901b1071350b50540cc0ed01900b0401b60321031c80d40f718e1b81bc10900f1040f40bc1000cf07f14714b1cd08e07810201402101d07a3650ca05012400101e01008f07517208807d1740ad0e816b16d16f16e03a0fa029 else (if page < 2 then 0x1660e30ac0e213c0d014112f11402e17f18c0d319e0801481b209b03705517304110f09e0710120af05b0b21c508701811d12809f0a40c818d0f00de01f0dd1810b912517c12206311b0250a611e01c05200a12e07c14f1061b715d1560d8065 else 0x14214317900705a17d0a008b1530260281261131150081e405f1e503d07b12d0f105c0a20db0e418f0730ae0bf0d506405d0c603016809a0fb12912c1550760940ee03403f06219706b1a20ba0391c713300c1161ae0bb02b15713f0fd1d0145)) else (if page < 4 then 0xb600613e04904c14603316c1671371191400c312302700506d09c02401a00400e0f30220a91b517b1ac1ab0c907909311006103517609806715a10c12a0e61840e51980e10b318a0030000770130170311200cb1170150a113200d0d712706f else (if page < 5 then 0x6c1e90c104800918b03b0ce1bb08602d02302c1bd08403c18503e0d10681951a91b40381e708517515819417819f95209908a0ef1830dc1ba15e1aa1a81bf1e604b0eb0740820a810a0960200360b10b40570590111051b10d208c0561a40b8 else 0xec14a02f0441be1381700e013909002a0f50f610119917e08306007014c0f20f81490460d60b00430421110450cd11c1121711ea016)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x494b95b309c809192836c31ba937c8bd949db09da6b3342d6400b578ad89ced9a3a0310d2b8402e4b1d3b0666065d018c196619a0e0f133a986891912676b15e3f9e0eb678fc22ce else 0x10590144756059c21b66a581b1252590cf5160591df3f47d90772c6d59080a028245bd5257d913ea9322ee116484c08d836b212ac813b2592c8fb8a591f93cb25328d60a4d20d431) else (if page < 3 then 0x51592c82343234a900b23fc6f0a6898e174a32a8c107db2591cf10b2136c85cb22a18ab92e9a2c8ee3726e3edbb243ac89570592c95a07072c9035c47ac80b30cda4d31a9c46c871 else 0xb259105644d006c94e15d5eb02474d3d54598ea50696389d92c807b2359a8a63f1f1a55cb2160ad1b53d92c8416152d422c39c125a7a10ce28a3564051c45b1e27ac96479d927b64)) else (if page < 6 then (if page < 5 then 0x41bf6c87bb2592b75e7b590716445312c9643c1215698b235d325e60ad0a61279146c8c9b2130bf4427d91eb6463a21647759d0e8edf34d92c8d8b243c4f641c9160c251706aac22 else 0x3ad51745272d917b22b23724a0935832855d0200c0af803592c89c7b9fec964b2592c964b24648764b2366c924421092f645bd92c83e23592c9500f58a9a700fbe901645f2fcf2f4) else (if page < 7 then 0x8b57e64289bc6ac829220c1cd29b21be0b64b221ec8e471c625517b2592c901b223ac964909cac964b2592aad3485925723b25907b64528a8b4749d342c964b25925ed58e590ab64 else (if page < 8 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b25067d6493c555cb0b2592c964b2592c964b2592c964b2592c964b2592c881b25903b64b2592c82d45d90c564b2592c964 else 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964) else (if page < 12 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else (if page < 13 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b25902b64b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964))) else (if page < 16 then (if page < 15 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964) else (if page < 17 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else (if page < 18 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964) else (if page < 22 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964)) else (if page < 25 then (if page < 24 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964) else (if page < 26 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else (if page < 27 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964)))) else (if page < 33 then (if page < 30 then (if page < 29 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964) else (if page < 31 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else (if page < 32 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964))) else (if page < 35 then (if page < 34 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964) else (if page < 36 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else (if page < 37 then 0xb2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964b2592c964 else 0x482c964b2592c964b2592c964b2592c964b2592c964))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 19 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x7701b80cc02f35094cd42333405a00f007003501900900293405a01d007803801a80c80293405a01d00700350190090029d407a03500af501e80d404bd406a03300af501a80cc04b6603701a80cf980dc06a033ec06e035019cb815c03e01800bc0540260074b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b815c06e01f00bc0540260076f01f80bc04fbc05e02b013cb015806c01800b40540240064b015806c01e00c005a02a0064b015806c01e00c005a0240065681b405a02bf405a02b006d581ac05e02bab01d80bc0575602f01680af580bc05a02bec05e02d015ca4233e40d2039014ca015006801c00a404c0240044a015006801c00c00520240045481a4062029d20310148097480c4052027a703380bc04f4e02f013801f380bc04e007a701b80a404fb80a404e007a501a809400b4a02d01280175014809400b680a404a0058c016007002000c80580280088c02600b003801000640280089701b805c00f5c03e017003ee01f00b801eb80dc0320179700c805c00f5c032017003ee01900b801f700f806402f2a05500a80165406a015002ca815403a015aa01d00a8017500e805400b5406a01900ad500c805400ba806402a005,0xe670e390e230e0d0da90d450ce10cb30c850c570c290bfa0bcc0b9f0b3b0ad70a730a0f09ab097d094f08eb0887082307f407c707980769073a070c06df06c9069b063705d305a405760548051904ea04bc048d04600431040203d503a8034402e002b102830256022801f901cb019e01710142011300e400b60089005b002d0000) else (0x63813c0920479e049023801f3813c092047ae04f024811ec8154092045c502a811400b940aa045002e2813408a005c502a813408b940aa04d022e2812408a005c502a812408b54092045002e502a812408b8a04d02481166812408a005ca04d0248116a8134092045a084de8212fa084b6800c0040010407c03c018008304102041018e08104072021c102080e40630407a039010e0810407e031c102080fc0730407e039010c101f80f4073fc07e03700fdf80fc06e02ffe04101f807ff810407e02f8203f017807ff810407e0378203f01d80bef40fa04101ede810407a02dfa04101e80b6080f405a01dbd02080f406be80ec06a02dfa04101e80ee080f407602d8203d01d80d6040f204101cf901c80a40337207902080e7c8104072019f204101c80a7c80e406a019f203901a80a7c8104072035f203901b8067c80e406e029f204101c80dfc80e406e035e406e03500cf203701a80a66c0b603b00f8070037019009a6c0b603b00e006e032013005a6c0b603b00f8070037013005bb80fc06e017,0xc1f0bf00bc20b940b660b380b090adb0aac0a7d0a4f0a2009f109c3099509660938090a08dc08c608b0089a0836080707d807a9077b074c071d06ef06c1069306640636060805da05ac057e054f052004f204c404950468043a040c03de03af03810352032402f602c8029a026c023e021001e201b40187015a00f60092002e0000)) else (if page < 3 then (0x2ac0d603b01780b0057029005aac0d603b01600ae052023005aac0d603b01780b0057023005b5c0ee057023eb81dc0be057ee057029811ef815c0a6017ee05f02b814eaa149aa03500e805c02c01540a4044aa03500b805802a8148088014aa03500e805c02c01540a4014aa03500e805c02c0154088014ea0550298117a81740aa053ba05502981174c0b6057029f302d815c0a7a605702a814f9815c0aa053b605702a814e9e149a784a69c06e02f014009e04a023003a9c0ce02f014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0de04f025d342934d0a0d342534c06601700a004d02501100194c06601b00a004d02501100194c06601b00b805002681280194c06601b00b805002681100199a06d0268037340ba04d006ed02e813408b9a0cb026812f2c0d604f025e581ac09a04bd604f026812e92141a484de92135a484be9212da484a692119a403200d0058028012408c044a403200b00500248118088008a403200d00580248118088008a403200d0058028012408c008a403200d00580280124088008d20490238026c815c092047c702b811c00f8e04f023801eb813c08e007ce057027811f1c092047003e3815c092047ae049023801f3815c092047,0xe8e0e2a0dc60d620d330d040cd60ca80c7a0c640c000b9c0b380ad40aa60a780a4a0a1b09ed09be09900962094c093608d2086e080a07a607770761074b073506d1066d060905a505760547051904ea04bb048c045e04480432041c040603f003da03c4036002fc0298023401d001a201740145011600e800ba008b005c002e0000) else (0x1e40e2069024f90348194093e40e2069032f9034819c093e40e2069033d842af610aad8429f610a6d84293610a0d8426f61097d8425b6108cd8010006102f01700b00500105801c006102f01700b00500105801c008003081780b00500105801c008003081700b005001070837c0c205fdf03f817c09fbe07f02f815ff817c0ae01fdf02f815c09ffc0be057027df02d815c09fbe06102f807ff81840be01fdf030817c09f840be04f00fff030817c09fbe06102f815f0817c0ae01ffe06102f815f0817c0ae04fc205f02d815f841ba06102eee81740aa04dba0550268077e81740aa04ddd030817403bba07d0308177e81840ba01ddd030817409b840ba04d00efd030817409bba06102e8157081740aa01dfa06102e8157081740aa04dba05b02a8137e81840ba05bc205d02d8137c8164092019c20590248067081640aa019c205902a8127081640ae049ab853eae149ab8506ae12dab03580ec05e02c015c0a4046ab03580bc05802b814808c016,0xb810b530b250af70ac90a9b0a850a6f0a590a430a2d0a170a0109eb09d509bf095b08f70893082f080007d107a207740745071706e906ba068c065d062f060105d205a405760548051a04eb04bc048e04600431040203d403a503770349031a02ec02be029002620234020601d801aa017c014e0120010a00f400de00c800640000))) else (if page < 6 then (if page < 5 then (0x7c81e40ea039f903c81d40d3e40ea06901cfc81e40ee039f207703480e7c81dc0ea039fe07702b80dff81dc0e6037f703c81dc06fee07903b815fc81dc0ae037f2077033815fdc0fe07903bff03c81dc06ffc0f207702bf903b81cc0afea07903a8157c81d40aa035f207503280d7c81d40ca055fa07903a8157e81e40ea065fa07903a81cee2161b88526e008003881b80d806802800c3c40e2069018c081c40da031f103881bc0a3e207103781b6de127f107781c40df6e07701f80e006f035019805dde06f02780bff81bc09e02fde06702780bff81bc0ce02ffe06f033813f781ac09e02ffe06f035813fbc0e206f017f1037813c05fde07f03881bff81c40de02ffe071037813f881bc0ce02fe206f03580bed80ec03e01c00da06a03200b3b40da04d016f681f40da02dfa06d02680b76819409a02dfa06d03280b7e81b40ca04de206d02680b7e81c40da02dfa0710368137681ac09a02dfa06d03580b7e81b40d604db4845ed00e803c01c00d206603200a2d00e803801a40cc06402400a3c81a4092029,0xc3f0c100be10bb30b840b560b280afa0acc0a9d0a6e0a400a1209e309b509870959092a08fc08ce08a0087208440816080007ea07860757072806f906ca06b40685062105f205c405960568053a050c04de04af04810452042403f603c8039a0336030702d802aa027c024e022001f201c401960168013a010c00f60092002e0000) else (0x27c132097043da826412a015d505a826412b32095042805754132095042da826412a085d504e826412b6a09d04c825674132095042c04102061020c04102079020c04102079030c081e40c20418103c81c40c30207d0308106040fa079038c081fc0e20618103f81e40830207f03c8186fe179bf8586fe149bf8506fc0fe04001fc0f4076037017afc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fbf81ec0de05ffe07b03b817efa179be85c6fa161be855efa149be8506fa12dbe03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfd03e81d407bfa07d03a81b7fc1f607f03dde81f407e03d81c80d405a01d7d81f40f603bfb03e81ec0b7fc0fa07b01dff03e81ec0e7790b8de42c3790abde4293790a0de426f7909ade425f79096de42537908cde010007903b01d00d005801c5e01f008003c81d80e806802c5e01f007903b01d00d005801c5e01f008003c81d80d005801c5e01f008003c81d00d005801c7c81e40d2039,0xc4a0c1b0bec0bbd0b8e0b5f0b300b010ad20aa30a730a430a1309e409b509860957092808f908ca08b4089e08880872080e07aa0746071806ea06d406be06a80692067c0666065005ec0588052404c004910462043303cf03a003710343031502ff02e902d302bd02a70291027b0265024f0239022301bf015b00f70093002f0000)) else (if page < 7 then (0x3bc15e0ab047f782fc15e0abbf05782ac11f5e0ab053823ff41da0bd056de02c015a0aa0520230059d80b005682a814808c0167682f415a08ded056829411bda0bd0568296f415a0a5046f682b415608dbd05682ac05b7a0ad0558237b415a0ab052de82b41560a5eb05682ac057d60af05682aee01600a90530290110028e805802a414c0a404400a3a01700b00548298110028e805c02c01520a404400a3a41720a9053f482a414e0a5e705b829c04f6e0af053809f9c16e0af053f382a414e087b7054829c04fce0b7054829edc1520a7043d782a414e027e705782a414f5e0a9053821edc15e0a9053da829410a025e505a829410b6a0ad0528216a414a085012f282a414a085b5054829404b6a0a90528216b41520a5012d682a414a085b8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018d905c8284133b20b904c82576414209904adc8284132095d9050826412f4209904b8257641ae09904beb826412e017b704c825c02fae0b704c825e6412e08700beb826412e087b704c825c10f3e09904b805f5c13e09904bdb827c132097,0xd460d170ce80cb90c8a0c5b0c050baf0b800b510b220af30ac40a950a660a370a0809d909aa095408fe08a80852082307f407c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a60477044803f2039c034602f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x1820bf057827ffc1820bf05be082fc16e09fc105f82dc15f820bf05d82bf0017a0ba05a02b013803cfc06002f41740b404e00f3f01800bd05d02b013803cfd05e82d407b7a0b504e80f6f416a0ad01efe82f416a0adbd05a82b413b820bd05680f70417a0ad04efe830417a0b5c105e82d413b820bd05a82b7f417a0bb05ade82ec16a0adc105e82ec15b720a904c80e7e41720a904cfc8304172099c105c82a4133720b50548267041720b504cdc82dc152099c105c82dc133ec0be05c02dc1640a601b7b02f81700b7059025806dec0be05c02dc14c09601b7b82dc14e097f705f82dc12fee0bf05b829efc16e0a704bfb82dc166097f705b82cc14f6e0b3053825efc16e0b304bdf82dc1660a7bc05c02d41640a404a00d3d01780b805a82c8128034f405c02d41640a404a00d3d01780b805a8290128034f505e82d414b7a0b50528257d416a0b3052da82cc14a095bd05a82cc14be60bb05b82cedc16a0b3019f982dc16a0b3bb05b82d4167dc0be05802bc1540a60475f02c015e0aa053023805ddc0b005782a814c08e0177702f81600af055023805ddc0be05802bc14c08e0177782fc15e08fef057829c05f5e0a704780bfbc15e0a7047df82bc14e08f,0xe090dda0dab0d7c0d4d0d1e0cc80c720c1c0bed0bbe0b8f0b600b310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce089f0870084107eb0795073f071006e106b206830654062505f605c70598054204ec04960440041103e203b303840355032602f702c80299024301ed0197014100eb00bc008d005e002f0000) else (0x3bc1a20cf063f603701a00cd0650310119b80d0066832818808c02676034019a0ca0620230099d80dc068033419408c0267603701a00cd0620230099da0cd06281377419a0c5026f6837419a0c5ed06e83341979a0cb0628137b419a0cb062ee83341960c5eb06d832c097b60cf065812fac1b60cf065f5833419604bdb066832c097d60db066832f3c19a0cb025f5833c19a0cbdb0678334197d00d8068032418c0c40446c03401920c60620220091d00d00648318188088024748364192049e906c832418bd20d9064831f9c18e087023e7831c10e047e7067831c10fae0cf063811f2418e087023f3832418e087cf064831c10fce0cf064831f3418a085022f2833418a085d5066831410b920c50428117941920c5042ea832418a085cd064831410baa0cd0648316000c105f02f01700b00506082f81780b805802800810006082f81780b00500102000c105f02e01600a00204001820bc05c02c014004080830417a0a180830417e041c105f82c4083820bf05e81070417e0bd05cff030017e0ba05b027807dfc0c005f82e815c09e01f7f02fc1740b6057027807dfe0bf05b827ffc17e0b7057ff82fc1760b7bf05d82dc15ffe0c105f827f0417e0af01fff830417e0af,0xe360e070db10d5b0d050caf0c590c2a0bfb0bcc0b9d0b6e0b3f0b100ae10ab20a830a540a2509f609c709980969091308bd08670838080907da07ab077c074d071e06ef06c0069106620633060405d505a605770548051904ea0493043d03e6038f0338030802d802a9027a024b01f5019f0149011a00eb00bc008d005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x3f01c00dd06d035013805cfc06e83681a80cc04e0173741aa0cd04efe83841ba09de106e83340bbc20dd0668277f41c20dd066f083741aa05ddd06d83340bbfa0dd06d8357741b60d5066f083741b605dfd07083741b7c20dd06d8337e01c00d906b0350190058f906c82640b3f20d90648267e41c20d904cf08364192099f906c8354133b20d50648267841b20d504cfc83641ae099d906b8324133c20d906b8267641ae0d504cfb03781b00d706902580adec0de06c035c18c09602b7b03781ae0d206302580adee0d906b815f641ae0c702bef83641ae057f706f83641afb80d806a834818809402a7a03601aa0d206202500a9e80dc06a834818809402a7a03701b00d506202500a9ea0d504a8157d41ba0d502aec835418a055f506c835418bba0d906a8157741b20d5062ea834c18a055d5069831412bba0d50698157641aa0d3062ed835c1a6053f306d835c1a7e60d5069814fcc1b60d5069ef034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809ddc0de068033c18c08e02777837c19e08fef067831c11fbe0cf063823fbc19e0cb027f7833c19608fdf067832c11f9e0cb063823fbc19e0cb063ef833c1960c7,0xde20d8c0d360d070cd80ca90c7a0c4b0c1c0bed0bbe0b8f0b600b310b020aac0a7d0a4e0a1f09f009c1099209630934090508d608a7085107fb07a507760747071806e90693063d05e7059105620533050404d504a604770448041903ea03bb038c035d032e02ff02a9025301fd01a701780149011a00eb00bc008d005e002f0000) else (0x1fc0ef075039819c0ae0377783ac19e0aff107782bc0dfe20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833fc41de0e7057f883bc1ce0cff107783ac15fe20ef075833ffc1e20ef075c041fa0f1076fe83b419a0adf107682b40dbe20ed06681b7c41da0cd056fe83c41da06dfd07883b415bfa0f10768337c41da0e5056fe83c41da0e5fd07683ac19be20ed07581b7c41da0eb056f883b41d60cdfd07883b41d7f20e906482a7c41d20c9054fc83c41d20a9f907883a4193f20e907282a7c41d20e5054f883a41ca0c9f9074839c153e20e907382a7c41d20e7064c001c20de06e03601a00a08003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00304041c20d9030f083741b20618083841ba0d9e106f83640c301070837c1b3c20df06e8367801be0da06b033813c05eff06f833c0bfbe0d7067817ffc1be0d7067ff837c1b605fff06f836c19ffe0df06d835f7c1b60d7067ff83841be05fff070837c13fc20df067817ffc1c20df067ff83841be0d7ff070837c1b7c20df06d833f801ba0da06a033013805c,0xcd90c830c540c250bf60bc70b980b690b3a0b0b0adc0aad0a7e0a4f0a1f09f009c1099209630934090508d608a708780849081a07eb07bc078d075e072f070006d106a206730644061505e605b70560050904b2045b042b03fc03cc039d036d033e02e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000)) else (if page < 12 then (0x1fa0ed05e81f7f41da0dd05efe83d41ba07dfd07a83b40fbfa0f507682f7f41ea0ed06ec041fa0f506efe83ec1ea07dfc07d83c81d40da05d01ebec1e60db03dff83ec1d607bff07d83cc0f7fa0fb05d81effc1fa0fb05dff83f41f60eb8003e41ec0f40740360171f20e906c81e6020f907481e7e41ea0e903cfc83dc1d2079fe07c03dc1cc0d605b01dbdc1ae0b703bfb839c1ae0b7ff07b82dc0effe0f706b82dffc1ee0e703bff83dc1ce0b7f7079835c16ffe0f707982dfe41ee0d705bfc83dc1ce0b7ff07c83dc16ffe0f907b835fe41ee0f305bfe03e01ea0f207203500e9ea0d505a81d7f41ea0b503afe83d41aa0b5fd07a839416bfa0f907a82d7d41e60d505afe83d41e60b5fd07a83cc1abfa0f907a83ce000f107703b01d00d00587883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00384001e20ec0740340160070f107482c40e30107883a40e30107883a41630107883a41a3e20ed07481c7c41da0e9058f883b41d20d18083c41da0e9f107783a40e3e20ef0748346020f107783a7c41de0ed058c041e20ef076f883bc1da0e98083fc1e20ef,0xd2d0cfe0ccf0ca00c710c420c130be30bb40b5e0b2f0b000ad10aa20a730a4409ed09be098e095f093008da08ab087c084d081e07ef07c0079107620733070406d506a60677062105f205c3059405650536050704d804a9047a042303cd0376031f02c8029902690239020901da01ab017c014c011d00ee00be008f005f00300000) else (if page < 13 then (0x38a0c4e28113820c0df82fb7e03ede82f37a03cdc82e36e036da80d3660b2d980cb5e0aed682b35a02cd582ab5602ad480a34e0a6d3809b4a0a4d2809332018cb825b2e016ca8252000ff07f03f41f80fb07d03e01ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907303941c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383941c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e307103801be0de06e036c1b40d906b83581aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1aa0d406983481980cb0652000ff07f03f41f80fb07d03e01ee0f607a03c01de0ee07603ac1d40e907383981ca0e407183881c00df06f03701b60da06c835c1ac0d406983481980cb0652020fe07e03e01c00c00404041c20c1040c041e20c1040c041e20e1060c041f20f1060c041fa0f1060c041fa0f1070c041fa0f9078c041fe0e1060c041fe0f1060c041fe0f1070c041fe0fd078c001fe0fa07b03b81bc0be8003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f7f83bc17e07fff077837c17ffe0f707782fffc1f60df05fc041fe0df03fc041fe0f706fc001fa0fa07a03b01b807c8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e7e837417a07d,0x196a1954193e1928191218fc18e618d018ba18a4188e18781862184c18361820180a17f417de17c817b2179c17861770175a1744172e1536133e11460f4e0d560b5e0966076e071706e706b706870657062705f705c7059705670537050704b00459040203ab035402fd02a702780249021a01eb01bb018b013400dd0086002f0000) else (0x1fa0f106681f40e204df107083340e2061026f8837c19a07102f8137fc19e0cd03f813c09bfe0e106581fc0c204bf907883240f2071024f883341920710268127fc1c20c103f8184083e20e106081c40c2041ef07083040de061020ff83c417a07f03880f7fc1c20bd03f818407bfe0f105981fc0e2033f105e82cc0e203d019ff838415e07f03080bfc41c20ad038818405bfa0cd05681f409a02df106582b40e204b016fd83c415607b03880af2c1820ab0258104057c20c90548184092029fd065829c0fa04b013f0832c14e061025809ffc1c20a503f818404bfa0cd05281f409a025f906f82640f205f00cf08324132061024806784192095030812402b008203fe0feff81fbfa0fcfe81f3f60fafc83e3ee0f6fb81dbea0f4fa81d3e2070f783bbde06ef683b3da06cf08383c2060ef837bbe05eee8373ba05cec8163ae0d6ea8353aa054e9834b9e0cee7813b9a0cce68133960cae5812b920c8e3831b8e046,0xb150acc0a830a3a09f109a8095f091608cd0884083b07f207a90760071706ce0685063c05f305aa0561051804cf0486043d03f403ab03620319030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000)))) else (if page < 16 then (if page < 15 then (0x1c0060011eb01580479c0a302767013804790048011db00d804768034011d7028c05d580a30165600b004750028011e60260098018c004c01000316c09801b0062d013003400c57026005c018ac04c00b00315009801400628c130018fc04981f3f00f8013e00498183800c0013d602b004f3809c013c8024004ed8126036b601b004ed0126034b401a004eb805c013ac016004ea0126028a8014004e601260189800c004ff011607cfc03e002f80116060e0030002f580ac00bd402a002f3809c00bcc04581333009800bc8024002ed806c00bb404580d2d006800bae017002eb005800ba804580a2a005000b980458063f41f20f103e81e40e3f60f907881ec0f2071ff07e83840fe07d030ff83e41c207f03c8187fc1ea0e103f81d40c3fe0f107081fc0e2061ff07483840fe069030ff83c419e07f038813ff41e20cf03e81c409ffe0e106781fc0c204f,0xa610a3f0a1d09fb09d909b7099509730951092f090d08eb08bc088d085e082f080007d107a20780075e073c071a06f806d606b406920670064e062c060a05e805c605a405820560053e051c04fa04d804b6049404720450042e040c03ea03c803a6038403620340031e02fc02da0291024801ff01b6016d012400db009200490000) else (0x190048021fe03000f8040e00600180081a80c002a01033018004c0207f02d80fc036fc05b01f006dc00b603000db5816c05601b6a02d80a8036ce05b013806d980b602600db2016c04801b5b010c06dfc0b403f00d3f016807c01a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034c805a01200696804301a5b02d006c034fe05701f805df80ae03e00bb8015c0600176b02b80ac02ed4057015005d9c0ae02700bb3015c04c0176402b809002ec0057010005d6c0ae01b00bad015c0340177f02b00fc02cfc05601f0059c00ac03000b3581580560166a02b00a802cce0560138059980ac02600b32015804801656010c059800ac02000b2d81580360165a02b006802cae05600b8059fc0a803f00a3f015007c0147002a00c0028d60540158051a80a802a00a33815004e0146602a0098028c80540120051500430146002a0080028b605400d8051680a801a00a2b815002e0145602a0058028fc05181f3f00f8023,0xb650b430b140ae50ab60a870a580a2909fa09cb099c096d093e090f08ed08be088f08600831080207d307a407750753072406f506c6069706680639060a05db05ac057d054e051f04f004c1049204630434040503d603a703850356032702f802c9029a026b023c020d01de01af01800151012f010000d100a20073004400220000)) else (if page < 17 then (0x1f007801e3401b3405a00d9a01d006da01d006cd0068016d0068017a00d002cb005d600bf005c901480264802400f4802400f1c04e0078e017003c7007801e7007801e3802400f3802400f7004801e500a80162803400b500680162802400b500480161c00f0a005e005e046efbf45e7b4c593fe07e01f80f9f80f803e01e3f01e007c0387f03800fc060fc07001f00c1fc0d603f015bf01ac07c02b7003580c0056fe06a01f80a9f80d403e0153c01a807002a6b03500ac054fe06701f809df80ce03e013b8019c0600276b03380ac04efe06601f8099f80cc03e0133801980600266b03300ac04cce0660138099fc0c803f0123f019007c0247003200c0048d60640158091a80c802a01233819004e024660320098048fc03e010f800c0043d602b010f3809c043,0x9410922090d08ec08cb08ab088a086a084b08370824081307f207d107b10790076f074e072e070d06ed06ce06ae068d066e064d062e0619060405f405dc05c405ac057d054e051f04f004c1049204630434040503d603a703780349031a02eb02bc028d025e022f020001d101a201730144011500e600b700880066004400220000) else (if page < 18 then (0x30814409b4409a049c2051027d102781268813c09b1c087ec07602bf603f01dfe03b015fa03b015f102080c7880c405304062029e2031016c101880b7101680a7880c405f0406202fc405e029c405e02dac04784082021c202100cc101080670808403b0404201d8202100fdf01f807ee80f403b7403a00df403a00dba01d00aed816eec0773e01f9d00edb00ef601da6013b804ea013d1028d880c684043440634404388086880271004c2009a200dc401b0803740134401f8803fc013e00d8f007cf017803e7807c01f7807c01f3c01e007bc01e007,0x6b206910670064f062e060d05f905d805b70597057705560535051404f304d204b20491047004500430041d03fc03db03ba0399037803570336031502f402d402b3029e02890274025f024b023802240212020001eb01d601c101ad019901860172015f014c013801250112010100ed00da00c900b800a300820061004100200000) else (0x12a093d0058028011c08c044688286c414362089d1046d882368411ba208fb1047d0823e3c11b9e0af047e7827c11f5e09f047e7823c10f5e08f043cf823c10f9a0ad046e6823410b5a08d042ce823410b9608bc7053821e9c12e087a7047821e5c11e087c7044821f1414a085c504a82169412a085c504682169411a0859504682168c10f260878b043d182164c10b1608587042fb039814fb81cc067ec0ee073f606b015ef03580af781ac097ec0da06bde06d035f7033811f7819c08fbc0d2067ea069032f981cfac0d7ce067be05b025df02d814ee816c097740b6053be05d02df1030814788144093840a2049,0x77507600717070206ed06d806c306ae06990684066f065a06450623060105df05bd059b057905570535051304f104dc04ba0498047604540432041003ee03cc03aa038803660351033c0327031202fd02e802d302b202910270024f022e020d01ec01cb01aa0189016801470132011d010800e700c600a500840063004200210000)))))) else (if page < 28 then (if page < 23 then (if page < 21 then (if page < 20 then (0x1ea0e5062f6839418bea0ed072f4839414bd20e5062fa83a41cbe60ebf3073f98397ec1b60cbfb06d834f6c1a60cbfb06f836f7c1b60cbdf06d834f741b60cbdd06d834f7c1ba0dbf10708347c41a20c9e10688327c41a20cde10688337c41a20cfe1068833f4419e0cdbf05d82aefc1760b3fb05e82eef41760abbd05d82cefc17a0bbf106082c7c41620a9f105882b7041620adf105882bf841820a1e1050826704142099a104e82668413e099df05f827f7c13e08fbf04f823f7c13e097bf04f825e7c12e08fdd05e8276f413a08dbd04e82567412a08dda05d02781380920456d82ef6c1177608bdb04fdd827f6c13b7609d9f04ee9824ecc1272e093,0x7f107cf07ad078b076907470725071006fb06e606c406a20680065e063c061a05f805d605b405920570054e052c050a04e804c604a404820460043e041c03fa03d803b6039403720350032e030c02ea02c802a6028402620240021e01fc01da01b8019601740152013000e700d200bd00a80093007e00690054003f002a00150000) else (0x1c00860420183c41ca0b805a82a4110028bc03e010007903401600ae04101bd3019807d03881700a004d02200335016809c04a82100290007e83e81e80f106a83340f9a808604201533010c0840267f83c41bc0d0067831811c04ee006a02000e806102e01600aa0500220080029c00ce04001b80c205e02c014009e046010003ab010c0840167c038010007f03c81a00c205802b8140070020e805c02d415a0a904400a3ec1be0bf04e02481152e07f03c41de0ae01f00bc04c009ff06082f01700b00500102980cc05401b00b805002200a0019f00e004001e40ec06803081780b005001c00822e07203501980c80420117f033810007f03b01b80ae050027811807c00efe06702000fe07603701780a004f02300f801d700b505682a414c0880145c02d014009c04c825811008400c0053c41700a905302200d2028f107382e01520a604400a3e41c20b804c8258110018a6033019006c02e01400900440067c83c41700a90530220051fe0b805b82c814c09601b540218108028b6043021006df40be05e02ec1640aad806b82dc16a09904a0220031fa0f406d83601ae0d504a0153fc1e20ec0740340160070fd07883b81d00d005801c3fc1ec0db06c035c1aa09602b70837c1ae0ba04f027012408ad805b82801320940440062980cc03601700a004d02500b7901a80cc064021008802400a0030013f81c008003f81d80dc06102f01700b003e0107f83b81ba0db068033c11c04e8003c41d80d005801e40d2029b0038010007903081780a0019fb079834fdc1e60d3f507982cfd41e60d3fb07a83cfdc1ea0f3eb06582afec1d60abef07582afbc1d60cbed075832fec1da0ebe7063829fdc1ce0a7ef073829fa41ce0a7e9073831fbc1d20e7,0x13e913ba136412f31282123911d511a611771114107d0fe60fb70f200eca0e810e100dba0d490cb20c5b0bc40b2d0ad70a5a0a0409ae095808e70891083b080c07dd0794073106ce0678062205bf055c050604a20426038f032c02c802640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)) else (if page < 22 then (0x6b02d80ec05e02c015c08c03e01c00dc04c016ff07883a01c20b005781c2000da06082f81700b5058028013c0920454001fe0da06082f01700b00490228081dc0de067832818c04ea0030010004101e00e005a0208003c41d80cf05802bc0e115021008802400a0030013681820bf057827012408aa0030010007f02080f0070037ef06802c015e0a70500230111e20e106f0360182060dd06a81840bb7807c02000fe079034015c092038d006082bc13e08c0446783341600a004e82381114806401a00b005502681240114806401a00b00500278124010007fc07003741b40d404e01f40ab928c420ba01d68032418c0c404401e40e2069ec05d82c015a0a404600b37019a0bc05002741290007f83841b80d004f8182000fd07d03b01b80b503e7e83ec1ea0d0066831011804cbc03e010007903401600aa035014fc835c1700a004c8220030017fe07d03d81980c804201100780380120057203501980c805a02100e804401e00e0048015c00df06d035819c09e030813f041620700147f83c41dc0e807082c00e12c05601b007802d0150092800c0040010407c03c01c6d030417a0b504f02481157e07883bc1be0af04001fc0ec05e01f5b023410c04c01b46013006102a80e006a0190045801fe0df06782000c20580280083541700a004c8258110018bc03fc1ee0d704001e40d005801c5e419006802c014009204400453819c07102f014009e046017fe83681820bd04f02481150007083781a00c905002640c17c07e02000fa07903601840aa03cff078830417c0b80500103f41700b50590290128034fd06e81840bb6007002000fa06102c01340417c07e02000fa07402e013408202dbe03f010007d03a01b00b8041016d801c008003081780b8058fd07a03601aa0cd06482500a90006082ec1700b00500102000ff07c83a01ae0b804c81e3e81bc0dc06d83481950007e83e81e20db06682f00f9b40c105f82dc1380920455a02600e805801e00e006a0240100064028008da06082f415a09e049022b5810c08402b67021810804e,0x177f16e8169216071589154014dc1485142e13d81374131112c81299122811df1189112510b41051101f0fbc0f660f1d0ec60e6f0e0c0d9b0d380caf0c190bb60b870b310ada0a830a2d09af0973090f089e084807d70773070f06b9065505e4058e0538050904a5043403c3036c030902b2024e020501a1014b00b4005e002f0000) else (0x74307901cb8183a81cc0e403501980c9d08e060ea07201a80c9d08e060e607201980c9798ba20a80145d02d2828813c02200f5e82df8288045798b7a0a20115d02d382880456f0b4e09e00f5bc2c98270039698afa09c00e64c31182e8075890bf60b401a6222fc82d0069bb8d8a0da02d6c706d016b631a7419c04ed3e0ce02769e33a8320091bbc1c0060ed60fc03e6ee363ec634fec434ee9e33be9c33ae4c312e4a311e222fde202fce102f4df82e8da42bed801c007f03c81840ae0500107f83f41c20db06802800c10007f83841b80cf050018292050018008001c00c0045040a003001000380180088003fc1ec0ee06d82f80fd7c07e02000fa074030813407802d8003fc1e20ec06782c00e1ae0be05c02dc1640a601b4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707283901c60e2070037c1bc0dc06d83681b20d706b03501a60d2066032c1940267883241700a905300a25c0ae03f813c08202f013003a5c0ae03f81b8082030017809801de80bc05d82e016e0b504a00d2580ac03e81340780300168093d81b40be05c02dc16a09e04e025812408a01b50018008003f810407802f0107f83c41820b704c8102e016e09f04c8250110018f606082dc15e0a904b00dbf41e80b805a82b415209401a7402e016e0af0548220051e00c004001c40d806802801040780380180083f81c00df06d02dc13209702f4001fe0f1074034015e070bd81c80d40660320108045fb03f81f7b01a20bc05802b414802ce006b02000ec06102f01600ae050023008002d4006002000fa04101c00d4060020,0x1283125e120511b9116d113b10ef10bd108b105910270ff50fc30f910f5f0f2d0efb0ed60ea40e7f0e4d0e280e030deb0dd30dbb0da30d8b0d730d5b0d430d2b0d130cfb0ce30c7f0c290bd20b7b0b240acd0a5c0a0509af07b7076e070a0699063605d2053b04d7048e043803e2037f03290292022f01d80181015e010800710000))) else (if page < 25 then (if page < 24 then (0x2f80fc04001fc0fa07403881ac0b9f80b605a01e40ea036d706482bc152099043c6013005801c006402c014d7063029813e088043801bb81a00cf06302e813c09c049023811404efe070037c1b40d604f01fc0afe80bf05e02e016e0b5050026412808801a0063601700b7050026411008700c6c035419a0c906302200917807c02000fe079034016006e019bc03e010007903401600aa04101afe83b016a0b005682a411802ca703380bc057028013c0940490077f83d81760b805b82d412c036fd070837417409e049022a800c0040010407803b01800bc0414c06601b00b8050026811005b2e08400c005ff010c08403e7f021810807ea704200a004f520a7042009e6412e08400bfa82d40f2075f107481a6da07203501980c80420115a40e406a0330190084022a281c80d406603201080452703901a80cc064021008a4a07203501980c80420114540e406a0330190084022a5816807401e00e00480154502d00e803c01c009002a4e08802400a00300090030012660420110048014006002494084022009002800c0048b810804401200500180097907201d00d806803281100494904f017807c02000f805801d6104f017807c02000f805801d4904e017007802000e80500190c05002300c004c02000b0038018008003cb40a00300100038018008b0814006002000700300114d02800c004000e0060022f2050018008001c00c00455c10c046013005801c008003d2410c046013005801c008003cb410c046013005801c008003cbc10c046013005801c008003d8410c046013005801c008003de410c046013005801c008003df410c046013005801c008003d0410c046013005801c008003d241080440120050018008002cd41080440120050018008002d841080440120050018008002de41080440120050018008002c641080440120050018008002d7c049022802400ab24569049004ab4022810800a0025680450218014006,0x163615c5157c153314dc148613fc13991302129f124911d811671104109310300fda0f690f050ed60ea70e780e490e1a0deb0dbc0d9a0d430cec0c950c3e0be70b900b390ae20a7e0a2709d00979091508b1084d07e9075f070806b1065a0603059f053b04d70473040f03ab034702e3027f021b01b7015300ef00b0007e003f0000) else (0x3b01b60d0066831011804cad008a02480280135208900c6f83200c205f0247e838419a0c40568132000f907083701a009903077034017c0b005782801180870174001e20ee07603a00e16007002000f206102b813c01bc20cf058027c118088b0038010007d03c81840aa0500107482a40e2069ff07883a019e0c10385c00fe07103601a00a004101800befc0fe04001fc0f406e02b80faa80d403b81d00b805802b815402e014c105e02e01600af056829c1480a00460100059ae0c905b82bc110087f606f03601ae0c905b821c0ad5a011400a0030013e81dc0ec07583281552c05601c409a03c01800b4049740ae05602ac14408a01780b7f41b80b5050027410bf80f807203501780b805a829012807d02a80d3541920a404c8230110085f405e02dc16a0a404a00d3d81bc0db06c035c1aa09602b53019807102e014009a044016cb015807d03600c005a02400eea832415a0a904a022010bb80bc05a828013a085ab03580ec05e02c015c09e019003c041dc0e106c834019e0c6047013af80fc04001fc0fa07402d8154079820be05c02dc1600af056828011c08d043810005da00c905802b414008e042d3819c07f02f014009e046017df415806c01e00c005a02400670837c19e0ba04e0248115c20df03f817ea80d403e81ec0e806d02c01540880149702b80fe03001780a804c00eec06082d41600ad0520230059aa0c905a82b4110085bc03e00fa07903b01c40d005802ad581ac07f03b01600ae04f023005b0417c0b805802bc15a0a6050023811a04001753819c07f037015c0a004f02300bff01a80a803c81d4051f80f004081fc0f3b40bf05982781380920455e01f008003c81d80d005801aee02f014009d04a0232f00f803f81f40f206802b8156c90248114086009002800d9c0bf053823c114086bc03e010007f03c81d00d005702ae702fc15c08f045021801d6808402f01680ac04401e00e00480140060026e036c1a00cf066831011804cab03580fe05802b814808c016aa03500fa07402c015409a04400a6c030416a0a004c822010a018,0x17b61760172116ff16c3167a162315b31569150514bc144b141c13d3136212fe128011e911a0113d10fe10b510510fee0fa50f0e0eb80e620dff0d9b0d370ce10c980c270bb60b450aa10a4b09e70983092d08fe0880081c07b9077006ff068e05f70586053d050104ab044703fe039a034102f802870231019b013800d400630000)) else (if page < 26 then (0x1dc0d0067831811c07f030817ff41e20ee06482a40e1c00c004c0087c41b00c906202a4110048c40520250118088042d840a004d01800b404000e0045201f20e905481600a00490230023781b60cf066831811c04ed606401d80d006102c015c09e04900b0023b81d60de06d833c18c08e0277f83c41b60cf063023809d2e05701ac07c030017809801d5606b01d80b0057021805ac00e004001840b00570278083741a80b404a8248108014b805802a414808803c81a4093fe0fd07d82781380920456601300630007883b01a00c105c02c015e0a004602200e00408003c41d00c105c02c015a08d0380103c41dc0e806082e41600af05682340e002eff07883041600af05682340e00400174001e20ee05802bc15a0a604681c005d0007783401820b805802bc14008c0440103441700b404e026412c08401a806000b0007883ac1a00b005782b40e1d00d706803241880880244001fa0fa076035417807cf107703a01a00b005782b414c0a504701c005d7807c03581980b604001e40d00580260107cc1b80d806a8310128054d505682a41320880428117c41700a905302200d2031ff07883041700af05001033018a08502a013008be20b80548290110069018e202b41520940440216000ff07d83cc1dc0de05f01fad010807402200f00700350120050018008002cd816c07f03c8104070037013005b2010c068028013c092044013005801c008003c001e20ee06802c00e00698c02600f205801b8080032008003d801c008003f81840b005002780838019008003401840b0057028013c09202000452410c04601780a402c00e004001eb4052019008a03401600ae0550280124014008c105f02dc16a0ad0500102000e106e036c19e0a00307d03d81e80f306902cafc0fe04001fc0ec06e02d80fa000ff06d03041780b0050027012408a0204d016807401e00ec07003701a80525c0f1077833c15c03e01800bc04c00ef907083601a00c1054828012408a0300102000e106c03401820b8058028012408a0300103d01b40bc05c02dc16a09e04e025012408a01a4001fe0c105b82a414004080037c1ba0c105c02c014009204501038419e0b004c8238118088f106482e01520a404400a35016807d03c81d6900c803401600ae050024801fb81b60d0067831811c04e,0x1a3d19da19911962190c18c3185f17ee1798170e16ab165515f1159a153614e0147d14271405136012e2125811db115d10d210550ff10f9b0f440ead0e220dcc0d760d200cca0c810c2b0be20b7e0ae70a7609df0988091708a6080f079e070406ae0657060e05aa051f04ae043003a6030e0277022001a2014c00f600ba00560000) else (if page < 27 then (0x3901a80cc04d0248114084022009002800ddc0de06e836c19e0c60277a036c1b00d506202500a97807c02000f207603a01600532c05601f40d804101800b404800cfe06002fc17a0ae04f00fbf41e20ed043021005a00d9702b807c03d01800bc05a0260070036f00f804001e40ec06102480e0053fe0fd07083781a00cd0500182000f1074033c1600af0384600b005501b80d4062019003f883941700b005682a4110028fe07e03e010207e030f502b81560a204500ec05f6c0ae05600d8063e20ef06002a00fc031a603c41da0ad02e0134088031e006402000d006102a8134092031d5062812408a031d6067031c092047f00600104063c00c806282000fa06803081600aa049018f083341600ad04c8238111c20cd05802b414008e0447f838419e0c6057813a900c802c01540a004d0248118011d00d806483100ae047003da02100f205502200f00700350120030010005fc06a02000fa07403601700b005502200f0029f80cc04001f40e806c02e014009a04401e0033601700a004c822006a015002fc835c1700a004c822006e017003da82b41520a604c8220051f20d505c028013208801a806002a005c804301a00b005702480dc062026003c600b003801a80c4032016002e402100d0058024811006202400a00172010806802c0154092035018809000b90084034012408c0440188090028005f807803a41cc0d505682a413208804281a2c00e004001840b6058018ed02e8142099049022bfc1600af055029811c02ea0030010004101d80e006e035bb05c02d41560a404a00d2dc15e0a905202641100288003fc1ec0ee05f02ac13c09c04902280fd0007f83d81dc0e006b033817c09e03f017b6c1ae0cf066823810e04edb06b833c19a0c6047013b841ae09904a022010e0188003f41e80ec06e02ec0f9d00b705802a41480880146b833c16e0a9044021f341920c50430153200900120050018009ae0cf05b829811c088043f602f016a0b00568214059fa0f107703401600790348126900c803c81c40b00500248118011d00b004c01e40820390140063c41ae0cf057817c08fe20cf05f02bc14c02e,0x186617dd1787173116cd165c160615b0153214c1145e140713a3134012f712a11265121c11b81148110c10d010a110170fc10f6b0f220eb10e5b0dc40d2d0c960c330bc30b6d0af00a730a0f099209150898080e07b7076e071806b4065e0608057d04f2049c044603f00399034302fa02be0275021f01c9016600f5009200490000) else (0x7f83c41c20d704c8182f80fc04001f40f206c030815408202de106b82dc15209900c520190058028013c092044003de01f007f03c81d00b004101bff837c19e0ba04e02481154c06601b00b8055028013409202df606f035c1a40c605b82640ad0006082f01700b70578283e00fe07d03c81a00c205802b81540a0020b003800fe07103081600ae0209b02d80f205701f00e006e02600cc001fe0c105c02bc1400408b02dc13203600f006002e006ff07c830417c0b004c8103fc1b40c105f82f412408d0457c03a41cc0e406402a2000c105a82c015a0990206401a00b0050024811006002000700300116007001e40c205c02c0140083bb8afa0da0510278138092045016804401e00e0048015e9078fb41fbe20d006682b414008e0447f02dc15209904701f80920470036b829813208e044021c08e006f107703a019a0ad0387c83c41dc0e806803040e16007002000c205c02c00c7b51c0fb5021c0aa049022810804401200552019006802c013c092007d0067832818c08e030817c0afae0d505c0280132094044021eb4031816e0af04c822811000a0034d816c07f03b00ec07003701a805be41e20ee07603401600708003f41e80ec06e036816a09e04902280f95a01920c7045013c08e00afd07883a01c20cd05801c35810c07903b01780ae049013005801c008003e0010000c004a703380fe061028013c08c02ffd07883b01d00e105801c3d01b80d706a8310128054a703380fe06e02b813c09200e9602b00de06c01e00bc05a0270125f01f808003e81d00d80550208076500a805181a007002f016d3819c06e02f015c09e0490075801c0080030817809202000cfe836817a0b504f0248115d00e1068032418c0990440123f01f00f507903901a80b503cde01f007f03c81a00aa03500cd3c1ac07602f01600ae04600b4001fa0f10740334160070b0038010007f030816009e020fa06f03701b60d20678337841ba07d02efc83c41820be04c8103e41e20c105e02640812b07d01f80f607203501680757c07e02000fe07d03a01cc0d803c,0x179b175216d4168b162715c3156d14fc1499144213b8135412e3128c122811d2116f112610cf10450fe10f2d0f170f010eab0e3b0dd80d8f0d390ce20cca0c570c000b9d0b3a0ac70a560a000975091c08c6082f0800079c074606f0068c061b05aa055304ef048b043503d2036f030b02a7025001ec01960167011e00d500710000))))) else (if page < 33 then (if page < 30 then (if page < 29 then (0xda06b03501a609202b8157fc1ee0ea07202dc145bb8c4605a02100ebfc1fa0fb0730390145fe0fb07303901b60a2fe07c03c01820680300140090040ddc5930510108045cc0d6067031c10c08402bff03e01e00b003401800a0048020676326810b3a192c085c80d40640314108044f207503981c80a2a2049022810c084d6067032018e08602373035819c0c7043011b9819c0c8063821808dcc0d6064031c10c046e406a03301900c50227203301900c50420112f80fc04001fc0fa07403580f005bae0d505c02801320960440216500a803400e005e029003d201ae0c704381a00b00500248023a01ae0d006483041700b704c822010a048f607703a01ce0c60537883a01aa0c904c822010a048a9053821c06c02ee806a834019209904402140914803c81600a00490230110052008d006082c0144099049023811808ad506682d41520a20450217c41dc0e806802c00fa06d016ee03541a40cd05e82d41180880428152000f1074034016007d03680b6900c805401a00b005002300a00117c07e02000fa07a03a017005b2605b82bc0de03601700a004e022e8068031015008802b811c0500078003c41d00d005801fc0de02fdb06a834019e0cd04281336c1ae0d0067831811c04e025da82a014808c044021409a04902280a3b01aa0d0066832811804cee06b834019e0ca047013b6c1aa0d0067833418808c0264b015807d01800b40540240064b015807d01d80c005e02d0120033c41a204e0267402e016e0b505802a41440920450220051e20ee07402a00e004c01600a2c205e01f00bc04001f00b5401c80d4066032016807402800f0072ac0d603b01780b0057024805800f0007f83d81c20db06802f814007e0307f83c41820b0057829811c02efc06002f41580ab04e00f2e00f004001c40dc06c0344001c20db0678334140060bc03e010007f03c81d00b003700cd8010006102f01700b0050020c001fe0f107603a019e0b0fd07a02e016a0a404e82640697807c02000fe07903981a00b0055,0x170c16b6166d162e15e5159c152c14ed14971427140213dd13941358131c12d3128a124111f811af116610f51092103b0fca0f400ef70e940e580df50d840d140cbe0c5b0bde0b7a0b090aa50a3409c40960090a08a7082a07d4077e071b06b706460617058d052a04d3045603e50367030402ae02570200018f012b00d400710000) else (0x2e015a0a9053022010a028d706a828013209604280632010c06802c013c092046013005801c008003fe83b01b60cf06682300999c07203501980c804e021001800964c1740ae051027813802eb805b028013c09904a022010a03700c001efc1700b705802a41400990468214050018b805b02c015c0a9052022010a02f014001f541700b6050027813208804280dc030007d705c02801320940440063f41e20d50668214099a808502a001bc419a0c104c823810bfa0f106a82a010a02d0140036d810c07902b811807c03801b809801c008003fc03c01d20e406381a00934102800c005e020006002000fd80dc06a833419208c0264b815c06d03580f806002f0075401c80d406603200a000c004ac03901a80cc0640160018009fe0ee068033c18c0ba04e024811c08a0277e83d41d40e606a828b5416e0a9050026410e018a4033c1900c704381a00b00500248023fc1fa0fb07883a41520a2f807003501900b805b82801320940440160031f00e006c83501900b8050026412808802c0062000fd07882c01500790348130093a00b805802881400990440218108018c105f82d01520a704e026410e08401a806000b3405a01e40e603c01c00dc06a02498043806000988cb785a706d02e813c042d8c62305d01080758941b40ba0216602f415808d0450212f20cc03601700a004d02200b75819c0ac024811c059fe0f106082c015e0a904380bac00ff06f835c10006102c0140041da814409204501080440120050018009a80cc0438130092045d706a82e014009904380635819009704201d80d006102c015c09e04900c0023e01c008003c81a00c205802b814009e03801b8083fc1fa0f207883a01a00b005101c31815e0a904b022010f4409804902280300060025d02d81680b304380dc06bfa0f207883b41cc0a2e004001840b0057028013c06002f0100030011fe0f306b835418c09904b015bfc1fa0f1074033c160070ddc57d051016808403a01100780390007f83c81e20e8073039015a0a20387e83d41d40e605a828a881320920450227e41600af05682a414409904902280d2028e805c02c015e0ad054828812408a01473035819c0c80638127fc1e40f10778390145f20f207883a81d20a2,0x1976192018ca183317dd176d1714168a1600157614ec1496144d141e13d5137212db1285122111cb1167110410a110170fce0f780efa0ea40e0d0d760d050c880bf10b800b510af80ab90a870a3e09da0991092e08bd083d07f4079e06fa065605e6059d054704f104a8041103ae035802e50267021e01e2015800db009200490000)) else (if page < 31 then (0xaa03500e806102c015409a014002f4032413208402a0130090004ff07b036c1ae0d504c82580ada78b260ba05102781380420116b83401920c404c821c091d00d50668324132048f105b82a413208804381a4051d00d706803241320870246a02100e806102c015409a035012002000b9e0cd05682a414008e0447703781a00cf063028409df40f607a03cc1b60d50597002000fa06102c014009a04101680380110007f83f41e20eb07401c2b4052019008a03401600a004f0268124015fe0fd07d837816e0a004e026411c085e106b830416e0990440063841aa0b804c82140310007f83f41dc0de05f027813809204501fa900d505682a413208503401600a004900474034019c0b805b82c01520a004f023011408804300a001d0007083241820b805802641240880300102a0108049004d581ac07902f01600ae04601b801ffc1fa0f1077034015a0708003fc1f40f6070833815c08f04281fb581a80cc02b012408bac0ce024811c00f4e07f83c41de0a802f014008c0280077e83b01c20d005402300aa04902280a2920b7054829c10c04600b0038010007ff07e83c41d00b004302100e004e8003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681ae0d606a034c1a40cc065832802aff07883801820a6047018005dfe0fd07882c01500700270130051500840140012e815c0a204f027012408a04300b800df00e006b03501900b8050026412808802c0062881300920450218030006ce06301980ac04e023810800c004c9859305d028813c09c0114c0210030004fd07883b81d80e105801c3b01780ad0548214059bb8afa0a2030817c09e04201d00880392e057010407603001780b404c00ee805a82c015209904280a2900c802c0140092044007802000f6007e83d01aa0c904c82140f206102c01500a00418003fc1f40ee06782dc13808503f01e40ee057ff07e83e81e20ee076835c19e0a203f6d03401740b004c8238118085a403381900a804281a00b00490146a8310148099046021692050026810405a0200070023f41e20dc068033418808c0264001fe0f6078837819e0be03f6b02e016c0a004f026412808500c001ea010a0280034001fe0fa07b03b819e0b704e02140fd4807703781a00cf06402380d00580280138092008003ca01800a8034010007002f003ff836817e0b704e0217a81cc0e405d82dc1660a2,0x1be01b6f1b0c1aa91a4319ed19a4194118eb1861180b17b5175f16d5167e15f11574151e14d5144a13bf13011276124711d61180110210b9107d0fff0f820f040e940c9c0c390bc90b9a0b1d0a860a3009c00967093808e20899081907a8075206e1063c05a4052704c40453040a03a6034302df0262023301b50103009f00560000) else (if page < 32 then (0xd605f82d812e08502bfc035810007903b01d00d005e02c015c08c0169602b00d803c01d80bc05a024ff07583781b60d0067823809d0007f83e81c80de06782f816e0a203f5581ac07f03b016c0b005702a805a000ff07d03d81dc0da060827012408a03f5381fe0f107782a00c205702800a000faa0c905c028013208500c4001fe0f1076034015e070f106a832415009904281e40d2029f1074035419209904281c40abfe0fa07703a81c80de05f02dc14407eab03580ec05b02c015c0a404f003c001fe0fa077037816e07eb003801ac0d403f81e40c205402800835816c09e04b821406d0007e83c81e20e6072034019e0b005101c3f41e20e807082b40e1d00d806b8340192088034811efc0fe04001fc0f206e02f010406ffa0f106e03341920850267e83c41920a804281840ba0550144001fe0fd07903c41cc0e406802c0144070d806b82dc15209904a0220031e20d806482a411008502a813408bae0d506082dc132088042d40214032009b004001fa0fa07a03b01c008003c81840b00550280082e01600a9052022006e027003f4035c19a0c904402140919e0c905782b4140088042f402dc15a0a90440214051fa0ec06d02b415209e04280b2ac0d6030816c0b005702a811802d6007003581a80ce04001840b005401067832415e0ad0500230111d00d8068032416e0a004c8214090018d006082e016c0b0052826411008500c001f8010a0600037483501980c8062815409b9c0ae04b823c10bd00c1054829013208801453819c06e030815c0a004f003e702b813c08f042fe83c41b60cd0648214099bb8afa0a203081740b405502100e804401eff077030415e08e01b80a404ffe0cf05f028013e096d605b027812e08502bff83c41d00e105781c3901a80cc06282136815e0ad05582841320920457403541a00c905c028013208702400625208402a813406a02400400178181c80d406603270307201c80d40660327f83b81ae0cf064823809d700b005482981100350128017b81bc0d0067828811c086042016809c03a00f0073681a00cd05782b41560a904c822010fd00b705802a413208804380a2d295f41500a202d00e805002200f0072000ff07e83d81c80de05f029c14407e,0x196019171880181c17b9173b16ca163f15c1156b151414a4144113c4135312fc127e123511aa116110fe108d10370fc70f3c0ed90e690e130de40d320ccf0c790c230bcd0b6a0af90a7b0a2509a8091e08ef0899085d080707a3076707110684062105d8058f0546050a04a7042a03c60387033b02e5028201de016100fe007e0000) else (0x3c41920b705a02c013208701a00a3f81f00e606b02f81700b705302580f2036ff07e83e81e60d205b82d77c1ac0d406982480ae055f106802bc14008c044021fc41c20c905a82a41320870140062c9836819c0bb051027813804eec05e02b41480a10166ee2d282a014405a01d00a003d6f01a80b404f027012a08702a8048015fe0fd07d03a81cc0e406902dc16a0a2e8068032418c08802a811400b844168034e807203401980c906302a011008403c81a4053fa0f1076835018a084fe07002b80fe07903701840ae03e01800bc04dfa0f107682a0098028bc03e010007f03c81a00b0037014f503981c80b705a82cc145e20d8068032418c08803c81a4053fc0f107003401920a804c821c10007f03c81c40d206101f0083f41f60e607202ec145c00d404001f40f206102f01600aa04400a6b8340192099043815408a005f806a02000fa07903b01a00c205802a8110029fc0e004001fc0ec06e03081780b005001f0083f81c00ae04001fc0f207603701840ae03e01800bc04c020fd07883a01a00cf05781c2b0150041018ff038010007f03c81b80c205702800f8041fc0f007001fc0f207103701a00c205802b80fba01a00c906302200d20550228016000fd07d03341780b503c81d40ab8c0a804c822010e03601700a37715f414406102e815408403a011007bfc1ee0e406783341960b70515a705402880b404101f80bc050022fd06a82e016a0ad05482500697807c02000f207303401600ae055fd06682d413a099fd06e033416a09d04c8073841920b504c82580316c0a803c8104073fc0d605b01e40efbb8afa0a202d010808203a0110087f818008103c81875419a0c90630264091fe0fd078839c1920b005101c3c41de07f037ea83401920c605402200f2069014ff03b81c00cf064829813208e04381fc0c204efe070037c1ac0ce02f5f82680fe05a02000fe07602f00ec07003701a8090029a00b805a02c014e0a004c822010e08401a80629c10e029013f0837c16c07e02700daf014007c030010007f03c816008203e01c00dc06a0158403c815c08803801b809004001900a0030010005b003801ac08604201fc0f20610280083a01920b604c815809c04801b7402e0152088043021006c02e0147402e015e0a905102481140870147c038010007f03c81840b005702a81400700350106c02fc1700b705802a41400990440214050018,0x1b3e1ace1a4419ee1998194218d2186c182317bd173d16c0165d163815a1155814c11478140713b113411276122d11a3114010a910120f540efe0ecf0e450dae0d3e0ccd0c6a0bea0b870b140ab10a400a0409ae0965092908ed087a083e07f50792076306f3065c0613056104ca049b045203a002fc027e021b01ab013b00970000)))) else (if page < 35 then (if page < 34 then (0xa204f027010c08400300137715f414406102e816809a04201d008803dae0d0064831413208702280176815c09e04e024810a02e0036b82d41520a004c822010a018d805b82d4132094044021c031fe0fd07883b01a00af0386c02dc15209904a022010e0189402a00d0038018008fd01780b5054826410a034ec06e03401160860420133ba0fd030ff835c15e0a004f8267c41c00c905a826410a06001478832416a0a904c82140514c06601ac0b804f02680b7c41c20c905a82a41440990430213fc1bc0da06782e816e0a004e026410bb40bb05b027813808501b001bf41e20cf06683241880a904602200e004c0247f03c41920b504c82140fc028e006b02000ec06102f01600ae050010003c00fc00d604001d80c205e02c015c0a0020004801ff41e20b5054023010a02c0145841fa0f1074032416a0a804402140ae05002380c0050020fd07882d415a0a404600b3f41e20d005801fc0de069fd078832415207f03780bf5c1a00ca064823810c08403f81840bfe20c905b82a41480990145b82a4132095044021406802e0145c02dc15e0a9052022005164c1b40b4051027813809204500d2e016e0a004c825011005700b801f5c1920b705a8264128018f1067832415e0a00460223f41e20a80428104068031f107402d816a09904280d8051e20e805a82a41320850145b02180f205702780f8070037013002000fd00e106803241700990428120031c20c905c0264128018ee05f02bc1540a60177e83841b40bc05d02d414009e042ff028811408603f001bf41f00c904c821c0f2058bce5be2c982e816809e04e00d00396f8b260ba05a028813c09c01a008bfc1fa0f1070832416e0b504c821c0c37e07f02000fe076030813c06e02fd5064830416a09900c4001fa0fa076036c19a0b503e4600f205701c00dc04001900a0016000ff07e83b01b60d305a81f3f81c007f03c81840ae04f02080bfb81820b7057821c05dfe0f105b82a014c08701700a3fc1e20b705a029810e0340174001e20ee07603a01a00adff07883bc1c80be05c02dc16a0a204b00dac00fe07003381500800308160050020c6054026411008702080d8063fc0c6054026411008702080fc0517a0b4056010407a034,0x195819021875181217af174c16e91693163015e61590153a151714ce146b141513be134e12d1126e11d7117410dd10460fe30f240ece0e780e220da50d4f0cdf0c890c160ba60b500afa0aa40a4109eb096108f108a8085f07ef07a6075006dd066a05ed057c053304cf045e03fa038a034102de027b0224019a011c00b900490000) else (0x1e60dc06c035c1aa0b504a0152640f2059bc821809e04901300580100079b04001fc0c105c02d81600a003f81e4070037013005ae815f414409e04e008a8813c09c0430210092009bc82a01080790340134092035014805000bfc0fc07802040f3fe0f607703981c80de05f02ec14407efc066028812408a04201f0092045bf03f810007f03d01d809e03ee0607d03901b40cc04dda067028813c09c0438138009fe0f6077037817c0bb03f01eed813c09c049021406c0069602b00fa04d02080c005a0248003c41d00d005801fc0e006f8003fc1fa0f207883401520a203853019806c02d814009a0440168033fc1dc0e00508180092047003ff83f41e20d705f02bc13c09c04902280fde20dc06803341880ad0460133e41e20a90520264110028f1074033c1820b905782b414409904902381140700177883b01d00cf05802bc0e1e20cd056828011c088bf03f81e20b705802bc1540a604702000fe07602f00bbf01f00f107603a01a00c005082641000709602a414a0850388134078030016f603701aa0d00668214099fe0fd07903c41da0d005802a4144070ff07b03b81cc0e406f036c17c0a203f5381e20ef06702a00bc05002300a001dfc0b6057010407fae0c904c821810807902a0104072018f107703a01a00b005782b414c08e04681c005dfe0f107702ec15e0a604700bbc41bc0d0067831815e08e0274001e20ee06802c00fa06d026d68045021006a029012802bc41a00ad050027411c088fe06f81840bfac0b604b82140ac0068003fc1f40f6078837817c0afd706202d41520990440214031880b50548264118088042eb027010a0560037e03e01c80dc06c03541920b404c82140f205401aea832414009904281e4082039d805a82a414009904402140317905c02c01520a4044021808c03700b0038010007bc82780fe04f01b808003e00e003fe02b010007d03a017009a04101800b4049f80cc04001f40e805c0280134088041016e702a010a028007fe03b01800b405802b414809c046010406a02cfc07c03c41d80e807003401800b004001c2f80fc04001f40e807102e010405bfe0fb07303901760a2c905c026412c0860420150068018d706482e01520a004c821006c018ff07e83d81e20ee07303901bc0be0516b832416e0b504c8214031b00d005b82c0140099047022010a018,0x1aad1a4a1a2819c4191218c6187017e517a9172c16bc1658160c15a9154614f0148c142813b7134612e3125911f611a010ef109910500f9e0f140ea30e4d0dd00d530cd50c990c1c0b850b220abf0a5b0a0209ac097d093408d0086d081707db073706d4067105cc055b04d10447040b037402ea0279023001c0015000d3007d0000)) else (if page < 36 then (0x1d40e607202ec16a0b30517f83c416e0b0057821c05db40bd05a82b413c09c049022aa013007902080e4031e80b705a82b413a08501a7083701780b504e82173815c09e047821bc81740b405980cae816c0b405980cbc81740b605980cba81740ac05580ab0417e07f01ff8828c0f2039ed06601b405b7e04101fd690660132c982a00515a41a8054bf04001fc0e106e034014008003f81e40dc05701f7403601a00c905c02c015208702400a3b817c0bc05782b41540a401700b3b01820bb05c02b414008c02000b3f41f60e6072032c14409e04e024af80fc03e81d00c204d02080b6ac0d603b01840ae04f024805a900c803401840aa04d0248022c007f03c81840b80580278082a80d403e81e40c20550220052fc0fe03f81e40dc06102b80fbb01c20db067833411804cf906a82e01400990428062f016a0b2054826410a034ee06f036c19e0cd063023bf41f20f10760324160070e706482e01600a904380a3541920b805a826412c0189502a80d403a01700ac0453203900e806c034019808a480a403200d005002500251018806402a013008a004a503280d405a027012c08526053019806c028013801a4c0a603300d805c028013c5812c05601b007802e0068b025806c01e00c005c00d1404a00d003801800a8013341880a404a022010be20ee0740384182070cf064829812c088043f883241520a605200a38419209904b0250031d40ba05702ac11402ae605702a014e0860137202d01580a504200939816c0ae053821804d8c0a604b0238110087b604f026012e08600b668324148094042f503681980cb02575036819c0cb0257e02140f8006ff06b82f81700a604c021c06c018d505a82a410a06402a012008a04201a00a004a0220027603541a00cd06482e813c092046022810a04c,0x1489143313dd137a133112db12921256121a11de11a211661137110810d910b71092106d10480fa30f260eb60e460dd60d720d0e0caa0c460be20b7e0b280ad20a7c0a2609d0097a092408cd0876081f07c80771071a06c3066c061505be0575052c04e3049a0451040803bf0376032d02e4029b025f022301e701b8014800970000) else (if page < 37 then (0x1b00b8050026411003700b801ff01e20d605c022010a07f03e01e40c2058028011806e0280070023f01f00c104c82140f804601b80c40530006082dc15e09902053c0fe07903081700b004f0107e038019009904281f00c205802300dc062029e006702d810c07f030816009e04601f00e006e0310130058010007b003800fe079030816009e020fc077034017c0b6054028010a07c01b80c4053fe0f8078830417c0b605802bc15a0a8051028010a07002000dc05c0290137e035c16c0a004c82180fc07c01b80c4053f80b6050026410a07c03c815c062029f106782c015e0a00460223fc1dc0e6072033c18c0b805b82d415a0a4050826410a04e01a6c02dc16a09904a0220030017bf05c02c015a0ab054829011008604280dc0500268c02600f205501c0080032008002da7057027405d0007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ac0d406983481980cb0653200d005802b81400920300178080018008003d801c007d03881840b00550106b835416a0a904c8258110018e806c034019208802a811400b0007883a019a0ad0387e03b01880c005802b414809c04c822010a03c0166a01d00d005c02c015c0aa0500268124028008003d581ac07903981600ae055023005bfc1fa0f106783341920a9b803c00fa07903881a00a002dab03580ec05e02b812408c03700cd381de0ce02f014009e046017d301e20ed06002b40c2050026811008000cf907983781b00d706a83180ad480788320180079038812408c008f1070835c19e0c6057813a000f1077034015a070036fc83c41d20a802c012408c03801b80a402c008003f5834019e0cd06202300da04c8a04302100140060027e83ec1cc0e406d828bb81d80eb06f836c155da0ba05782b01560a204500be5c0bf05381c409e041017809a980fc066026010e06c02a814003000cd606082fc16a0b0054826411008502b80a0031dc0de06d834019e0b00560280138088043813b341920af0568280110087ff070830417c0b805801023009802b815407002000c802000b5a02500a804501a007003001780b405200afd07983901b60d806a83301900540268127fc1fa0f907b83c41d00e607203581a00b6058028bf41e80d806a83101700b705a828413209404902280a8034f106001e40b3e20ec07403401600af056829c14808c03800b3a016009803c8104072018b805802a414c088016809400be40f107783981c80cf05164028813c05a02400e803c01ca082780fe05e020808003e016003cc81e60b703900e806c0330114001fe0fa07b03c41bc0b7057ea833416a0a40440217c41d60af056829811c02e,0x1ed91e761d9e1d211cd71c731bdc1b041aa01a091917188d181017ba16ef168c15e815771545135a12c3125f11fc1199114f10ab10070f960f400edc0e6b0e070d7c0d190ca80c520bfb0b570af40aab0a620a1909b6095208d4083d07a6075006fa068905fc057204ce041003e1034a02f40291023b01d801670103009f00560000) else (0x2000fc078838417809903e01000620290024001f80e106802f013207c03c8180062029002fe035019008403e01a00b004901a80c40480058003f01c20de06802640f807903000c4053f80e106f034013207c03c81840620298003f01bc0d005802b411a08703e01c009c02e8003c41dc0c705802bc15a08d04381c005d6107e03601a00b604c821810007c03c81d809e031014805800f6008003841bc0d7068028013207f03c816009e0208c04001f80e9070837c1ae0d005d02d810e07c03c80c40536007e03800fe07c03c816009e020b003f01dc0d7068021c0fe07c03c816009c031b004041f80f106081fc0f80580278082000fc06b834013207f03e017c09ffc0fc07c03c41d00e006b82e015a0a904c823410007f03e01e40e005801880a3f01f00f106b830413208503f81f008c037018d201f80c803e01a00b0046018c001820b805b028007e031,0xa5e09d3093b08a40819079c0704067905ad0508044903d8034002c20251015200bb00570000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2386 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (9550+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 9550 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 9550 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 9550 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 9550 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 9550 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 9550 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 9550 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 9550 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 9550 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 9550 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 9550 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 9550 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 9550 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 9550 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 9550 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 9550 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 9550 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 9550 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 9550 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 9550 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 9550 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 9550 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 9550 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 9550 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 9550 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 9550 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 9550 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 9550 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 9550 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 9550 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 9550 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 9550 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 9550 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 9550 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 9550 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val) < 9550 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val) < 9550 ∧ rawSeed (2304+i.val) = rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 18, refAt (2368+i.val) < 9550 ∧ rawSeed (2368+i.val) = rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2386) : refAt (i) < 9550 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_19 : i < 1216
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := seedPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := seedPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := seedPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := seedPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_14 : i < 896
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · by_cases hp12_13 : i < 832
            · have h := seedPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := seedPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := seedPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_28 : i < 1792
    · by_cases hp19_23 : i < 1472
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases hp23_25 : i < 1600
        · by_cases hp23_24 : i < 1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases hp25_26 : i < 1664
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases hp26_27 : i < 1728
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := seedPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
    · by_cases hp28_33 : i < 2112
      · by_cases hp28_30 : i < 1920
        · by_cases hp28_29 : i < 1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
      · by_cases hp33_35 : i < 2240
        · by_cases hp33_34 : i < 2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := seedPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
        · by_cases hp35_36 : i < 2304
          · have h := seedPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases hp36_37 : i < 2368
            · have h := seedPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<9550, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2386) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<9550, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2386
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b10745841dc12be092f03198228c251e029f031b8065c0fe6026506bc8010400760039001b807a405ae002f00e1823840f6e08e904558227c1132025b020180b3c01060de9080f80c2c1f2a0327089c820b4001e0951082082e3204b707cd04af80804102607fd02128308407ba095103f0840740443025d04164065e22fa0043047381ff4007e0629041f80424136208e103db8236c0f9a0783039b81d641d1608ab01e380fe4032e0e6504af830e420ed0197847381ff4136208e103db8236c0f9a03f9065081f84078e020104098010400760bcd08be8010c007e0629041f804240c6e0633001781e0c0e6e075907458229c11460feb0727820b420060832804bc228c22fa08e703fe800fc0c52083f002184a3c03da029f031b818cc005e09b1047081edc11b607cd03c181cdc0eb20e8b04538054c20ba07f301fc832840fc2009705658299c105a083307e5831741cc9015383ac81d5c100e078103c182d541b8a0845073982e140e6a0737040983d8c1b82081d05c08048612be114c8084c229c1146075903ab8201c0f02078305aa83714108a0e7305c281cd40e6e09d904e88275410260825040e808041ec6007d80f684a3a007f004308be8239c0ffa09b1047081edc11b607cd04748229c115608a3044f81d640eae080703c081e0c16aa0dc50422839cc170a0735039b849e41bba07f303f08024400fa096f04ec8274413aa081304128207404020f6300f680484251e083f0200815cc197a0de307d080f3c24da1131001f401f611ce07fd046d81f3424f207f300488010c005e117d04d8823840f6e08e90453822ac11460759039b81e0c00fa010900cb820fc04ca02db00a98108c0806022104ab83994253201c3052d84134179a115e8110c239c0ffa09b104558236c0f9a127900cb820fc0fe6026500a98108c005e02db0084802440086117d047481e0c0e6e075907458229c11460e43093380e24104a05a100e182f3414b5019783f98239c0ffa09b1047081edc11b607cd0474822ac0eb2073703c1810040ae60cd5065e831cc079e126f07324054e11560783039b81d641d1608e9046d81f3411c207b7047381ff41362014304128042424f207f30048837740fc200430017845f4114e08a3016d8070c251e0a5b014f8080400760a2706bc8204c06e2025d083b820b41fd60e648084c239c0ffa08db03e6849e40fe600430017845f4136208e103db823a40f06073703ac83a2c114e08ab04518361c1b0a04030200820fc04ca02db00a1820940386104d00848457a02870af301b88499a02130541040982f34005e08db03e68239c0ffa0d870200820fc05b6127903f98099408060d850048822ac11c207b706ee81f840086117d04748229c1146089f03ac81cdc0f06104d00ee8407c053e01ed02d180a2c022a055d01b880db404ba116d040e820b401c60f14803ec23840f6e08e9046d81f3411560ccd047381ff41bba07e1093c81fcc0086002f08be8229c11460759039b81e0c00fa0d8706c28100c080203f701ff80f8c150a083f08968298c13c60265016d84134203e05a107408176c0bb200c3864e801ae00d611ee803ec239c0ffa08db03e6849e40fe600430017845f4136208e103db81e0c0e6e07590745822ac11460757040381e0416aa0dc50422839cc170a0735003e82e0c18b2092f04ab849a424f61267041982184104a126b0947803f404ca02db0409813442529007d847381ff411b607cd093c81fcc012200430017845f4136208e103db823a40f06073703ac83a2c114e08ab045181d5c100e078105aa83714108a0e7305c281cd4108e084905c08257c20ee114d066a820fc225a0265016d8296c15560bcd0100835ac1ee210188021c00bc11ce07fd031a8030a005f117d047381ff4136208e103db8236c0f9a08e903c181cdc0eb20e8b0453822441156089f044c81d5c100e078105aa83714108a0e7305c281cd4106e063504ed849e41bba129d03f981f84032e0091042382124004e12a105c080f9407c603d704af841dc1862114d066a80d9406e20825040e820fc0b3e0a2702d18075c04ca101f016c81b24079e041501c8800bc12a2003f002180a3c02860153003e83e4c2522028700a5805341d7e082d04198096c0212012d026a803e41796052d040981144044204f10365c03c4027506c98424820dc0ffa09b103c181cdc0eb20e8b045583d5419220813069980da609aa082c816cc26c407a20c8b063a4030e115608e703fe823840f6e0ddd03f08236c0f9a127903f9823a413b60ccd04d981e0c0e6e0759074581d5c100e078105aa83714108a0e7305c281cd42536019704238030c17020d8706c280f4420ee03f701ff80f8c19b20e9b04cb8298c1d0205db02ec8076613c60c9c80cbc239c0ffa08db03e6849e411c207b704ed826cc0f06073703ac83a2c0eae080703c082d541b8a0845073982e140e6a0b8309518255c24d203e301eb82b8c146608328061c276c2536052500ec845f411ce07fd046d81f3424f207f30455823840f6e0ddd03f08022411d209b303c181cdc0eb20e8b0453822440eae080703c082d541b8a0845073982e140e6a0b87042382124004e0b8104af841dc229a0cd5040e820fc04ca02db055581b240186028505e68289c20b211a106b580da4087e0951080f8209407220403052a4030e136609db083b821240a4a01d90453822ac1146089f044c80b64052a0297014f80784034e019703658405c17160e9100788030c08a20ab7094b41b2e1092000100068466c17b6094f06dc8334c1d2200c3055b41b2611ce07fd046d81f3424f207f30455823840f6e0ddd03f08022422fa084903c181cdc0eb20e8b04d981d5c100e078105aa83714108a0e7305c281cd4108e0b8104af8453411d209db083b83354107e0265016d82aac103a002704538227c0d960201036b835bc22da1173014780a6c0d92003f072283464202608330669803e4254b0577041242aae114e089f03ac81cdc0f0608130100835bc22da0aaa8951c239c2545) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b7046d81f3411d20783039b81d641d1608a70448822ac0eae080703c082d541b8a0845073982e140e6a095f083b8010407960cd708a881f84203e025d0535820b41b66101c8020c025c0402081308be8010c11ce07fd001f818a4107e010905e683dc41066073503ac81d5c100e078103c182d541b8a0845073982e140e6e084b062c8236c0f9a) (ReplayFast.packedGroup 0 0x20c2f34005e01c30084826c411c2))))
def a0 : List (Nat × Nat) := [(23,0x7e03c413207c03c8180062029), (31,0x8003f01e209903e01e4062029), (32,0x3f01e20e0064830415009904382000fe07c03c81d40d205802780c4052020), (33,0x7e03c41c209903e01e4062029), (53,0x1740b605a02cc06e035), (62,0x14907e03800fe07c03c816009e020), (75,0xfc07882640f8079034013c062029), (97,0x1f40f607a03cc1a40ba05b02d006e035), (132,0x1f80f107003440fe07c03c8160062029), (144,0x3c419a0af0568280110087), (161,0x2000f106782f41600af0568280110070), (169,0x14807e03c41900af056828011007c03401600a004f), (203,0xfc07882dc13207c03c81a4062029), (236,0x3e81ec0f4079837c1b60b2), (272,0x1f80d403e01e40ea035), (364,0x8003e41c20df068030416009904902280c0040), (436,0x1f80e106c82640f8054), (868,0x2000fc06802e013207c03401800b004001a80c4048005), (869,0x14c06603140d805c0280134018005), (1365,0x1f80f8066032010808003e01e40ec06102c00e0062029), (2386,0x1f80f107782bc0f804e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9105c7832cc00f2011b048b809f400d200f9007d8081410660bc905478244c0afd000780168204c125e001103ce81e0c0e6e075907458229c1156089f041e845f4000e0355080280d5c0f9a094d046e8237c11b207fd03db826c4229a116d00a1820dc007e02db017483594083e0c67008480db4104a00f900dd831c40236019780aa8490a007f0783039b81d6411560007000881e741d16035704a6840140f9a08dd046f81ff411b207b700a183e140fe6083d053281f84011a002d0409824bc1362114d08b680d540656117d039a81d5c100e078105aa83714108a0e7305c28212c18b208a3044f82264007e082504e88319c1c861015041f84a1c0002100d0419400fe0f06073703ac822ac000e001103ce83a2c06ae094d080281f3411ba08df03fe823640f6e0143041b800b41026092f04d88453422da0a6503f080d540656094f041e845f41f0a07f3039a81d5c100e078105aa83714108a0e7305c28212c18b208a3001f818a414be0109066c80f8c0376097d001d8333a0287063504ed833641c8501098419822ac0022079d03c181cdc0eb20e8b07c281fcc107a0007080281f3411b207b7053281f84011a002d0409824bc06ae094d046e81ff41362114d08b680d5406560d67046f825440692094f039a81d5c100e078105aa83714108a0e7305c28212c18b2089f044c818a414be0e8f01f283a541a8e082c801fc20dc107e026506c6800ae05ae109c8003c20f422fa002d0409822ac0022079d03c181cdc0eb20e8b07c281fcc0e6a0757040381e0416aa0dc50422839cc170a084b062c824bc114e089f05c380f3c079a03d503fe81f8411ba08e3047581f340f6e095f019e80d640056003f06e580e3c198e116d01b18276c13a20c71041b8209405da0007008d8030601f2009786e6820ca000f08a704518227c1132012b00f682e441a4e01dd000383c9a007f001103ce80f340fc2073503ac81d5c100e078103c182d541b8a0845073982e140e6e084b062c83a2c115603cf03fe823740f9a033d01ac800ac12be08e303db80f54107a117d00168204c1f0a07f304978229c1122057b02bb815cc104a083f013280b740172002f04198373414aa01c3001f820dc1aa2116c801fc02e405ba08a7044f822640236012b014d8403c1721002f84538224401f20a568016c22ac0022079d03c181cdc0eb20e8b07c281fcc114e0891045181d5c100e078105aa83714108a0e7305c281cd413b20027041e845f4005a03cf03fe8237411c608eb03e681edc12be033d05fd80d6410660cc70135815ec0aee05730412820fc039e02dd005c83f5c14aa02d706d9803e41b2e128e8016c2764004e083d08be822ac0022079d03c181cdc0eb20e8b07c281fcc114e08a301aa82c9c200a094d03e68237411be08d903fe81edc13620e43066c80dac06de06370314818d4084a05a5041f820dc250e00c1080f8411410650027800881e740f06073703ac83a2c115603d308a98291c200a094d03e68237411b207fd06c281edc06d60e428008c1e0c0e6e07590745822ac11d208e7046d823840ffa07cd03db826c4005e083d031980f44005a001104ec8150419b210768008c22ac11ce07fd047081edc005e083d0319837740fc2073503ac81d5c100e078103c182d541b8a0845073982e140e6e002d042583164004e0e8b04d88236c0f9a095f08a6824bc002203d10409845b4007e083700218020c031e018d0416802261d4e08328041c204c0f06073703ac83a2c1a660d35069d820b2007f078303ac81cdc1d1608e103db8239c0ffa09b1046d81f34005a095f08a6824bc1026116d0455800bc107a063306ee81f840e6a0757040381e0416aa0dc50422839cc170a084b062c8009c002203d104ed813741922003f0021c000403260d34801fc13741026073503ac81d5c100e078103c182d541b8a0845073982e140e6e084b062c824bc1d160a4b019080c24001a083300c6834d2005b0011046d81f3411ce07fd0017820f41b0e03f903f9822ac11c207b70319837740fc2008903c181cdc0eb20e8b0474826c41b0a0143041280f441122089f03ab8201c0f020b5506e2821141ce60b85039a839941702004304ab800b419a20cdb02d0815740a860541040e8204c01fa003f026e8324424fe0b9f091b8473403260036801fc204c11ce07fd01e8826c4007e08368008c239c0ffa002f041e80f440c6609b1047081edc11b607cd047481e0c0e6e07590745822ac179a0cd900088010c00cf0cd102d04010e0e6e075903ab8201c0f02078305aa83714108a0e7305c281cd417020e65045583a2c11d208db03e6823840f6e08e703fe826c4005e083d0319836140286082506c380fe40fe603d104ed82764106e0813007e800fe24ea003980c98063c006f11c304164004611ce07fd0017820f40c6608e103db823a4179a1251040e822ac07a20cd9001c800dc11b607cd06c380fe40fe60ddd03f0802241b0a03e301fb81cdc0eb203ff04cb822fc0f060e8b04d88050c104a0401041f80f94080608a704518227c11320757040381e0416aa0dc50422839cc170a073505c38212c125e1077062c8276c13b2083704098070c22da003f00008064c171a0b8905c7801e4004601df00338004421f9003f80e181cd40eb20757040381e040f060b5506e2821141ce60b85039b8212c18b2092f03f081fcc199e0bdb0184820cc04e6018d007c82bfa007708a3044f8226400020b8d06cd400be11ce07fd04d8823840f6e08db03e6823a40f06073703ac83a2c114e08ab0451845f4005e0043001f818cc0c6e0629041f804240076082504b3815dc24ce114d04ab83994212207f30048809941556101b021d80cf419fe0a5b05e6841940aaa114e801dc45f4008608e703fe800fc0c52083f0084818cc13620783039b81d641d16009705e6808041026019703f9800ec1cca1269093d820cc008304d107ec400ee22fa08e703fe800fc0c6608a30314820fc0086128f014f818dc012e019703f9809941af202010409800ec0081) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11d504cb4001e0e6a075903ab8201c0f02078305aa83714108a0e7305c281cdc10960c590497800440f3a0e8b0453822ac113e089907c281fcc005a0813000380f4c22a60a47001384014129e034904ed8274413aa07cd041b8209422da08dd046f823640ffa0d8503db818cc07ca03e301ee80db4065607e106388333c047a000100458064c0086) (ReplayFast.packedGroup 0 0x4f08d903f981edc0686095b02ae82fdc18fe))))
def a1 : List (Nat × Nat) := [(3,0x3f01e20e804c821c0f8031), (8,0x1f80f104c81f0062029), (19,0x3f01e20d7068033418c0c406082e01520a004e024811408804381f009804001b00c405e006), (21,0x16107f02000fe076030813c06e02f), (23,0x3f819c08003f81d80dc057027812407c031), (27,0xfc07c82e014009904281f00a8018), (28,0x1f80f905c028013208503e01840b2049), (29,0x70021010006102f01240880350188090032005), (32,0x74035c1a00c904c82200d2047), (33,0x32010806803081240880350188090032005), (51,0x10007883a01a00c105c02c015e0a004602200e0040), (65,0x7e03e41900b8050026410807c03401600880350188090030005), (68,0xfc06a82e014009904381f00ac018), (75,0x1f80a604c823811008703e015808e006), (96,0x3f014c099047022010e07c027812408e006), (203,0xa483bc19c05e028013c08c02f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x103fe823740f9a033d04af823ac000e054504098212c0f06073703ac83a2c114e0891045582bcc1fda05a30412820fc0af60da50419837342512014a8039c01c403da0027000081ff411ba07cd04af8238c0f6e08eb000881e74000e0543041e845f40f06073703ac83a2c114e08ab0451837440aba09b3057983fb4106e0825041f84094195100718013800440f3a000103fe823740f9a033d04af8238c0f6e08eb00038150c107a117d02a28204c179a092f042581e0c0e6e075907458229c1156089f008a8045c22da0dcd02ae820cc15e6006d807c82092004f0783039b81d641d16001103ce800040ffa08dd03e680cf411c607b7069e81f8412be000702a1820f422fa0545040982f340e6a0757040381e0416aa0dc50422839cc170a084b062c824bc114e08ab044f80bac0b2e058f02c480e2c071e11e300368045401c2116d00758009a00db083d03fe8025411c607b7046e81f3422fa073503ac81d5c100e078103c182d541b8a0845073982e140e6e084b062c824bc1d16089f044c804ac05360abb05f480a0c00e20073041682e441ab200e108b68009e12b60c7f07c3400060022079d00038150c107a117d02a28204c179a092f03c181cdc0eb20e8b04538227c1362002704128274412c20099019e81f3411b207b707b6845b4022a01ed0000818a40c6a05890060820fa000308a7000881e74000e054504098150c107a117d05e68227c0f060759049781cdc004e082507458258413620099019e81f3411b207b707b6845b4022a0129014d82744225e08df046e80d0c0fe60bd301e7814f40e6a0757040381e0416aa0dc50422839cc170a084b062c822ac1132128102108107c1bba00fb03f0820fc011a0ec1013280a1c010e0001003682e4201330759039b8009c104a09d1045581e0c12c20e43000881e74079e0e8b01ad80804013208dd0471823ac0f9a07b701b782bca0403002704128258413a2001103ce8001c0a86083d08be8151410260bcd042581e0c0e6e075907458229c113e0629031a81624107e00c100f68045c1b9a044504198464403bf0c8102498042605fe0bf28060c20dc114e08a3094682cec10650099800881e74079e0783039b81d641d1608ab01ad8009c104a09d104b08390c1362000702a1820f422fa0537029e81514179a073503ab8201c0f020b5506e2821141ce60b85042583164125e0421020f800fc1d6a099d03db8239411b2120f03e68077c232a127902bb82bcc15de083f01d280e740fe6054b09128347404ca0e6704f38278c005b05d7064e4009e0022079d01e7826c4000e0543041e845f40a8a0813029b814f4179a073503ac81d5c100e078103c182d541b8a0845073982e140e6e084b062c824bc1d1608a704558227c004e063504ed800b4107e009903db8236411c607cd02108107c1522095f019e849e420ee03ff01ad8483c0fe60eb504ce8265c232a04e501d180424018201168084c20f404ca09b108be8204c125e0783039b81d641d1608ab044f80a6c03120109016d82fac1dd603270752820ca021309b10409824bc0f06073703ac83a2c19220c9f02988133c03ae08330742803e42322124505ed805ea013300270016820fc13b60635000881e74079e09b100038150c107a117d02a282f340f06073703ac83a2c114e08ab004c8237401a600cf03e680cf402a6107701ad8294c0536036b014280a0c1bde026505fe40266004e002d041f8276c0c6a001103ce80f3c1362000702a1820f422fa0545040982f340e6a075903ab8201c0f02078305aa83714108a0e7305c281cdc10960c59049783a2c114e08ab045181084083e0a9106ee847a407c607e1001f80cf40686094d076081fcc081e114d0000802641356081d07b18047c03da10970949820ca007f08ab06ee81f840f3a03cf04d88107c1026073503ac81d5c100e078103c182d541b8a0845073982e140e6e084b062c824bc1d16035b07c580dac06da0d330364825f4105a095d001f83564150a00e1063f845b2005b09db031a800440f3a03cf04d88001c0a86083d08be815141026053d05e681cd40eb20757040381e040f060b5506e2821141ce60b85039b8212c18b20e8b0453822ac113e01df046e8237c11b20b1905508297c0f6e128101ee800b40fc201150094803ec129a003f07c581b22004f001103ce822ac004e083f00ef82364021207b680efc3abc0f990143819e83842021308a7000881e74000e054504098150c107a117d05e68227c0f06073703ac83a2c13620027041f800b4022a01890094818a4106e03cf029b814f40e6a0757040381e0416aa0dc50422839cc170a084b062c824bc115608dd046f82c6415420a5f06ee81fcc2502040501f182a140fc20e77001f803ec0b16010907c5834cc0086082d07538333c10660bdb01358473a021307f3041e81f84011a09b101e784a04114e081308be8227c022a0129014d820fc0e6a075903ab8201c0f02078305aa83714108a0e7305c281cdc10960c59049782f4c1d820de90021820cc0a260621013780a1c00da0086807dc1fcc0fc2008d03ac81cdc080a0a8501f1818a40f3a03cf039a81d5c100e078103c182d541b8a0845073982e1410960c59049783a2c1c86036b01b880d6c0b460bd304a7825441d820e830309818441bd20833003cc127c098d003f81e7826c41026073503ac81d5c100e078103c182d541b8a0845073982e140e6e084b062c824bc1d1608ab04a68252c1f160d33002182abc1059002d831481cd40eb20757040381e040f060b5506e2821141ce60b85039b8212c18b2092f04558038422da0dc30075827541ba2095b02ae820b412be095d023a831fc0f9a04fb05428237419310027841b800440f3a03cf04d88001c0a86083d08be8151410260bcd039a81d640eae080703c081e0c16aa0dc50422839cc170a0737042583164125e0e8b04538228c113e128f016d80a7c03da0ca7008a8045c1ec6083308b68370c01d600ff018482754105a0e9f0753836f40f9a0beb017982374004d) (ReplayFast.packedGroup 2 0x7381c58376405ce01a708f182aec03ba00a507934009e00e20147001381e0c0022079d0003814f40a6e000103fe823740f9a095f019e8238c0f6e12010733823ac0a8a0813049781cdc0eb20e8b0455801cc103a116d072c802640b060d5d066980e3c20ee036304d980d6c106e031f018c806a4033a0cc304164026600e201550013800440f3a))
def a2 : List (Nat × Nat) := [(0,0x3f01e20c104c821c0f8031), (19,0x3f01e20d004c821c0f8031), (22,0x3f81f40f807a03cc1cc0d606902d8164076), (31,0x4001f80d0064030415a0a604c821c0f806802c0100062028), (54,0x1f80ce03e015c092047), (56,0x5201f80f104c821c0f8031), (57,0x6ee2be85802800ee07003001600af053028811c07903081600a004f026810808203801a80b8044020), (60,0x7b03cc1bc0db06b831812c056), (132,0x1fc0e006f83681ac09904b821c0fe057), (161,0xff07883041600af054823810e02e), (239,0x1fc0ee07003581a00cf063026412e08e04381fc0ae04e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1285016d809941a060a5a800dc20dc104a0577000081cdc0eb20757040381e040f060b5506e2821141ce60b85039a82e041d16001103ce8001c01f60d2303f98054c190e0813045583f1419720d39041980d6c067e1153041e83994114e0891044f82e1c0ffa08e3004780b9c0f6e095704be826bc135a01cb094182e7c0256029b00f68007c0036028506ec834b404ca026f0040820fc01c20abb040e8231c1ab60dd707bd820b20397083d041b80b9c011e082502bb8229c1146010706818124c14b6051900c7c0994107d015383c181cdc0eb20e8b000881e74000e00fb069181fcc22a600010732822ac079e03cd03fe81f8411c607b704ab825f4135e09b3018f80c64222208370060833dc0aba055504128207402a6018f00f78072c105a019d0077c03bc1ab901cb80a981e0c0e6e07590745800440f3a0007007d8348c0fe608ab000083994079e07fd047181edc12ae097d04d980304104a057708a9820f4106e02e7018c833dc11d60757040381e0416aa0dc50422839cc170a073505c08229c113e042d06608204c022a011b05e68040c020e0d6b04198124c0a32063a80c7c20f4106e02e7047181edc0fc2073703ac81d5c100e078103c182d541b8a0845073982e140e6a000105c0839940022079d07458229c1146089f06ec807740352019d04168448419820813008d8040c1a06083280a9c1e0c0e6e07590745800440f3a0007007d8348c0fe608ab000083994079e07fd047181edc12ae097d04d980304104a057701e681f84135e111102ae8207422a6083d041b80b9c0ac203d504538228c11320b5506e2821140e6a075705c381e04100e012b00a3807b41a4e0dd900ee834b4033a01a7041683a44198208c900e5804fc1576049500568118c1f2e0374807dc1d640e6e07830000839940022079d0455824fc06520e4303db8238c0ff900c180038030403da0837039b81d640eae080703c081e0c16aa0dc50422839cc170a0735000082e041cca001103ce83a2c112208ab04518227c22a6083d0947820fc0ae600cb064380d6c19720fc5040980cfc1a7200fd041982e7c0026001f007082074011609b10721824f41dd5008b8409820dc0f06073703ac83a2c16aa0dc5042281cd40eae0b8703c08201c0ffa008b017381f841ab612550416403860002073703ac81d5c100e078103c182d541b8a0845073982e140e6a0b81000881e741d160c870409822ac1f8a0cb9069c820cc06aa053d041f8454c107a01ed014d83994114e08a30772825640ffa08e301738023c0f6e0ead05568157415aa0373078c84984228100cb83c181cdc0eb20e8b000881e7422a6083d00f6804ac106e000107328229c115608a305aa83714108a073503ab82e1c0f02080701e780f3407aa07fd03f08238c05ce008b069381edc03ba081d04ab83c9c0aba08b90888403060e6e075903ab8201c0f02078305aa83714108a0e7305c281cd400020b810732800440f3a0e8b0455803840ffa00cb0471820740f6e0dd104ad81574065209af003880f34018100e1839b81d640eae080703c081e0c16aa0dc50422839cc170a0735000082e041cca001103ce83a2c115603cf0721824fc00e100cb839b81d640eae080703c081e0c16aa0dc50422839cc170a0735000082e041cca001103ce83a2c115607fd047181edc12ae032904be8454c135e083d003880f34063200270060c44440fc1007183ce8321c1972003786e08204a004f08e303db80ca412ae08370453833dc004e0c430218820b4033a0dd900f783572004f08130071837e2000f073703ac81d5c100e078103c182d541b8a0845073982e140e6a000105c0839940022079d07458229c170e09db04ec8274413aa0837040982094103a0007019d81fcc006e08e303db80ca422a6083d08be8009c00e203cd03f08022c1bf200a5806e802661982082c8045c023c05ce08a70451804ac03da0d2706ec8077400e701a70793401c6006e09db041b81e0c0e6e07590745800440f3a000107328238c0f6e032908a9820f405ce117d000380cec0fe6034103ab8201c0f020b5506e2821141ce60b85039a82e0413a2082504ec8204c01fa09d5040e825ec114e0891044f832e402a60d3906ad82e7c1066082d0266849fa004f001103ce8001c067607f3001b81e0c0e6e07590745800041cca08e303db80ca422a6083d00478276c106e02e708be80d040eae080703c082d541b8a0845073982e140e6a0b8104e88209413b20813007e825d412f608a70448822ac113e03cf006583eac004e0cb907708165c0b22058b041f8054c10660f2901b981004053610e7055680f8c1a41003784ec8204c13b6083704bd81d640e6e07830000839940022079d03fe80f3c00e2117d00c98063c006e083c8038c25ec0ffa001103ce80f3c197a083f000380cec0fe60341039b81d640eae080703c081e0c16aa0dc50422839cc170a0735000082e0413a2082504ec8204c01fa09db041b839941d16089f0013820f422a6063306c380cb41286128101ff81f841de6008b0009849ca004f001103ce80f3c106e073703ac81d5c100e078103c182d541b8a0845073982e140e6a000105c0839941d1608a704488228c113e128f093e82e641a7e12848003c2744104a09d904098276c12f6073703ac81d5c100e078103c182d541b8a0845073982e140e6a000105c0800440f3a0e8b04518001c0f6e08e303fe80f3c148e0a4f041e845f4197a0dc1003e820fa000f09d104128276c106e09d904ba825ec0eb2073703c1800041cca001103ce83a2c114e08ab045182d541b8a0845039a81d5c170e07810403834f406520eff03f080d6422a603cf01e480f54179a0591041e81ff4242a07f300a98238c05ce012b00f68444403ba0d27045c83c9a0003001103ce81e0c0e6e075907458229c115608a305aa83714108a073503ab82e1c0f02080700038150c107a117d000081ff411ba08e303e681edc12be033d069e81f84012a00710095807b4004e09db04e8827540b1608370412801cc1039) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8ab07e2832e41a72083304488227c104a001b04d9848ec099e0441093f82e7c2505001b8412800040e6e075903ab8201c0f02078305aa83714108a0e7305c281cd417020e8b000881e74000e00fb069181fcc02a60c870409822ac1f8a0cb9069c820cc22a6083d07328229c11460837000d826c41c860957049e81edc1dd608e30049832f4107e) (ReplayFast.packedGroup 0 0x37))))
def a3 : List (Nat × Nat) := [(0,0x1f80f104c821c0f8031), (3,0x3f01e20d105782640f8031), (13,0x1f80f106402e015e0a9052026411c08804301f00b004e02480dc062007), (19,0x14807e03c41da0e0054825011008503e01e40b004f0268104062007), (27,0xa403f019007c034016009e007), (56,0xa403f01e20b805202200f805802780c4050007), (57,0x1bb8afa0a2030817c0ba04f0268108074022), (69,0x2920fc070035c1900c0054826412c07c03c81a00b004f02680dc062018), (76,0xfc05682a413208804281f00a8045), (82,0x1f80ad054826411008503e0134092045), (96,0x7e03c41c00af052026411c07c02c013c06e031), (101,0xa483f01e20e005c829013207c02c013c06e031), (119,0x14c07883b418a0ad02e015409a031), (125,0x7e03c41a00a504c82380f8031), (169,0xfc07882e415e09904701f00b0031), (199,0x1fc0fc03e01e40ee037)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd868011c00440f3a0759039b81e0c00020e65019481edc11ca03cf000d8001c002a096704128258c12d2096f04b581d5c100e078105aa83714108a0e7305c281cd417020e8b0448822ac22fa003707ab80d5c07060dc908d08008a006f0bcd02a2800da004708a300038005412ce082504b5800440f3a03cf03ac81cdc0f060001073280ca40f6e08e3065e820fc22fa128f00f480a7c03c60837016d80cb40fc2096f03ab8201c0f020b5506e2821141ce60b85039a82e041d1608ab044f81fcc1f66008d013282fac1c1200130011832fc00de034100424006e000e001504b38209412c6096904b7825ac0e6e075903ab8201c0f02078305aa83714108a0e7305c281cd400020b810732800440f3a0e8b045382244115601ed000d82f340496008b01e783eac1d0e0cbf07ab81edc07060fb304718168423420dc9065e818dc106e083d041f8070c1449008b800881e7411560759039b81e0c00020e65000d82f341e4607e10125804ac000e001504b3820941d1607fd046e8238c0f6e0329074483efc1d0e0359041e81fcc0126117d00654006e0536012b00038005412ce082504b4825bc12d6073703ac81d5c100e078103c182d541b8a0845073982e140e6a000105c0839940022079d0745822ac003607fd046e8238c11d607b701948454c1a46083d03f9845f4011e008b01e68032c0fc2009308ce80d641026053d029b803f4015a035d01bf80dec1cce00d301758189c031e02848069c20f4011e117d00c480a6c01a60285053d8099404de0833041f803860a0e06188069c45f405ba02e7041f837fc10660f5100e880306196a061a8056c204c0fc207b703fe81e0c0e6e0759074580dd406e600ad02ae8160c0b1e081d08558478c13820abb01f980b9c133e099b0296833dc09aa00e3072d4024e0ffa008f03db825bc0702037901c180d4c23ae05a1055f802b405d60aed041f4022e0f06073703ac83a2c0022079d000083994003607fd047181edc06521153041e845f4002a0d2303f98001c12ce082504b4825ac0eae080703c082d541b8a0845073982e140e6a0b810448822ac113e0eff064383f1406f20813069c80dcc01fa083302ae82e7c0622081d0009849fc099e008a800dc0054000e096f03ac81cdc0f0600010732800440f3a0e8b045580f3c0036117d041e8454c0a860a47031980ca4070607b70472816820037001103ce80f3c023e0007000a8258c12ce096904b7825ac0e6e075903ab8201c0f02078305aa83714108a0e7305c281cd400020b81073283a2c112208ab000d8204c0a8a10e306438392c1eae07e107d9820b41ad207f2800dc00440f3a03cf00c4807b4000e001504b38209412de096b039b81d640eae080703c081e0c16aa0dc50422839cc170a0735000082e041cca0e8b04558228c01fa001b03db8238c197a083f09458108424f2038103f980d6c148e128507d9820f4106610290040c073c187d001b839b81d640eae080703c081e0c16aa0dc50422839cc170a0735000082e04000e001504b38209401fa001103ce80f3c0536096304b5839941d160891044f80ca41dfe115306918321c0682083d03f982e7c1a720013041983bb421ee1285041681f84107e025d0046832f401a60282800ac001c12d2096f039b81d640eae080703c081e0c16aa0dc50422839cc170a0735000082e041cca001103ce83a2c114e08ab045182e1c0f9a08dd046c81ff40f6e03cf01948321c1972115307778204c107a0b1908be820fc002a0837016d8006c03da0b3b00ee8371c106601c907e5820b41ab601a3081d820740aba0373023b8285c1ac5001b80038006c104a096503c181cdc0eb20e8b000881e7400020e6503e6823640f6e032908a9820f422fa08dd03fe80f3c190e0813065c825a412de08a7044f804541eb2082d007482b7c103a055d0794831fc15090015800d820940f06073703ac83a2c0022079d0000839940f9a08d903db80ca422a6083d08be823740ffa03cf06438204c0eae080703c082d541b8a0845073982e140e6a0b81045583bbc19720eff0003825ac114e063502108107c152203b901dd80f8c1862001509418320c020e0833003ec133c09910015845581f3411ba07fd046c81edc0c6a0ddd03f0800440f3a03cf03ac81cdc0f060001073283a2c0eae080703c082d541b8a0845073982e140e6a0b81019483bbc1632083f08a9820f41972029b000a820cc1f960f5f002ec364c10590015814d822ac0f9a08dd03fe823640f6e063506ee81f840eb2073700038006c104a0965000881e74079e096b020f82a140f060001073283a2c0eae080703c082d541b8a0845073982e140e6a0b81019483bbc1632083f08a9820f422fa0c87040983bfc068e0cb9045382244113e0103013182e7c002a10bd07ae80be4105a025d014480b6c193e04e50274849341039001b83e6823740ffa001103ce80f3c0eb2073703c1800041cca0e8b03ab8201c0f020b5506e2821141ce60b85039a82e04115608d903db80ca41dde0b19041f8454c107a117d06438204c1dfe03470003825bc12d6089104518227c11320b870038803f4047602d500f680494173e128f094581084083e0a9108f480fec181603e501f18265c1862005d045f84a4c1066001d01318073c238e10bd01668327c05f208f3027482eb41d210007839b81d640eae080703c081e0c16aa0dc50422839cc170a0735000082e041cca001103ce83a2c115608a3000381f3411ba08d903fe81edc136203cf04ab80ca412fa115307778276c13a2083d058c8209422fa083f003e801c2000f001103ce81e0c0e6e075907458001c01f61153041e845f40f06073703ac83a2c0022079d0003803ec1a4607f303ab8201c0f020b5506e2821141ce60b85039a800041702089104558227c02a60c87065c83f1410260d3904198006c01820071007e826cc099e127f05cf4006e0002073703ac81d5c100e078103c182d541b8a0845073982e140e6a0b810745800440f3a0007007d8348c0fe6015306438006c1025) (ReplayFast.packedGroup 2 0x37c0bdc05f2031d04168067404ba0a6d07e68037410250023800d8001c002a0967041281cdc0eb20757040381e040f060b5506e2821141ce60b85039a800041702001103ce83a2c079e002308a9801c422fa083c8011c00440f3a03cf000a8001c0eb2073703c1800041cca0e8b019481edc11c60023041e8291c0702))
def a4 : List (Nat × Nat) := [(3,0x1f80f104c82380f8031), (10,0x1f80f105702640f8031), (13,0x2920fc07882640f8031), (17,0x1f80f106082640f8031), (27,0x14807e03c41d20a903e016009e007), (46,0x2f00fc07c03500fe07c03c81a006a019), (55,0x1f80f107002e415209904a822010a08003e01e40c2058028013406a020), (62,0x7b03841bc0d7063026412c056), (64,0x15606b01fc0ec05802b813c032007), (73,0x5001f80f107083001720b005782a414e0a404781f00f207001b80d405c02c), (96,0x4001fe0f3077037817c07e), (112,0x8003fc1ec0ee070835c17c07e)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd41060b80a7c05420b8b000c820dc1cea062b07aa400660e6a075903ab8201c0f02078305aa83714108a0e7305c281cdc000e0c5905c083a2c0002083b047281edc11d607fd04d88237c0f9a081309118207401e208e903ce82fec10660c1b08be822ac079e0e8706348229c114601bd06f58078413ae013502288383408760013811382092001b0001060d820ec11d2079d047281edc11d607fd01e781e0c0e6e07590745822ac11be07cd03ab8201c0f020b5506e2821141ce60b85039a8001c1702033d01ad80cac1d0e09f9069e81f8412be0c5908c3845f418d209b1044f822641dbe119106dd80c2417a207f304198023415ca028d069b8004c089a12230190845b4001a0b8a8009c0004107608df03e681cdc0eb20757040381e040f060b5506e2821141ce60b85039a8001c1702095f08c3845f411d2079d047281edc115608eb03fe80f3c1d0e0c6904d883a2c114e089f09418045401f2116d07b68209200230001041d823a40f3a08eb03fe80f3c0f06073703ac83a2c115608df03e681d5c100e078105aa83714108a0e7305c281cd4000e0b81019e80d6c12be118708be823940f6e0e870634826c4114e089f02ee8151c007e127909408107c1bce081301b0820fc071e022b0008833cc022a0dcd08b6820cc13a61043041b400460002083b047581ff4136208df03e6823a40f3a03cf047281edc1156075903c181cdc1d0e05dd06f3820fc0eae080703c082d541b8a0845073982e140e6a000705c08257c067a0e8b01ad8107c06c2038f0115849e40fe60265021080ffc150a117101f18151c102612810634845f4007e053902ec8177c1a7a07e1062c8461c05aa02cf000880c2c1d3e0ccf023f800640d9a0c490742400460252011f03c081cd40eb2073703ab82e1c0002083b047581ff411ca07b7047481e74079e09b104558237c0f9a0783074381774083e03e3021080ffc22ee0b3f05a18379c107e080705aa83714108a0e7305c28001c1702095f019e83a2c06b6036101c7808ac24f207f30132834f40fc2008d08b88151c10260a910940831a422fa003f019583164230e0b5306dc834dc15b200830753839ac22da083305a582734005e0b5c8003c0004107608e903ce823940f6e08df03e6822ac0eb20783039b823ac0ffa03cf0743831a413620e8b03ab8201c0f020b5506e2821141ce60b85039a8211c17060957019483bfc1a460341019f8317c0fe603dd03f080234000e01290008820b41a5e05df02ee849fc1bce1179041f40046000e029b03c181cdc0eb20e8b0000820ec11d2079d046f81f3411ca07b7039a81d5c100e078105aa83714108a0e7305c28211c17060329069181fcc11d607fd04ab80f3c136208ab077f8317c07ba07e10046845f41d0e0c69012e8004c10260fc102a382094050600110172820da0027000703c181cdc0eb20e8b0000820ec11d2079d046f81f3411ca07b7039a81d5c100e078105aa83714108a0e7305c28211c17060329069181fcc11d607fd01e783bfc0682084b045583a1c13620891044f8004c1f82044d0412849fc01fa0b9e8009c45f4000e011f03c181cdc0eb20e8b0000820ec11d2079d046f81f3411ca07b7039a81d5c100e078105aa83714108a0e7305c28211c17060329069181fcc11d607fd04ab80f3c136208ab077f8317c07ba07e106b480974024e029b004680f940682084b0743831a41122089f069c820cc1dd602f9003b8004c104a00fd05cf82b2400fe02868009c0004107608e903ce823940f6e08df03e6822ac0eb20783039b823ac0ffa03cf0743831a413620e8b04b383db41912081d041b80b941ab500078000820ec11ca07b7039b81cd40eb20757040381e040f060b5506e2821141ce60b85042382e0c12ae117d047481e7411be07cd0455823ac0ffa03cf0743831a413620e8b044f8001c105a0013041283edc12ce0f6d000ac204c15be081c8009c0004107608e503db823ac0ffa08df03e681cdc0e6a075903ab8201c0f02078305aa83714108a0e7305c28211c17060957047481e74065203cf04d8822ac1d160eff062f80f740fc2117d0003820b404ba0d2303f98023407ca0e8706348229c11460b870009820dc05ca001504098151c1d460283041980a34052a029f0268835a403ba0dc7019080714207602f9064b400561096117d0453822441156089f007e8370419e6044d0141849fc223500138000820ec11ca07b7047581ff411be07cd039b81cd40eb20757040381e040f060b5506e2821141ce60b85042382e0c12ae08e903ce80ca4079e09b1045583a2c1dfe0c5f01ee81f8422fa00070416809741a4607f3004680d0410960e8706348229c113e0011007e8370419e609d707e0830dc089a0c0f093f8108422f606390141400460002083b047281edc11d607fd046f81f340e6e073503ac81d5c100e078103c182d541b8a0845073982e14108e0b8304ab823a40f3a032901e7826c411560e8b077f8317c07ba07e1012e8348c0fe6008d0425845f41d0e0c6904538224411460b8704098275c1f820c3702a38136c15c60c0f093f82a1408421221045f818e41cde083f01418070c04ca0297014f8446403c20db907d14001e0002083b047481e7411ca07b701948255c11be07cd045581d640f060737047581ff4079e0e87063483a2c114e089f062683d641025000183c181cdc0eb20e8b04558227c0eae080703c082d541b8a0845073982e140e6a001103ce800041cca0b810003825ac002a096704128006c004607fd046e8238c11d607b701948454c1a46083d03f9845f4011e0071001b80f3406b207e101a080e0c004e0abf0049820fc01b60299005c832c41bee10b100098007c04ba08330037c3bf410590027800881e740e6e075903ab8201c0f02078305aa83714108a0e7305c281cd400020b8100038005412ce0825000d83a2c1cca002303fe8238c0f6e032908a9820f422fa00370475822ac06b2038306e58207412de05a10175825a42426007101e681f84114e08a3041b801bc004d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x757040381e0416aa0dc50422839cc170a0735000382e04067a035b0195834f40fc20c5908c3845f41d0e0c6904d88229c113e0899060d8003410260bfb026b820cc04c6) (ReplayFast.packedGroup 0 0xcc23ac0ffa03cf03c181cdc0eb20e8b04558237c0f9a))))
def a5 : List (Nat × Nat) := [(0,0xfc07882640f8031), (3,0x1f809903e01e4062007), (6,0x14807e03e013207f03e01e4092031), (8,0x3f01f20d504c81f00f2031), (9,0x1f80ce03f81f00e206f), (10,0x14807e033019007c03401600aa008), (12,0x2900fc07c03c01aa0ad05482640fe07c03c81c4062028), (55,0xfc06b828013209604281f00a8018)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8d08ae83a841d060911009c81cfc0e7a0717038c81e1423be079704bc825b418e20b8502ab8156c0bea0793047f821ec033a0113028481c040a660493024a8136c088606f703c882e04027a0c7d044082e92022705b5004d8479c0b5a115d03cb81e4c033a0785043d823fc11ba02e7046a80bcc0386088900898472c053e01ef00f882e9c1c020bdd0870830d4109e00ed042d83b5a05ff070907ed8189c13b6078903b181f4418f6115d04de826cc06aa09ef02e38287c0b420e93036884654127e061504be83eb40785011385e682c2c0136009508f380bb404760889005e82374011e009d07b28070c11f602e7046a816d40b6605ad0746845741d420e830488840ac0f0a079704bb831c40aae055b03c9821ec033a0e0700f7807c403ce0ba705ee830d400be011304278216c069e0bbb08d640bb60f7602ed03c340bce0ef6009b004a81e540fb202ed82d68457205d7080105ad82d341cda077903bd83cbc05630995083940abe1aaa02af015882c3a05d3093b08b382d6c132a0f788172c212c12720937049d81d5c0f020735040382d541d5502e3849c824ec0c120d170170c48c4132d02df839d81c540eb60e9c80c8c22c4115e073900c882fe205bb074d068740b6e1e160f388167c25ec12e2047703fb40b3605c60af4800bc005c231d02a18623821ec174901fb804a82c0203ef0257014f80b0c18260bff00fd807dc14b1029784c482634132a10da80a6c21bc10d6014c814ac15742115028f875480802051b02570642809f40ff1028b8133815c41f710287841580a1603fe12468141c1cfc0e320717039e82e1c1f060b3c813ec26e41bb90273817f809c6080a0f9e8137c265c19d60c8102bb8103a04d7010307a840686119e01a100ed4099e1fc2082e8132c1d840f8a07cf0469849c204bb0e51008b8111c1d0900a180508234c24bd025b84738236c1e7a07fa8125c49040f4d024980508234c007b003d0010c21540041022b82ac80fa4044f0b0508454081619f60767092f836b2040311e1039381ca4170101e987d8829fa03c707550399802e203af0d570731400961d7a002503af4072e1502032d03ec4047e023e0021042882cd20007011f00738000c24be089705c8402ae125e0f2d03b4821d42451009182b3831c4141a0620803dc026c0142009103b381d9407fa1184803ac46a40fca0bb48002c0014122a08d30559801ec150e007500558481a0393095104a480d5a032b08d1004e8487a0327098304c0829140e95018f801e8394c004a123280c6c1104020a079880a9c1dbc1b3e0770809cc027423f10135804e834120253040101fe8464a024f0bfd03f980b840571011183df803ee1ca60dac807bc22ac11d205a08078c1e840e86071d001283164170a0841092e83bd201b707ed055181fca01a70307018783294170100cb83c683c14007a002506d6402e621de0b57039881d4c100a07b503e5839cc170a121c8056c2354156100a587a9821a406ad00998550825f41bc20a5e804bc283c23150093855382be2011b0a11022d83fca01170603030281544011305a907334021e07c2008582d8818120107075f02b182f9a00d30069003fc09c4010d007784da818ac0a5d007180e18075c15d20b56801fc04dc027202b2801cc24bc12660931049a83f241e66086503ae4007e032a0cab008f837e20023058f020e841c2001b062906464001e112208ab044f81d640e6e0783074580004107608e904758237c11ca079d03fe81f340f6e09b101e783a1c18d20007041e814e40a7e0547040980044001a0147000f824bc230e0957019483bfc1a460341062f81fcc1a720833069f8134c173e00fd00838209412ce0f6d064482074106e00230013820b41caa0303054281444247e0e6702be833b2004f08a7044c8356c033a0249009d4008e0f06073703ac83a2c0149001f80088003403da0001041d823940f6e08df03e6822ac11d2075903c181cdc0f3a08eb03fe80f3c1d0e0007041e8151c10260c6904d883a2c11460757040381e0416aa0dc50422839cc170a0735073282e0c12be033d069e80d6c0fc2032b000d834cc107e082d026c835041a6a116d07b68353c104a0837000cc0b7c1b1900118000820ec11ca07b7046f81f34115608e903ac81e0c0e6e079d047581ff4079e0e870003820f40a8e08130634826c41d160757040381e0416aa0dc50422839cc170a07350270800441cca0b8304258257c067a0d3d01ad81f8406560d41000c834c402220096800cc1d640e6e0783073283a2c01ee116d04168353c106e019300c68022200230007041e813840002083b047281edc11be07cd0455823a40eb20783039b81e7411d607fd01e783a1c0a8e08130634826c41d1608a704488227c125e1187019483bfc1a46034103f9849fc0072083700088324c139e0caf0412400460f06073703ac83a2c01ee00988006c0004107608e503db8237c0f9a08ab047481d640f06073703ce823ac0ffa03cf07438001c107a05470409831a413620e8b04538227c19e6011500068399422da084b04af80cf41eda0dcd0412803e41065000d8000820ec11ca07b7046f81f34115608e903ac81e0c0e6e079d047581ff4079e0e870003820f40a8e08130634826c41d1608a7044f8461c1eb20dc104168209415be096707b682072000f0001041d823a40f3a08e503db8237c0f9a08ab03ac81e0c0e6e08eb03fe80f3c1d0e0c6904d883a2c114e089f03ab8201c0f020b5506e2821141ce60b85039a845f4000e118705c08316412be033d069e80d6c0fc2032b000d845c4107e001f00088305c053600190006820b410260e6f012e8488c1ede081c8008c0004107608e903ce823940f6e08eb03fe80f3c0f06073703ac83a2c115608df03e681d5c100e078105aa83714108a0e7305c281cd4000e0b81019e80d6c06560d3d03f083164230e117d0743831a40a8e0011094f8204a003f026301328099c106607f3018482c5200370a5f01b0834a2003300110000820ec11d2079d0472800640f6d) (ReplayFast.packedGroup 4 0x145820681f5c17c20605029981ba409aa0b1b03ed8051405e7019d06f9406de0e1e0627080f815c40b0607d90304822241b4a01b7093b40bb61366050902868149417de0e6508f984402027b070903b1826cc0f120c7b03138276c0f76057308608102c22520f4f0368846540a4a10c305184044e012a008f03e88189c13b611e7004d81e240e12115d02e38027c02260a1f017680cec081603c48089c479c012a008f004d802740e16070f0378848540e1a070903138276c05ce08d5009e81c1c0226078903b181f4422ba05450765837ec0b5607d503ee81f6c120201bd060680a64053e0b1b00f081ba4036e019d03018070e0aae07d68089c04f413ea07070371802f411ba11e7004f8026c013a06f1090a81c340e12062704ed80b9c11aa05b502d6845741d06102b009c81cfc0e7a0717038c8477c0f2e0f4f05c281e1405fe079106ef8240418fa091105018070c05e60889011d8044c1e56097307a28045402560125059a82c6c0607004f00304044e0aae055b00894070e0c4e09db03848457413ea0e8307a781e140e0e070b0386814240e02049304b682cb41e76087b04458070a05ff10ad084f80bd41cc901c383138276c22ba073d039f8477c170a09b3038c81c5c0b2605f5074c814cc204204cf03c881e6418fa0ba30606404f60dc608dd08f380254013e008f004d802740de21215038681c240c4e09db046a83f6c1eca02ff02da816cc0b5a))
def a6 : List (Nat × Nat) := [(1,0x52413008403c81540920380120064010005), (2,0x13207982dc16809803a01840b005501c00d806a02d0120088032008), (3,0x7e02640f8031), (6,0x3fc1e20c105b82a4140040), (8,0x8083c41d20c1056829014202c), (11,0x2d813c09804b8218032007), (12,0xb003800fe071030816009e020), (13,0x7f83041700b005782b414c0a5050023808002e), (15,0x6402600f205002781240880370100064010007), (16,0x11804c01600700250100064010005), (17,0xfc05682a413208503e0134092045), (18,0x15809804380a404a018), (19,0xa603801980c803881a00c20550268124088031), (28,0x54026010a009), (30,0x12808c02a013006802c00e00600290100064010005), (31,0x17c07e033410007d03a013407800d), (52,0x13605b01fc0e603e01c00dc06a026), (56,0x1bbc1e20d806081fc0be04f), (58,0x2d812c05601b008803c017009002800c004), (59,0x3fc1c20de06c0340182060), (61,0xff06b82e014c09804381e4072029), (63,0x13605b01fc0e603e01c00dc064026), (65,0xfd06682d41600a904c0230058018), (66,0x8003f41f40f906e02f016a07c), (67,0x8003f41f40f906e030416a07c), (68,0x3f41f20f507503981c80a2), (69,0x4001fa0fa07c83981c80dc06682f014407c), (70,0x8003fc1f40f607583341960c104e024811407e), (72,0x10007f83d81e20eb07403780fc070), (73,0x4001fe0fd06d03041700b004f0248114040), (75,0xed06d033019604a), (76,0xff07883681a00c105c02c01400920470228110040), (80,0x11804c01e40c20550148064010005), (82,0x7402e01600a60440210092009), (85,0x14c07e033013008703601540a0018), (86,0x16007f837c19e08003081600a0041), (92,0x12807002b81580a8051024811406803000e0060029), (101,0x2500c005401a008003801800bc05a008), (105,0x2b4052416e09904b822808c02f0148038014008), (109,0x2f80fc06a02d81000790360184078036), (120,0x2e815c0ac051027812408a01700a404a006), (123,0x4001e20ee0740340062029), (125,0x12806002a00d004001c00bc052004), (136,0x12806002b815006802000e0052004), (137,0x3fc1fa0f5078838416807f03c8184082039), (143,0x52413005802800e006002000c8038010005), (147,0x2f80fc05b02d00f407903881b0078036), (148,0x3fc1cc0c105f829c10c026), (154,0x3a016009803c8104072028), (156,0xa804c01e4082039), (158,0x7f83f41f40f607883901c20b805b82d00fe06101a00b8050018), (162,0x2000ff07e83e81e80e106f03401980c005f82e816e0b4050026412408a04001fc0f806c030814009204101a00bc05a020), (166,0x53819c06e02f014009e00b), (169,0x4a015c0ac054028c0d0038), (198,0x19e0c7054012408e028), (199,0x128054022810c08403400e006002f01680a4014008), (200,0x2300980308154070013), (201,0xff05c0298126036), (202,0x11804c01e40ae0550208064010005), (208,0xb0038010006102c01540a001d), (219,0x1fe0fd07d03d01e20ef074838416807f03c81840b005702480d005e020), (225,0x1fa0f107682d0098034), (228,0x3a018e0b805802a410e028), (229,0x19c0a9052821809c034), (235,0x1ac0ce064031c10c049), (241,0x4a01c00ae05602a014406803000e0060029), (244,0x7002180c0006), (251,0x58422e0fc07c02000fe07d03c81c80e205c02b8154084022), (253,0x14006002000fa07902080d4060020), (256,0x660218098006), (258,0x2300e006002600f205502000e0010006), (275,0x2000f107703b01d00bc05802b414802c), (277,0x2000fd07883b81d00b505802b414802c), (292,0x12808c02a013007903401840b00300148064010005), (293,0x5301e20ed06001840a004d022010005800c), (301,0x7f83c41c00a60470180062029), (302,0x2900ce064031c10e06802c0140092008), (306,0x2c00fe070033815c09803c81840b002e), (307,0x2c00fe07003581a807903081500a0020), (309,0x15606b01e40bc05802b812406e007), (311,0x1e20d0067831817e0ba05b0278138092047022809c03e), (312,0x1fe0cf060828013e096), (313,0x3fc19e0c1050027c132087), (318,0x2000c105a82b4132040), (321,0x5402880b403a014008803c01c), (322,0xb803c00fa079038814009202d), (323,0x17007803500fa07902a014009202d), (325,0x16007883bc1c00d606a02000f206102c01500a0020), (326,0x80035015a09903e81e40ea040), (327,0x1a80cc026012408a006), (330,0x4001e20ee074034019a0ad), (331,0xbb05b021406c006), (336,0x3300e205c0280134088030016808001c008), (343,0x7e83c018008003e81d40e20680280104070020), (344,0x164c19c0bb051027813804e), (358,0x14006001f40c204101e00e005a020), (359,0x3b01b80ca0600284098040), (365,0x5400a000c004), (366,0xc8024002800c004), (367,0x4c006000c004), (368,0x1fa0fb07303901740a204f027012408a), (369,0x8003f41e80ec07303901b809e04e022810e07c), (370,0x7e021c0f8004), (372,0x59306702781380870270108044004), (373,0x593067027813804e), (374,0x3fc1c20df06802e016e0b0057028813209204502200c2018), (377,0x14c06601b00c2055028013409202d), (385,0x25c0ae03700f807a03001780b401c00d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a9804a81f5c12b209d5039081d140e8e11e7017682e140e3e0849062c81f64110608fb004e81d8c03e2034503ed80bdc086604eb023d827a408ba04bd02668135c0fba07d500dd82f9202270095039081d140e8e11e7017682e140e3e000b0424831640136009f03c48023c0fa2009d063d805140ec601b7073b845f413a2051502b8806a4022607d707178115412b207db01ac80b0c03da0345019f82bdc179a054503ea831f41202031c81acc002c012a074503a38479c05da0b85004d8027c0f12008f03e88027418f60145039081d8c036e0e77028a815c40352011303eb8256408aa09d108be826f40146035901aa80d5c12860947051883bac064e047b029481f74077203bf027782a54037a061681acc02540e8a074708f380bb4170a009b004f81e24011e07d1004e831ec028a072103b1806dc1cee000b028a815c40352011303eb827441c5e07db04ac8115422fa071f05e68150c0a8a07d5063e82404069e047b023b8251401d2055702c783bac022a07e107f181f7406a7029b060940d3e09de04e506ec4044e013a009503b1845f401360789063d8023c0fa211e7004f823fc067a034f02a281f5406a602f7017c80c540fb6016f00ce803741bb211c9031381f8402260fe281a9c026c012a078901a78150c179a08ff046a802740ec6117d063d8023c0fa2009f077580c640fba062707ae83f8c0fb6011306f681f82069f009b004a81e24137a009d063d8023c0fa20763004f80d5406ae0943019380c64077203bf03138188a067b0721038f8212418b2074703c481d8c18f601b700a2826f403ca01ed018a83bac064e07dd019882c441f7e035501ab81eec0f46033301dc80efc11ba1161088281f8206630bcd02a28320c0fa9031583c4826f40e3e0721017b8250c0fb610c5068a81f54179a0c7d056f406a60ae2051504e8802540e42074503a38479c05da0b85038f8002c10920c5904978026c013e0789004781f44013a0c7b00a281d8c22fa09bd0051825ac12e209b300d480c54128a02f7018d8250c0fb610c5068a81f54179a0c7d048080cf40fae019d019880d2603da0dd8819ec24040a2a08d508df81154020e0495072e8045c194e05cf00f68132c1bb209df00ce811ea0353009d004a81d8c1366097104b5815c40a2a09d1046a8002c23ce009b004f81e24011e07d1063d805140e8e072100db839dc0e8a02ed05c2845f4014601a9022a8125411f6033d071781f6c068a0dd906728363418d604ef03ee81f841e36047681a2c02540e42074503a38479c05da0b85038f8212418b2009d03b1845f4013607890161807b4067e0bcd02a2837040fa9033f804d802540f1209bd004e831ec011e07d1004f8028c1f7e035503d18251c18fe055702af837f40fc1033d847d80274012a076304d9825ac0ae20721038f8212418b2117d004d81e24137a0c7b004781f44013e06f9018c83f8c03ca01ed031280cc4067a07e080d4c0274012a076304d8826cc12d60571028a81c840e8a074708f380bb4170a071f00058212418b2009b004f81e24011e07d1063d80514036e0e7708be826f4014607d7047f80c6403d601ef00f2807b403520331019ec2c441f7e035503dd81e8c066600b1046e82c7a066309d1038f81c84179a054503ea83d8c18fa0f06818ec041c022d01a983eb823fc0ae2051504e8823540f120145073b81d140e8e02ed05c2826f40e3e072103f0818941fc6031d02e38188c081601a903dd82c6c06620a2903828168419fa0bcd07b181f52066307e1031281f5c0a2a0331050e82a3408c6033d0301815640ab60a2f03d140cf60c4a05f7037582cb2066307e103028182406ee108080d4c1e24033a01a903ed8126c0b560f69025c80ebc063f094701ad40c760c4a051504e8845741cce070507fc40c6611fe08d5004e802540ec6117d004d81e2418f6008f03e88028c1bb20a9b00ce81f840fb6062507f182cec0fba02ff826683f3a001711e7004d8027c012a0789004781f44013a0c7b00a281d1c0e42076300db839dc0e8a02ed05c2845f4137a071f00518399410960343018383dcc20fe108d03ea8237405ce08a904b5825c412f609b308c881f7c12020c7d062c8097403da0dd900ee8145c001610f1017f8344c0ae207dd065382cec092a0fe3022a81894061307d700d281f8205ff01ed03ea81f7c120207d9074282224099a0b3503ed821cc10a6087506358068c0f460e6903eb81f840ab204748005c028c013a009503b18027c23ce009b03c48023c0fa202e704d981f7c137a072103a38399420fe07d50480822a422fa0c7b07b981c7c0e8a02ed05c2831f4060e034304b58464404ba01ed00ee8145c1bb209b104bd825c4148a035b07c280514036e0e77018d8002c0fb602ff054d806b40fae030903ec83a1419ca030b82e7828d206130e25022a8129c1519025d87668097205ff07db073b8262c132a07e1031280bfc0b560ed108ae83a0c1d3211f1066481b940dce03f507f180d84245d02ff83ed81f8409da062503ea839dc131e098b04de81c8414ea02e303eb8486c0b2a11428005c02540e42074708f3839941096071f03a280bb4170a0c59004781f44013a0763004d81e24137a107f03ea831f4013e02e704d981f7c120208a9063d83dcc028a01b7073b845f40146000b025a8039c022a01ed06ec831ac033a07e103eb8189414e902ed84c78262c132a0773083382d0416e610a08005c1c840e8e0e6504c78262c132a0773083382d0416e6071f03a28002c14ed02e783b181c840e8e0e6501838263c1316099503b98419c16820b73063d81c7c0e8a0ecf052880c9c0fb6000b80078002c20da0b8305b88428c170901b784de814f406aa0f85019883992028b03450526404f618f60bef08008399202270095004d81e240a8a07d504808023c0fa2009d03b1837ec0fba09b308be8479c1d96053d04de831ec0e420747004f8189c13b602e7046a81c240de2070f08ae8171c0226013d037180bb4036e0f4f02d18188c0f46055702ad810240289) (ReplayFast.packedGroup 2 0x7e107d3831ac1366097c8086c1f5c12b209d503ec81c840e8a0747017682e140e3e0849062c824bc1cee098f03b1845f413ca09e9022d839f406b20361067280d740fba010d06f840d861366062704be8481423e5035d83eb81f6411f6092f08be831ac19ca07e103ee83e94061a0e5f026340d660ec607db017b810cc1eba04bd0672813340fb9))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8d500058263c0136009f08f381d1c0e420789004e81d8c011e07d1063d806dc028a117d04de8028c0fae09d504ac806a4069e010d023d811dc128e043302ab843040fb6) (ReplayFast.packedGroup 0 0x35986fd81f72021b0095008981f6411f6))))
def a7 : List (Nat × Nat) := [(5,0x7f83c41b60b404201e4082039), (134,0xff078836c1680790308130082039), (137,0xff078836c19e0b403c8184082039), (158,0xd805f82e016e0b005482881400990490228050018), (162,0x3c41ce0b805b82a4110028), (212,0x5841e20db06702d010a0790308130082039), (219,0x3c41ca0b805b82a41440990490228110028), (302,0x148064031c10e06802c0140092008), (371,0x1b60b805b82d01520a20500210068018), (374,0x59306d82d0144034), (383,0x6b835416e0a904c8250110018), (388,0x1f80cc05a01840ba034), (389,0x7f836c1b00d706a82dc12c056), (394,0x5680a403c416e0b404c825411008502c0134068028), (396,0x2c00ff07d03c41dc0e006f02d01280790308134082039), (398,0x148064031c0d00580280124010007), (399,0x6282e01600a9053022010a028), (408,0x2900f107482d015205802b8140068007), (414,0x15a02c20ff07883b81bc0b805b82d01440a004281600a004d02080d0050018), (415,0x5f01e20e806d834019a0b404602140f206102a8130082039), (418,0x5841e20db068033416808c04281e40c20550278130082039), (420,0xa483800f206102e01600a0041), (423,0x16006e836c19a07903081600a0041), (425,0xa483e00fe07d03c81a00ae055), (428,0x7082dc1680a904c8158068018), (432,0x3fc1f40f607883841bc0d006702dc16009e04c8230110086)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b05b382d8c167e0b6f05b48233424b208c3043b81e8c18ee055d0927811e406e60a1708cc80f2e0db211888025c1eec11ba00b70792801940f46004b01e4c157406e501cd80e68055c029e0fe50485809d402d103a383b981f4c1d6e0b65042182dc4074503c783b181f44061e092f042481f4c0e3e074503b981c840e8e0b8105da82e14234e08bb085f40e3e111607dd049781f540fa6071f03a281dcc0e42074701c78263418da0eb703ec82d9401f2084305b880e4417020b8501d1c210416d60b6f045b822d4167e0b5f075c82d8a07230867077d40e3e111607dd0497821240faa071f03a281c840e8e0fa704cb842fc170a0c7d062c8040c172e0ba100d480e2c0fc6040903138142422160ff681c5c303402cb0165060240e0e125e07d503e981c7c0e8a077303b181c840e8e0945021b80c9c061e030100d482e04170a0381842080dae217e0b6f04c482cfc1d6e0b6305b28210c068b0b71075d406a610ce01030089c2e7c0231000b804e802540ec6117d004d81e24137a0c7b038f81d14011e07d1039081d1c23ce009f005180bb4170a000b03f180dac1092092f0089831640fae09d504ac806a40fbe09b306fd8139412fa07dd044580cfc18fa010301a282f340a8a037f04a2810dc128e10bd008c83d0c06b5037f82728275418fe047b02c780dde13ca053081a2c256412fa088b04978263c06aa0f5704a38301a067f034503b1406a6012a009d004d8028c013e11e7004781f44001607e301b58044c0fae09d503b181e240352033f01a2c1f540a8a10ae819fc0254001607e3004d81e24011e07d1004e81d8c03520dfb03ee8098c037a00a3004f8479c06d60f5d03ed823540e42074503a380bb4170a071f04248316422fa0901008180cfc179a0543019880a6c03da018906068078402c7016300c140cfe012a072103a281d1c23ce02ed05c281c7c013a009b00518027c011e07d1000581f8c06d60849062c81e240ec601a906fd81f7402060c7d04de8044c0fae095904ea831ec1366097d044583d740fb6092f01aa80d5c067e094301a3842f4172901a9804e8026c0146009f004a8479c011e07d1000581f8c06d6011303eb8256413aa072103a281d1c05da0b85038f8212418b2076308be81e24068a07dd01bf8240406ee02c300f6806a406620e2f019f81f6a06ff0095000581f8c068a07dd00de80274013600a3004f8479c011e07d101b58044c0fae095904ea81d8c22fa078903ea83e940a8a0f7503f081f6c033e033f01bdc0b0c15290345804a80274013600a3004f8479c011e07d1000581f8c06d6011303eb81e2418f6034503ea815141f850345804e8026c0146009f004a8479c011e07d1000581f8c06d6011303eb8256413aa072103a281d1c05da0b85038f8212418b2076308be81e2418fa090101bb80b0c03da01a90288838bc0fb6033f01a28151406f30bcd022a82754022e01150083803a415ee0583063f40dde11aa009d004d8028c013e009508f38023c0fa2000b03f180dac022607d704ac827540ec6117d06c680d3c0fb20e2f022a81f6c08ee0c6b01bac155c0fc1036b83a281d1c05da0b8503b1845f40f1209bd063d81c7c0e420e65017380d0c060e0f73083f822a412d609b308c881f540fbe0c7d04808097403da0d8d059d81f641a2607dc8089c02540e8a074708f380bb4170a009d03b1845f401360789063d81c7c011e07d103908027c10920c59008980c5406d607df06fd83d74215a07dd03ed81f5418fa0371806e8040c06df08fd008d40dae01360095004e81d8c011e07d103c4831ec22fa074503a38479c05da0b85008980c540e42071f042483164001607e3004f8028c11aa036b04d9837ec06c610ad019381f7403ea07d5018780db6037a0263070a40dae11fe08d50089802540e42074503a38479c05da0b85038f8212418b2000b03f1802740ec6117d004d81e2418f6008f03e88027c0146036b03ee806f404c60b3b01988434c21aa0b1107df81eec0f4608dd067a40dae11fe009b004a802740ec6008f03e881e2418f6117d03a281d1c23ce02ed05c28044c062a0721038f8212418b2009f077583f3c05fe096b04bd813440fb607d500ce831f401ba0dd908e68046c1bf201ef05e68041c0fb20fbf0716814440f460cf1043d8050202270095000581f8c013a076308be8023c0fa2009b03c48027c014601ed00898235411fe036306ec82cec033a07dd03ed80d9605ee02fe81b1c23fc0ec60dfb07ae81f740fb6035d80de808b6033a01e08089c0254011e07d1004e81d8c0136078903ef8276c1366011303ea8151409b60fb48089c0254001607e3004d81e24011e07d1004e81d8c0fbe0dfb03ee8098c013e0f5d03ed826cc0312029b015f81c840e8a074708f380bb4170a071f042483164131e098b04ca845f418f600a300818044c146210bd026e805ec03aa010d03f083214182601b1054c82f341f7e07a28086c276c131e099500864044e0fbe09b304ed81e24137a072103a3824f41286097d08608454c19c20fa70609830c40fc2010d85f0818bc0a61000b804a81d140e8e11e7017682e140136009f039081e24013a0763004781f4418f601b708be81c7c0146000b042483164021a07df06ff8276c13660505031383d740a6207dd055282ce40fb604e5027481f540fc207d7063e8037402060c85047e8396c0236111500b781e8c02ce02f9065b40436012a072103a281d1c23ce02ed05c281c7c00160849062c802740ec6117d004d81e2418f6008f03e88027c022607d9047d8043406ba01ed018a808b40fba0fcf017f813440fb607d5006e837e2045b01ed00f2807c40e42071f0424831640fb20883047d823540f1209bd019883ea416220fbf01aa815d40f7607a3019982374045a087b08b082e9c0fc20c7d067e81f5205ff0c7b017f40d7611aa009d004a81d8c22fa008f03e88027c0146035900ce81f6c1eba0ce503ee81334061a030a81acc23ec013a009503b1845f4011e07d1004d81e2401460e0706ec806ec06b1) (ReplayFast.packedGroup 2 0xc248025c025401360789004781f44013a076306fd81f740a8a07d508f38002c18f60959004f845f4179a09b304de825f41116035b01a380e0c19ee02ef0051805140e8e072100db8150c1eba07db086080e3c078e0103043380be40f7608dd038f81d14170e07d303b98263418da07d9047c8370402de0155009280624039a0b5f05a882d341cda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x55d02a58157c0b0607e103d18399c190a0c130144802c4057207e302e8817a408120509030b407360536016f03ed811d408f204f30293813dc091207e102d18321418c2) (ReplayFast.packedGroup 0 0x39b01b700a2845f4014602bf014d807340aae))))
def a8 : List (Nat × Nat) := [(5,0x1e20db05a01e4082039), (37,0xf107483841a00cd05a029013e08503c8130082039), (134,0xfd07883841bc0db0500248114060), (137,0x6402180d0058024811808802600b0038010007), (177,0x2ac0d603b01d40bc05d02c015c0aa046), (178,0x2ac0d603f81d40b005702a811808a016), (212,0x32010c06802c015c092044013005801c007), (230,0x5241f00f107483841b20d4068033c19a0c405d82e016e0b405802a4144099049023c11808a04401e40d005702a813008203901a00a002e014), (278,0x16004001840bc05802a814009a020), (383,0x35c1aa0b70548264128018), (415,0x1e20e106802e01680a90428120068018), (418,0x6232f3169c1b40ba0510278084022), (428,0xb002d00f206102e013c082039), (430,0x2c008003f81840b005702a814009a020), (433,0x5801c20b805b82d015208504001fc0c205802680d0040018), (434,0x35c1aa0b7054826410a018), (437,0x169cb260da05a028813c0920450108068022), (438,0x2ac0d603f81e40c205802b812402c007), (439,0xa403200b004d0248118088008), (440,0x14806401600ae0550268124010007), (442,0x1e20ed06682d00f8034), (443,0x8003841b80db068032c140060), (444,0x14807883a41bc0db067833419008c02c01540a004e0260124010007), (445,0x5f41c008003081780b8058), (447,0x1e20e9070836c19a0c405002300c004c), (448,0xb260da05a028813c0920450108068022), (449,0x1b40cd06403141700b705a028814008804281a00b005701a009803000e), (453,0x2f015607c035810007f03c81a00b005702a811808a016), (455,0x1f00f107303901c20da06b032016e0b405802b814409c047823011008504001e40d005802a80d004c016), (456,0x32010c06802c013c092046013005801c007), (465,0x164c1b40ba05a0288138034), (483,0x1b40b4051027010a03601a006002e006), (484,0x7883341600ad055029011802c), (485,0x75036819c0cb06082ac08202b)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbcd0005802740ec6117d04de831ec0e3e0745004781f440e42074708f38027c05de0945017b824f421860943012781f6c2182035b01a38014403d602c300f3807b402d6013105c2831f418b20ca306e0822040fba07d905d380c5403370095004781f44013a0763018681f6c01360789063d8093c0fbe08d500058027c23ce07470390806dc028a00a303eb8059c033604ff03f0811d4190a055d02af82a5c0f45019b83eb81c841092071f03a281d1c02620b85062c82204132e07d102ab811e405220457073381724073603c308f182a2402e7006500278035202d7084903ea81c7c0e8a072103a38263407460f1905c28259418fa0c59056e81f6202cf07d700d18067c06ea04748028c02540fbe08d5004e81d8c22fa00a306ec831ac033a01a303f083c440fad004b8424802540136078902a281f540a860bcd00058027c23ce07470390802740ec6008f03e8831ec036e014508be826f40e3e07450051826cc1bf60f5d03ee81f6c009607d7002882634130e030101d180c9c170a02f9049e8430c12860315063e8316412fa0c6d086080d6c02de015500f6826a4134e034701c7805ac036a01b100b3818bc0fc1016b83ec8040c0fb600dd047e8493402d6025700b981f84186a0aa9031781f8c1f0205c707e840146012a009d03b18027c1eba07db004d81e240a8a07d5002581f5c01ba008f03e8837ec0fba09b3049782124179a000b08be826f418f6071f03a281c840e8e11e7009882e1418b20051049e824fc217a10c101ad81eec068e01338440806a200a30095004e81d8c013e0f5d03ed82f340136078902a281f5422fa004b03eb81c840e3e074503a38479c0016013105c2831f415be018900918049403da015500a3805bc011e07d106fd81f7410920c590081831ec1f5e024f006e823f4136601b700a2826f4170e07d303b98028c12fa088b009980c8c10f60b35046680334018e005100cd833dc217a033308a382c7c00a607e108f28074409f201b505b48050416da0b71042182d9416920e6d05a682d4416be0157048780602033707db03a381c7c0e8a072105c381f4c0ee602ef017c82da416da0b71042182d9416920e6d05a682d4416be014980cd804fe02ae016a8028c1f5c10f6088b012781e24137a07d3038f81d141dfe0cb7019d80d1c21860fa70792833a400ca005f0028815e417ba115b009f806c4177e014903f0846bc0ab206dd079540c8e0fb6117d04de81c840e8e07a30194832dc05de02f904cb82b540ab207e106428300a049f07890471823740f4610c3065b404ce125e0789046580074173e0347077f83c4c0f45013183e981dcc0e42074701c04012e012a009d03b18027c1eba07db004d81e24011e07d106fd81f74125e054503ea82f340016117d04de831ec0fa6071f03a281dcc0e42074708f382564009608fd006e804c40662011d05c0803e4170a07d90420831b406d50131804a8026c0f12054503ea8012c11fa09bd004e81d8c13660c7b04ac825f4013e0f5d03ed8023c0fa20dfb03ee82f34001611e703a381c84036e014508be8028c02aa01ed0127804c40fc2062f02ab813cc02ce02910471807440dfa0213029881bec02661267028481eec18ca07e28099c23f411160959049781e240fb211f3007c8053c2182013304a3811f203a3062f04de81d8c13660c7b04be837ec0fba092f02a281f540b4601d102988235406c607e3076583f44165a05c701b0407461116049103ec847cc03a2057b06ce40a461f7a07a280b3c0274012a076304d98026c0f120c7b04be831b4135207d902988067406b1013180f680a6c02de02bf004a802740ec6009f07ae81f6c0136078902a281f54009600dd047e826f413660c7b04ac825f41116008f03e8837ec0fba054305e68002c22fa11e700518321403620c1300b3805b4051207e3017c805c4064e0e070180804c4153207a3065b83bfc068e03828098c1bfc1ada05570879814241f4d004b84ac80254013a0763004f83d740fb6009b03c48023c0fa20dfb03ee826cc1092054503ea8150c179a000b08f381d1c0e420c7b00db8051422fa09bd00518012c0652094301998251c0f460327047180c040646055702a58157c0b1e058303f08399c190a00b1048a80f1c08f603d1093381f64231208f9007c804c4052202bf014d80ae41826028903f181744081603d582f48187a052307a302a281f540a860bcd03e981c7c0e8a077301988045c023a089500728014c145a0291013480a2207a300a3004a8479c013a076308be8002c179a009b03c481514011e07d106fd81f74013e0f5d03ed8012c0652033303d18238c13660c7b04a180c9c0602032302ab8157c0fc20c85005880f1c0b1e094704de8256412fa084903ea81f4c0e3e074503b981eec1f4e03cd048082a8c033e02bb015f80b0c1c0e0abd062280cc4037201bf060440f1e0fc207a303ea81c7c0e8a072103a3813dc09ea02b3085f80aec057e0b850029831f411360ca28191c0274012a0763004781f441366009f004d81e2418f6004b04a180c9c06020a31019481e8c128e09bd04ac825f41eba07db06fd81f741092054503ea8002c22fa071f03a281c840e8e11e70051811d408f204f30293813dc09ea07e1085f83214170a0c7d062c8040c06460fa702448168c12060d07015f844320647009503f08026c0f12054503ea8150c179a009d03b1845f4137a0c7b00518499c0fb20dc1015f80a6c221a0c1300e6c3fb40fc5004b804d802540f1209bd004e81d8c13660c7b04ac825f41116009f07ae81f6c011e07d106fd81f74125e054503ea8150c179a000b08f381d1c0e4201b700a2845f4014610c101ad80d1c07060cf7017780be4071e030f019180f1c02060e5d002583e9c132e01cd0198837041206090101e8811d408f2052701e9c12240b4503d182c78160c079a052101e7c11b415ed03cd823d8121c0a6101cd804e8026c012a0789063d81d8c013e09b3004781f44061e032304de825f40fb60dfb03ee8150c179a11e703a381c840399) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x901046a82124179a000b004e81d8c22fa0c7b038f81d14011e07d1039081d1c23ce009f009882e1418fa0c59008a8045c1b820c83042f8218c020e07d903ee80c341dd60fcf017f825ac135e0d2b03ed82b7c01d2024f067b82e9c06a202ef00cd81eea05df057702038124c097e03c080e8c02540136078902a281f54009607df0480823541092) (ReplayFast.packedGroup 1 0x5ef07dd017f81f6c01d2005080b5c261c02d502ef80f380b0c03d601d1004a8026c0f12054503ea8012c0fbe))))
def a9 : List (Nat × Nat) := [(37,0xf107483841a00b404281e4082039), (40,0xb003c41c00d006202d011807902a8140082039), (152,0xb260da05a028813c034), (153,0x32010c06802c015c092044017809802c007), (159,0x15406a01700b605802b8154088014), (164,0x15406a016c0b005702a8134088014), (179,0x1e20d006202d011806102e8154098034), (181,0x5201b40d006402d01600a204f826411808503401600a0034), (185,0x28012e06002b810004101f00c005e02d013008001c00d), (205,0x5f028012e07883801ae0d4068033c1880b4057027813808c04281e409804101c80bc04c00d), (230,0x10007883b01a00b405781f80e0034), (232,0xf1074834016809504281e4082039), (295,0x1880b705a026411008502080d0062028), (328,0xfd07603681680a904f021406802c), (375,0xb085201e20e906802d013c08c04281e4082039), (379,0x5801e20e006802dc1680a904c825011807902b014009204502080e4068018), (486,0x8003841b80d006783341880a004782300c004c), (487,0x7703b41bc0dd067833418c04e), (489,0x10007883b01a00cf06582c011e070), (490,0x8003fc1ec0f307702f80fc07b)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x333049f83efc128607450005804c4170a071f05c082c440f760881046e845f401460329019180cac18fa0ba7002881f6c05fe07dd059d83394066307e302b881f6206570161004e802540ec6004b04d9825ec1152009f004d81e2418f609bd000780d540e42074708f38023c0fa20f8507328251c127e07450005804c4170a071f05c082c440f760881046e80d5c068e014503ea8391c1996044f03ed81f74021e005107308079c174e057103f1802f414c1032980b080274012a07630025826cc12f608a9004f8026c0f120c7b04de8003c06aa072103a38479c011e07d107c283994128e093f03a28002c02620b85038f82e04162207bb04408237403ca0ba90028831f40fb60315872381f5202c30095004e81d8c009609b303ef826c412f6009b03c4831ec011e07d1000781c840e8e11e704de83e141cca0fbf03d18027c06aa09470199824fc162207bb046e8028c113603150480823ec11fe07d5072381f640fae10d9067c8137c0fb607e108a48095c033e00b1010e8031e186602b28025c0254013a009b03c4831ec011e07d1000781c840e8e11e703b1826f41f0a0e6507df81e8c013e035504a182c5c128e0333049f81d140016013105c281c7c17020b1103dd8220411ba035701a380c9c1dd6030f03ee8012c1eae016b006380584113608a105cd82e74062a032302b8815e4164607e28191c1e8c05f20a3703f040c56120a0903019f81f7a05f300b10122c38fc00a500c7844082374112e089d00668031c17360b9d00298017c048a05790127c1694035f055f08f2405860136009503c4826f4013e009d063d8003c06aa072103a38479c0ec6008f03e883e141cca093f03a28002c02620b8501ab80d1c162207bb046e81c7c1702088107df81e8c12860eeb019380c3c0096097d058b83d5c0fba09470199845f401460161044a831f40faa033f0227806bc0fbe048f02468121403ca024f08b080cf40fc202f783f18098c017a01bd086484132049f07a303eb811e40aae055f06bb81f8202c30095004e8026c0f120c7b000781d140e8e11e70005804c4170a071f039081d8c011e07d104de83e141702009f01aa83994128e0943077581f7406ae0347058881eec11ba088107df81e8c064e030f0025805ac1462093f08be8028c172a0b9905cf82e8417360bab0792821ec10ee07d700d781f541906011b0683809ec04ee01fd06d7805f4121a024f07ae836c40fb607e100b0802c405660e3b02af80bbe0a4e04748127c02540e8a074708f38002c02620b85004d81e24013a0763004781f44137a0c7b000783e14013e035701a382c440f7608dd038f81c8417020881073283efc0f46035504a183bac064e030f002581f74128e093f042481f7c00a201bf00e8c2ef4236101af804a81d140e8e11e70005804c4170a009b03c4802740ec6008f03e8826f418f6000f07c28027c06ae0347058881eec11ba071f039082e0411020e6507df81e8c06aa0943077580c9c061e004b04a3824fc215a0fef002881f6a02d7010300878113c0fa9004b838f81c84170208ad04ec8275413a209db03ea81f5c0fbe0c7d07a4821ec11aa0baa8007c003c12f6016a8007c0744012a009b03c4815140faa0721038f81d140e8e11e70005804c4170a0c7d05e68027c013a0763004781f4418f601b708be826f4170e07d303b98028c00960e6505c180d0c060e035b001484654001e08a904b5825c4136609af08c881f7c1202025d00f68376403ba090705af82d44169a0e6d05a482d9410860b7100e282db416d201a70438806bc0fae055d023a8230401d700eb05c840716037e01c503ee834340fb1000f83b180c1c0faa09bd063d81d1c1d9e032703ed8003c01ce0ce3053b839a41332097d04b081f6411f2011505c8821d422aa07d68014c00a4065607a280e8c02540e8a074708f38002c02620b85004e8026c0f120c7b038f8023c0fa2076303908027c130e030104d682c5c155e07db00b58012c1706000f0528405ae0136009503c481514179a074503a38479c0016013105c2822b413aa09d104ed81f5c02d607d88098c04c4131a098701d1405ae012a07df046a81f54013a076308be8026c0f120c7b038f8023c0fa20721004f8028c18fa0f630653807b40fba0dd9018680674155e07da8025c2124012a009b03c4815140faa0bcd0005802740ec6117d063d81c7c0e8a008f03e881c840e8e11e7004f8012c0fbe08d5048080744162e013100b582e1412e2087d049f8250418fa0c59077584304049e07dd092c81eea052309ad0193405ae012a077308f381f4c0016009d03b1845f4009607df004d81e240a8a07d50480805ac03da0dd900518235403ba090705af82d44169a0e6d05a482d9410860b71009180744125e084905e68027c011e07d1063d805140e8e071f03a281c84170e0b3d009882e1418fa0c5901488093c196e0cf7002881e8c066607db017f82b9c0fba0ca7059d8040c038201bf03ec81f8c1cba0b7505b6815c4167e049305b1825ac11160967059a81eec118a087b05b481f5c228a098905698157c16ce00b307fd40a46012a0721042481c7c0e8a074708f38002c02620b85062c81f5418fa00a303ef8240411aa009d03b1845f403da01dd04978026c013e0789004781f4418f6014504de8251c2182035b03dd80d1c11ba0881059a80a440fba0c6f059d8040c038207d903f183974173e057107b5842f20523009d004a81d8c22fa07df03ea8240403da0dd9004f8023c0fa2009b03c4831ec128e10c103dd823740e42071f03a281d1c23ce000b009882e1418fa08d504248316411020b350462826f406b6034703b981f4c014601dd048382d7c16a20b4d073682d2416ca084305b880494025601b705c383bac05fe09af04d881f6c16d200e9063582db41cb607e1005d8155c00ca00d5002780a4202d701d1004a8026c0f12054503ea8012c0fbe0901042482f340016009d03b1845f4137a071f03a28023c0fa2072103a38479c02d60131017782e1418fa0c59008a8320c05ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x355039081d1c23ce0f8507328250c05fe07dd03eb80584009609b303ef8002c1a5609af04bd822a4128e093f00db8051422fa00a306ec8077416760ce50573807040fc607d9023d83c0c22160571022b83f9a06470161004a802740ec6004b04d981f7c12f608a9004f8026c0f120c7b04de8003c06aa072103a38479c011e07d107c283994128e) (ReplayFast.packedGroup 0 0xca60136078903b18023c0fa2009f063d826f4001e))))
def a10 : List (Nat × Nat) := [(7,0x1e20e905a01e4082039), (20,0x1680a905280d004a005), (37,0x1e20b405001e4082039), (99,0x7e02b010007d03a01b00b803c01800b404800c), (117,0x149062821009202400a0030010005), (152,0x59306d02d0144034), (176,0x1e20b403c8144082039), (181,0xe8068031016808802b811c068007), (215,0x7883b40da02d), (226,0x16e0b40530238110087030817c06801f), (232,0x6201900b4054026011407401e00e0048014004), (290,0x12c07883b81d00d005802b00fa03c01800b404800c), (295,0x7883b81d00d005801c00da02d), (328,0x2e013e09904b0250110018), (375,0x10107603841b20d0066831011804c), (379,0xfe07e83c41c00c905a02a410007903081600ae05002080d005e020), (380,0x12c07883b81d00d005802b00fa04101800b404800c), (394,0xe806a83401680990440214090034), (401,0x3c4168079038010407200c), (404,0x2c00f106a82d00f204c02080e4068018), (405,0x7883bc168079024010407200c), (408,0x1e20ef05a01f809c034)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe790761826b414fe08d50588823740c4a117d05ea80254014605a70702828e4045e056707418072c1cfa0e8d083d822241f8e098500f38387400be122b04c9802f42112061d018682b0a0337009b04de802740a8a1211000583c8c18f609d908f38027c02ba0ec3011c826bc03350239804d8027c013a0c7b04de815142422000b07918023c13b2015d0520805140c4a0b27004a829cc2212113b02da80bec09ae03b30541812dc08a603ab0738817f41c09019b804d8027418f6000b004f829f423ce09bd02a2848441e46008f04ec8057414820145073c829fc11aa062508be802540146004b06ec831ac033a01a30538805860aae0ace80aec45f4214a01c9026f8114a009701e5046e8189418f60c870197826f40a8a0f2305328276414820a7f053483b0c028a08d504d68012c19960cf9022782a0c06360e710749849241c0a0a7102a483a6418aa0e8d0031c0e5c00a300b301d54012e03de054504de845d4174e08810444843fc150200e707498492414e2000f80ce8311a001711e7004a8027c011e009b004e81d1c0e42078903b181f4418f609bd00a2806dc0016000f058880d541f0a07bb0732823741f7e093f01998251c0f46004b04bd826cc135e0d2b00b08018c00a201e500cd81f5419f2031700ae80cac05f207e1011c83c0c0c4a05a702a483a641cfa02f781cd80f0a04730095004d81e24137a000f004e831ec011e07d1004f82c440f7608dd039081d1c23ce076307c2839941f7e0355019981e8c0096097b00ae826cc128e0161049f8018c00a201e500cd80cac05f207e103ea8332c0fba07df0454845f4014602f680aec026c013e009503c48023c0fa2009d063d805140e8a074708f38002c02620b85038f81c840ec609bd000783e141702004b04bd80d541cca094700cd81f54199607dd02278043c1cc209b300b0824fc00c6005100fa80b0c02ba07df04d783efc0f460943058b82c440f76088101ab80d1c22fa0b8703e981dcc01460895043d821dc173207d700b382da4003a0b6d05b88210c16ca0b49073682d3416a20b5f00ab806e403060275013181f8c2492110d03f04066e013a0095004d81e24011e07d1000781c840e8e11e703b1826f418f60f85073281d140016013105c281c7c1702009f01aa8250c0096097b00b08057400c609b304a3824fc00a201ed011c807d403e607df0695826bc11520fbf03d182c5c162207bb04408237406ae034700db8051422fa0b8703e981dcc18fa0ba7043d821dc02ce0b6900cd80c640fba016b05cc80c3c003a0b6d05b88210c16ca0b49073682d3416a20b5305af8211402ae01b9019e8060a06330c7b026883f3a03370095004e8026c0f120c7b004781f44001e072103a38479c0ec609bd07c2839941f7e07a3004f82c440f7608dd00b08012c12f609b301aa8251c127e0063002881d140016013105c281c7c170208810454831f4174e087b00ae807fc128601ed011c8079c058601eb04d782c5c06ae034708be8320c1b8207dd00cd81f620473076308be831ec1fd202ff018a81f7403fe0c828031c05840096097b0454802540e8a074708f38002c02620b85038f81c8401360789004e81d8c011e07d104de831ec001e0f8505c08027c162207bb0440823741cca07db011c80794062a0c7d003182e9a04730095004e8026c0f120763004781f44013e0c7b04de8003c06aa072103a38479c1f0a0e6504a180bfc0fba015d00b08012c136607df0005834ac115201b700a2845f4014601dd0194837ac19ca01c103f181f6422160571018c4057602c2009d004a81d8c009609b304bd8026c0f120c7b004781f44001e072103a38479c137a0f85073283efc0f46009f01aa8251c127e0323043d808e402ba01e5002880ca40fb50239804a8027401360789063d8023c0fa2000f039081d1c23ce076304de83e141cca0fbf03d180c8c10f607d700b08012c136607df04d8825ec013e035504a3824fc0e8a000b009882e140e3e0b8100a28028c0faa0e470665833e409be044f03ed81f74021e005100b383984058610d903f0845240162021d0119c32140565015d804a8027401360789063d8023c0fa2000f039081d1c23ce076304de83e141cca0fbf03d180c8c10f607d700b08012c136607df0005834ac135e097b004f80d5412860b1704a3824fc06ae034703a2804c4170a071f05c082c440f7601b700a28018c00a201eb0161807c403ce015d011981f74061a019b03ec803f41b5607e3051c8173c1e06054b078080f0a0467032300ae8012c12f6009d004a81d8c1366009f004d81e2418f609bd000780d540e42074708f38023c0fa20f8507328251c02c2093f0028807d403da01e700f8807cc058601eb07df81e8c10f607df00b381c7c0e8a0b8704d7821dc16d207d7044a8002c1a560943058b804c4170a0b81058881eec1102035701a3806dc028a117d03e981dcc02d60b99018780074064a0b6d05b88210c16ca0b49073682d3416a20b5305af8211402ae01b9019e8060c033604d103ec83674190602390921808cc03fa05a502a582df2067b07d1013a8098c04d202610136805b40fc600e5078182de40786039b05bf405760096097b004e802540ec609b3004f8026c0f120c7b04de8003c06aa072103a38479c011e07d107c283994128e0161049f8014403da02c307df81e8c10f607df00b381f5c112a094303a28002c02620b85038f82e04162207bb044080d5c068e117d005180bfc0fba016b05cc80c3c064a04d702568320c08ea027b02ab8157c152e07e08031c0254013a009b03c4831ec011e07d1000781c840e8e11e703b1826f41f0a0e6507df81e8c10ee087b044a805840016004b0695822f4136607df04bd8027c06aa094701998250c10920745009882e140e3e0b81058881eec110208dd01ab80d1c22fa07d303b981f6c05fe07dd00b580ca403ce01ed00fa82e64061e001d01928135c1906011b013b807f403f211b105de806e40306015d05e38011c19d2006300628247c15790329804a802740651) (ReplayFast.packedGroup 2 0x19b88038299414d20b27064382764062e022f06b98066a0637062508be82c9c0a8a09bd04ec846ec068610a5026f816c40bc205bf090c40c5e013609bd004e8484400160f23063d8027c14fa11e7004782904028a0e79011783a6420c604a9083d408be0136009d063d8002c013e0a7d08f3826f424220f23004782904028a))
def a11 : List (Nat × Nat) := [(5,0xf105a01e4082039), (7,0x14c06601c40c2055028013408802d), (37,0x5841fe0fd07883801920c405c02d41520a204e026410c055028010406c03401780a003000c), (40,0xf405c02d416409402080f406802d), (49,0x1e80f305c02dc16a09402080f406802d), (174,0xfd07403401920c405c02c0152099044021c0f2028), (176,0x8003f41f40f106e033416a07c), (205,0x3fc1fa0f107403801920b805a82a411008604201e40aa05002080e406c028), (279,0xff07e83c41d80e807003401520a705282180f2055028010407202f), (281,0x2f80fc06a02d010007d03c81b00b803c), (284,0x1fe0fd07883241880a903c8150082039), (379,0x7b03cc17c0bb05c02dc12c036), (396,0x35c1920b70548264128018), (397,0xff07e83c41c80c905c02d41520a204c821c0f2028)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x57106758472402da1085081e836ec17aa04930695821440012084d00ab822f417c60b690141817440c161037044280a2400be0ba705e68091c0b4100e7806d804e42056009b052180c1c013a009f08f381c640e7e0e8b006780c9c1362097904b58002c21ea04df04ec83ce42372102d03cd81e5c0f3a00a3046a8066c03e6023903cc80a7c05ae0c1d042381cf423be0b8508be81c5c011e079f031d806f404c6032b0606803cc20a6085104268039c0f2a043b08cf84214207a0dbb084182f541c62104a8073c036c0136079903cf8098c0272009d0005840ac060e102d03cd806f411aa11e7038c81cfc1d16117d04ec8027c011e00a3007380c8a01e700db004d804e4013e009d0005840ac1486030708dc81e5c13b20f39081681e6c0f3a00a3046a8066c03e6023903cc8479c0e32073f07458033c21ea04df014f830740f3e0c0d01958098c037a032704d8818ec135e097904b580b5c22fa008f007a841a401cf109304a8810f40f0e114b083e8478c06fa105702d04033e01b6009b004e8002c13b2102b009c83ce41486009f0183846e4205a079b03cb81e74014608d500cd807cc0472079900f880a7c183a11e7038c81cfc1d16117d004780bf405e20f7f08e481e4c10a6084f007a823ec0376032304a8810fc087600e7045582244019e08eb082382374227e055d0847836dc0c7605a28073c026c01b60a4300518023c0272117d08f381c640e7e0e8b004e8002c205603070816827641e72009f08dc81e6c0f2e079d046a8066c03e6023903cc80bf423920853042783074053e02f1007a80c8c087e043d04a8806ec11f6019f00b48056401e600e7016b8211c0f1e076b05d383a5c110e108f03cf8098c16060de5010380cac24a604df0606841f403ee020308f182464238d032b85e6815041825032383cd823ec11aa1085074b840f201eb00f5007381c640e7e09d903ca8258408761069022882f340bbe0c13014481e7c04da057105f183b4a047310bb082880bf42391019b83cb80c1c205a079b00cf845f413b20c6b054a8240411f6079504b0810ec02ba0799085d83dc409a20f77087d8146c05fa0bcd02a08316c0baa104e80aec1e54037a01c1053781e7a01b7000b08f38027c011e00a3004d8027418f609bd053e81514164e12110791845f4043e019b011c80d0c129e07f103fa846e411aa07ed00ae81fcc033e00db06c6831ac152a090100de8402201b7009d063d8026c013e000b02a282994011e0b27011c80d0c0f4a0a7d04de848441e46094f08dc805740fe600b108f38087c0fe208d500cd824e4126e1005089e81fd41ac20e4905ea82764014601eb016182c6c01b609b1071f8441c203e106103f740bee033e08d5092b80b0c2219015d88be81514137a09d90852805740c5a04df07cc8363c0dea11d8811cc0274013611e7000581514137a1211010f8066c22fa0f23004f82c9c17aa0c7b05328321c13b2008f00518290414fe0a69076182f5c200e014505888235411c6096b04d8826b4017a0239086484184150610bb0186844ec12fe039f070e8264412a60411086380f0c0baa05c90826828ac1d3208ff00d1843aa0473009d02a2826f4242209d9063d8027c0136000b07918479c1d8609b10532829a411c6021f053f82354011e100700cd82f5c190e032f005182f6401620b1b006b807ac057a0239071f80be41546089b089d8402a0473009b04de802740a8a1211000583c8c23ce021f00cd82f5c0146117d053f82354011e009f063d8401c13b20ec304d88299414d200b1058d807ac1b1a0a81064380cbc11c600d708b0829c401b200bd052082c44028a0b2705ea829f40af20569002f8399c112602fa810fc26f40a8a0f23083a8437a0337019b004e81514137a121108be8002c013e009b063d8321c065e0a6505938276423ce008f00518087c126e093901a1840140392094f04a681fcc0f4a0d6103f8846e4016208d503f68095c033e111703f4808e411f60c6b016182a8c221a031782af828e2047307f303f881fb4033e07eb02b8838fc092600db028e80dea043f019b004e81514137a121108be8026c00160f23004f82c9c17aa0c7b064380cbc14ca0a7d04ec8479c011e00a30520829fc14d20ec3080382f64028a08d50471825ac135e09b104d6802c4043e0317051c8084406460a8102b8808e400a611610446829c4063602fb05588399c06530457024a40c5e014609bd02a28027424220c7b004d8027c00160a6507918321c065e019b053f8087c13b211e70761826b4135e0bd900478401c14d20b2705ea8087406460317054040c8e14fe08d505ec845f40146009d044480c6c18d60ce5089d82a0a06370a6905ec802c411c6008f052080254013e00a3004e80b0c03ca0aa300298458414e61109089d8225410e60a71026b810a4061e0a83087f835241731031782b88066c013609bd004e815142422000b079182f6418f6009f0532829a4043a00a3064380cbc14fe021f00588276423ce0ec304d6826c4135e096b04718023c148201450803845f4164e0bd5053e802541f1a0a83011c8014c22c2088d044a821cc14e210ff02a58399c05f602c30551844241efa030f008182e6205f70a7f046a845f41bb20c6b00d6829cc1a2202fb026b8330a04730a7f046a8035c03ca00d506ec82ac4016e00bb00d5806641f11021f853482f64016208e304ec8226c120208fb0482823fc15020a390538815c40abe0f75017c829cc05760aa280cdc026c137a009d02a28484400160f23063d8027c14fa11e7018d8437c14fe019b047d824141e81019b804d8027418f6000b004f829f423ce09bd02a2848441e46008f018d82904028a0e7904ec83b0c13620a6505348238c200e062508be8321c065e0b27004a8028c14fe019b0539844242276023902da80bec085203bf01dc80ecc150603ab053880fbc10f60317002983154043e0a38818bc235401ae01e5058d807740382061c80cdc026c137a009d02a28484400160f2300478027c18f611e7053e80c6c0335) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11c904298213c1d2d00f5847d82144109a0e968079c42240c3d000980738036c0272102b004d8290c060e009d004f8479c0e32073f07458033c064e09af04bc825ac001610f5026f827641e7211b9081681e6c0f2e079d005182354033601f3011c81e6403ce029f00cf83074108e073d08ef82e140e2e0b8708be81dac011e0795007a810ec233e) (ReplayFast.packedGroup 0 0x4c1e64019e032704bc8039c0012016908fe81e1a02d308fb046a8237401ea))))
def a12 : List (Nat × Nat) := [(4,0x2a80fc07883801ac0d406482e016e0a804c825811008704202000fa07903081600aa04101c80a0030005), (109,0x1e20c905481e4082039), (121,0x2000ff07d03d81e20e405f02e016e0b505102580fc036), (122,0x38010006102c015c09e030017808002a005), (174,0x1e20d006302a011c06102f815c09c028), (205,0xb003c41a80c905b82d415009904382000fa0790140080030005), (271,0xf1070832416a0a90510264050018), (284,0x5501ae0d4068032416e0b504c821c0fa0790308154030005), (381,0x3f01c008003e81d00e206102c015408202d), (395,0x7f83c41d00d006682c00e006d), (397,0x5841f80e806482b014409e04e026410c08403c81b00c204101c809804800e), (401,0x38018c0a804c822010e08002c015c09e04101b00a0018008), (404,0x7703ac1bc0d0067833411c04e), (405,0x17807883a419207f03e81e40ae055)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f100f58025423ce102b038c81cfc1d160b170103842dc11aa110303cc83c2c22fa076b005181e54222601bb0085805ec227e0fbb0131809b421ae0625068f8478c01aa0baf013cc02bc04bf00a701414018e013600db03ce8002c02720009004f8027405ea10ad087283f4c01ce102b00518023c012a11e7046a842dc02d2030f038c81cfc1d160b1701038440c0f320f0b08be8013c02b60063045c840c412aa07930868821ec04be10b903ca8444c03760ba708698098c04da10d702058347a04bf01f500f3823540f32076b03c382204174e0859042d83c941f7602830128c06fc01760e1880adc07d403e202d7004d8027c012a11e700058036c205601390004802740e32073f074580bd4162e10ad08728081c216e08d5088181e641e16117d005183fc421ae01bd01318407c21aa10d300bd8471c174e010b005e821f40f2a10b903c34013e03ea01e700f58026c013e009508f38002c01b6102b009c80024013a0719039f83a2c05ea0b17085684394040e10b7046a8440c0f320f0b08be8028c0c620625086b806f404c610d50869805ec174e010b0431821f40f2a10d1085c81e1c1856004f058d4018e0d5e00db009c840ac013a11e7004d81c640e7e0e8b00058002405ea0a31026f81aec013e0fef034b81e74215a10e507e98039c03ea01f100f58028c011e0095046a842dc02d2030f032782c5c040e10e906e981afc0d4e110303cc81a640c9a0f0b08be81a6c0cda0671033781b1c0cba065306ea8018c0d22079500dd8042c0d42017b00c081a0404ea026301368056c0d6606c3086b8347c0d720693066f8478c081603b901d883c0c081203fd035e83f8c0cee00d5033381e1c0cb6066b054f827940cf603ef055480cd4067209470344819d4151606b1033281e140caa067f03468314c0cc206408031c026c01b6079d0005804e40012009f004e80bd4215a10e507e98039c03ea102b00518023c012a11e7046a842dc02d2030f088181e640e32073f074582c5c1e16117d0031806ec0216017b0109c098c04da10d7066f83c2200c700db009c840ac013a11e7004d81c640e7e0e8b00058002405ea0a31026f8027c1fde079d0856843941fa600e700f2807bc053e00a300478025411aa10b700b480c3c22060799058b8276400c600ed04ac8155c231a10b9019b81e1c049a05a704b68084c19020439011c4084e13b2055702d3825b405ea118d019c80cd4066e09590868810ac21ca0719039f83a2c22fa099701ca80f6c0756025f0109810e4089e0ad700ae8124c0de60c0d014482c34159a05cd07844084e20aa0e8d022b811e418ae087b01098012400ad024d817a84634066e055708be82f340a6a023904cb80f6c20aa103f060680a241e3a10d6811cc48c42131022581ca80e84073a09970111c48c40c0d00ed806d8026c013a009f009c840ac23ce0719039f83a2c00160009017a82c5c0e7a071705c381dac22ee0b77042182d14146204df0856843941fa600e7014f80254040e10b7088181e6422fa09d90051808e4179a053b02248112c0b3a1033007682a7c19ee039504b482fd201db07930128807d403ca01ef046a81e641e16078f04ec80cd4127e033903c2842e412fa0c55043d8084c188e078704458029c049a00ed05d38088c044a085b07c783eec048f0845073d408e601b6009b03c98002c02720009004f8027405ea10ad087283f4c01ce01f500f38079403de009508f3840ac0e32073f074582c5c040e10b7046a8440c0f320f0b08be81e3c13b210cf092583eec047205a70845825cc136e078503c3821ec04260c470440810c401da0ba7067b8216406720f25062a8015c1cf600c500238211400be0241811283e420473079304ec815640ab6054903c282f7410f60431006e8113c08720e99074680e5c048d006383ce843941fa60207085b80bd40e32073f074582764047207930120831c4146e055902ad8152412e6078505ee821ec086200dd0227833dc08720339074c83a3400c600528120c1e4c0f3a073f04ec814d40a7604490120815640ab60549074c81e141d1a0397043d8091e075603a901f780ce400a5024182d1825b4092e0c8108e981404159d0239887281e6405ea073f04ec8155c231a05a3063880cdc12da0535022480574092e049306408115c23a60b0d083c841aa040f02f5038c81cfc13b208fb0482823fc0f2a07930818825641faa05570215831fc08f20997022b80e5407b603ab02f983a340a6a056d06384039e0016009b006d804e40012009f004e80bd4215a10e5046a840ac2206079908be8479c012a00a3054a8376419ca01bd00e08241411fe00e703ca8435c0f260571031283cec20620fe30101c25b41ec1016983ce80bd4215a10e507e981c640e7e0e8b058b8440c22fa11b9019380c9412d6097104bc826bc09be00e700ed81e7421ca0fd303cc83c2c0e32073f074582764053e01f100678435c0c4a0cdf07f883f8c20f201c1083d805a41d4210cf02d3815240aa60e7d0784803cc0f2a0aa900fbc102c0f0d0169831282764179a053500b48066e1d320ace80b4c3f8c22fa09dd078183c640a02061f01ed81744207e02888073c25e412e2096b017a8276411f60905047f81e540f260fd502ab810ac18fe0479078c8115c072a03db01d5817cc1d1a0d8f05008168a019f0799013184394037a01f1014f843441e1602f508be8276421a610d505d3821ec0f260fd502ab810ac18fe0479078c80e5407b603ab02f98097c181a0bcd07628433c089e05a70241844fa001311e7004d8036c0e32073f009c83a2c22fa102b04ec8002c013e00a3004e83ce4148603070816846e40f360797046a80024214a062d026f809e40a82027f02d8817840b7a0bef087a8494c0b8205c302e283a6412f202fd03cf81e64237a05a700de824140e260deb0120829b405ae02d100d181c44159d0009806d8026c0272009d0005840ac14860307081681e6c11aa009f08dc81e5c1e7211e7038c81cfc1d16117d04ec8028c0f3a019b00f9808e40011) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf0b08be81c640e7e024d01098435205e3000b004d8036c02720009004f8027405ea10ad0872840ac22060799078583fc40af20577086b8471c05a300bd03c34093603ea029f03ce843940f320f0b038c81cfc1d16117d01098434c02f60ba70867821ec0a82024d03c9409fe01b6009b0005804e40012009f004e80bd4215a10e507e98039c03ea) (ReplayFast.packedGroup 1 0x33e05e200cf0109806f4038210d7066f83f8a019f062d03128033c21ad021383ce843940f32))))
def a13 : List (Nat × Nat) := [(4,0x1e20c904201e4082039), (39,0x2c210107e83c41920a003c8104072016), (49,0x78832414007c03c8154082039), (103,0x5f82c214e07e83c41c00d606783241700b705a82c01500a204f0270132092047023011408804282000f8079030815c0aa05002080e406803001680a0040016), (115,0xb003f41e20c903c8170082039), (118,0x8003f41e20ee06783301920a004e01e40e20550270104072016), (173,0x2c20fd07883bc1920a003c8104072016), (180,0x7883241700b705a82a014409904b021410007c03c815406c03401800a0040018), (205,0x2000fd07d03c81e20e606e02d414407c), (251,0x1fe0bf05b82a005c028), (257,0x1fe0fd07d837816e0b10500270132085), (259,0x3f41e20c905c02dc16a0a805102781320850308144068028), (273,0x2000fd07a03b01cc0e406d82f014407c), (274,0x4001fa0ec073039016e0b5059829414409e04e024811407c), (284,0x2000fd07603981c80db06682d414407c), (288,0x1c0c0e407103781a80c802f), (291,0x702311816808403a), (296,0xb081840ae041017808003e016), (303,0x1500a202d010407a02d014008803c01c), (316,0xa8051016808203d01680a004401e), (319,0x3f41e20ce06483000f205502080e405a016), (360,0x15c0a803f810407e028), (376,0x2fc14e07883bc19e0c903c8140082039)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x117d04ec8028c0f2e109b088f825ac017e055f076d8460415ce016900c3807d401aa11e300ac405a6001600db08f38026c0e32073f009c83a2c0012009f004e80bd4215a10e500318013c015200e703c98276412b2042b005f8157c18fe0797081582c5c23020479088f826bc12d611b901878135c231a0337088181e641e16117d0104806ec037a015d03ca8435c08720483091a83c0c221601688104c036c0272009b000483c2c2056009d00058440c0f3211e7038c81cfc1d16009f017a842b421ca00630027802a401ce079303cb8083c12b200bf02af83b6c15ce09d90215831fc162e1181023c80844223e097908dc80c3c213600b104718235422fa00a3054a805ec03d601f101318035402fe11e301044083e0206010f0811408260f2e04d7017a84634066e042b087281e641e160719039f83a2c13b210d7051c814d42216016900ccc3fc40ae208fb03ca405fe0f26095907858117c246a07950889823ec0376010b00a7405a61cfa0e67030b816bc0382051f0240812ec17da049d00818060202b3079302158256413b2055f023c80bd4231a0337087283394152a079500de8070402ba1235086b810e409060e7d08b7402fe01b60139004e8002c01360797084d8002405ea11e7038c81cfc1d16009f08568439400c6004f00548039c0f26118d019c80cd4016208e3046a840ac2206079908be8028c017e02bd015d80b0c01aa0abd0477805a2017f00db009c8002401360797088f826bc12d6009d00058426c05ea11e7038c81cfc1d16009f08568439400c6004f00548039c0f26118d019c80cd4066e042b04ac802c411c608d508158440c0f32117d04ec8025401460159067281e541c4a0d2b045e80e5402d200d7006a8478c017e02b3054a816e4037a01c101d58435c138e0571030b840e4092900bf845e81e5c09ae02f503c984634066e042b039f81c640e7a071705c381dac13b201ad00d580664228a0cc305b480a0c206e054b0733802fc0f0e056f01a5805fa02d3076b002983114113601db00ee80664037e028280acc036c02720009004d81e5c223e09af04b5840ac013e009d0005846e4061e04d7084d80bd423ce0719039f83a2c215a10e500318013c015200e703c98463406720335019b810ac12b200b10471823542206073d038b82e1c0ed609d90051807ac03ca01f5006a82af4188a08ef05b4805a40a9601590159806b403320cc3025e811ec050610370733827a4017e078702b780d2c1a56017f889b8435a02b3009b039f81c640e7a071705c3804e4135e0b6903cb81e6422fa102b004a8027c0146027502dc8094c097604b706bd82b9c1a5602b501ca8056202d3009b039f81c640e7a071705c3804e40f2e111f04d782da42056009f004e846e4061e04d703c9810ac12b2110303cc83a2c05ea0b1708be8025401460edb08c082b9c072a02b3015a809d40b720253025d80566075609c704e2805640372015f80af805fa02b30927047781dac05061037005f8360c236d00e780588238c11aa0139004f8027405ea10ad08be8028c01360a9b010d80b0c03ca0aa303cb8447c085a0c2704b884584018b0339067b402a6009e006300058026c01b6013900048027c013a02f508568439411aa102b088181e6423ce0719039f83a2c162e0f0b08be81e3c0ed60095005181e14184e033504ab81e5c183a118d067b8067c0f2604310217823fc15360a6d016180b5c03e6029f00f8805b402ae01590073802a40ac2020f00b483fc405e210d703ca8407c1f5100a980f780b0c01360793047f8067c11aa076b005182a8c1b420a5d0062802a40506088d0103c06fc003a0bae80b4c067c12ae033504dd8212413b20d0b056a816941b6e03e701f58265c179a032b02dd82a8c056e05ed01448056e04120215013482c24178202ab045a8469201cf00db004d840ac013a01390005800242206079908f381c640e7e0e8b03c28309c0f2e0335017a8255c19ee043108be8018c013e10ad08728067c009e0c1d046a8028c231a0793054d807cc02da015900ab80a7c058601eb047f829b4085e09bb058b821240e7a071705c381e3c0ed609d9004a847dc074e03a908bb80f7407d6039705bb82a8c056e0b7f042181584041e0209010a82d1406e6015b0422839ec116a08f101528469401aa0d5f05e0816941b6e026900734056e042a02090107845a416f602690509816941b6e00e785e680a22009f0063004e8027c01b6013908158479c01360719039f83a2c00160009017a82c5c012a00e70027803b60f0a095708684039e05ea0719039f81e4c20620fa507ea805a4132d004f80318002c013600db009c80024013e009d017a842b421ca08d500518025423ce102b038c81cfc1d160b170103842dc01ce0c6b00f280bf4001200db004d8002c0272009f004e80bd4215a10e508f381c640e7e0e8b003180254216e102b058b8081c01ce0fd3010d8235401460c6b00f7807940162024d05ee810c41e16110303cc8084c217a015b002780c9c13b20a9f067b80ec412e60955013f8312c084e05f90076409fe0012095504b98026c01b60f0b009c8002c05ea009f08f381c640e7e0e8b08158027422060799004a8018c162e10ad08728081c216e00e707e98235401460c6b00f780794042610bd00ad8013c13b203e102ff803b604fe05a30381803b2042710b7017a825c421a200b101098086c049a0bdd0218833dc05fb0335019c84582049b118d036781b7c163d0213817a81c640e7e079307d283f541a56016982fd81804164100e7809c80bd422fa009b03cb816d4223e042d06138135c1e3e0971067b81e14152601e5019c845840f250063806d804e400160009017a8026c0e32073f081580254013e079d003181e5c0b6a111f02168135c242d00cf81ed80eaa00c7009b004f8025423ce000b006d840ac02720009004e81c640e7e0e8b017a82c5c215a10e503ce8081c216e08d5088181e64011e00a307e9805a4061e00e7016b807c400c6096b04b8825e4135e09b108688033c04fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x42b04ac83c2c22fa0719039f81dac13b202c100c5807d4030a0aa3071b831ac19ca0a9502af8226c0f2a01bd00dc806fc03820c7f0711848d421ae08f3073e80664050608b904cb83c0c22c900bf80048036c0136000b08f381c640e7e013907458027c013a02f508568439400c6004f00548039c0f26095900588238c11aa102b088181e64162e) (ReplayFast.packedGroup 1 0x61e16fe0269064e805ec0b8e01bd086b405a621ca019f012b80bd40f26118d019c80cd4066e))))
def a14 : List (Nat × Nat) := [(39,0x1fa0f106481e4082039), (49,0x1e20c903e01e4082039), (84,0x1e20c903c810407202c), (95,0x1e20c903c8150082039), (98,0x31016a094046022010a025), (103,0x7e83d01760b805a82c8128034), (115,0xfc06482d415008804281f40f2061026810407202d), (118,0x3f41e20b50540214058028), (172,0x16007883801920be05d82dc16a0a8051026411c08504001b40b805802b8130050020), (173,0x1f409403f01f40f607903b81c80da05a02b8134084034011006002a004), (175,0x15606b034c0ec05e02d81600ae016), (180,0x55c1f80f1070032416e0b5054028813c09904282000fa07902b815409803c01800b4050020), (191,0xa703ac1a00cb06202a010a06d030815c098028), (195,0xe8615607d03d01e20d6069032416e0b5059026410a079039019c0c205802b8118050016), (204,0x14e07f83c41de0a8030815c050007), (259,0x16104f01840ae03e010007c01c007), (263,0x35419a0c904c815c08e007), (294,0x4b01fa0cd064825010a07d02680f006002d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x625011c4039e125e093303f783ffc194e01bd00e080c9c0fd607f504b5825ec135e09ad02b88458c09260103072e4038e05ea11250893825c4064e0ef104d183f7a015f04370071803a4197500a988f18002c05ea11e70498824cc1d16117d002780254013e008f004d8027403da00a90057826f42166032d05e680d6c01ce07f304098461c162e10c101d780ee412020c8306e08219c23820327041982094022e09c1020b835d412d60d2b0220833aa01cf009f0057826f423ce0931049983a2c0136000b019680d6c2166054305e6807b4053e01eb08f18235405ea117d04248013c012a008f005180274153e09c901d781c8c0eea07e503a481f9c120201b9008a8227c10ce027f05dc8039c21da05b702d6816d4051211ed0495846d4014e00d504d883b1c180101b980dc81fb40b6a0cc1087681e9411c6027e80dcc0cb405ea117d007480374224e11a30662402be015201ed046a845f41266093100278002c012a009b039e81c5c23be079103ce82e1412020c7d085b803b402d20ba7043e821ec20be00ae80b4c1cf4126611df05c2824c40e2e0791063e83c2c1102085f088981e1c022e0d0704e882f34209100af804e8026c0146009f004a8479c0016004f08be840ac02d211e300f5842dc04fe00ed039e824cc23be0b85049881c5c0f220c7d00dc802ba04ff03ef01f080352015f02f5005780eaa0373009d004d8028c013e009508f38002c009e117d0815805a4128e00ed085b81cf4126611df05c2824c40e2e0791063e80bd41d160b170785807ac23c605b102da81e5c0426079304ea831fc20620a89006a806e412f20ec88109c07b410f600dd0104c3c84174d01b9839e824cc23be0b85049881c5c0f220c7d0785807b403ce0793023a831fc0be6099707628101c1c720787042f8218c1ae20ba68057c251c1e16076b00f58478c05ea0931049983a2c139203a105f8825ec13620d2b006a822fc015e00a70141821fc174e087b00bfc31fc0f2501698076842dc0e7a093308ef82e141262071703c8831f41e16076b00f6807ac23c602f5074582a7c19ee09c901d880c9c13620d2b006a822fc07de00af005380a0c074e087f02da82e9c0f2e087b007481e4c1bf205570064c3be40f2900a9800580bd423ce0931049983a2c009e0095004f8023c0136009d005480324016a00e7081581e440f0a09bb019a8255c1a1603a701d6833dc13f6055d01d881e4c064a0e2b02578396a01cf0931049983a2c137a0a7d085980cb4238210ed029b80d6c143e03af073381e940a9a0d0a8064c002c23ce0931049983a2c015200bf00f6807ac23c608d5017a845f4009e009f00478028c013600d5044f822ac114e08dd006480cb41972035b007380cec0f4a07e7065b83d641aa607ec8073c229c113e07a103e0832dc1eb20d5303e34032623c601eb005182354001611e70498824cc1d1600a9005f8035411ba08eb0453822ac113e02c3017a845f4009e0095004f8026c013a102b03c883c2c0f0a10b703c380cd412ae040b067b803240f320eeb051e825ec099a04d303cb82a8c1aa6056105e68443a0193079f03c8807b405ae0c8300818471c179a011b080f8038c1c3500bf817a80254013e008f004d8027413620419020b80c9c1dd600bf081581e140762033501d6402a603d611e3046a8002c05ea11e70498824cc1d16117d002780254013e008f00518026c013a08e300588035413620419020b80c9c1dd600bf081581cf40e2e11df03c883c2c015203f905c2823f418fa0787044083d9a017f122708e080ec40fdd00a9820d8106403da02d708f18013c0136102b03c883c2c0f32079301fe80fe412020c8304ea81e7c238e07870031c2f341c61004f80058479c013e00a3004d8027413b200db0815804e40e7e071908be83a2c001202f50881842b40f3210e5046a8018c009e00a90471802c401ce079308c680cd4067200bf012b80bec02b2055f00648478c02d201eb014f80354158203fd020d8435c0656059e80b4c028c01b60139004f8027400160009017a842b4013610e5046a8018c009e00a90471802c423ce0719039f83a2c01ce079308c680cd4067200bf00ac8032423c609d904ac810ac0abe0c7f00cf840ac2206079908be81dac18d60a95044d806f4037201bf086b8102c1e0603fd03c3822e401aa0283006b8388202b30aa3015d80b0c00a6089b06354032600c6000b004d8036c02720009004f8027405ea10ad0872802fc033e11e7038c81cfc1d16004f00548039c0f26118d019c80cd4066e042b04ac802c411c608d508158440c0f320b1708be81dac13b200a302af831fc02b209970695822e401920c6b067282a541136079500de806e4037e01c1091a842e421ae028303c3839f40ae20e21005b8186401ae0629006a4032601b6013908158027423ce009b038c81cfc1d16000b000480bd4013e10ad08728018c009e00a9007381e4c13b2095902158157c18fe01590695828c409be0f0b088181e64217a0b1704cb822e408f200a3046a8238c016200bf00b4845f404ae02fb00cf84634066e02c3014f807c41c6e017f01048032404c6032b0719805ea01930799087280bd4231a0337045c807c4041201eb02158256411aa0f0b038c81cfc1d16076b04ec8435c1cfa0199010980a9c055205e901418399c10fe0baf029a803240176110f0129c26dc0f0d0213845c823540f32076b04ec8185c0c3e051f0314842e4090e00d503c382b8411e200bb02cc80a0c1c660fba8104c3c2c0ed601bd00dc806fc038210d70141839f40332018781548185a02b3000b006d8479c01360719039f804e41d160009004f8027405ea10ad08728018c009e00a9007381e4c13b2095902158157c18fe0479023a8085c041600a3081582c5c22060799046a8238c016200bf00b48067c231a0337078581cf40e2e0b8708be81e3c0ed60095045e82624072a1177056d82ddc2372111f0107812cc094a08430187825ac24960fbb01d582d1402b209c7073d807c4108a017f05bd8061c1f21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd7505e7825ac12f604af078c80a240b7604e3072d8145c1cee0177050e80d3c151a04c7022a8397c020e11870074c31ac1dcd00e780578077403b6032d04de80bd41262093307458039c21ee096b04bd826bc136209ad007483904099a07e9054d806740fe60a9f02da828ec183100e984a080bd40fda0e5b00cf81fcc153e055704e48104c1e32) (ReplayFast.packedGroup 1 0x1cf02f504978013c012a00af008a80a6c01ce0b17086080eec075e03b908e080ea4153e0327019282704082e))))
def a15 : List (Nat × Nat) := [(39,0xf106481e4082039), (49,0x8003c41a00b003f81bc0d202f), (84,0x2c20f107002fc13208503c8184082039), (87,0x628214092045), (95,0x1820bf05a826411008503c810407202c), (100,0xfd076036c19a0a80460138098028), (113,0x6202fc1700b505802a413208804280d8050018), (115,0x5801f00f107303901c00c505f82e016a0b0054829c1480a204c823011008504001e40d006102f81600a004902080f80720360140080030008), (116,0x5801c00d404282000fa0790308140040006), (172,0x1f80e005602000fa07903601840aa03c01800b4048020), (180,0x5201fa0f106402a010a07902c014005000f), (191,0x76036c1a00c40540230098028), (195,0xff07b03b81bc0be03f01f40f603b), (260,0xb0852019005802801240880300100030010007), (265,0xb083200b005502801340920300168080010007), (297,0xf105882a005c028), (319,0x14007e82f416a08002080f8060020)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8b019680d6c05ea02ff01a1802bc023a0115043380df4135e1123007c804140202096b04978080411ea0895014f814dc14fa084908e080ea4153e0bcf02d78461c05120e6700d2802d404c2026304898350c1b9e0215074183b5424ca0ef681bec0c9c064203b3025780ea2068701ed014f80b0c1202032d017a824c412660e8b08be824bc224a0cb704b881ea40e36074103b681ecc0f5a0327064180ecc170211c101d482a7c170a0bcf03db839cc051201a5005a8211404d202610140c45a405650169817a803a4224a112704b883cd201d300af072d40076015208d5000580bd423ce0931049983a2c22fa004f004a8027c0146009b004e840ac0f220f0b04808219c01d201ed000e805a41362028101a1825c412f60785086880ccc015e011505e6807fc2292036382aa815741cb50343804e8026c013e004f08f3824c412660e8b000580bd41e16079104808028c012a117d046a802a4205600e900f68007402d209af04bc825ac0f2e01f500f880b0c10ce008f04718084c0f26037d018680d0c06b200af021a804541bf2036303ca80dac2419037d804e8026c0016004f081581e4412020281004f805a412f2079708be81e6409c6010306418498c04ee036300bd80664037a079e81a1c002c01360793017a8479c1262093307458468c066e095904ea8013c0f220901004e8027c20560b1708be8023c061a0a3d01a180d6406c6036b07338152c06eb0a11023c40dae0ba60a0701e040d8e0136004f03c8807fc179a09d50051834240b4a036183ce8157c1bf9035981cb80d5e0b9203c281aac27540a960351822b811e2069709330498812fc0a220b1c81a1c27541e1607910433824bc12660931071c83c5c1b82018d04318346c132e0395059580f0c141205c9025f8465c1cce033f82b58124a0503079108be80a041906079900d3c134c1479016983c8845f41dd6032103cc8138c05020c82800ec0274013600a3004f8025423ce000b08be823540152102b002781e44120200e900fa807b405860f0b043380bd412620933074580cf40f32010306418046c1a0e0281013d82f3404ee01f900fe802bc003a01a701998411c0f0a087b05d3805a423a2079c8199c0cd405fb0957067b4069e05ea033d03c98468c066a0785077481e740162079304ea81e641e16078f03b5821241c6e02b302af8082c035601830190842f4095a017d08d8824b4178d018384d884522003b009b002781e4412020f0b0433802740146009f004a8479c0016117d046a802a4205600e900f6824c412660e8b017a80cf40f320103008d802bc19060277013d807d4058601eb03b582b9c034e017b00c184354217a001d0484825c412f609b1067b80cd4208e078505d380bf41dc6087703c9806ac0f3a028302af802c4066602b880d3c2b9c0136004f03c8824041e16086700f6845f4013a000b08f3824c412660e8b017a840ac067a079900818046c015e0c8305e6809ec1a0e01e50161807ac0ed608d500518241c037a01bf00dd81e7c0f2a0c6704e88069c066a0339082381e1405fa079300d58155c0abe079d0622802c4057202830199c23c401a902fd80f683c2c0f22086704808069410f6079d00b482e9a034f1203067b81e4c12e601a5074981e7201d302f50498824cc1d160b1700ed80774034e00e903cb8480c067a079303cc82a6c037a0ce500e081e740f3e079502da818940ae20e0307ad403a605ea093304988067c033a01a3007381e740f260a9f04ea82564206203950074406b60c4a0ace80d3c24c412660e8b049f8251c034e01ad03cb806740346079300dcc275408e901ad817a824cc12620ae7019e81e64037a0ce503cf81e5413a201ab054d81e740b6a062506da80674212a04b880d5c45140f2501a784a380cdc120e02f50498824cc1d1600e703cb82b9c034e079d054d81e4c0a96033d00d581e640f3a0a9b03c9827540f2e0947049f80cdc0ed602f50498824cc1d1601bd00df833940382079f014181e541cfa08bd02b8838940c2e0d2b086e80aa4182a05ef0511838f2034f079702a4815940b6a0da703cc806f419ca01c103cf81e541cfa0f0e8073c067c033a105f03ce402a611aa000b017a8479c126209330745845f4009e0095004f8028c0136009d00548039c2056079107858240410ce01db00ee8241c037202fd019a824fc0672104703c28069c0f3a0a9b0635806b4035600b103c981e5c13aa1145010e80ccc0f32033d8266828f206670785082381dac23c608d500de806fc0f3e0283020580ff40f0e00d50197c011401af00d7055e4069e153a01a703c980c1e13aa0f1080d3c2a74120e076b08f182354033a01a7043d81e5c0b6a0da703cc806f4037e079f01418102c07fa00a703c383b7401a902fd817a8468c19ee079304b882a6c064e079d015ac0ec4153d01b9804d8039c1e16004f03c88219c1202102b004e8027c23ce0931049983a2c001602f50148802a423c608d508be802540146094700dc81e5c08660793054d81e74216e00ed02da821ec1896027f0095805a4166501b984a38250403b602f50499824c4033e01a100ce8068c0f3a0793081782a7c0aae09d504e4803a608ee099704f681154159e062508434039e013a009f08f3824c412660e8b000580bd4052200a908f18235422fa004f004a8023c0146009b04de842cc065a054301ad8038c056a10c101d780ee4238203a9019380c941382041706ba825ac12f60d2b02578138c01d201b904808219c01cd01b980dc823ec11fe080b0404815c405e304550713403a6109200e9048080b5e0e4a02dc815ac0274013e11e70498824cc1d16000b017a80a44009e008f03f38240401ce086708b1826bc064e0eeb0153c3e742255029184d180a4201d302f501d780ee407520a9f01928461c095e00e880dcc1f9c075e03b901d482a7c064a08130257805de18d6080c8073c028c015208d508be80774013a009b00478027c001611e70498824cc1d1609bd007182504065a035b0859814dc0a860bcd053e8478c01cd) (ReplayFast.packedGroup 3 0x14181a38196421820667058b814dc179a00a9033c819340d360685004a819b40ce2008f0337819740ca600a300f7807b406860941005780454023a0895043380df412d6097b04d7826c422460105007c81a0c0d1e038101ca80e5c073203b301da8265c1cce0669032880c940d7204af0251812c4095606b5087681a5402820b13075880d7e0ad20c8080a0c1a7c0d26067b0497808040cfa0663034681aec0cae06a70363837540d82118700d2802d402820a79009d819cc07e2046503588153c06e60689035580d7c14260a15032f81abc226606bd0546819240c76060d036140e0622fa000b004d842cc179a004f00f682404013a00a3004f8025423ce054304de824c41266))
def a16 : List (Nat × Nat) := [(14,0xf107002a013208503c8184082039), (84,0xf107002fc13208503c8184082039), (107,0x50415806c01e00b4054024), (115,0x3c41da0a803081740aa028), (116,0x3901a80cc064031410a049), (160,0x7582c20f807883a41c80e006b03541980c805c02dc16a0b0054829c1480a204c825012408a04402140f206102c014009204101c80b0050018), (180,0x3e01c80e006a03301900b805a82a41320880428160092018), (187,0x5801c00d406402000fa0790308140090020), (193,0x1f80f807883b01d00d00508264100070), (211,0x7c835c16e0b504c8250110018), (213,0x7603701aa0d00540214098028), (214,0x7f83f41f40f1076037016a07c), (220,0x3c41d80dc066831011804c), (320,0x1c0c2f80fc04001f40e8072033017009a03c), (328,0x2fc17009f04c8250110018), (339,0x1ac0b604f025c10a006), (346,0xfd05f82e016e0b5052025c128034), (363,0x64012000c004), (376,0x77036c1ae0d0067833411c04e), (382,0x1880ad0520250110085), (387,0x3f41e20dc066831011804c), (407,0xa082b00d803c01d80bc05a024), (409,0x1880b50568250110085), (414,0x6b835416e0b504c8250110018), (415,0xf107583781a00cf06302bc11c04e), (421,0xdf06c835c19e0be05c02dc16a09e04e025810a036), (424,0x7603ac1a00cf066831011804c), (426,0x3c41d60cf066831011804c), (427,0x79835c17c0b805b82c812c036), (428,0x79835c17c0b805b82d412c036), (431,0x7883ac1b60d0067831811c04e), (432,0x17c07e03c41da0cd05402000f206102a810405a028), (433,0x3c41da0d4064031415a044), (437,0x77839c1ae0be05c02dc12c036), (442,0x7783b01d60d0066831011804c), (446,0xd506282e016e0b5053829014009904a0220068018)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x117d002780254011e00a3004e824040202017500ed80a2c061a10f701ac825ac1cce054b01a180e541e32045b01a7811dc026e019d0396847740f8e0ee7063e8237411020dda81a1c0ea4153e0d948145c45f409c608290192831ac07660a9f0419405d6013a00a300478027c012a11e700058013c11aa00a9000e8026c126209330745829f421660bcd02a1814dc137a032d01ad8430401660101048080bd4234604370720845f403da0115044a8227c02ea030d027180e7c135e111c80bac0a7c1262001d08f38002c01660e41004f826f412660e8b004d80cb406b610b302a182f3405ea117d0027802540146009d01928138c02ea05d501da80a2404ab0bcf01d4405d6013a009f000580bd423ce0931049983a2c162e117d004d8007421660bcd0027802cc065a11a3021b8240403da011d008a8219c064e09af07208150c064a04e3007f829f40a6e008f005480d641cce054b04d8825ac113e088f047a8079c01460095046a826f406b610c100808256413aa0347042480f0c072a0f1901cd8116c02ea04c702888144c1b9e00bd002f8246c04760f30807fc24bc126609310220803fc02f302eb03a781cac1821017584988479c00160e41004d842cc179a117d04808013c065a02f5049983a2c2346043700f68045410ce0ee7008e807cc03d6095904ea82354012a00a304ef827ac0942047700ce805b4179e025708768461c0c1203ef031282c6c1b9d0101848080cb405ea0931049983a2c2346043704ac827541c82034704de845f4109201750186843dc1f9e04c102628130c06b2096b01e18399c072a0913078c8116c04aa029f00f68320c023a0ee7047a8040401f2017908198346c05120259077b4095603ba0ce5059d836fc0706082680bac240405ea117d027180c9424c603b301df80ea4153e0bcf02dd80e041436017500ee831ac167601c1013380a2c0c2d01758480807cc053e01ed01448320c023a0175077380696033e016c80a0c2354153602c308e8402ce013e001d04de8479c1262093307458026c0016032d01ad80d1c2182009d017a82c5c2166053702a182f3414fa00a9046a845f4125e004f004a8023c0146014104718095412020169017f80d0c10f601a5054f816d4072a039701d980ed421da0e03073380c9c07c2096b04b8825ec224a00af01cf802cc06bd039f83e48448c1102086706ed40d7e23ce093304988265c24620901046a824bc009e000b004f8023c0146035f01cd80e8c077610a681cdc24bc12660931079b40d7e1202086700f78040c194e07c5072e80d7a0687090108be808040f860819043382204190601030653807b4173e0e5d070f8205c03ba0b3b0187842f40382081f04b584224092501a584808238c11aa117d043d806941536039b08c381f3403df0867092c406961202117d00f680694230e0c8304194069603de02c3048080cb405ea01a5010d8474417ba0bcf005780ea4224a03b304b880c9a04ab014104718007411aa117d04248013c0016009500518026c0ffe07770404823fc10f6034301cf8204c153600b100d28086c058601ef00f282a6415460bdd0029809542306080c81cfc013c101208ff004f8002c003a032d08f3824c412660e8b004d843040f82014104de80d6c21660537053e802a405ea009500478028c013a0a9f01ca80ecc076a032704b8826c41a561125091880e7c05fe05b50407843b4016603a3040a80eee0c4a00f281d1c2354167603a180f582c6a073f039f040440d0e009e080900058026c003a10b3017a8479c12620933074580254013e0cb701a18204c162605b501cfc3ebc10190343802781ffc0282009f000580074065a11e70498824cc1d16009b086081f0410920725016e82204137a035b01a38238c0146009508be80bd411aa080901a18079c1e4a02c301d080e54013a0b1703bb81d34170e03b30193826bc22ee0b3f05a182b641cd60b5905a882d4c108a0d2b04d8823fc10f60ba7042b8216c03de01eb0859814dc0a860a7d00548023c01620b1b01cf40e86065a02f508e080ea4153e00b305e782cbc10250141804f8002c003a032d08f3824c412660e8b004d84304013a02f5058b826f406b610b3029b8150c179a0a7d00548235422fa0849002780254011e00a300a081c940ffe074d03bb81f04101207ab016e82e1c11ba08ff04ab82204068601eb016180a7c03de10cd040980694073203e701ee80fac07b2117704cb82c6c01aa0b3f045f82054017600b705a182b6424160e6b043c82d64174e0b51042d8215c16a6084501cf80ea4179e0289015980adc0ba2092901e1845a4061a0269040740e7e102a080900d2823fc05ea0931049983a2c22fa03b301da80c9407060c7902898138c101e0b030660809a404c21169052440e66137a0d0b08e080df60a9a105a81a1c23fc03b60a9b00ce8204c206a080c80a0c027c003a09bd08f3824c412660e8b004d8002c065a035b08598150c14fa08d5017a845f4009e009500518027402d2014101a180c9c06fa03b3065b82a7c0f5a0a9b03db40d0e0282009d000e8002c05ea009f0027845f423ce0931049983a2c01360a7d08598150c02d202ff04de80cb406b60347086082f3411aa092f004a8028c12e21125005780d0c061e03b3054f80e6c07020a9b0100804cc0f85038184978461c026607cc81a1c007423ce0931049983a2c001609710892802bc136209af04bd825ac01460901046a845f4028201dd004e80bd4013e004f004d829f42166054300b480bfc065a10c1058b826f406b6053705e6802a4012a008f0192812bc21da03a904e180e5c076a0997073380d0c10ce0115009580e040732039b841982a6c1031039980ee82cec03820383041f80e3e1536081e81c1c422422810381846a82c4c07de07a103d982c6c19ca01c103dc83fe40f5d03438497824c404021123054d82cec230e10a708448189416610141804e80074001602f5004f8013c22fa11e70498824cc1d16009b053e842cc0a860169017f81a64120209bd01968050406b5) (ReplayFast.packedGroup 2 0x30d087b83f3c06b2096b04d78399c0686054b01ca80ed41e32045b00ba823ec026e01e70592820540a260383040a4068e033a01a3023b405d61016034b02b481252026f08d500ed80d3c033a04768080c02cc0016001d019680bd423ce0931049983a2c2346043704ac827541c82009f004d84304137a035b0859814dc0a860bcd053e802a411aa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11e70498824cc1d16009b0860804040f820849039280b74110200b307208203412b209d504de80d6c068e009d017a82c5c2166053702a1829f40152117d004a8023c0146) (ReplayFast.packedGroup 0 0x4de009e009f000580074065a))))
def a17 : List (Nat × Nat) := [(89,0x1e20e006602dc13208503c8184082039), (127,0x6b831c13c09c042812408e006), (128,0x1e20e005b826410a0790308124082039), (155,0x1e20e006b82dc13208503c8184082039), (160,0x1f80e004001f40e806102c013408202d), (188,0x670278138092045021809c006), (209,0x76034019a0ca04601840ba055), (210,0x15406a01f40e806102c01540a4044), (247,0x3200d005802b81400920300178080018007), (298,0x5c02d41640a404a01e40ea034), (417,0x3e01e40e406a02e016a0b205202500f2034), (446,0xf107683981c80b705a82cc15a0a2), (448,0x7e032015c08503e01a00b0057024811004c016), (449,0x3fc1ec0f107303901bc0db05f02e016e0b505102580fc036), (455,0x2c00fe070033010007e03e81840b0020), (460,0xf107303901780b705a82b41520a204c821406802c), (461,0x5d02b814409e04e021405c006), (463,0x1ac0c8057027010a06802c01580a004902200c004000c), (464,0xb0830010007f02080f005e020)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88103c282cd410ee01c70141402ce1202000b017a80274013e11e70498824cc1d16001d04d980c9c013600a300478013c22fa08d5005480c3c162e03210292814ac09ba0eeb07ae8025402a200df0096802cc1e16079506418040c02de029b00f6806241f76013304a0807040f0e088100f08079403d600ed037083f6a03d700a3004d81e74183a019f00b6c05b40512017180b88381a03cb078704408240419060125009581dac11aa104703c2807bc10ee0283005b80114038e0061037781bb4234101e1846a806fc01760bb080e3c029c17bd01c184db8499a0267117d0027824040136009f004a8479c001608d5004e800741eba02f50498824cc1d1609b3019380c8409ba052b02928028c011e00a900a8804b41e160c8300f68051c061e00df02948276c0666104703c2804cc033a087b0703807bc037a078703cf826dc15fa06fd0623405461202009d004d8028c011e009f00058013c22fa11e70498824cc1d1608d5000e802a41eba02f5005780ccc02a20797077381ec4065a112504718430410fa01ef03e340546001611e70498824cc1d1602f5005780ccc1202009d004d8028c011e009f0027845f411aa001d0054826cc0642052904ed824bc01ba0133019684494218211a3043e808040f860cdd00f7404ce1202004f00518026c1e16079303c28320c12b20475015f8054201670901000580bd4013a009f08f3824c412660e8b000e826cc064e009b00518023c009e117d046a802a4061e03210294814940a5604dd07ae8276c012a00df0059804b41e160793064182564057e0133019a8251c0f0a047500a8c155c06c10133804d81e54013a009f000580bd423ce0931049983a2c0146008f0027845f411aa001d005482c5c136603210294814940a5604dd07ae8276c012a11a304fb8377c13e2056d050180d0c09260af701ca825b408aa046904cb8168c23ea103101f381e74183a078500cf84432025b117d0498824cc1d16030f006f8240405ea092f04de829f4065a035b086080ee4068e03b301df80ea4153e034301c08286c1bda061d03e7804cc214d00df849781e5c1dce09bd019680d6c21820347009981f1a01670901000580bd4013a009f08f3824c412660e8b000e826cc064e009b00518023c009e117d046a802a4061e0b170190814ac09ba0f5d0497802540166096d0445825a401be0a7d01968449401d2035b086081bf408e6034701d9847cc165a01a9054f8429c1bda1186806fc25a4033a0901000580bd4013a009f08f3824c412660e8b000e826cc064e009b00518023c009e117d046a802a4061e03210292814ac09ba0eeb07ae802540ed60f0b03ca8320c02060967015f8055403da018903c38381c1f7608dd00de806fc03de079f043d821e403320785086880a0c1fc60335019981e74183a02a904fb8313c016a02b68059c06741202009d004f8479c1262093307458002c05ea001d04d983bac13b6117d04978013c0146009b005983c2c1906010300f68381c02ba0a03072e402ce033a0901000580bd4013a009f08f3824c412660e8b000e826cc064e009b00518023c009e117d046a802a4061e03210292814ac09ba0f5d04ed80254137a0a7d0196825f406b610c104ab825641de2034701d980efc07520a9f01a182f3c07020a1b088a837b40c3a07b88054c0bd413660321029283bac064e0f5d04ed824bc0f1607e7085a804dc0fda07ef04de80cb4179a053704c68263c1342010501ad83c6412b20ab5006e8067400ae07eb0249812640aee056908c581b4c232500578480806ec01f201e100f680472003b08d5000580bd423ce0931049983a2c22fa092f04248013c012a009f00478028c0136009d0054800742166032d05e68150c0a6e00b3039181dd40fca074903f382404038201c7019383bac0642013704d080c140fde04e3072081fa4020a01e70672806ec01f20ca700f88079403da0b03044a8223c113e0867008e809a404c20bb7006f833041afe11b303d280834025a005704928054203cf008f002781f9c120208d5005181fac13a2049302b8815dc0af207f5089e84112020b0105072e407760fd609d103f781f9c03b6010308c983974226901c788be824c412660e8b085982f34038207e70480814dc125e096b04b8825ec135e09ad08928458c015e0867008a807b4038e07ef00818329c16760e5d03f5829bc0fe901c784de824c412660e8b019680d6c125e10b3029b826b4135e116300ed8464c179a117d03f38240412e2112500578219c022a01ed00e38220c01fa0d8d03fa82e7c0622125503f6831ac22ae07f280edc0d04006607bc80e3c1f9c1202117d085982f34126209330745825c4224a00af04d6826bc22c60867008a807b403ba01db04bd825ac0382053702a180cb414fa02f503f58071c24aa07ed00b4831ac033a07f3054f8155c1df201a304cb8115c23fd01c783f581f9c126611630433842cc0a6e05430196824c41d160a7d04de80bd40622031300e381ef40aee038d024a8079c1a4a099680f3c1f9c05ea0931049983a2c13c20461022a8399c0fd2016900ce845fa038f09bd01ad824bc1dde088100198340c173d01c183f38240405ea09330080804dc12e209af08928458c015e0867008a807b403ba01c100e381fbc0a3607ea809bc0c9c1dd60f0d015340406135a09a50193402ce013e001d04de8479c1262093307458026c0016032d01ad842cc0a860bcd053e802a411aa02f508be8013c012a00a3004e82c5c218200b307208275412b211a3021b804040ffe077703e08203411ba013704078138c223a032504d7826c4076603bf08e080ea4153e034305e78204c122a0a1b005a8067c05160215063c82a5403d602c300f980a7c01aa02b3015b805b4051200b702af8248402ae026900f380aac132e0b0901ec8085c0f55028b860980a6416350215840a818740b02061680f3c22fc102608dd03bb81ffc11aa0c7904ee82794152a047700f580b0c053e0b1b006a80acc056e0289005b82484042a01758155809a41611) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x529077583d7413b600b305e6809dc03fe01f900fe842cc1e16079703ca8219c020600df008d802bc01ba033303c98411c0f0a095908d1811d40abe055700e080ce40f3a0787005882a8c057602c1055e831141f76124b00bd8011c008a01bf070b4037e0ed608d500958055403120fbb00bd806f4037e079f00cc8319c1f360abf03c3822ac1376) (ReplayFast.packedGroup 1 0x47817a80274013e11e70498824cc1d16001d04d980c9c013600a300478013c22fa08d5005480c3c0642))))
def a18 : List (Nat × Nat) := [(14,0x78838013208503c8184082039), (35,0x7882d413208503c81840ae0500270124082039), (43,0x32010006803081700b00570278124088020), (84,0x7883841900b805b02d413208804282000c205801b00a0040018), (128,0x37c17009f04c8250110018), (130,0x3981ac0c806382180ae049), (150,0x4001f00f106f03501900b805b82d41520a204c825c10a07903401840ae04902200d0050020), (155,0xb805b028013c09904a022010a018), (168,0x3c413208503c81a00c20570248114082039), (182,0x1780b005501f00d404001e40e806803081700b005702a8140088041), (184,0x2c008003b81840b805802b814c0a0041), (186,0xfa03f01ec0f207703901a80c805a02b8108074022), (224,0x1e20cf0578280118088), (227,0x140060020008203b01800bc05a020), (237,0x16c0a905380d804e007), (238,0xf107303781ac0c805b02a414e08e043013806c007), (240,0x14904f01840ae041017807c02c00e), (243,0x7883801bc0c605b02380f206102b8138082039), (245,0x1780b005501f80f806a02a00f206803081600ae0550280110082039), (266,0x7d03d81e20de06402f80fc048), (325,0xf806002000fe07d03c81a00ae05502080f005e020)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66b01878193c068e065908608199c017a0677058383bac0d32069701908276c0d1e00a9035d8195c003a06a50326845f40d360849002781a140cda06710047819bc014606c7032e8194c1baa08f5008781d440e5e077d0414820840166067d00df819ec03d6095908d1825f4022a062702c7816240b360523029381b140d5606af035881a8c0d3e0d8b00f2822e407ce066503d9807cc08ee0af700d88086c020e0d4500fac2bc4234901f3822c8121408d60687034182ca203cb06a30357820840d32068f032b81934126609310336819c42246099700838349407b20683057b819840cca0459034381912022b09db04de80cb4016601eb04ac825f42346082100df820a4016a069702a181aec0cae064d0499824c403ca011501f3847ea022b088b04ac819ec0cfa08210359802d40ce606c1032c8199c017a0677046e82c1c0d32068f05e681a940d3606850363837540cca07b300f681a2c03e20521027b813d408de0467008a81a8c0d3a1123070781aac0d1209030083819840d620b2d034181b140c9501f1834f807c2022b08210290813d408ce112304338041c022a0af700928325203e3068b04ed81a941baa0b37029881b140a1604870246812440d420689023b81a0c0d5e0595010e81ac40d52063c80f6c237413b608fd0238806c408e6021b054c814c4058a049106328168a03d70829007482064066608fd00d8844540f6501e584ca8262c193e03f10272803a4196d01bf8499824c40c6a03dd055c8011c0f660c9f040c813a411fa11148087c002c012a02f501968027c013a11e70498824cc1d1609b30193826f40136035b009b80ecc07520bcf08e0802d4068e10c1005e823741dd60f5d0054842cc0a860bcd029b8007422fa092f00278028c020a0263008180a241dce0293014d8042c05160635055c80f7c021e088f044582b7c033f0ee501004043e125e093304988019400be086d080f82e04026602eb03a782e120217092f044e82294022a0adf005780346234602008054c027c137a11e70498824cc1d16009b000580cb406b610b302a182f3414fa001d017a82124009e009500478028c013a072503f38204405ba0b1706fd84304068e09b307ae8203c0f820327040682374110203b901d980efc238203a9054f80d0c179e081304f98286c016a010f00858202c01520c13005e80b1c05260065061d8067c10b600d101458232c119a120b07928358c11e607ab015c8255c0ac203728068c204401a203dd002382e8c037b07ab00ddc21ec1011019f80278042c1016000b004d842cc0a86009d004f8007410220f5d04068023c0fce0dfb040782f34012a032d017a826f423ce0931049983a2c06b609b3019380ecc153e081301dc80efc07520a7d01a18286c01520c130149821240e4a02dd086081f04110208dd01a3802f400be0579014e8098c238200b5085e8276c162e053708be824bc01460e5d05cb805ec113a050b014582bdc0c6a0ab900cec27840a61010b80058025405ea032d004f8023c009e07e704de8479c1262093307458026c06b6009d000e820441366032701d980ea414fa10b302a183d7406860a1d034984704153e0813005a82f3c0d660a1b0335821240e4a02dd06fd8203c217a064f01df80ee4218207c10440820340d2e032101a3819640d320b17035d8195c179a06a50326845f40d36066d0338819bc014606c7032e8194c0216068100ce8304c05260b2480cec19cc0d7a06c1035c819e40f82066704ed824cc1262068506ea81b0c102a021500548189c0c3e050502908143c0d220f4d02c181634047a0ab900a8c1a7c0d42097d035581ac40d5a067b04ab825541282095903328383c0cfe068d03308190a021f000b004a80bd4065a009f00478013c0fce09bd08f3824c412660e8b004d80d6c013a001d0408826cc064e03b301d4829f42166054307ae80d0c14360a9f040984704077e03b9042481c9405ba10c103e0822041bf6080f085e8203413b60347058b82f34125e08a100878042c11ee0b9b040482c9412b208150054825f40c4e0f4c8087c2294114200b50027821240e4a02dd03e08220411ba08110497824cc1262000b00518202c01520c13005e80a2c05260b97002f818d41572010f02bc804ce193e050306be402a6102a0509010a4011e12660931031a8382c1571001d800580bd423ce0931049983a2c22fa004f004a8027c011e00a3004d8027411aa001d04d983d74064e0eeb0190813740a4a0529005482c5c008e079104068203c137a0a7d085980cb4179a035b086080ee4076603bf03e08470407520a9f01a18204c143a0a1b005a808541bda028b047d823fc1572080b0096c362c10110047800580bd4013a009f08f3824c412660e8b000e826cc064e009b00518023c009e117d046a802a4061e0eeb07ae8276c120201330023806ec025a0f0b03cb8054404ee11cf00fa806241c0e0df900ce8067c01ce079303ce825641e890151804d804b41e160867004e8027c003a0f5d03cb804cc008e0901000580bd423ce0931049983a2c1366032700518023c009e117d046a802a4061e0b170190814a40a5604dd07758054419060cef002b805bc053601ed01318067c01ce01eb03cf82b3c18a20cde8096c04cc013a009b00518023c013e000b0027845f423ce0931049983a2c11aa001d005480bd4136603210292814ac09ba032707ae8025421660bcd00a8804b202670901004e8026c0146008f004f8002c009e117d08f3824c412660e8b046a80074015202f504d980c840a4a052b026e83bac064e0f5d004a81e64105209bd053e842cc065a0bcd01ad84304077203b301df81f24238203a9054f80d0c11ba0bcf0419824541436019f005a802cc026602bf014d807b4056e0289070380b240c3a08348099c20a41066019f03be81cbc10060751048080bd422fa0933049882124022a011d044a8219c18fa039f057882e14117203e708d2839cc0f66104f06a282114123a020b006fc085c1f2100b380578468c1e95004784808011c0015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc30808ac1a7c13b6068f0352837540d46053103138163c0b12059b036281aac0d5e0af703588116408d601f3034381a2c0cca0663031f80d9c0cc1010f80058025405ea032d004f8027423ce0931049983a2c1366032704de8026c06b6013701d980ea414fa10b302a183d7406860a1d034982f3c0d6611c1005a819cc14360a9f036080efc0d72) (ReplayFast.packedGroup 0 0x1e5834782f340d8e01150291807940cca07b300f6807c203cb0933049880f9c07b2))))
def a19 : List (Nat × Nat) := [(14,0x3c413208503c8184082039), (35,0x3c41c20cf066830417a0b5050027810a060), (84,0x7882a413208503c8120082039), (89,0xd606a02901280880428158092045), (104,0x6202901280880430214098006), (111,0x1c0c0fa07203681a80cc02d), (133,0xa4032014809404402140d005802a8124042006), (135,0x1e20e1054827813208503f81f40f204e023810407202f), (138,0x2000fe07e83f01f60fa07603ac1d40e9072038c1c40e006f83781b80db06d03641ae0d406983481980cb06501e20e907083781b80cf066831818a0bd050023c0c004e), (150,0xfa06f03701b60d20678320098048), (153,0x10007703841b60cf06302800c004e), (168,0x10007f83f81fa0fc07d83e81e80f007603ac1d40e907383901c60df06f03701b60da06c835c1a80d306903301960ca03f01d80dc068030017a0b0050023811008503801b80bc03c), (206,0x8003841bc0db068032c140060), (207,0x78830413208e0430214098006), (221,0xcc064012005a00d), (222,0xcc06402b009000d), (223,0x3f01e20e106b033c1820bd05a828013c08504001f40e806002b0124088041), (242,0x7f03f41f80fb07d03b01d60ea07483901c60e2070037c1bc0dc06d83681b20d706a034c1a40cc06583280fc07883a41c20dc06c835819e0cd063031417a0b5058028011e08c04282000fe07d03a01800ac055027012408202f), (245,0xfc07203581a80cc06402d412808804282000fa07402b0124088041), (250,0x2500840340110070030015009002800c004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa90083800d403d207f1044183704218203470095804940f9601ed059282374064e08390454826c401a21089005b82a7c1cf2062501da8187a016f009b08f3824c412660e8b00058027c14fa008f000e800d4065a07f1086081f2c020e092f00f48220c137a035b01a3845f40152004f085982f341b8201250592820e405ea01ed0051802540a6e012b046e80274064e08a904d880344211209710892823e410ce0b3504bd825ac01fa0b9f093181cc40ea60b8705ab820140efe0543041b807c401aa00bb005b803e4072a03b5078c822fc07060b310748827940a26058f043c8138c1c52081a807cc0ea407860bcf025780366143205ba8068c0cb405ea11e301d780354153e01f1041b400d6020e00a9004f826f423ce0931049983a2c0136000b019680d6c2166054305e6814dc14fa001d017a845f4125e004f004a8023c0146009d04ed826cc1eba03270775800d4162e10c101a380ee40766029d08e080ea4153e0343005a82f3c143600d10414802cc0f9201eb046e8222412b2097d08f9806fc01f20b25005e80364024a00d506e08042a01f30299041a4034600160095017a80cb4013e009d08f3824c412660e8b04d980c9c137a009b01ad8028c011e004f000e842cc0a6e0bcd02a1802a4020e003501d980ea4179e030f01a3843041dd60f5d08be803e401a2029b008b80a2404c6023d03e740346125e0dc1008c83b9c015e00dd00684045e0c4e01070054803e400160095017a80cb4013e009d08f3824c412660e8b04d980c9c137a009b01ad8028c011e004f000e842cc0a6e0bcd02a1800d4076603a9053e83d7406860a1b05e782a7c22fa0eeb014e80efc077210c1058b8276c11f202bf014d8055405120263014c8187c0c3a0fa70287825f424860959008b400d613660eeb019383d7413b608f904de845f4125e013703f681fbc131a098704c782684060a00f9078c821f412ae0959055a81e9401ba0119014d8051c0312103300878189c15a201b5027e8311c21c2013b02ad8086421e600348087c1fbc0fea10290611400d60e9207e503ba81c8c06b6092f042481ef423260eef001a828b2020f00a9004f826f423ce0931049983a2c0136000b019680d6c2166054305e6814dc14fa001d017a845f4125e0849002780254011e00a3004e8043c020e09db04d983d74064e0eeb014e81c8c0eea07e503a4804dc0fda07ef03f5807cc0fe6098f04d282684020a0c6d03178126403ba049304ab82564156a053102c6815dc0ad207a508c5823f401ba01b507ee81ef42326012f048a800d4145a0259010c83acc1819029d819680bd421820347018780ecc153e0833041680e0401ba00af08d182072020f02f50498824cc1d16092f00f481fc41046083704e882a7c072a039701d98399c064e056904b5834ac190204610083805a61c4e0e5c8087c02a4013e09bd08f3824c412660e8b004d8002c065a035b08598150c179a0537053e8007405ea117d04978013c012a008f005180274021e01e903f88208c162e10c101a3827440f9608dd0440807b4064e03250454825ac12e209af04d884494015e0169041c802f403e200d5006c804ac00be0119080f80a7402060107041880d2c0925029d81d7835d4238101f1805a802c4073207b480b4c0bd4064e09710892826bc12d603250411827440fe2092f00f4824cc1262057108ac807c405fe05cf0713805a417c604550695407c6065a02f50497824cc126204e3072e812bc092610ed01d48270c1be901ed8497807a410ce030d0187820c4020601a905cf802bc190611a300a8c23f41035010f8347802a40016009b08598150c0d76009f04de8479c12620933074580cb406b6065705e6814dc14fa001d035280bd40c9a117d034d824bc009e0685004a819b40ce2008f03378028c0d8e065d004e8194c1baa09db04d983d74064e0eeb019081a5c0d32010f0361807b403e2066700f982c5c068e03b9018780ecc077e0659033c8193c0cd611c101d482a7c068606b9005a82f3c0d820a1d050d819cc0d660693035e808f40c4e029907098187c0c3a01d707d382ae40b06058d02ba814840a1e068300a8408f6047a0834814cc189c0a12029382b88186a047b092f04988429c105e086700818220403520b9f0106c2b7c041700af08d18207a03e709b3077580c9c13b6092f009b81fbc0fd607f5080882684020a0a6e80f8c0cec070a038703f781fac202201050249407b603da07ef03f581fd40f7a010506a6407b6137a035b086080ee4077e07c503e7807960c4e0113828483c3a021f009d004f8479c1262093307458002c05ea09b3077580c9c1eba09db0054826f40136032d01ad842cc0a860bcd053e845f4125e004f004a8028c02260137008784304068e030f01d981d0c0e3a07c703e482a7c04ae0c1301638045c12b211a304be802bc111601a905c082e141082125d008ec43e4132a039a808bc1f1c01d207c30199806c4153207a08089c0274013e11e70498824cc1d16000b017a826cc1dd6032707ae8276c015209bd004d80cb406b610b302a182f340a6e092f00278023c0146098f018082694134207ed03f781fac12fa02570609804140926049904ab82564156a02c702bb815a4231607a500d88464c0daa0a988087c02f411ba11e70498824cc1d16009d000580bd4013e09b3019083bac064e0f5d00548026c21660543035d826f4065a035b05e6814dc14fa001d08be824bc009e00950336819c4011e066f032e8194c01460137086080d1c061e03b301df8199c0cd611c101d482a7c068606b905e782454143a069300878397402260263014480a4c0536029d0673805f41166011900578468c023a01170449823f4172e0200808ec223c10ce0065002f833a40402086d046b808dc1afd0119808c822840239011383408193c0cb2069704ed8195c179a064d034d824bc0d0a08290410802cc0cfa01bf00f5819ec12b211a304be8222c03ca04f508918219c022501e584ac820840d6600b5033981b04017a0677058381a6403c9) (ReplayFast.packedGroup 2 0x10784db8276c1e16088b04418444c0aee0c3d06b5403f60f220867014480a6c172e0893071c403e6120601ff06838034605360c24805dc189c1f36057308948187c03fe050f005bc098c1ff900a983c3800cc232d0035800e8002c05ea11e70498824cc1d16117d04978013c012a009f00478028c0136009d04de829f42166032d029b82f3406b6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x107854f81e7407520bcf03c883c2c0f32010303cb8276c10ce092f01a1827c414360ddf0082802a4069a00bb03cf8098c01f2010706d7830bc039e07950085c259c2269) (ReplayFast.packedGroup 0 0x25f00dd008bc06c42229))))
def a20 : List (Nat × Nat) := [(26,0x3c415209904281e4082039), (84,0x39815c0a80538218050007), (91,0x7c035810007f03c81d00d005e02c015c08c016), (93,0x1fe0fa07c03d81e20e8070835817c0af04001e40e805802b812408c016), (104,0x14907c01f40f207603881a00b0055), (108,0x3f01f00f707a83901a8074), (124,0x3e019007d03c81d80e205802a812408c008), (126,0x3e01900a804302000f207603a01a00b0046014009802c007), (131,0xf807b03c41c80e106c83581a80c805f02e016e0b505902a014e0a404a021410007902c00d0050016), (133,0x3c41bc0d0067831815e04e), (135,0x2ac0fe06b02d80f2058027811806c016), (137,0x8003fc1ec0f1070833c17c07e), (139,0x3f019808003e81d00aa050026811008202d), (140,0x52019006802c012408c044), (142,0x57028813c09c049021405c006), (151,0x3f019808003e81d00aa050026812408202d), (168,0xe006601800a2049), (180,0x3b81cc0d006783281900c7047021809c046), (242,0x3fc1ec0f1070833c17c07e), (261,0xfe052025011008503f0130092045), (262,0x2900fe064029012808804281f80d005802a812408a008), (329,0x8003fc1f40f106f033c17c07e), (332,0x3fc1f40f1070833c17c07e)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x56d080f815dc0ad2004903ce80adc0f0a09bb019a8255c066600af015281e4c1cb6029f04fe80b54024a0d0b01b9830a418c60c9b0030802d4009a01d2815bc1e740f220f0b03cc8040c0476056902b681a040f3609db043381a1403620793015b82564054a0527015ec161408e901b1814f806c4057e0a98815bc1e7401620673058381b04203e06ad02b881b140ad2056d035881acc0d6e065b033c8193c0d32079b04ed81a940d36066d0338819bc0d8e065d06ea81e4c12b21251033280a9419ee0337073380e5c078a0a21050c81a4c07560047033d804bc0b0e021d04be80a74056604f701e640a96128e0435073380e5c078a0a1901d4404be0d5609590345819340cfe0cf7023a811e4066e0339029083624091604590733819540d46069d034781a1c072e066b092d401260ad20577080f815b40ae2079107858040c136609db0433845f401da062f074680124053e079304ac8155c025d029f847e8352a025f079107858219c05ea0933049883d14023608fd03c984714206201eb06474012612660931016a8049423b60c6300308139c17c2004900f580e540bce0a3e807ec1e441e1607990081808ec006208dd042e8196c0cf2079704ed819340cda067108d0804bc01fa029f0333826ec054a0058811dc1e640f2a08f900e7808ec1b220c1e8152c1e140f2e079107858219c0c5e0c7102a98156c0aae00e903c9833dc11fa00dd043d80ce402360123059a8033400a5005983c2819940f2209db03cb804bc23420f0b001881e6412660931038b81cf4170e079d005880164015e00dd03c980a94043a029d061d8395c03a602b88152c276c05de0c70802cc1e7401620673058381b040f2209db03cb804bc2342067b035781ac40d6600bd0785800c411ba0799008181a040c9e0699034b8219c12660931038b81cf4170e069b0342819741baa067d015580aec18760e5700e980adc057204f700d88157c0d3e0477023a81a2c0d560c7108e281164128e06270291839fc0d0e0657035181a4c00b202d3016a80ab200b306c5035b81b1c22d60c630347801641e7d01d3859e81e3c0ed602a3015283e44108a106f08138074a057702bd015f80ab601aa08a5008d40aae0f3a07930153c23f4022d029f83cb83c2c0f220a3702d280a7c06660dcb02aa803a2053f079d03cc81c5c0f1e073d03b581e1401620e3f014e80ae41b420ac704658074e03a61209058d40a760f0a00bd046e81e640ed602bd015d80b0401aa0ff5044b8232c119a0237802a808a6008a02828097c25cc12ae0959051b81e140f26012f03ce403f6126209b709338259c0726114f04ab824fc1a4a122c8032c02ec003a009b001a81e6c23ce0931049983a2c013a000b017a8027c13660321026e83bac0f32102b019380c3c1eba079704ed82c5c1e16004f03c8845f4125e009500478028c01fa01bf002f826dc1a02126702bb8259c0726088104ab824fc1a4a029d091682f3403fe05a4802fc026c009e003503c883c2c013a009f08f3824c412660e8b000580bd4003a079b04d983bac0f32010301908137420560327018783d740f2e0717039e82e1c167a0867058b81e3c0ed6117d04978028c0f0e08dd0440802f4172a0b9b05d0836bc00ca0ce9002f8492c1fea01d500e9808dc0452101f016582dd416ee084305a282d1c1cd60b4b05a780a7404f60bcd00fe83e44108a106f05b083c9411da010d070d81e74036202b6814ec040c10ce0ba105cb80e2c035100fd83c883c2c0f32010303cd8276c10ce092f03cf8189c01fa0531012b821f412ae095903c281e4c11fa00dd00da8046c028e0b9f052e8311c110211e5012cc3fb40f0d025783cd81e7c0c4e079107858219c03e603b702e58171c04320e83073e8377c1fc605e3050681e7401f20c70810cc0cdc020e03a880f9c189c13b605310499824c4078a0e1301ca80e5c132e061907418267c066e03a70083c27fc19ed00fd83cc83c2c10ce092f02848143c22260dae805dc00d40136009d004f8479c1262093307458002c05ea001d03cd826cc1dd60799081580c9c061e09db058b83c2c009e079108be824bc077e0107019a824fc208e00330089808640176079d0317803f40f3e0e13030f807b603d605e50854403f6125e0f0b010c81e640206086700df807040f0e11970440802f4140a0a0b05cd836bc164a005f00ea8124c12da0e30805dc026c125e11e70498824cc1d1600350785800740f3609db04d98041c127e02190027845f42056000b017a80274013e0327018783bac0f3203bf00198044c066a0785082380ce4066e03b303c88040c064204dd07ae81e5c10ce071703c781cf40ed600950051802c404ae00bb01d5803e401fa0bcd00fc807f403da079f08d0807cc0c5e01bf00e081e1c110200bd05c982e5417360ba106d7833a401aa0c3b07928492c03a6023d846682b12037f079907858219c125e07950889806fa04330a070054826dc15d501f3812b8026c0f0a00b108238013c0f22079900818219c0e2e078f039e81dac014605a10638826dc0bfe021d03c382204017a0b9d05ca82e6c17420daf06748311418760f2509258074c158901ed83cc8040c10ce062707cd81e1c232e0881050382e541b5e0c710287817fc043a0619031180ab40571011383c883c2c02060277013181e7c0c4e011300f6407c60a12061880f6c3c2c0f22092f03ca8444c072101eb8499824c41b3100bb83cb8095c1e16003303c881e64020609db0497802ec0b7605f102fc83d1403d602770131806a40f3e02990889407ae0c5e025703c88219c01f200fd05e6836a418e209b700eec281c232d0033801980d340f0d00bb83c883c2c0f3201030433824bc13e20a1b06ef802a4017609b701a68499c0f3e079508898098c037f01cf06d74041e006a102b000580bd4013a009f08f3824c412660e8b000e8026c0f3609b3019380efc07660321026e80c3c1eba079707758013c0f22117d004a8028c07520a9f05e781e74020e09ff01998468c0f0a07930097c23f4025d) (ReplayFast.packedGroup 3 0x93023b0032802ec0cb606790190813740d760f5d03cb81a5c10ce0b17035281934012a066d03388023c0cde0653005180124009a029f071c804640f26090300578039412b2033300e081e140cce0061060e80adc00b1006184ed8155c1e89004d83cc81e6c13b60933049880a6c0312028900bd82f3c183a01d50317804340a6201eb059082f820093009b08be800d4009e0791004e8027c23ce0931049983a2c001602f5000e81e6c13660eeb081580c9c061e0f0b03cc8040c047600bd0032800c411ba085d005d80c8409ba06bb07ae81e5c0d2e0867038b81cf4170e0b1703528023c0cde0653004a8028c04f601ff00fe803f40ae2))
def a21 : List (Nat × Nat) := [(25,0x16e0a805380a004e007), (36,0x1e20e807083581900be05c02dc16a0a8051028013209404402140fe07903b01800b0049023010407202f014006002c007), (38,0xa483e01e20d606a02e016e0b5054028013c09404282000fe07903b01a00c005802300d0050016), (44,0x1f80f006f83701b60da06b834c1980ca03f01e20ee07403841b20d606a033c1900ac054028813c08504001fc0ec07403801900b004101780a004e016), (47,0x1e20ae04c82140fe07903b0104072026), (48,0x1fa0f1070833415008c02a812408a028), (50,0xf105f026410a07903b0104072026), (93,0x7882f814e09904281e4082039), (131,0x3d41ca0a404a0230110085), (137,0x3d81e20e106402f815008503c81dc0b005701c80a004c016), (151,0x4001fe0fe07e83f01f60fa07c03dc1e80f007603ac1d40e9072038c1c00df06f03701b60da06b03501a60cc06581de0ec07503981c20d9068033c19a0c405b82d414409404402140fa04c), (216,0xfc06402000fa07402c015409a049023010405a008), (223,0x35819c0a804281fc0f207602480a004c016), (233,0x2be83001500a204f02000fe07d03d81a80cc06402d015c08203c01780a002c007), (238,0x1de0ae054029c10c026), (245,0x1fa0da05e82d413c085), (246,0xff07e83ec1c20da05a828013c085), (248,0x8003fc1ec0ee070833c17c07e), (249,0xff07b03c41c20de05f02e016e0b5053028814009e04a023011008503f018006c034), (268,0xe505c02d4164094046022010a034), (276,0x1500a202d00bc05a02b014008803c01c), (283,0x4b01580a805101b00b403c01800bc05a028011007803800c), (285,0x35819c0a803f81d80b004902300bc050016), (286,0x7203501980c805a0210104074022010807802400a), (299,0x7c03c41bc0c805f02e016e0b505402981440a004f025c12808c04402140fc07903b01800b005502300d8068028), (300,0x10007f83c41d80d005401c005c028), (334,0x17d06b03001580a805102000fe07603601600aa04101e00bc050016), (335,0xa403200b0055026812408c008), (339,0x3f019808003e81d00aa04d024811008202d), (341,0x3f01980a804001d00aa049022010405a028), (342,0x2901400640300100058024811808804101f00f0060008), (349,0x17d0640300100058024811808804101f00f0060008), (350,0x10107883bc1b80d0066831011804c)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x791078583bac0f32010307ae81e5c13b6086708be824bc008a005903cf8189c07fa0055091e814c4166e0613083c814140c1e079500eb83c5c1e0608f905e6831041bf20c710726802bc0a960e67067b8017e074a0c9c802cc01140136003503ce81e4c12b20049002781e441e16009d004f8479c1262093307458002c05ea001d03cd826cc1dd60799008180c8409ba102b019380c3c1eba079704ed8219c22fa0263007c8019401ba0787011d8016400aa0b36802cc026c22fa0035002781e44013a009f08f3824c412660e8b000580bd4003a079b04d983bac20560327018783c2c0f32010301318276c0092079304ac8011410ce0f5d03cb80c8409ba079d007c8019401ba0787011d8017c0cce009501d88086401aa07850058819cc0cca0c1d035981b040772065b01de81ae423c60677034081aec0c9e0699034b82c5c0d4a064d034d81a140cda06710047819bc014606c7032e8194c0d8a00bd019c8251c01fa09bf033d835d417e205bb050e827c40d260ddf00898161c043a005900fe80394176602888089c256406aa06b105838276c1baa0c71080f81ab4025d00fd83c8824c412660e8b017a81e6c13660eeb019380c3c1e160799008181e1c0476079d03c2802c40762079304ac8086423c60321026e83d740f2e09db058b825f4079a04e506c4813d415120d7505f8816ec13e20ddf071d80a74056500dd83c8826dc24ce097d078b80e24195900bd88f181e441e160867067b80eb4015e041706ba8046c136e00bc806ac0cd424a2034304f88377a00cb0045001a8026c0f26095908158002c05ea009d004f8479c126209330745800740f3609b3019380124076211e3002781e441e160eeb03cc8040c10ce0b1708be80254083606270032826ec066a033301d6802bc1aea011b005ec499c017708f903ca4019623ce0931049983a2c013a000b017a8027c003a009b001a81e6c13660321029181a8c0a4e062700248106c009e117d03c883c2c10ce0f5d03cb813741dd60799008181e7404c600f9035882c1c008a0c1d03c98478c0d02102b019380c3c13b6078f03b581a940d3606850047819bc014606c7032e802540cca07850058819cc00ca07950889806fc04760f17047c8073c0f0e0bcd00fc807f414aa017b04db838d40af602310160838fc1b020bc48032c1a7c0d8a067b035981b0405ea032701d8825640432068b033580ee40cb603bd035c819dc0d76030f032783bac0d320697058b819340cda06710329837540382066706ba81044075a0bf104e580ce4128e05bb050e819840caa067f023a811ec0d260585010e811640d5e06a903438191a008b009b004e8027c003a003503cd83d74183a079d03c982564001602f508f3824c412660e8b04d980c9c2056004901dc8196c23c6067701d880c8409ba06bb002781e441e160eeb03cc8040c061e079704ed8219c162e06a50326845f4012a066d03388023c0cde0653005180afc053601890925800c40f3e0263060983fd401f2017b05e6807e403fa01d500e781e540382066703c38017c008a041b0293835d4075a033504a380af400b1004583ce81e6c13b60933049881c5c0e7a0b870785849440a62078502728362409ea00b10544838dc1cae01d28018c04ac23c60f0b03cc8040c0f3609db0433824bc0c4e040b01fe81e1c11ba088105cf800c400aa0531059b814140a1e079507d383c0c11f2114d045c831040f0a03ed006a8225c11960044802ac139409ea0f028022c3c2c0f0e088103cd8189c031201230092805540f3a079904ed81e3c0ed6092f042483d1c0302015701418011400aa0ed901088085c24720bc3071080ce42365005583138048c057e02b3002a813dc13760d4f002dc2cdc23e50049804d8013c006a0791078580274013e11e70498824cc1d16000b017a800740f3609b3077581e640206102b019380c3c1eba079701908276c10ce0b1703c781dac22fa0849004a8023c014600bb0024809d404ee026301348098404da011303cf80f1410ba062701ca80e5c1c260997045c8255403e6052102848143c18820c5103ca83c5c073a03e701f681e7411f202bf00b78055403120cf703c28052c227e014f00c0802bc0362061f04918055c05560065015c80aa40bd60283046582ec400b6078708d5842ac048611eb036d808fa00cb055f010b811dc1782045f08d2830b40bdd0049805d8026c009e003503c883c2c013a009f08f3824c412660e8b000580bd4003a079b04d983bac0f32010301908137420560327018783d740f2e09db043382c5c0ed6117d004a8023c00ca085d002481e7c0c4e00bd047e80374053e014700c4805ec02fa050f00ab8095c0a62087d04ab82564036a104703c282f74166a021b0465823340f3a0283045e82f82017b001d004d800d40f36004903cf8189c1e160065042e802ec009e0791004e8027c23ce0931049983a2c001602f504d983bac0f32010301908137420560327018783d740f2e09db043382c5c22fa0095004781e4c12b2025702848143c0f2a017b047c8062c030a018900a5844fc1e2e0df9068382f34015e006107cd831c41c360295067b81e740f0e021d019c802c41b450049804d800d41e160065042e802ec009e0791004e8027c23ce0931049983a2c001602f5000e81e6c13660eeb03cc8040c20560327018783d740f2e09db043381e3c0ed6117d00478028c0092078704db834040f2a08f900e7805ec0582018b00c48052c227e0f17014f8341c046a0e3501188432c04f60bcd00fe82f140f3a0e1b0151802d60162004d871f80ae20093009b0027800d40f220f0b004e8027c23ce0931049983a2c001602f5000e81e6c13660eeb03cc8040c064204dd081580c9c061e0f5d03cb8219c162e117d004a8028c00920bcd002680a7c1c72011903c982294015e095901bf80ccc00c2078503ce802c4051609bf031a82bea0093009b08be800d4009e0791004e8027c23ce0931049983a2c001602f5000e81e6c13660eeb081580c9c061e0f0b03cc8040c0091) (ReplayFast.packedGroup 2 0x16609e60531053182b3a008b003508158002c05ea009d004f8479c126209330745800740136079b04d980c9c009203b104ed802540f26095900228155c09e60a9f04a3811d2008b009f004a8002c23ce0931049983a2c05ea0035081580274003a009b03cd826cc064e004901d881e4c12b2021901dc80ef4009e))
def a22 : List (Nat × Nat) := [(24,0x2920ff07e03c41ac0cd05f82dc16a0a8051028013c08804282000e807203001600aa04902080d0050016), (34,0x3c413208503c8130082039), (36,0x3c417c09904281e4082039), (38,0x17c07e03c41dc0e806802c010007d03d01d007802d), (42,0x3fc1c20dd06682fc16e085), (44,0x2000fd07603841a00cd05f82d414009c04902280f8060), (45,0x2000ff070837015c0a004f023c10c060), (47,0x7d03d81e60d205e82d41640a5), (90,0x17c07e03c41dc0e806802c010007d03d01d008202d), (93,0xce0540144092028)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x53809d8014c22b601b300668029c166a0065843f80a0a00b3062f04d98276c1266093108188155c00b1
def a23 : List (Nat × Nat) := [(41,0x29814909603301580a805101b00aa050026811008203901800b40500240110030010007), (44,0x1fa0f1070833417e0b504c82140f8060), (50,0xa80510168074028011007001e007)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2387 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2387 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2387 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2387 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2387 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 36, outRef (320+i.val) < 2387 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 356) : outRef (i) < 2387 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_3 : i < 192
  · by_cases hp0_1 : i < 64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · by_cases hp1_2 : i < 128
      · have h := routePg1 ⟨i-64,by omega⟩
        rw [show 64+(i-64)=i by omega] at h
        exact h
      · have h := routePg2 ⟨i-128,by omega⟩
        rw [show 128+(i-128)=i by omega] at h
        exact h
  · by_cases hp3_4 : i < 256
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
    · by_cases hp4_5 : i < 320
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 356 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 356 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 356 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 356 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 356 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 356 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 356 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 356 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 356 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 356 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 356 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 356 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 356 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 356 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 356 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 356 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 356 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 356 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 356 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 356 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 356 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 356 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 356 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 356 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 356 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 356 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 356 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 356 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 356 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 356 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 356 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 356 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 356 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 356 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 356 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val) < 356 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val) < 356 → wantedMask (newAt (2304+i.val)) = get4 s24 (2304+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 19, newAt (2368+i.val) < 356 → wantedMask (newAt (2368+i.val)) = get4 s24 (2368+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2387) : newAt (i) < 356 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_19 : i < 1216
  · by_cases hp0_9 : i < 576
    · by_cases hp0_4 : i < 256
      · by_cases hp0_2 : i < 128
        · by_cases hp0_1 : i < 64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · have h := newPg1 ⟨i-64,by omega⟩
            rw [show 64+(i-64)=i by omega] at h
            exact h
        · by_cases hp2_3 : i < 192
          · have h := newPg2 ⟨i-128,by omega⟩
            rw [show 128+(i-128)=i by omega] at h
            exact h
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
      · by_cases hp4_6 : i < 384
        · by_cases hp4_5 : i < 320
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
        · by_cases hp6_7 : i < 448
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
          · by_cases hp7_8 : i < 512
            · have h := newPg7 ⟨i-448,by omega⟩
              rw [show 448+(i-448)=i by omega] at h
              exact h
            · have h := newPg8 ⟨i-512,by omega⟩
              rw [show 512+(i-512)=i by omega] at h
              exact h
    · by_cases hp9_14 : i < 896
      · by_cases hp9_11 : i < 704
        · by_cases hp9_10 : i < 640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
        · by_cases hp11_12 : i < 768
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
          · by_cases hp12_13 : i < 832
            · have h := newPg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
            · have h := newPg13 ⟨i-832,by omega⟩
              rw [show 832+(i-832)=i by omega] at h
              exact h
      · by_cases hp14_16 : i < 1024
        · by_cases hp14_15 : i < 960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · by_cases hp17_18 : i < 1152
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
            · have h := newPg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
  · by_cases hp19_28 : i < 1792
    · by_cases hp19_23 : i < 1472
      · by_cases hp19_21 : i < 1344
        · by_cases hp19_20 : i < 1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
      · by_cases hp23_25 : i < 1600
        · by_cases hp23_24 : i < 1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
        · by_cases hp25_26 : i < 1664
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
          · by_cases hp26_27 : i < 1728
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
            · have h := newPg27 ⟨i-1728,by omega⟩
              rw [show 1728+(i-1728)=i by omega] at h
              exact h
    · by_cases hp28_33 : i < 2112
      · by_cases hp28_30 : i < 1920
        · by_cases hp28_29 : i < 1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases hp31_32 : i < 2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
      · by_cases hp33_35 : i < 2240
        · by_cases hp33_34 : i < 2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · have h := newPg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
        · by_cases hp35_36 : i < 2304
          · have h := newPg35 ⟨i-2240,by omega⟩
            rw [show 2240+(i-2240)=i by omega] at h
            exact h
          · by_cases hp36_37 : i < 2368
            · have h := newPg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 9550
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-9550 < 356 := by omega
    have rr := routeEq (i-9550) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 9550+(i-9550) by omega]
    change Replay.Sat f (wantedMask (i-9550))
    rw [ne]
    exact good _
