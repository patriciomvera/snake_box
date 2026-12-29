import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xa54d25079c3c11fc0fdcf343f23cc0fc47ea87b1fa1e4c7e0792a54524c6ac3571ac0dc06bc8e93a71d32948878a490a8c54c2a715e0ab10647423c71cd8f2c7913c61e5cf1a78a06d03601ae0d412b09604d425d2db11908c04c726613209860b005582a41500a7 else 0x4b718f130a63656da5bd2fab845c023ad4ee8d75c098651d08e730aa3591c2a6d5362d551c05b841a1610b06b262d920bcb04a692cd2060b00a662cca05d5aa5a441096055a45a3410295cb2a81552b2b715a04d626c1348f3d4b8a5552554c842e21910d942ca17) else (if page < 3 then 0x222d3ba95ecb31f20f78802cd41feb34c8003ffa76d2ba9323781bd0df593cc9aa71534698f4bba56d2605c62e51730bb85d4c8b66633199a4cc7662b30d9840fe07d83e41f00f707b03d41e94baa56525ccea68634199ed6546da5c12c78db06de36cac712e2970 else 0xa73d34e97f4b1a4e9adcd966c435f3c55dbe6eb78818fdd7064179c990cc7cdfa75b9901d6adf377fb7e1b46f14311b6b4c3adab31039ddb44efd7399721a825e469f9718bb45c42ecb4dcb8a5dd69d175dccaeb065c92d49c24e0272137c9c74efa72b9b8880441)) else (if page < 6 then (if page < 5 then 0x599c2dd5d4af4761abb95e4ebd852427d50ce86542aa41d07510a85d41aa034faa7953a29a94cca6052ca93c9eb4f627c13dee2181326e93449b6704268604a9b5702c03a012912494b6f9222db549324420169256dd3f39b70ffc4212155a9f50aa82d4029f34f1 else 0x7d431318aefab62ebec60f0fb86273165f5afb383d318df6f07e88c545ea27509a7ed3d69d74c3a5ad285754ba8a8b53aa9ad4c2a502dd96e2b885c5ae16020b895c3ae2971900fa8ad446a0f4fba79d3a69ab4c1a59d27d618b115872cbd66ab3c774acca144ee7) else (if page < 7 then 0x51e291947aa3f520aa6a4a52f154eaa655372f09284bbe6c736291e256138f30191b22bd1608b7497c804fde7da3f21f7a4272103d89ec26012fc97ccbe25d67639761d8a5d12e597214aca9252d29d14ccbeb20d904c82249726392b493189ec5b7d7b119892c55 else 0x9db4ed654ec0360d3031812c08602b1ba6ab3959c52ed1766bcd9a22f457993455e7cdfe686b7b5bd2e45726b8f5ca2e42664b929b8ccba718b4293ead2d6832845a2cc624f928198aad1e6df28098a4df25053169b54df558f268935cc124d53039b24c0a6e136e))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x9444f8e51d42b945d0827bf41fa163a7dd9726f9394f524e33d19e8508e842e5b7293951cb125a92fc9624bd25792e506247addc6eeb79e7f2d8c6c73711b84dc19deb70e775203688b461a28d606af358e43321b90c4ecd9d93c9675cf1a78b3bb6584ef2770cae else 0xa2e4d3a8d346f809405e66f01599a4fee02701699b406e67b3fe99ccfea8a93359feccee7f94679563e1df16f897de3ef9f7b2b87dfbf01f8343da1a5111e5f406a03bd21e1cf287923ca5e4b3f8793d0927ed28a7784a41de72899f24a3650f3e1946508a7c128f) else (if page < 11 then 0x892ce2222b10c883442a21148085942ea7010bd85fce0a183384a17c31270f432a2fc30a86147ca40c2ae15b37485542b26e7375a12c2c26f1428a2bc2a66e5376a13d1ea6a5069833c21e10908da3740a205502c9a6d02a69134f814c0ae69302f9a85036699409 else 0x9eccf12764c896114e796f93899bccda52bc8c39921fc8f0a7352b092fc8a751ba8e45f22f51808c24ea23031859d4ceb28933aa9d6cebe8994768c1ceae75d44b9d851368ef3b1a2751e290b16a8b8ce8e743446a3a4e962871428a0453229d1529cc4e6e2a139a)) else (if page < 14 then (if page < 13 then 0x6d93569aaed4369cb4bda5cd2d62b3129882c3a6153099658a8153f29f1452a285132895448a22496a41d1f68fa46e232508a83d3ff1e9ceba5f22f617acb9c5cc2de937a2ff489a43c45e16747fa3ac08e8db460a243cca878f0fa19bb75d5ce63a0ad001b353eb else 0x30818d4c683ec1f38e45c4ca13378a828dc86d61880c3460e3ae1d08e5080a3fb1f70e2c7f23eb1f48258128092189037c1680af04a824c10a08301754f6a63158899c31e06cf5974a3761b12d2063faf7d568a384a3a2a8fdd22f38d15224564157d53ea5c6adc0) else (if page < 15 then 0x9964c36683340987cca656727793b48ce46322e916c7aa6af2b4956c87a42f20f1a148ca46122a914c85a41d20c8e7468dc6c8807fe9ea5c68d727193bf1c32d3569a3681b3cd2c6f837bda60d9b43fa1f5404811407a34d1a47f64b5a5a90048c837015c8ae0611 else 0x60210663ced1660cc1753b43d57dab4660f6c1c29f9f9555ecff2972fca0cd06807214c173e55b4f2278574e8b12f02988ba941d9b3d0728fb47ba3cd1aa8d1466982cc227af3079eb51765e52f59e1d13e81d3de9eecfd27e73daa01d00a7b73f29ab4c4a62332d)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x7440a3221f0c9214c35d3da4c236a8c915fcebe68d9795f2b19288894e5628b6b369c3dc468d1a87d1075eb8f5e5b62c4d47cf182ac9a8dda036f72d43a17ce31986787fc4b45dc7482506068dd37ac1faa64d0e187c0dfc8a2cf2723c7d9f1a4268fb9f9e1fc8b5 else 0x38798ccc185565a93be5df753aa9cd4e2a6f533951be1040a2045502ad4cca7f11e3290ce486663292fa531d0f0878968a1e8a4438f43b61dc7e9164c164642d318a410d07b2a5b5cc3665050c383471af0792848587b049bd703232d3499f47047820be65e2cb08) else (if page < 19 then 0x2d416a49f07bc1b2aa21cd241e20f980cc045ee2c4b9a091c0e002d269882ec076009514a885aa3bc29ea19c6711c2363c5128fe1480b489811328ab9e18f570a388d347cef472e017882440020810507f841804502000f407603a022010808204301c811c07efc8 else 0x20c4d7cf445a15f8275cbecf5b8f49f7cfc0d1505aa34459c547130bdb1ef90744f72c0c6d0b312f1c1bc178ba1062c4e974abf8404b0597ea59b7609c9e6467232bf3e087a29761aa15ed48097804603052000c64c009cd4c09944563e49e8697a46da9792325ae)) else (if page < 22 then (if page < 21 then 0x67f2289a3889f40626dd9068898069b24d5f18d82a1ed1828a035088a1540ca0515001a63f043e7aa02c817008004f013529d0333769cd0fbae4d1784110ef8d0d12007cdc2ebfe13ac334d530d64e802e5a2693560d90e14c313e527c43806b0526108a897febfd else 0x61988980a821c7ba8ac60e0be351a282c1cabf901932d88089f47bebdf932d06c522b9587c6a5a7cbb610ce65912b6b818ab0281722b4305682e90550a360c2d273560db1b98bde879b8fe1f22605383745e44e4316b332d2ca3e84d38d99a48f567ce3401c82f88) else (if page < 23 then 0x7354b3a5b72da5e93b218f0c776434b5d97ac8510a81f84632f64a326ad8ea9284c1379a4683593f61fb444ac026004a95830c17607b044ddcfda1afc3b21c04565f71efc1353517b8c180aba55e33e2b60aaaed116584751d4984367aff1ecabe67bb2e38070e72 else 0x81e3e6d52e72289b3f1042e5090673b1d290a01052cb3dc84d2382781e09f71f5080bf1cefa06316da7d80ca8ad6c53dac5d870861aa55941e5325f42a840be3ed03227cd3363675f2888c5f60816e680dd1526c73e3b0d0d440cd14d1b0a5bc221644464e59b2dc))) else (if page < 28 then (if page < 26 then (if page < 25 then 0x2513e52f69972a094bc85812807638edb0693f332196414254e67b1f219ac54f60f958254933810a1ab45a265789a14de592826323292148ee8405b15512c0f634870aadec209f326c0ec1e40e2813c7e631ecf002ecafcf732d27aab0c0ca70504f494d160c7d5 else 0x3989cc8e66783984913c89c4be939b8a1af4dd79b6b4a2654d8b775b0dc45aae1187a78190eb9961f1c986e41057bd47f40fe0ca342a001eae0a22169a91b729f78b708c0bcc37c58b995a2932c75bb90884c88f85e727663d09f852f93e89fcd1e03b38907a6516) else (if page < 27 then 0x4ca8e0907ceac6c09ca9f2c77342382284b678003508cc6aaa6a6de3b125982dd9a5c0fe5ab0da8c88c2dddc245182a5400f829b50aaf281fef2159daef614e336203ae817b42a913f33e885034d3ea2f661d4d3b355111d73acb75f6afc60bc53d2a19bd20e318b else 0xb3a01b809c29307d1fa00a2e677579a78d4eee8594cb20a1822b21faca1c46f3b3598badbd0dce66502745eec8032634f5cf06670570124fd668f336cccd7c207303901b4f7a7844099aad4005d333081ad8c4c5186e1b384f732b07ec1361320e304d90f133e917)) else (if page < 30 then (if page < 29 then 0xc545f53083786be4607eefb80bc0f5f3ad1b64fb565856c25613b56d96ede16f6b555aa6c2f604b305adacbf6c0b1bd8cec1968eb85db0abf7652b32db86df765ab69d72ec9b6bcb5edbf2e1365eaf95bd2dcb716b86594eddf70ab685a52b2f6d7aded736c1b5b8 else 0xbdf6062f6381cbd7deeaf297a6bebe197081788b9cdec307b838ba2e0b6e63783ba5dd1ef897c5c0b5d22ee383bc1cdee7053832bcc5fa310f7f3bd25cdaecb821c2f5cb6e7183fc2b61db03b7bcc24dcb2e5773bba65e16f157a2bb3dd3afdd7f4c30de570ff880) else (if page < 31 then 0xc3c6213087885c325e82fd57acc22e177025879bff61eb0057e9c3be12f0af7b6be9618ef81859bf7ddff0cd7dfc45e0d30dd735c065e32f9379fc075eff0d184fbd4dfdef23790bf6dfe6f5179eb99decb111842bb6601afe3813c15e1faee588abd55fff02f789 else (if page < 32 then 0xc8ee4cb2679f5cab65e730398fc8d66373a993dce0e7d326f9c0ce7e73729d8d4c6be50316f964cd2633b3ef985cf9633736d8f2c97e50b17f903c63e4b32039bfc78e66f3dd8f6c6364731cb93aca2e36f363920c69e5872139c3ce2e6a33e78cccdc64fb307925 else 0x34058e0ca2639b1c38d8cabe3471b39aec5ce59f1b5943cbb63432119abc73e30b3218bec5ae5e32eb971cbe65f71939e4c92646f1638c1cc9e3933ab8f3c6b657b36b9b2cb9e3d3247900cb763d72e1986c9ae5ef2f593fc9b66c3255941))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x1500d11f00014304708111d0040e60700601e116803206e02e1b04cc0ba21916f0a683903f1711200770b100311009609719209e0a104c01618c1a01615220912751380590891ee2cc03707414804318a0a824504007806914483d0c6337025 else (if page < 2 then 0xac0051470080d803103c11e0f91320a514f0b30da4050270bf05a01e10b1cb0580951dd0010a308e21a05d0d900e00f1f51362161bc11611209f00a0871bd0183250d11c60390425500a913503e0b510118d1031b514633983c04404b3340b7 else 0x1b81c383e0ae0680b007e22a1410561f90c00d50671b632d23d05e02a06c1671400620200e803a1240280e406b11116a1590450e712c04807104a0461cc08f32f2da1b35000d70a70be0e32cd01a0b48371ed1b40e00f100c0901f319e238166)) else (if page < 4 then 0x8d04e55c10e0aa33609356910483a24f1cd07b11308a08606502f0b607506d03d0330290bd0230b90e501306602214c0761b701701b0a21c223201913103401f02100200601201405007c04d2b70306950071a133f073342011505134088114 else (if page < 5 then 0x5120c0720d40352870ec0e20b20af1c00840c70fd7db7921c40520260380ee02c0f60a004103b0cb2bf0100f40fa03607923f0091873381090802130b81970240c409802d00b14d15201d01c22d07f0c113e20b06f05f13726a2410ad05702b else 0x6a0f5)))
  (v >>> (12*(i%64))) &&& 4095
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x13931d47993298a32c0748276d6748c4f4cb770be252a802b5d0a4384b4011573385a8a86a9b61d0d6e231b0556e8687ed071b458923301847c85889623a7c64b48fc371134cce3c else 0x85ae684ce79d0a3e061237dd80d634f53435838c1d6ac515040abb59389df42a12a68434832b8c742a11b8246a80ada8542a14ba7ecfa13f99a1b21266849b1d2613c43059424e07) else (if page < 3 then 0x37a3dcf42a10b1cb17203b4968b39cdc46ba9b2f2047fa13ec9c09480a4eb423336c39282c8768542a150a85130f880d3427cd082a844b195ff42a13c422c12bbc28534a15087319 else 0xa150a6542a1484ef42a14a68122a15090d42a14ae8539a150a84a74e8d9c8a3474e28487a150a8542a11c8c47b48d09673ca1508a742a150a854292d0a85429980a8514a150a14b4)) else (if page < 6 then (if page < 5 then 0xa14268542a150a8413829789ac2a11d9af42a150a849ca150a8542a150a84a5a150a84251e9e07142a150a8542a116e84c0791694221a13f285423650a3542a150a84f7245089542 else 0xa150a8542a150a8542a150a8542a15084d421550a8542a1282843255a028542a15082f42a150a8542a15093f42a150a8542a143e85423a50a20e0a150a840c3e91a84041dd096eaa) else (if page < 7 then 0xa1508ac5ca150a84bf6f2c48e8849d0a842ea150a8542a150a8542a150a8542a15099018a120a8542a150a85428b50a8542a107a8542a15089219a102a85428e50a8542a150a8542 else 0xa150a8542a15096b42a1508bf4241d0a8542a10411342a150a8542a150a8542a15086742a1508d142a150a8542a150a8542a150a8542a1509e89735d0a8542a114a852f5f36a8535))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x8f5095f42a150a8481a150a8542a13668542a150a1942a12e28542a150a8542a150a8542a150a8542a11905742a117685428c50a8542a150a853e8450a8542a150a8542a150a8542 else 0xa150a8542a150a8542a15082942a150a8542a150a8542a14128542a150a8542a150a8542a150a8542a150a8542a150a8542a150a85427ad0a8542a150a8542a15081142a150a0742) else (if page < 11 then 0x9250a8542a150a85426650a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a85429d50a8542a150a8542 else 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a12528542a150a8542a150a8542a15091a0fa150a8542a150a8542a150a8542)) else (if page < 14 then (if page < 13 then 0x63d0a8542a15088b1b00bea8441a150a85424ad096142a150a8542a1508a942a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542 else 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a13168542) else (if page < 15 then 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542 else 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a1508e342a150a8542 else 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542) else (if page < 19 then 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542 else 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a842da150a8542a150a8542a150a8542)) else (if page < 22 then (if page < 21 then 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a105a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a15098742a150a8492 else 0xa150a8542a150a8542a150a8542a150a8542a150a8542a1509f142a150a8542a150a8542a150a84fda150a8542a150a8542a150a844fa150a8542a150a8542a150a8542a150a8542) else (if page < 23 then 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542 else 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542 else 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542) else (if page < 27 then 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a15099542a150a8542a150a8542a150a8542a150a8542a150a8542 else 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542)) else (if page < 30 then (if page < 29 then 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542 else 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542) else (if page < 31 then 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a14c28542a150a8542a150a8542a150a8542a150a8542 else (if page < 32 then 0xa150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a854298d0a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542 else 0x2f40644a13d851424550a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542a150a8542))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x9784a65e1199702b80dc03e01800bc05400e9702b80dc03e01800bc04c00eaf01f80bc01fbc07e02f007d781bc05e027de02f013803f780fc05e027fc05e027007ef01780ac01fbc07e02f015fe02f015803f780bc056027bc056027007fe02f015809e5a1299684665806c01e00c005a02a0120032580ac01e00c005a02a0120032580ac03600c005a02a0120032580ac03600f006002d0150032580ac03600f006002d0120032b40da03d016d681b405a025da03d016809656127d602f01680ae521199401a007003001480980480089402a00d003001480980480089402a00d003801480980480089402a00d003801800a404c0089402a00d003801800a4048008a903480e4053a4072029012e901c80a404fc80a404e025fc06e02f013d4829c052027e406e029013e701b80bc04f4e037014809e9c05e029013d280b404a005d405a025002d280a404a005b4052025002c600b0038010006402c014004460130058010006402c01400446013005801c008003201600446013005801c00800320140044c8164072019b203900c80566404201900af203700c805e5c0ae01900bd701b806402fb807c032017aa03500a801654032015002d500c805400ba806402a005e806402a005,0xe500e3a0e240dc00d5c0d2d0cff0cd00ca20c740c470c190beb0bbe0b900b630b360b200b0a0aa60a4209de097a091608e708b8088a08740846083007cc0768070406a0063c060d05df05b105840557052804fb04cd049e046f0440041303e403b7035302ef028b022701f801ca019b016e013f011100e400b600870059002c0000) else (0xfc076037017ff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc05f0407e03b017e082f408203d8103e810407b7a07d01e80b6f40fa03d01afd01e80d405b7a07d02080f7e810407a01dbd02080f405bf408203d016c101e80b403b0407a035016fd01e80ec05b7a03d01d80d7e80f4076035fa04101e80ee080f407602db903c80e40337207901c80a6e407202900cf901c80a40337207902080e7c8104072019f204101c80a6080e4052019b903c80e406be407203500cf901c80d4053c80d4052019f204101c80d6080e406a0198203901a80a6e40f203901bf901c80dc033e4072037014f20370148067c81040720378203901b8066080e406e029f203901b80d7901b80d4033c80dc06a0298203901b80d7f81dc07e0378203f01c80dfb80dc04e017ee037019805f7019809c02f6e03901b809e6a12d9a84a66a1198203d01c80d6680b401e00e006a0320120052680b403a00f006a0320120052680b403a00f00700350120053901b80d4067d80dc06a033,0xbe00bb30b850b570b290afb0acd0a9f0a700a410a1209e309b509860958092908fb08cd089f08710842081407e607b80789075a072b06fd06ce06a006720644061505e705b9058c055e0530050204d304a50477044a041c03ee03c0039203650338030a02dc02ae02800252022501f601e001ca01b40186012200be005a002d0000)) else (if page < 3 then (0x2a80d403a01700b005502200529e149a784a69c0ce03701780a004f025011a9c0ce03701780a004f025003a9c0ce03701780a004f023003b7817c09e00fcf02f813c08f7c09e047007ef02f813c08fbc09e04b007df027812c01f4d0a4d342534d08cd300d805c028013409404400653019806c028013409404400653019806c02e014009a0440066d02e813408b7409a04b022d242834909ad2425f49096d242534908cd200d0058028012408c044004520190058028012408c044004520190068028012408c04400452019006802c014009204600452019006802c014009204400459024811c08b920c7024811ec815c092047c702b813c08f8e057024811f1c09e049023e7027812408f5c09e049023e2815408a005c5026811400b9409a045002d5026811400b8a04902280172812408a005aa04902280166812408a005a084b682129a084668008002080f80780380180082800c0040010407c03c0180082800c0040010407c0380180082800c0040010407803801800830410204101cc08104072021c1040810407b8204101e80e6080f40720218102080fc0430407e039010c101f80f40737e03f01b80bff80fc06e02f,0xd9e0d3a0d240d0e0caa0c460be20bb40b850b570b290afb0acd0ab70aa10a8b0a2709c3095f0931090308ed08d708c108ab0895087f081b07b7075306ef068b065d062e060005d105a205730545051704e804b9048b045d042e040003d203a4038e0378036202fe029a023601d201a301740145011600e800b9008b005d002e0000) else (0x1610a0d8426b61096d842536108cd8010006102f01700b00500105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500107082040c205de103081740b3c206102f8087840c205f02eff02f813c03fbe07f02f815ff817c0ae01fdf03f81840bffc0c205f00fe102f813c03ffc0c205f027ef81840be057c205f02b807ff81840be057c205f02b813ff81840be05bc205f02d813fe81740aa04ddd03e81840bbf40c205d00eee81840ba04dc205d0268077e81840ba04dc205d02a8077e81840ba055c205d02a8137e81840ba05bc205d02d8157640b204900cec81e40b2049d90308164033b206102c812708164092019f205902a8066c8154092019c205902a8067081640aa049b20570248067081640ae019c205902b8126c815c0aa019c205902b81570817c0b2057ab03580ec05e02c015c0a4046ab03580ec05e02c015c08c016ee057023805ef815c08e017ee057029805eb814c08e017be057029805eaa149aa8507081740b2055aa03500b805802a8148088014aa03500e805802a8148088014,0xc950c7f0c690c530c3d0c270bc30b5f0afb0a970a680a390a0a09db09ad097e0950092108f308c508970868083a080c07de07b007820754072506f706c8069a066c063e061005e205b405860557052804f904ca049c046e0440041203e403b60388035a032c02fe02d0026c020801da01ac017e01500122010c00f600c800640000))) else (if page < 6 then (if page < 5 then (0x1e40ee06901cfc83dc0f2077f703b815c06fee07f03b80dfdc0fe07702bff03b819c06ffc0f207701bff03c81dc0aff20f503c81d6040fa07903afa81d40aa035f503e81d40abf40ea05501afd03c81d406bf40f207502adc42c3710abdc42ab710a7dc429b710a4dc42837109adc425f71096dc42537108cdc010007103701b00d00500185c01e007103701b00d00500185c01e008003881b80d00500185c01e008003881b00d00500187882040e2051f107781c40dfde07f03780bff81bc09e02fef03881bc05fde071037813f881bc09e02fef03f81c40dffc0e206f017ff03881bc09fe20ed03881b6040fa071036f681b409a02ded03e81b405bda07d0368137e81b409a02dfa06d0328137b40e206d016f1036813405bda07d03881b7e81c40da02dfa0710368137e81c40da065fa06d0358137e81c40da06be206902480a7c81c40d2029f20710348126c2157b08556c214fb08536c2149,0xad50aa70a780a490a1a09eb09bd098f09610932090308d408a508770849081b080507ef07d907c307ad07970781076b0755073f0729071306af064b05e705830554052504f604c80499046a043c040d03df03b103820353032402f502c60298026a023b020d01de01b001820154012600f800ca009c006e00580042002c00160000) else (0x1020790388186040fa061020c081f40e20418103e81c40c30207d03c8106040fa079030c081f40f20718082040fe0618103f81840830207f0388106040fe071030c081fc0f20618103f81e40e30207f03e8106040fe07d030c081fc0fa0718103f81f40f37f0b8dfc2c37f0aadfc29b7f0a4dfc2837f096dfc2537f08cdf81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f5f42e37d0a0df426b7d096df42337c07e02000fa07a03a01b00797c07e02000fa0740360170079fa07d02e80f7f40fa06d01efd036817407bfa07d03a81b7e81d40da03dfa07b02e80f7e81ec0da03dfa07b03a80f7e81ec0ea06dbc85c6f2161bc8556f214dbc8526f2141bc84d6f212dbc84a6f2119bc02000f207603a01a00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f903c8164073f207903480e7e410207901cfc82040f2059f207503480e7e410207903afc81e40ee059,0xad50aa60a770a480a1909ea09bb098c095c092d08fe08cf08a008710842081307e407b5079f07890773075d07470731071b070506ef068b0627061105fb05e505cf05b9055504f104c2049304650436040803da03ac037e0350033a0324030e02f802e202cc02b602a0028a0274021001ac0148011900ea00bb008c005e002f0000)) else (if page < 7 then (0x2f01700b50590290128034f405e02e016a0b204a00d3d01700b50590290128034f405e02d41640a404a00d3d01780b805a8290128034f505a825406bea0b50528257d417a0b5052fa82e416a035b905a825406b720b505280d7d41720b5052dc82d414a095f505a82cc14bea0bd05a82cfcc16e0b5059f702f81600af055029811ddc0be05802bc15408e0177782fc15e02fef05f82bc14fd80bc05802b41540a40465e02c015a0aa0520230059d80b005682a814808c0167602f01600ad05502300597a0ad05280b7a01700b00548298148088e805c02c01520a605200a3a01700a90530290110028e805c02c01520a604400a3a01700b00548290110028b9054829c113520a705282279c16e0a7013db82bc14e027e705b82bc14fce0b7054829f9c15e0a9053db82bc1520a7bd05a82b414b6a0ad05280979416a0ad052da82a414a025e505a82a414bca0ad0548296d415a0a9052dc028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031b2099044806764172099044ec826412a089b904c8254113b209904b82575c16e09904bfa835416a095d505a826412b0104081840830104081c40830104081c40c3020710308106040f2061020c081e40e2041,0xef60ea00e4a0df40d9e0d480d190cea0cbb0c8c0c5d0c2e0bff0bd00ba10b720b430aed0a970a680a3909e3098d093708e108b2085c080607b0075a070406d506a606770648061905ea05bb058c055d052e04ff04d004a10472044303ed0397034102eb029502660237020801d901aa017b014c011d00ed00bd008d005e002f0000) else (0x39419a0c9062ea83341920c580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e016004080030417c0bc05c02800810006082f81780b00500102000c105f02e01600a00204001820bc05c02c01400408083041620418083041720b180830417e0bdc105f82f4173fc0c005f82e815c09e01f7f02fc1740b6057027807dfe0bf05780fffc17e0b7057ff830417e03fc105f82bc07ffe0c105f82bf0417e0b701fff830417e0b7c105f82dc15ff80c005e82e816809c01e7e030017a0ba0560270079fa0bd05680f7f417a0b501ede82d415a03dfd06082f407b820bd05680f7f41820bd056e082f416a03dfd06082f416b820bd05a82b6020f906082e7e417209901cfc82e4152099f906082e4073820b904c80e7e41820b904ce082e4152039f906082e4153820b90548267e41720b504cfc82e416a0a9c105c82d4073f20c105c82d7041720b504ce082e416a0a9f906082e416f820b905b8267041720b7054e082e416e0b5f907b82e416fec0be05c02dc1640a601b7b82dc14e097f705f82dc12fee0bf05b829fdc16e0b304bfb82dc1660a7f705f82dc1677e0b7059829fe41ea0b905ae082f41720b5,0xd9e0d6f0d400ce90c930c3c0be50b8e0b370ae00ab00a800a500a2109cb09750946091708e808b9088a085b082c07fd07a70751072206f306c4069506660637060805d905aa057a054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01a701780149011a00eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1b20d70648267e41b20d7064f083641ae099f907083641afb20d706a8267e41b20d706aec835c1aa0c9e106c835c1abf20f706c835fd81bc0d806b831812c056f706b825c0afee0d7063825fdc1be0d704bfb837c1ae0c7f706b834c12fee0d7069831f7c1ae0d3063fc83d41b20d5e106e83641abe80dc06c03541a409402a7a03601aa0d206202500a9e80dc06a834818809402a7a03701b00d506202500a9ea0d50628257d41ba0d504aec835418a095dd06c835412baa0d30628257741aa0d304af9835c1aa0d3ee06f034019e0ca063023b781a00cf065031811c04eee068033c1940c6047013bb81bc0d0067832811c04efd076837419bb80d0066832818808c02676034019a0ca0620230099da0dd0668137b419a0c5026ee833418a04ded06e833418bda0d10668137b41a20cd062f403601a00c90630310111d00d006483181880880247403601a00c90630220091d00d806803241880880246c8324112049c90628224093b20c90628127641920c5044ec832418e089c90638314113b20c906383175c1920c7023f3835c1920c7cf064831c08fce0cf064831f5c19e0c9063ee835419a0c5d5066831408bca0d50668317941aa0c9062e6832418a045,0xe090dda0dab0d7c0d4d0d1e0cef0cc00c910c620c0c0bdd0bae0b7f0b500b210af20ac30a940a650a0f09b90963090d08de08af08800851082207f307c4076e071806c2066c063d05e7059105620533050404d504a60477042103cb0375031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7f83c41de0e7f107783ac15ffe0f107783ae020fd07883b7b419a0ad036fe83b419a06dfd076833415bda0e506681b7b41ca0cd056fe83b41ca0cdf107682b40dbe20ed06681b7c41da0cd056fe83c41da06dfd07883b415bfa0f10768337c41da0e5056f883b41ca0cdfd07883b41cbda0eb06682b7f41da0eb066f883b41d60adf107683ac19bfa0f107683ae000e106f03701b00d00507083781b80d806802800c10007083781b00d00500182000e106e03601a00a00304041c20a1030c041c20d1030f083641a20618083841ba0a1e106e83640c3c20df06c8187841be0dd030c041c20df06ef0837c1ba0d98083fc1c20dffe070037c1b40ce04f017bfc1be0d7067ff83841be0cfe106f835c0bff80e006e83681a809c02e7e83741aa05ddd06a83340bbfa0e106e8177841ba0cd02efe83841ba0cde106e83540bbfa0e106e8357841ba0d5066fc8364192099e106c82640b3f20e106c8267841b20c902cf08364192099f90708364193f20d906a8267641aa0c904cfc83641aa0c9e106c8354133f20e106c8357841b20d5064fc83641ae099,0xcb30c840c550c260bf60bc70b980b690b3a0b0b0adc0aad0a7e0a4f0a2009f109c2099309640935090608d708a80879084a07f3079d074606ef06bf068f06600630060105d205a305730544051404be048f0460043103db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0xfe07d83c81d40da05d01ea000f907b03d01d00d805c4001f20f607a03a01b00788003e41ec0f407402e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f10107c83dc1ebfc0f707903981ac0b603b7b835c16e077f7073835c16ff20f705b81dfe41ee0d703bfc83dc1ae0b7f907b839c0eff20f707382dfe41ee0e706bff83e41ee077ff07c83dc16ffe0f907b835ffc1f20f7073fc83dc1e6077f907b83cc1affe0f907b83ce020fd07c83d7f41ea0b503afe83d41aa075fd07a835416bf20f505a81d7e41ea0d503afc83d41aa0b5f907a839416bf20f50728357f41f20f503afe83e41ea0b5fd07c83d41abfa0f907a8397d41e60b503afa83cc1aa0b5f907a83cc16bf20f50798357f41f20f5079c001e20ee07603a01a00b08003c41dc0e806802c00e10007883b01d00d005801c3c41da0d1038f883bc162071f107783b40e30107883bc1dbde0cf05781bffc1de0af037ff83bc19e06fff077839c15ffe0ef073833fbc1d60cf057ff83bc1d60aff107782bc0dfe20ef06781bfc41de0cf057ff83c41de06fff07883bc15ffe0f1077833fc41de0e7057f883bc1ce0cf,0xd780d220ccb0c740c1d0bc70b700b190ae90a930a640a350a0609d709a80979094a091b08ec08bd088e085f0830080107d207a207730744071506e606b706880659062a05fb05cc059d056e053f051004e104b20483042c03d5037e034f032002f102c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x3920c8e3831b8a0c4e2811382040df82fb7a03cdc82e36e0b6da82d35e02ed680b3560aad480a34e026d2809332018cb805b2a0148003fc1fc0fd07e03e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948083f81f80f807803001010107f03f01e00e00600202020f10608206020f10708206020f10708306020f90608206020f90708206020f90708306020f90788306020f90788386020fd0708306020fd0788306020fd07c8306020fd07c8386020fd07c83c6020ff0608206020ff0708306020ff0788306020ff0788386020ff07c8306020ff07c8386020ff07c83c6020ff07e8306020ff07e8386020ff07e83c6020ff07e83e6000ff07d03d81dc0be03f7f83bc17e07fff07b83bc17ffe0fb06f82fffc1f60ef06fff83ec1ee0ef8083fc1de0bf8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07a03b01b80bc03e7e837417a07dfd07a82f40fbfa0f506e81f7f41ea0dd05efe83d41da0bd8083f417a07d8083f41ba0bd,0xe820e6c0e560e400e2a0e140dfe0de80dd20dbc0da60d900d7a0d640d4e0d380d220d0c0cf60ce00ae808f008990842081207e207b207820752072206f206c2069206620632060205d205a205720542051204e204b204820452042203f203c2036b033c030d02de02af0280025001f901a2014b011c00ed00be008f006000300000))) else (if page < 14 then (if page < 13 then (0x7c838419a0790308137f41e20c903e81c4093ea0f106481d40e2049f106e83240e205d024f8835419207102a8127e419a0c903c8134093e20cd06481c409a049e106683240c204d024fc83c41820790388107e41c20c103c8184083e20df06081c40be041f906983040f2053020f083341820610268107c41920c10388124083e20c905c81c4092039f106482d40e204901afc830416a07902080d7841820b5030810406bf60e105981ec0c2033f106e82cc0e205d019fb833416607702680cfc419a0b30388134067f20c105981e4082033cd06082cc09a041019fe83c415a07d03880b7c41920ad038812405bf20c105681e408202df106082b40e2041016f082d415a06101a80b70415e0ad02080bc05be20c905481c4092029cd06482a409a049014f882b415207101680a7c41920a7038812404ffa0f905281f40f2025fd07c82640fa07900cfe838413207d0308067e41c209903c8184033e20cd04c81c409a019f906482640f204900ce6830413204d02080673c182097027810402f008203fe0fefe83f3f2078fb81dbea0f4f883c3de06ef683b3d20e8f08383be05eee8373ba05cec8363b2058eb815baa054e9834b9e0cee68133960ca,0xddf0d960d4d0d040cbb0c720c290be00b970b4e0b050abc0a730a2a09e10998094f090608bd0874082b07e207990750070706be0675062c05e3059a0551050804bf0476042d03e4039b0352030902c00277022e01e501ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x4101080770808403f0404201fbe01f007fc02e00fba01d006e88146c406342021a2031a2021c404344013880261004d1006e200d8401b4401f8803e1007f8036780bc01f3c03e00fbc03e00f9a00d002da00d002f401a00589004c501280162805400b2805400b1401a0059401a00594012005a802400bc00bc08ddf7e8bcffc08b03f7e022c0f9f008b03c78022c0e1c008b0306b022c0ad9c08b02766022c0999008b02445810f00116040b604580dad0116034ae04580bab011602ca804580a28c117160239804580624c11716013fb07883840f6071030fc83c41c20790388187e41c20d303c81840a7fa0f106681f40e204d,0x7a3078207610740071f070006df06ca06b506a0068c067806650651063e062b0617060405f105dd05ca05b705a60585056405440523050304e404cf04ae048d046d044c042c040c03ed03dd03c503ad038b036903470325030302e102bf029d027b026602440222020001de01bc019a01850170014e0139012400db009200490000)) else (if page < 15 then (0xc105882b6c415a0a9f105882bf041620afb105782a6c415e0ade1060828784142099c105082676c1177608b9f045ce822f401600a00470230111a20b1d1050d882874411362089a1044c5802f2c1175608b8f045c6822f24152089c904c8226a41320898b043c58217a81cc0a7ac09602bf606d035e9033809fd816c0a7740b604bba05b029df02e816f881840a3c40a2049c2051024f102881370814409b4409a049e2051027e1028813e8813c0934409e04df603b015fa03b015f102080c7880c405304062029e2031016c101880b7101680a7880c405f0406202fc405e029c405e02dc2041010e10108066080840338404201d,0x7a407820760073e071c06fa06d806b606940672065d06480633061e05d505c005ab05960581056c05570542052d0518050304ee04cc04aa04880473045e043d041c03fb03da03b90398037703560335031402f302d202b10290026f024e022d020c01eb01cb01aa0189016801470126010600e500c400a400840063004200210000) else (0x1fe0c105e02e01600a00205501a807402f81600ae055022005c029a00b0050022c111d00d5068032418c0880247e83841820b805a82c0081fa0f107603a01a00c105801c3f81e008003f81d80e206e03401780a003e0187f033810007f03b01b80bc050027811807c00efd07883b01d00d005802040f2061e806c035419a0c90440123841b80d80680280102079038fe83841820bc05c02c0081f20e105c026412c08800c7c83c41700a905302200516c08604200db2010c0840246c030416a0a004c82501100188003041700b505802b4140040ff07883b01d00d005801c3f41e20ee07403401600709402a00d003801a80c0052005d805b82801320940440062fc0fe06f82000fe076037015c07db00d705b82a414009900c5c01e008003f81c40d004f0185c01e008003e81c40d004d0185841fc08003f81d80dc05e01f7e82c015a0aa0520230059ac09e04c025c12408602b8066f00f804001f40f206802c00e006b6007002000f206102f0140033f60f3069fb83cc167ee0f3069fd83dc1e7f60f5079fb83d41e7f60ef075fd83b41d7de0ed075f3831c14fee0e7053fb839c18fde0e7053f7839c18fee0ef073f2831414bea0e5052fa839418bce0e5f10708347c41a20c9e10688327c41a20cde106883374419a0c9f1068833f841a20cfd106783274419e0cdf106082c7c41620a9c105882a7c41620ad,0xfd90f830f050ec90e730e1d0dba0d230c8c0c1c0bc60b630b0d0ab70a610a320a0309a0093c08e60890082c07d60765070f06ab064705e3058d052a04b904550433041103ef03cd03ab0389036703450323030102df02bd029b027902570235021301f101dc01ba0198017601540132011000ee00cc00aa00880066004400220000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x1f80e006e83681a809c03e815630098030815c07003700c8023fc1fa0f9074035c1aa0788003e41ec0e806a82e012a0789a02d00fa07901e00d405202400a4001fa0f907b03a016a0a903c5c01e007f03881b00d00500187c835c1700a004c82200300179702b80f606b01f00bc043fc0fa07b033019008402200f007002400aa0030010004101f00f0071820bf051021810807903b815fa01b00d70678324110048fd060828810c08403c8164033fa0e106c03541a00c10307202d01580a50430213fc1fa0f907b03a01b00d503c6a82e014009904b02200317807f83dc1ae08003c81a00b0038be03f010007d03a01b00c205501e4b815c06e01f00c005e026010c001fe0f9074037c1b00bf05c01e33019006c03401700b0050026812408800c0047c83a01aa0cd06482200910007f83e41d00d706482e00f118030815c06e02900c8052000ff070834019e0c905002640c10007083781a00c905002640c17c07e02000fa07903601840aa03cbc03f41ea0b504001e40d005801c7e82e016a0b20520250069fa0dd03081775c1920b70548280132018b0038010007d030816009a020b0038010006102f01700b12c05601b006a03001680a8019fa0f406c035419a0c904a0152000f907b03601aa0c105a81e2000f906082f81600990205501a80b403a01700ac04401e00e00480150007f83e41d00d705c02640f12902800c004000e0060022d013007402c00f007003501200800320140046a027013009504902100aa019d604302100ad5c08604200bbc010c08403867021810804ee004302100c1e20e505c02d41520880147803b41d40e406602b2000f907403541920b805a81e2000f907a03a01aa0c905c01e2980cc03e81c40b80500268110019a80b404e0254108014e806c033419208804302100a8048d404302100a9a00cd05682a414008e0447e83c41c20d806a82800c1c00d404001d00c205c02c01540a00440100053341920b0056828011c088e805c02d415a0a904400a3f41f20f407883601920b803c5e02d41600ad05502a411802c,0x1795173216ce1678161415a3153f14db147814211398134112de1288122511cf1186112310cd105c0feb0f870f160e7f0e290dc50d6e0cfd0c990c280bb70b610b320adc0a780a2109bd095a08f6089f081507b1075a06c306600631060205d305a40575051f04d60472040e039d035402e402b5025f02090172011c00c600630000) else (0x5e62de82880456f0b4e09e00f5a62be8270039648afa09800c64c31182e8075bb8d8a0da02d6c706d016b631a7f621a774f19df4e19d71117effc1e20c105e02e015e0a08003fc1c20dc06782800c14902800c004000e006002282050018008001c00c0047f83d81700b7053025807e036f605f02e016e0b5052825812a036a0030010007f02080e005e020f106482e01520a60144b815c07f037010406002f013003bd017e0bc05c02dc16a0a704a00d2580ac03e81340780300168092800c004001fc08203c0178082800c004001040700350168083fc1e20c105b82640817e07f02000fe076037017808202fff07c83d01e20e805c02dc0f10007f83e41e80e805c02dc0f17807c02000fa079034016006a019ff07c83d01d00c105b81e3f41e80b805a82b415209401a4a015007102480e0052024ff07c83a01c20d805c02dc0f10007f83e41d00d805c02dc0f1d00b805b82bc1520880144a015006801c00d405a0290044001fe0f1074034015e070bf03f810007f03e81b80cc06402f010807c02200f007002400abc83c01c00c804001c40d006102e016009e049fd81fc0fbf80b404001f40e806c02e00f007003501200529c0ce03701780b2050027812408a00ea001fc0fa071030810406e035bf03f810007f03b01c40c204f01f76037019a0ca06201339816c0a8053828810c037014dc01e008003881b00d0050020d0018008003881040780380104641c008003081700b00500104b815c07f03880dc05e0260075c01e008003881b00d0050014de01f007d03c81d80d005801c4001820be05c02d41600ad02077037819e0ca063013bfc1ee0f1074034016007f03850018008003e810407002d0107403601920c60620122000e106f03701b0060f907883b01c20a90387c83c41d80e105802a40e1e20e106f0360182060dd06a81840bb7807c02000fe079034015c092038,0x158f155d152b14f914c714951463143e1426140e13f613de13c61370131912c2126b12081198113410eb107a100a0fa60f420ede0e950e240dc10d5d0cec0c960c330bdc0b790b150abf0a5b0a04093808a0087d07e6076807040693064a05e70583051f04bb045703f3038f032b02e2027f021b01d20188013f00e900a000710000)) else (if page < 19 then (0x2f00f804001f40f206802a80dc0337807c02000f206802b80dc033820b901b00d0031820b905a80d80517e09603f815808003f81f40dc06c02f017407c03001680900197807c02000f2076034016006b7807c01fc0fa079034015c0ab1804c01600ae03701a80640291804c01600ae03801b80640297e8afa0a204f027004401e00e5e62be828813c09c01100780397807c02000f207603a01a00337807c02000fe079034015c052019bc03e010007f03c81d00d005702adc413c05e01f00bc04001f00b4a015006801800b4052026002dc40a0030016808001c008002dc01e008003f81c40d0050017c6013005801c006402c014fd06082f81700b00500102000c105e02dc1600a00206c035c1820b704c8220031ae0c906082dc13208800c5e01f008003f81e40d005801b80665c0ae04302100e204f01f009af00f804001e40d005802a810406b0007e83e41d00d505c02640f140060020008203c01b80c00414c07e83841ba06c028013408800cfd076834019a0ca06202300991804c01840aa04101a80640114c06601b00b8050026811005b1804c01600ae04101b80640112805401a008203701780a40112e08400c005ff010c08403e7f021810807ea704200a004f520a7042009fd416a07903ac0418208103ccc82240916107301d80dc068033811804d6107201d00d806803281100490805002200c004802000a0038018008002dc40a0030010003801800896814006002000700300116102800c004000e0060022f2050018008001c00c0044640a00300100038018008bf81400600200070030011710420110048014006002000b490420110048014006002000b350420110048014006002000b2d0420110048014006002000b290420110048014006002000b610420110048014006002000b4f0420110048014006002000b4d0420110048014006002000b550420110048014006002000b190420110048014006002000b7f0420110048014006002000b410420110048014006002000bc0c1d40e607201a80cc064,0x173e16cd1669162d15f1152514c1145d13f91395132f12c9126511f41183111f10bb10570ff30f9c0f460eef0e990e430dd20d6e0cfd0c990c350bc40b610afd0a990a3509d109a209730944091508e608b7088708650801079d071306bc0665060e05b70560050904a5044103dd0379031502b1024d01e90185012100bd00590000) else (0x9482600b003800c8058029f40f607a03cc1a40b2a704200dc04f7807c01f40f2071034016006a0198003fc1820b70548280081fc0f003f81f40ec071034017809e03e0186802c014009904a8238118019f907083781a00c105002640c1c20cf058026411c08c0447403041700a90520220051e20c905c02a41480880147c83c41b00c906202200914806401a00b0050024805400b7003f81f40e206e034014006002d9402a00d003701a80bc052008a90448062300e105082600ae03800c80500110007c83841b80d004c8182000e106c035419a0a00304001e20ee07603a00e17007883bc10007103601a00a00308003e01820bc05a02c01500a004c0100071e00ac04001f40e2068028010405a0240065c02c01520a604401c40d2039e806803241880880308164033fe0f1074033c1820708c02600ae0350148080032005bf03f810007f03d01b80ae03e9402a00d003501800a40320058003f41f20ec06e030416a07cbf03f80fe07d03b01b80bc03efd07c83041700ad05001031c15c0a8053828810c02f014fc83841820b70578102000c105b82d415a0a00205501a807d02e01600aa04401a8066000f9074036017007f03b815e580bd05281f409a0300168093e81dc0ec07583281552c05601c409a03c01800b40492805401a006e02f0148066000e106c035c19e0a00304b815c07f03700ec06002f016803afc0fe04001fc0e205e02b80dc05f2c05601b007e03001780b404e0240064a015006801a80b4052019f405e02dc16a0a404a00d2fc0fe04001fc0ec07102f00dc05f71042011006a02d00c803000b7106282100aa02d012006400b4c06601c40b8050026811005b5406a01d00b805802a8134032005bf03f810007f03e81d80dc03b017db02a00fe07603400e006e02f0148058011b301b80d69c0ce03f81780a004f02300bfb01780b0056822c059fa0e106c034019a0c103070837c0fe05fbf03f81de08003f81d80bc037017df01f808003e81e40d805c01a80b6f00f804001fc0fa07903400dc06b7007802000fa071034014005b7807c01f40f20710340154070019,0x180c17b5176c173d16cc167515eb1588152514cf1479142313cd136912f812941272120111aa115311091098100d0f830f200ebd0e740e100dac0d480ce40c800c2a0bc70b7e0b270ab60a5209ee09a5094108ea0893082207b1073306dc0686061505b1054d04e904780407037d035a02f602ad0257022801b7014600d500710000))) else (if page < 22 then (if page < 21 then (0x7c83a01aa0cd0440218108048fd05802a814808c0430210059f20e806b833c1920880245802a814808c04302100f802c9702b810c084037013c07c03701800a6000e8060821810807f03780be9009904481a00b00500227602c015408c043021008203d0167682b410c08403881b6c00ff06f833c10c08404001600a0020b0038010007f030817009e020b604f026012e0920430212000f1074033c1600af0387402e01600af054828811003401600a3f41f20c105f02e01600ad020780204082031ae05602a00631804c01840aa03701a80640114c07883b415a05c0268110063e00c002080c78019008003401840b805802801240880200045202300c804c01a00b005002480e004001900400178419a0b0056828011c088fc06a02000fa07403601700b005502200f0029f80f807803841b80d806803001400800306c02e014009904400d402a0058c0160070035018806402c005a403200d00580280134092008002e402100d0058024811006202400a00166010805802200e006a0240100064018008002ff82c015e0aa053023805dfa0f1074034019a0b004081c2de15f413c09c0308087141680ac0528288049d00b705802a414808801466832418a08602a52019007903881600a00490230023f41e20ee06482a40e1de0bf05b029c1440860137883601920c4054822009161028013405a02901000380113006102c013c07003000c805001c00c0045801c007f03e81840b805802b8143f41f20c105c02d41600a00206b03200ec06803081600ae04f0248058011fe0f9074035c1820b804c81e2c00e004001840b00570278082000fd07c83a01b00b505481e2800c003c818408203e01c00c3441700b404e026412c08401a806000bd00d706803241880880247f83c41d00c105802bc15a07002000bbe41c20c105e02e01600409a030417a0b405681d00700350120052f007f03e81e40ec06802c00e006b0007e83e81d80d505e01f35417e0bc05c02dc16a0a705200d2000f907983a01b00d706a81e2d010807402200f00700350120050018008002ff83c41d80e806082c015e0708003f41f20d106082d4081c00c804001a00c205802b814009e0490100022000c105f02d41600a00204001fe0c105e02bc140040,0x19ab194818e5188f182c17ae174a16f31683163a15bc1558150214ab142e13cb139c136d130912a5127611df113a10e4104d0fc30f600efc0e8b0e0e0d770d210cbe0c720c290bd30b970b260add0a870a3109cd094308d2086f07e50782071e06ba065605d90583050604b0043203c1036a02fa029601ff019c014500ae00570000) else (0xb003800f206102e01600a0041b0814009e0300178080018008a481540880350148030010005d005802b813c09204401800bc04000c0044001c20d706783241400609402a00f204902080a4048008f907883b81d00d006081c2000c105e02d41600990204001fa0f907403041700b705a82a41480a003c00d2c00e004001840b8058018ca015007903400d4060029002ff83f41820bc05802bc1400409802200e004802000c805802800c0040017c01c00ce04001c40dc06803081780b0050027811bc01c008003881b80d006102f01600a000fb803f41da0cd04001c40d00500187c83c41c20d506682800c10007c83841aa0cd05001829c0ce03f81840a004f02300bff41e20ec0740384160070f406082d415a0a904a00d3d01b80d706a8310128054a703380fe06e02b813c09200ea0030010007d02080f806e035f907083781b00d00608183b01b80d0065023010c0840267f02000fe076037017808203e01e00e0060020a0020008203e01e00e0060019b0038010006102f0124040019ae04302100e206f027ec035416a0a905002640311806b82dc13009702c00e00400190047c83d416a0860420153a01c20d006483181320880244a00d003801a80b405202600452019006802c01340920440046a021810801900a8016300d604c021810806101c00dc0320088003f41e20e806682c00e1d00d706a834019e0c90620122c00e004001fc0c20580278082580ac03e81b006a02d0148033781a00ca063023810c0840274001820bc05c02c01120408003e41d00d806b830416e0788003f41f20e806482e010c08403c0152000fd07c83a01aa0c905c01e23009802c014407001900a0022f80fc04001f40d806102a80f006ba20c9043021009dc20dd03e8177841b209904302100a92805401e40d003701780a4011ac0ce0430210092047b801fc0e206c03401840a0030017c6013005801c008003e019007dc01e008604202000fe06802800be580ac03e81b00820300168090019d00d70678324132048fe07e83e01c20de06c03401800a00400183fc1fa0e106e036019e060e10688218108048b504c825410c08402a7f83e41c20dc06c0340140060,0x18d41870180c17a8171f16c81664160e15b7151214bb145713f4136a12c6123c11cb1175111e10ba1064100e0fb80f540ef00e9a0e370da00d3c0cd80c8f0c390bbb0b720b0f0aab0a4709fe0980092908c6086207fe079b074406e0066205fe059a052904ed04be0475041103c8035702f30282021101c8013e00e800ac00630000)) else (if page < 23 then (0x1b40d606a034c12405702aff83dc1d40e405b828bfc1f20f70750390145fe0fd07d83981c80a2fe07c03c01820680300140090040e606b033818e086042015f3b19340859d0c96042e406a032018a0840227903a81cc0e405173035819c0c7043011b901980c8062821008919028013c05e02901000300114803c81600ae055028013c0920290040016b015006c03400f007002d0148090018008f607703a01ce0c60536082dc1600a904580bafc0fe04001fc0f4079030815c05f88c1b40ba03f81f40f60428003c41d00d005801f40da02dbf03f80fe07d03c819c0bc03e017f7035c1a00cf065023809d5f01172c05601f406002d0150090019320890146802c014009904580a29205002780c005e0200060023fc1f20c105b82c0140040fd07c830416a0b00500103fc1fa0c105b82d41600a08003fc1fa0c105b82d41600408003f41820be05b82d41600408003fc1820bc05b82c0152040ff070830416e0a90205c010007103701b00d0021b803c010007103701b00d13505601b007803001680900190007c83a01c20d705c02dc0f10007c83d01d00d705b82d40f15606b01d80ea05e02c015c0aa01600afe83c41820b505482800810007f83e41ea0e806082dc16a0b005481000517104e017007802000e805000b0007f83c41d80e806782c3fc1e20e106b82640c1fa0f907883a019a0b003870835416a0a904c8063841ae0b7054826403161060020008203c01c00c00417e07f01fc0fa079037017807c037e106482e013209600c5c41c008003081780b80589402a00f206801a80b40520089302100cc036014009c0440068003041700b005001f407a02d8003041700b005001fc08003f017d801c007f03881840b00570104001fe0c105c02bc1400408003841aa0cd04c8183fc1f20c105f02c01320408003fc1c20d706482800c1820bd03e80f75010807402e01600aa0440120050018008002fc83640b2055,0x160515af1566151d14d41464140e13e913c4137b133f12f612ad124911be113410eb10a210310fd80f740f030ead0e950e310e0f0dc60d620d0c0cb60c600bfc0b980b340aeb0a940a3d09d9097509110893083d07a5074106ea06a1064b060205b9055504e4049b044403e0037c031802a7024301ec01a2014c00f500c6002f0000) else (0xff07e83ec1e20c905802880e10007f83841b80d706481835016809c04a821006b2c05601f409a03501800b40490007f83f41e80e607203701780a203e70307201c80d40660325c40a003f01800bc0560200060023b81bc0d80680288132092044021810804e00c4a00d003801800a404c024002f303581a20c90638218108057ff07703041600af04580bbfc1fa0f006082a0140040018d501a807403081600aa04d00a0017fc1fa0fb06b83541920c7062828b6419209904302100a9d00d50668324132048ff07e83c41d00d005681c35010807403081600aa04d01a8090010005fd07c01f80f205802480d40319e0cd05682a414008e04453019806c02e014009a049002f03075039815a0a905281a80cc064ff07883bc16c0a7051021804d9808403e81700a004d02200d405a0140040016500c105b02c415006801c00d4052008b803fc1e00ef04001c40d005001852410804401a80b4028008002fe83b01820b004580b3f41d80e1068022c0990007f83841ae0d004c8182900c803881a00b00490220022c983681740a204f0270084022bc83f41ba0cd03c81840b0050020ff83b816e0af054823805d5c0ac03880c75c1700a004c8250110018fd078830416a0990207f83c41820990430210080036b8821009a0490120050010005b0038010006f03081600a004f010003e8208402200d405a0140040016920fd076833410007103401400617007802000e2068028013c05fe00ac04001c40d806802800f005a0240064001fe0c105b82c0132040f004001c40d005002780c005e0200060022900d506683140d005802801240114806403140d00580280124010005ee068032818c08e043021009d9808403601700a004d022009002800c0040017b01600ad052022c0596007f837c1ae08003081600a0020f107403981ca0b005702b41520990440218108028b003f41ba0cd03c81840b0050020d801fa0dd06a82000c20580280134041800ac04001b008203801a80b4040005c005402000d004101c00d405a0290100022520e004001840bc0580280083f41e40f10768398145c008003081600ae05002780c005e0200060023501900c505682a414a044e406a032018a0860427c83dc1de0ea07202dc145fe0f207883bc1c80a2,0x19cc1969191218c9186517e7179b172a1693162f15cc1576151314a2143213e913a0134a12c0125d120711a3113010cd10360fb80f470ee30e9a0e510dfa0d960d300cbf0c690c3a0be40b9b0b380ad40a5609f20981091d0893083c07b2074106d0066d05d6058d051c047804070389030c0282021e01d5013e00e8009f00490000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0xa804201a008803801a80c0052014006002000bb00d6050027813208804302100a803400c50018008003f8104078038017f8037c19c08003881a00ae04f02300bfe41b00d505a828013208800c7c836016a0a004c8250110018fd06082f410c08403a01c409a03801a80c00480149402a012408604201e40d003701a80c000d2c07e830417a08604201c409a0350180017f41a00c9060828010c0840300153b01b80d0045821810804cff05f02d81600af05502a014408e043021005d4006001fc0f204101c00bc0414006001f40f204101c00b404150084034015409a03801800b4052014002eb832416e0b504c8250031d00c904c821810807f030817c091d00b7057826411008604200a32418e086042013c08fc20c905c0264128018ff07e830416e0b50206a83241820b504c8062000ff06082f01700af0504001e20ee07603a01a00ada8034014009e03801b80c005e02901000300116007f03801ac080030816009e020f005402000e2068027810406e02f0148023e018008003e81e40d005802a810407002d0104001fa0fa07803a81cc0e405e02d41580a203e6c02d414009904b0220031fe0fd07d03a81cc0e406902dc16a0a2bc03e010007f03c81a00b0037014ff038015c08003f81e40ec06e030815c07c0300178098041e80f306982f01700b504a00d3f41ca0c505e02e016a09401a4001fa0fa06682f016a07903a8156e016a0a004c825811005500a8017841920b504c8258031fc0f004001fc0ec07103401780a003701800bffc1fa0e10678324132060b803c0100071034013405bf00a804001e40ec06802c00e00600290120022000fd070834019a0c904c81835010807402e01600aa0510220090028005a002000fe04101c00dc06a02d0107f83f41e20e706482c0144070e806c0340192088026812008a0059402a00f206801a80b4052005f107781fc0df9a0c906082b414008e044569051024810c084e806b8324132086042013809129042013409202400a002000bfa0f207683981c80ad0517402e0152088043021006c02e0147f83c81de0e4067828bf41f00e106f03601a00c005002000c16004001fc0c205c02c015c0a00419682000fe04101e00e006e02d0107e83c41d00e105681c25208003881b80d806802800c3601ae0b7054826412808800c5001fe0c005f82000e206102080e3a01820a90520264110028,0x1b201a8919ff199b191e18bb185817b41729169e162e15d8154114dd147913ef1399132912c6127d123411eb11a2114b10f4105d0fec0f620ecb0e330ddd0d600cef0c310bce0b6b0afa0a8a0a4109aa095408fd086608020778070706a4063405d005a1054b050c04a9044503ef037f033602b9024801d7018e012a00c700560000) else (0x7202b01500a50420093901680a80528210049c80b40560294108024e605b02b814e0860137803001620ae05602a35013809804a82100296809c04c0254108014d605b027812e08600b70030014209e04e0263c81b40d6069814b841aa0d0064822c10c05402670835c1a00c9045813be81e60d706a82dc16be20e706c035c1a00c90620123e81e20eb06502bc15bc20d506803341940c40460132640f2059b803c00f207103601a00a0041f004001c40d005002780bc04000c0047f03c010007f03b01c40d005e027810406f4409e04e0218108049004dc01e007d03c81c40d004d0187683841a20c50420112fc0fe04001fc0f407602780fb841b00d505002040f206002b0106580ac03e81340820300168092980cc036016c0a004d02200b4019980c8062829410804d002f083781b00d506682800c1b00d705b82a414009904a022300100061027810407003501780b4010005c005402000fa06802080e005a0290100016800c005e82000fa04101c00c0041fe0f106082d81600af05682a014408e04301c008003701700a7241700b0051026410c0840305a02a00fa07403400e006a02d014805000b680a8051027813808604201d00d003c01c00c0048014b0038010007d030817809a0208003c41d00d005801f40e006d026dc01e00c9054828011c088043021010007d0340140061fc0e106f83681ac0ce04f01feb015007d034013407803801680a404800c0046b03500f205900cd3019807d02d814009e04d0220033c41a00c00540288140092044021810808003f81f40d0038f006002000fa07103401400820380168083f01820bd05d02d015809c03efa83a81cc0e4059828af80fc06e835419a08003e81d00d803cc005a01f40f204101c00d40600240100052d015007d03a01a007003501680a4028008be03f010007d03a01c40b8041016e082fc16c03ffe04001fc0ec07103701b00d005e02800f8061e20c90608280116088b803c01a20c9060824810c08404001a00a00309402a012408604201e40e203701ae482e013209604302100a803400c6b83241700a9050026410803600c78839c1b00d70648220091e00a804001c40d004f01c00c005e029010002000be00ce04302100a39c08003f81c40d806802f014009e046018003b601ae0d405b82801380990440218108018,0x1a7b1a3219e919a01957190e18c5187c183317ea17ae174b170216b91656160d15aa1588152414a7141d13c71363131a12b6124611e21171111b10c510620fd80f4e0edd0e120daf0d250c740c100b9f0aed0a8a09f309b70946088807fe079b075206d4064a05c0054f05200489044003a8033702c702570201015d0121008a0000)) else (if page < 27 then (0xa703bc19c05e028013c08c02fa603c41da0ad03e81b00c205002681100197007802000e206e0280124053f20f306f03601ae0d5063015bac1a00cf066831011806d0267e83e418a0bc05a82b015009904a0210068024f107083701b00d006081825c0bf05381c409e041017809ae007903881b80d806102800a65e06102800c003200e006001720130058028012408c04401c00800320140046382d81500a7043009a3009802b815407002000c802000b580a803601a008203501680a4018008cc05401f40e205c028013409204401c00a404800cc0054021810803901ac001e20e806802c00fa06d026ff03dc16c07702bfc83dc1d40e607202dc1452805b02d015c0a804302100d00290044001e20ec07583a01a00af8003fc1e40f107403901a00b005101c3e41ee0ea072035c145f20e806c035c1aa0b805b82d40f18a0b40540294144086042510218108029004f883000f2059ff07e83c41d00d006602c00b8050026811006002d01000380114408b0430210032009f107582bc15a0a604700bbe015007f03e81e40d003801b80d406002900400170015007d034010407003701780a4040008f205d02d8166032c105f81fc07fa80c502280177419a07d02ee082e40f0039bf02080ffe41ea07d03adc41fc0e006703280fe07d03b01b80c205e02c014009e042009002afc0fe06502000fe07d03b01b80bc04c025810803c01c0095f82000fe07083701a00a004001fc0f206e02b80fa000f907403601820b7058029c1400780206002a010004101e00dc06002f0148090011f009804001e40d005802b80dc0400190044001de0e8070836019e0c906202800c0048e006a01f40f206102a814008802000a7002000c205c02c014007801d00a0032fc16e0b505982c015209504400a3fc1fa0f107403041780af0380103fc1f20f107403541700b703c5801c008003f81840b8057024d800fe07903081700b004f0105501a807d03c81840aa04400a5f81fc07f03c81b80c205701f52013208903401600a004680030416a0ad0548280081fe0f906082f81520a00207e83e41e20ec06482c00e1f20d505a826412c08800c6c03541820b504c82200312a05501a807402c015808bc41dc0e807083040e1900a804c022410c084,0x19b4195018c5186117fe179b170416ae164a15e6158214eb14a2143113b4131012c71263122711d1115310fc107e10350fc50f6f0f330f040e390df00d9a0cf60c6c0c300c010bd20ba30b740b520b230a4a098b08e6085b07d1074706bc063f05c2055204e2047f041b03b7035302ef0298024101eb0195013f00e9009200490000) else (0x1e60d505c02dc16a0a404a00d29011806402600d005802480e004a01900400166010807902a81100700240100064018008002fc032010007f03c81a00b0050024811006e01900474035c1a00c9044013408a005e806082d415a0a904400a2a010806802200e006a0300148064018008002d801c008003f81840b805702ad801c008003f81840b805802bd801c008003e81840aa0490105801c008003f81840aa04f0107f83e41e20e806b82d415007802cf881e4082039fd07d83c41da0e6059828b8416a0a904302100a8018c803401600ae04f024810405e0200060022a80d403e81e40b00550268110029e20e003c8104073c00c804302100a3be0cf030817e920e003f81e40c20570280082c20c803401600a00490220023fc1e20de068033c19408e0277703981a00cf065032011c086042013b3c18e086042012408f9008403401600aa05002480b4048014002d680a4032010c08403401600aa05002781240114806401a00b00490230112800c0040010407603001780b4041cc0d6064031c10c057024f6034019a0ca04601840ba055b0830010007f02080f005e020e004001840b005702780c005e02000a8016920c50420124048014006002000be20e705c02dc1520880147e83c018008003e81d40e20680280104070020a0030010007d03c810406a0300104001e20ee074034019a0ad80030416a0ad04c81023009803c81840aa02900c802000b2808c02a013007903401840b00300148064010005a4826010807902a812407002400c802000bd00b004c01e40820390147f83981820bf053821804d0007883b81d00d001880a6c00e003f81c40c20580278082000c105c02d814003f018d802000e106e03601a00a004001700b005000cf803000fe071034014008203801780823009803c815407002000c802000bfa0f907083541a00c105001e4083e40e106082e816c0b30308106000f907983a01700b705a81e2c00e003e81c40c205802a80835013007902e01600aa04401c00d40400190044001e20eb074034015e0ade806c034019208802a811400b0007883a019a0ad0384001f80f907403901b00d405c02d00f00749402a00d003701a80c0052005a803401100700300148090042014002cd016807d03c80d405a02900a5c01e008003881a009e02fb803c00fa07903881a00a002d,0x1a9d1a3a19a2190b1867180417ae171716b3164f15eb1587151714e81492143c13b21341130512c9129a123611d2116f10f210a9101f0f850f2e0ebd0e670e040da00d160ca50c4f0bb80b470af00aa60a350990090508af08590802079e074706af063205c1055104ee048a0426038f033802d5028b0200019c011f00bb00640000))) else (if page < 30 then (if page < 29 then (0x1da0b40540294117f20e106c832011606802a814009e041014fe838415a08b0267f83e41ee097045805bfc1cc0c105f829c10c0840144001fe0fd07c83741b00c105b82800f00408003c01c20cd05882a011608103881b80d0061028010005a0290077b03d417c0bd05c02dc16a0a601b7c833416e0b0054022c10207103001025812808003fc1680ae05602a014009904581b00d004d02000b4053e20c105b826410c08403f0103b01c80b0054022c059d80e4068032011604cec07203001600a804582000d004101a8083c01a20cd04582000fe07103401840b003001078038019c08b04001fc0e20680308160060020ec06a834011604cbe03f01f20f507603541a0095045818408202df907b03a01b00d505a82640f1fe0f9074035c18209903c7e03801b40d406803341940c404e02300fa0550266803341940c404601840ba0550265801f80e004582000c2058026808325022c03dc20c8058022c10806f02700bbfc1c20af045821009d0007f82a414009904582181080400177f83c01c20d8060828010c0840388147f41f20e106c02e016a07103480a7f41f20e807083001700a804c822c11008401c80a6800c004001e408203701800bc0410007f82bc1520a004c8218108040e106482c013208bb00500264116071028fc83601aa0b5050026412c018ec05a82c011602cee05b82c015e08b0174001f20f107403601a00b805802bc1440780384001f20f306c02e016e0b503c7e022c08203d016fc838419a09904302100f806094030015008604201a006a02d0148022f01600aa052023011602ce106f821810805f027d80298116071037813ff41f20e807083601700b503c6802bc1520a004c822f841a008b04201c40da02d9703841ae0c905702a413208b04201c408202600c7f83e41d00e106c02dc132078f907883a81d00e4070836019e0b805b82d41600a20387c83dc1e40ea07202dc145fc0fc07d822fc41d60b504580b2000f907503a01b00d705a8288132078f106802a4140099045d922be81e40b2057b803b419a0ad04001c40d0050020fe83b410c071036801bf41f20e106682640c11804c01600aa04101a80640112805b02d015c0ac05401a00700290047f03000fe07d037015c08203b01780835019007d03a01a00b00550268124028008,0x1a3519f9196f193318ea188717fc172316b31636155d14fa14b1146813de134712b0127411dc11791123107f100f0f9e0f790f160ecd0e4f0dd20d620cbe0c4d0bdc0ba00b570af40ab80a6f09d70973093708d40856080007b7076e070b06c2066c05c7056404b3045d042e03f20374032b02ec027b023201e901850107008a0000) else (0xb003e41ec0ed07582f815a08b04001f80fa020a904581f408203da0030015208b04001fc0780300105802a411607f02080fe800c0054822c10007d01c00c00416007001f40e206102b8154041f20d705b82d414008b04400628012806002dc16008b04001a007003001700a40414107f02b811608003e81c40d406402f014407c03a01800b2e00fc078030011608003881a00a1f80ec05882b41160710378132c00f906c02dc11608804001840bc05c02800d0040018b883001780ad054022c10006802800e006002c0100016f816007e03e41e00b805b826411608003c01c40d8068030816c0780300106803341940c904602180fa06102e81334019a0ca064823010c07d03081740a804c9602b011607d03880f0060029002f0835c1a008b027012408f2c056022c0fa06c02080c005200c002d501a807402e015c0aa04400a5c41f20f006c035c1920c0054022c10007d03881a00c0038002fc83c01b00d0054028011608003881a00c004101f80f407002f002dc41800ae04001fc0dc04101e00c005e026be05b82c015e08b017009ef80fc07c83d410007d03601700792806082a011606801c00c000b5a02900c804302100d006102a814009e04900470834019208b02a0133841a00c904582181080540265c41c00d0064022c10007d03401840b00500106a834019a0ca04601f40c205d0260116000d806682c01520a004581800b2049b2457d06082840317c0b0053022c05dc80d0064022c0fa071036dc01e00ef04001c40d0050017d801c00800308178092019f906a830415a0a9045806402a0058c02600b00370100064028008ff07c830415e0a904c822c0817007802000fe07103601a009f4806401a00c20550280124010005b005301c00d0062022c10007d0388124040019002e803341940c404601f40c205d0267783801ac0d0063022c09d60070037c19e08003081700b1fc08b03d81dc07f60070032411608003e81c40b0020dc06a834019a0ca0648230099e00c1058822c100071034014009e0200040017c0100071034014009e02f0168080010005f0056022c10007d03881a00a00350120016e20f9076038019c0cd060826412a08b04001f40dc059028013c0980490228016e20fe067022c10007d03701780b4050027813006e02f010007002d69c2e20fe07c83c01ae0c105f82bc13208b04001f40e206802f013c040018b0038010006102e01400920199403601ae0d506082c413208b03400600114c066022c0fa071030812400b7107f02b81580a804582000fa07103701a80d006102b80f805fc20d004581c40de02fa4032011606802b81540a1b00d606082e016c08b0440063fc1b00cf060822c0c1fe0e106c033c182060,0x1edc1e441e081d971d4e1cdd1c791c161b711ab21a4119de192c187a1787170a1680160f15b9153b14d7140b133312a8125211e1117d10e3109a10370f9f0f220ea40e650e290dd30d6f0d180ca80c440be10b7d0b0c0a6709f709a1093d09010890082d0796070c0682058204a903b4035002c502610195014c00f5009200490000)) else (if page < 31 then (0xb883e01c00d006482a011607d03881a00b17c0b004a01f80d1064822c0f207103476034018808b0265c01e00e106802c415208b04302101000710345c01f80f0058822c1000710340142d011607901c8067fc1600a604580ba800c004001e408203c01a80c0041fa0d5068032411604ca403f41a00c804581a00b0050027dc41fa0a804582000e206803080e22c0f206102cdc41fe0fd054022c10007903401840a0030fd060822c0f2059fd06082f4116034ee058029811602ea483f41e00e407003201820b004582000e206802f0162900c804581a00b00570280137fc1a00c6045813ac00ff077034011608003c814009c020ff07e822c0f2039014dc01fa0f004582000f207103701a00a1a00a904582200c2021fe07703801a008b0275f81fc0fd07c03c01c20d8068030014008b03881a00ae05002080bfc01c20d0064822c0f207103401640a0041016803a900fd07083201160790340143f41e00e106002bc15008b04001c40d8068028010407002de106802dc16008b03881be2c0f2059024c001c20c9050022c10c08403f01800ad9008403401600aa05002480d405a014002e8030414008b03c80e406f648afa0d0060828011602800c68030414009904580a3f41c20b804581e408003900cca02000f0070830415008b04001c40d004f01bcc022c082021ff07803b81c208b0388147fc1fa0f9077030411606102c815c09d2806002a011608003781a00a003801800bc0417107e82a011608003401840a00380186c035c1aa0c0054022c072018d806a82e01620af054022c0720188003f81f20f407803601700b705a822c10007803881a00c205902080c005f2806082a011606801c00c2c014009403f41f20e4064830016e0b0054022c10007f03401840b205001800b80412806082a011606801b80c00332805602a010007103601a009a03001780b40520240078016c00f0070032411608003f81c40d006102c00c0041c20d0056022c108071036fe83841a00c40458132e20f0070022c10007f03881a00c205802480c0040008b60458104072035bf03e41ee0d704582000c204f017da022c08203d01ce8032811c08604201840be04e024811ff41b00cd060822c0c14806a832018a08403401600a00490047782bc116071037dc01fa0f907803981c80e0067830011608003e01c40d005001e00bc0417007e83c01c80c806082c011608003881a006188c2f80ff07e03e41ae0b804c822c10007803601800797107e03e41e00e406402e015209904582000fc07803881a00ac04101f80d8040018,0x1d281c9d1c1f1be31b4b1ada1a9e1a6219f119a8193718c61897180c17d01794175816a6164216061588153f14c11478142f135612b2124e1190113a110b108d10030fad0f470efe0e9b0e030dd40d7e0d010c690beb0b880b180a2509ce08c1085d079e06f906a3065a05a8056c04fb04bf044203f9037b033f025901c1010d0000) else (if page < 32 then (0x2020f007083401800a904582200e206802800e4040019a0030015208b04001fc0fa0410180082c00f9078036419208b04001fc0e20680180083b01780b505682a4117d80a9045810407a02cb803c01780b5054822c10007103401340610007f83e41920b804581e008203901ac001fe0f906c03241600a904581e0082039f706c02e016e0a704c825011001880036015208b03c010407a039f107783b41b00b804581e2c00e0068032411608003f816009a020d0064822c0fe06102ffc83641920c0050822fb81c20d006002c015008b04001c40de06801c00835810c08403f81840bffa0f9078832415a0708003e41e40f107783a01a00af05682880e1f20e807083001700a804c822c11008604201f0072029b8830016a0a804582000d005001c00b0040005f906482b415009904582000f006802080e0042005b0038010006102e015c0aa0500105c41b00d0064822c11004d0120050010005b803c0116068030813408202df00430210102061020cc8254116015002f4822e6412e08b04302100ac036f10680304152099045cc022c06a015002ff83c41c208b0274a41fe0ee068022c0f205002080c005e0200060022800c005802a411607f03c81040700300106802c01160410140086820c805601b00d00580280124078030016802000b28054022c0d003801800bc05a0290044b015808b03e8134082030014803000b4006002a011608003e80d4060020e006b032010c08404001a00c2058028013c0920200047c8364116059c004001fc09e04902080f006002f0100030011d80b004581f408203d8003fc1dc0ea07203781820b705101fa000fc06082e01680b005602a014008b03601a007802d00600229012d06c03201700b7050026411606803081100720240060017601ae0b805b828013209400c4601f20c105c822c0c2049002d801f20f707002dc11608003081240410007203541820b8054028011607802080e40494c07883901600a804581f40c20490160016000c805802bc1160700274001fe0f806803201820a9050022c10007d03c81a009e04d02080e005e019aa03501a00c404581f40f204900c8016f80fc07003501a008b04001f40f203c016cb01e20ed06682b007803001680900190006b835419a0a00458182000de06a834014008b0307303381900c7043013c093a00c906082c013208bb4045806402a005f107083601920c104581f40ba054b0038011607d03c81340417807c034013208b04001f40d005801adc41f00e1054022c0fa07103401600a0019,0x1cda1c281baa1b121ac91a8019f5197718ec187c181817c2174416fb16b2160e15c5157c14f1144013a813041293120811a4115b111f110a10b4106b102f0ff30f4e0ec30e7a0dd50d570cd90c680bb70b880af10aa80a2a095e0892082f07cb074d06b5062a05d304e0046203d70359030202ab0255020c01d001600109008b0000) else (0x10007c83dc1ea0f207403981c20d806803281820b805802a81520a7052028814008c045821810807803001640a004d024811004c02500c803000b7107c83841b008b03401340880059604001f20c105a82c01580a004581340800300127c83841b009904581a009a005e106c026411604d0228017041160290128017041160710368134059f20e106c022c0d004d00c0016a414a08b01280170416008b03881b409be00b004581fc0dc068028013408802900a002000b4807f03e41e20e106c03401900c104c822c0e206c034014008802e9402d015008b03c81a0060029002cb015808b03e81340780300125c41fc0f907083601a00c80608264116071034014008802fe106c032417008b0340134030005e10608264116009ff06c0304116051026e0022c0d004d002c601f20e106c822c0820380040017fc1fa0e106c022c0f004101cca01b00d7057822c0f006802080e006c030010802000b7106c02e01520a6045811008203901b80b4018008002f782d81520a704580bfd81de0d705f02e015c0a804b022c06c02ffe077030016008b0175001e20d006002a411607f03c80c3f41e20e104581040634907e83c415008b03c8154092044020803000b0007e83e41d00e106a82e00f10007e82e011607802c8124033c20d005c02c015208b00c5241fa0b0045811006a014006002000b2807e82bc15008b0340104070008002fc82e411604101cfc830017208b04001f40d006102c812400bfe0fd07883bc1b00d704581e38010007f03081700a004f01800bc04000c0047c830017209904582000fa0680100016500a804581a008203701800b7b81ae0d0045813bf81e20ee070022c10c0840277f03c41dc0c004580ba000e206c034014009e0300178080018008b40458104072019e006402000d006102b814009e0490100023fc1e20be05802bc11602ee1068022c10007103601a00a004f01800bc04000c0047702f816008b0177c83a01c20d805c021810807e03c00dbc01800a904581fc0e206802800fc070020b803f81e00ee070034011608003f81c40d0030b803f41e00b5054822c10007103401340616007f83b819208b04001e40a004e0107e03c01800a904582000e206802800e0041fc0e0068022c0fe071037813ac010107f03c01c00d006483001700b704581e00e206802800bc04160070032411608003f81700a0020,0x1b09193918c8182317c0176a172e16e51682164615fd15591480140f13ab12ec127c124011f711bb114a10e710350f830f3a0eb00e670df60dad0d150cb10c4d0bf70b790afb0abf0a3509d2093b08be085a081e07bb077206e806ac062205cc051b04df046203d8034002b5023701ad014a00710000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2106 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (6659+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 6659 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 6659 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 6659 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 6659 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 6659 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 6659 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 6659 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 6659 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 6659 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 6659 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 6659 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 6659 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 6659 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 6659 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 6659 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 6659 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 6659 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 6659 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 6659 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 6659 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 6659 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 6659 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 6659 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 6659 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 6659 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 6659 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 6659 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 6659 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 6659 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 6659 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 6659 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 6659 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 58, refAt (2048+i.val) < 6659 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2106) : refAt (i) < 6659 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_16 : i < 1024
  · by_cases hp0_8 : i < 512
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
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases hp8_12 : i < 768
      · by_cases hp8_10 : i < 640
        · by_cases hp8_9 : i < 576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases hp10_11 : i < 704
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := seedPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases hp12_14 : i < 896
        · by_cases hp12_13 : i < 832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases hp14_15 : i < 960
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases hp16_24 : i < 1536
    · by_cases hp16_20 : i < 1280
      · by_cases hp16_18 : i < 1152
        · by_cases hp16_17 : i < 1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases hp18_19 : i < 1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases hp24_28 : i < 1792
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6659, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2106) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6659, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2106
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f03858010400560ebc8137c02340e8a074700be8048c0fc20fcb009781e5c0846074d034984194209e106d009581b140d86088d03ad80a340196069106a38171c0ee606cd02be809bc0d32028701f782d1c077a06af013e81a52050f0693006581a440e8e074506a381a7c0ece076903b581a3c0eda0bc105a9819b40e2e0acf076681194008e08270707841e204fb0b13011182d8c0c9607dc8137c02340e8a074700be8048c0fc20fcb009781e5c0846074d034984194209e106d009581b140d86088d03ad80a340196069106a38171c0ee606cd01378197c168e03ef035780ef407820cad034a409be0b8e0fcb02be81eac04fa069303a281d1c101e0773034f81d9c0ed2069103b581a3c0eda0bc105a9833cc08a60457024e81ef408c20ced03578209c0cd206830132832e41c1e0b7501f783a040d2a03c50358821dc05360a128046c1d140e8e017d009181f841f96012f03cb8108c0e9a069308328413c20da012b036281b0c111a075b01468032c101e069106a38171c0ee6076903a981d3c0ece026f029c8150c0a7e06af034c833f420ea0cb9034a839a406aa022501e2821dc196e08ad004681ba4050e00188146c1a4c0f2e074503a38203c0b8e0fcb03b481d4c0e9e076703488068c0aea0573040c840e40f6e07ab02a2814fc0d3206af05b6833f401760cb9034a839a406aa04d501e28208c0e320cb680d1c1a4c0e8a0747040783f2c0ed2075303a781d9c0d2203b501ce80e8c0d320cf300d1814e40a8a053f029781abc19720cfd034a80d54078a03e7065b81c2c0e320697080983f740d5501a3834d81a4c0e8a0747040781a441a8e0fcb02bd8115c0f5607bd02308228c104e027b05ba815bc1d060f7304268011c13c5017d88328413c0b8e0fcb00be8068c00060a45034c80e8c0ae501a38146805f4209e107105698199c0d22074703a2841941a8e05c703b981b341f9609170485828040d2603ad07db815d40d420aa100d6806a403460ec1081b8203c0d4e06af02ac826b4093e06b103528208c20c20ab9817083aba14030fcb038881c640d2a06ab060481e6c0d5e0527083a8296a051b017d0827841c415a60667034881d1c0e8a106506a38171c0ee606cd07e580a040ae60a0105228245c12220913055083edc0d26028d04e38030c20de06988550c2ae40d410a4583a381d14000a000304078282e0a8606988500c0a040d22074703a28351c209e05c703b981b341f96001507db81a84035201a3081b8203c0d4e06af02a28150c166a0699034d8000c01460a0b077e819fe01d603ee824fc1ca40d9a079b06b98127c17ae08150659400560d22074703a28351c209e06cd034980a34018600bb000a819be0d320913083740a360d26069103a381d141a8e104f036683b341be60911034c80014157d0281834881d1c0e8a0d47082781b34076a03a301d681a641be6069280bec413c20e20ad308328171c0ee606cd07e581a7c0ece0769034881dac0d1e076d05e082d4c0e8e074500be83d1405020f6907b280a341c1e01ab014381f840d5e06a7040781e5c1f6e0ce9058383e4420ea0acf0390838a405060ecd00b2819fa050706b103498171c1f960747034881c440e2e070b038c81a540d2e06ab06818149c137a050302878296c0d3608a3016b83af4192e02c880bec413c20e20ad30333841b40d22074703a2841941a8e07730366805f412720283037480a240d320b47038d840f40d550289805f829120507074503a3805f41272104f083882b4c0cce106d0348841941a8e05c703b981b341f96028303cd81fec05120d03060482b640d2a080b005f8000c0cde090705504202e0f3605c703b983f2c0d16074703a281d9c0d22069901d1814ec168e03bf02be8366c0f4a080f041482e2c0d0b07bf01be419be0d22074703a28351c209e06cd005f8000c1796091107a581d341d99028983cd81dcc0d9a074703a281cb420c2068503378202c1ae60b4704078251c0d320009048540a0e209e074703a28208c0e5a10610121821cc048e0283014480c0405fe093705a383a0c0d3206a50001808d418e60a01034b42b4e0e8e074503b181bc40f0e077f03bc8208c0d2a08250396808740ceb0e890123405f620e2104f03a381d1402fa06f103c38194e19aa082280bec199c0d22074703a2841941a8e104f02e381dcc0d9a0fcb033a8001400060007040781a640a8603a302be8194c1d6a069505898088c1f6e06a103948050c02fa020100a88014c0dd206d9038981c240e2a069703558340c161a0a6707cd81e6c0a1e06b10569841d40d4e0887068b83e421f6f07970792c1d340ff50653882781a640746069300658194c0e2e071101f780ef40d29065383498413c0d3203a3036681dac1e4a005f083783edc077a03fb01be8194c070f0387083ec1efc1a7d106f81d180fbc077a106e833ac199c20da069103a381d1420ca0d4708278171c0ee606cd048b8244412160907033a81f840f2e07fb03a681a4c01960019037483c920ceb0fcb03948050c0f2e0675083a819fe02ba081501128149c0d550667883681a440e8e074508328351c209e05c703b981b341f9606c1083481a4c0f0603ad0831827b40eba074d035081ca40cce0f4500a18053403121079083d81abc20ea0887033f8276c1bbe080e883dc40cc168e0698883cc1c0c018e00188333c413c20d2069307e580eb420c609ed03a681a840e520783036081a440e8e074508328351c0d9a107300a18199c12720e25083bc40cc0d3106678827841a40d260fcb01d68418c13da074d035081ca40d22074703a2841941a8e107300a180624029a05c702b981d740f06034b0360841b40ee606cd0699841d4110e099904ed81c140cce0eb30695c34ac0fc5099983a381d141332080e8443c1a840e52014300b38214c102a0225044381aaa20eb0a9b00e08132220e71069034980eb40b8e0fcb02ba815cc0f6e0783083180d2c0f5a09ed03a681a840e520745049981d740ee606cd03a981d3c0e8e07550348806b420e5) (ReplayFast.packedGroup 3 0x50f08b70111803a41a860047060b82d8c126e07e10323816d4160e08270707825c204fb002b035681a4c0196074703a281a441a9a06cd03a981d3c14fa07110631837cc101e012f0137c127408a5017d835681a4c0d1a00cb03a381d140d220d4d03b980234116e0047004783614127205c10432841e413a9008d83a981d3c04fa06948015c413c1f96075303a781d1c0e8a07670348841941a8e106d00be8048c0256012f036281b0c0fc2080f044681e5c0846075b03a681a4c051a00cb0046809bc073a03a3034d81a6419e60453024e81abc04ca0cb9034a800ac04fb0355073f80d4200570699013281a4c0ed2074703a281d9c0d2203c501f3821dc196e))
def a0 : List (Nat × Nat) := [(10,0x4001f20f505802a014008b034016409a0440180090032005), (21,0x3e41c20d804581a009a005), (70,0x1780b405802a011602c), (190,0x7c03841820bc05a02c015009804581a006a014), (209,0x4001f20d8068031c1880c105c82c015009804581e00d00540120064028005), (311,0x7e83d01c20d806a8310128054), (318,0x3f41e80e106c02c01500a404a022c0d004d01a8064028005), (320,0xf905c822c0d004d02200c0032005), (321,0x3f81f20e106803041600a804582000ec05e02e0134088031), (323,0x1648afa0f8070830416a0a8050026010c08403e81e40d004d01c00dc06a03001680a404801900a0030010005), (324,0x4c02100f205802200d404802000c8030010005), (451,0xf705f82e8166032), (809,0x170078021810807d03c81a009a030), (823,0x10007c83041600a0045821009a04402000d006002400a0030010005), (826,0x5c01e00e1068022c0e206c034014006002f), (831,0x10006082e01600a003e810007a035), (834,0x7b83d01e60bc05c02d4128034), (1029,0x1fa0f907883bc1da0e106c030416009804581e4068019), (1091,0x3e41c20cc06402c015208b03e81a00b80580268110018008), (1228,0x15406a022c0e805c02c0134032005), (1280,0x5302000e106c02c014008b0268110062029), (1285,0xf907a8354116034), (1314,0x1f20f5045806402a005), (1360,0xa4032011606802c0134088008), (1372,0xb803c00fe07d03881b00d004f), (1385,0x5c01c20c1058822c0d004d), (1685,0x10007c83a01b00c1058029c14008604201e0080036), (1938,0x1a00c905802a414008b), (2011,0x1c20c905802a414008b), (2103,0x9604001f20c105a82c014008b0268100060024), (2105,0x7c83841b00c104581e00b204d0220094032005), (2106,0x8003841b00d005001f40ba04d), (2107,0x2920fd05a02c011604400a0030010005), (2108,0x8c02600f20580208064028008), (2109,0x14907e83e41820b0050022c08804000a0030010005), (2110,0xf705d02d8166032)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f036081b0c0d72002b03568413c0ee60fcb034f81d9c0ed2069103b581a3c0eda0bc105a981ca41e8a03eb03c3817340ff6009904f38059c029e015106af809b411f209e105a68280415ea0ecd057580ecc0d3203ef06d980f0420b10099882781dcc0c8e03eb02e6841d40f0e0729004781b040d8606b9001581ab40d9a0fcb03a381d141c7e0fb7034681a4c000a000300658203c0d3204310293808940132015d03388276a013306ad034681a4c01960f4503a381d1402c602a100b28225c15ea003d002081ba40e22001b034a80264137607e28218c1ca40ce60d6281f5c00ac0d5a0f4503948191c011e06c3035c8413c0ee6074703a28208c0c96025d012c8095c13ce014b009f810c407d60f810329c1e0c1f6d03eb882781a7c0ece0769034881dac0d1e076d05e082d4c11f2105501f5838fa08630729036683f2c0d3e076703b481a440ed6068f03b682f0416a61075040a819c4099209db021883e5c0852074b047c4192e005606ad03a381d14104602f3010b83d140e520647004781b0c0d72104f03b982b4c06da0b3903fd81c641e8e0b4f034981a6c0d1a0fb706fc809b40b6a09368323c023c005606ad082781d1c0e8a06f303b181e6c0f2e078d041181a840d4a106107a28279c04ae064701b680bcc0e32070f059c81a4c0d2e023701178389c066e1013073b824da0c8f008f001581ab40f2e06a107a281bcc13ce025700b38413c0ec6074703a281e6c1046106103c681a940eba06c303b981b34127205c104a3805ec0586069901df813ac000a000704078152408a60cd302c7413ae0d3e076703b481a440ed6068f03b682f0416a608f907e681f7a0587000305ed405ee0e8e0745041180b9c045e0f548047c00ac0d5a104f03b981b341f96076903a381d140ece0691004781e0c1f6e06a1066b8048c1e8a0aa1014f8245c20d2106300bd81d740f36034506008208c073e068d034c827e42066093880bdc413c0d9a076703a381d140ed2069103b98023c0f060fb703508335c0246002b035683d141542091708348095c029a0729079d81a3420f202c3020b81abc02f6069901cf80fbc0ffe092f02e681ac41046095d06fc8127e16be07e2820bc1d9c0e8e074503b481a440ee6078307db81a8419ae07e9081980b3e073e06988161c1d9c0e8e074503b481a44209e0773004781e0c1f6e06a1066b8048c005606ad07a282a840d9a02c3049c80efc20ed02c3882781b340ece074703a281da40d220773004781e0c1f6e06a1066b8048c005606ad07a282a84122e1069079d81a3404ae072900bd81a64077a06950111809b4125e05cd04c18208a04db076703a381d140ed2069103508335c0246002b035683d141542020100c481ca4209e07730366841d410a6026d06d0810c409360f968136c0bd404da09db04cc405ee209e06cd03b381d1c0e8a0769034881dcc011e078307db81a8419ae0123001581ab41e8a0aa1048b841a41e76068d083180a7c0e520fcb0012827e4118a06950355824bc1736107506c6813ac10a5008f882781d1c0e8a069103498353420d2008f03b181d6c15a60bb307e981f82011f104f0349841a40e8e0745034883534005606ad03668023c20d60cdf071f8245c1541008f882781a4c20d2002b035681dcc1f96074703a281a34019604170091804ac0fc207970230805ec011e0ecd038881c2c0e320695034b81aac0a4e03c301de80f14116a04eb035781a64059e06b107c38099405860465816f80aea011f068d006581d1c0e8a069106a68011c00be008f01b5831b40d5e0b05016780ef40d2a036983888234a059f0877034c405f60e8e0745034881a4c1a9a0b63034a405ee005606ad034981a340196046103a281d1c082e012303f081e5c0256080f0143804bc0d220d4d082781dcc0d3e076703b481dac0d1e076d05e082d4c02fa03ef01fd81c5c0e060d3507668047c059e0047014b805ec049a036b083c831b409960e0f035781a9c199e036d067482c1c15ee041302568046c0e4206b107d682644044a069701e980da208c30693082781d1c0e8a05cd02da8208c0d62072d038c8418410e6045f812683b32082f104f0349841a40e8e07450348835340d9a0911022f83b340b9a0367838c8208a050f0fcb03a381d140246012f044681f8202fb017d034c800ac0d5a069303468032c209e077303a381d14050e093902e08117c0256080f024e80d9c02460a8481b3c1d140e8e080f02a481a4c0d1a00cb0348835340ea6074f03fd83404082e0c6d01b58114c008e0367076681c4414f9045f882781a4c20d2074703a281a441a9a07730366824441216036f850083b32050f104f00be81a64072e002b035681a4c0d1a00cb083481d1c0e8a069106a681b34050e0711011183b34059e0047014b805ec049a0911060b804bc06d6036d02e680da206db074703a28194a06d3074503a381f840f2e069b034981ab41f96069101b48340c0e5a02f30124825f41d1206a707b08339411450369834d81a4c0e8e069103d38228c06d1036b834681c141ed2001881b4c1e9c0e8a074703f081e5c0d36077307e58132c1a4a06a503908316c1c520b6b06bf82c1c0d2e0ebd03588143c192e0b1c8143c413c02fa069901cb81a6c0d26002b035681dcc1f96075303a881d3c0e8e0745034881a5406aa036901b380a1c0db206ed038b81c2c0e3206970355832f40b9a079b06d381ac414060a6703fd8307c05be0d3d013981a941a020c5b03f883f9c0537098b026540a1e005606ad034981a340196104f083481d1c0e8a069106a681dcc0d9a0ecd00238093412220c170095804bc0fc2080f03cb8115c050e05cd032940a1e0d3e076703b481a440ed6068f03b682f0416a6028d07b48383c050d028d834683acc12b60705000680a1e0996027d822f81a9a02fb068d00158413c0ea6074f00be80dbc06d6036d01cb81a6c04fa06af071581ab40d26068d00658413c20d2074703a281a441a9a0773036681a7c0ece076903b581a3c0eda0bc105a981c44050d) (ReplayFast.packedGroup 3 0x1edc05941d9a0711038c81c5c0e16069503558340c14060697050c826ec0a1e03db035881a6c05be0c41013983da41386098b04424197e0d9a104f004781b0c0132074503a381f8402c60005040781dcc0c8e1075021883edc005606ad03498032c06de0fcb050080db41d9a0d5f014b807e40c9607210828833a40d620827016f8259a0c97107500ae8276c09360f69017a8368206df0693004781b0c209e0773012c8093406dd043183a281d1c0fc20fcb03ad81e1c15a607ed041180fae04b2026d83968205202c7104f034f81d9c0ed2069103b581a3c0eda0bc105a9823e420aa0e3f01d580ecc0de2045f0569402660c8e))
def a1 : List (Nat × Nat) := [(71,0x3841b008b0340134028005), (76,0x70836011607d0340134092005), (177,0x70836019208b0340134030005), (189,0x17007e83c011607f03c81a00a004f), (190,0xac054022c0d806801e00e004800c), (310,0xa603300fa07102e013408800c), (318,0xdf069831c116056), (323,0x1b00c6045813408a005), (326,0x4602000e106c034c1a00c7050026011605801c00dc028008), (333,0x8003841b00d005001fc0c005f), (353,0xfd07c01f80f205802480d402a005), (359,0xc105c82a4116034), (435,0xf00430210062029), (436,0x9602b00fa04d01e00b4052024), (437,0x8c026011607903080e0028008), (438,0xb803c011607d03c81a009a030), (439,0x5c42000e106c02c015008b0340134070005), (493,0xbf05e029a10007c03a01c20d806082d41600a8050022c0fa07903400e0052005), (501,0xb883300fa07102e013408800c), (523,0xa483f41c20c105e02a41160440200050018005), (536,0xe106c03541820b104581f40d005c026812008800c), (559,0xb8830415008b03400e0060005), (560,0x10107082c015008b0340134070005), (562,0x17c07e01fc0fa07903a01b00b803c), (591,0x6082c015208b043021006c02e), (629,0xd806082d414008b044006002a005), (803,0x3841b00d104581a009a005), (805,0x1600a604001c20d806a834014008b03e81e40d8050026811003200c), (809,0x1c20c906082a414008b), (815,0x14c08003841b008b03e81a009a005)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd7034983cec0fc2078301d581e6419220347041180c1c05fe03050175824d407e206ad049b812640aea055706d440c6604ae014f001581aa40e56104f036683f2c0d16074703a280c640d261069048b8048c025e008f03f0824b40846079903b18208c20c2071907668010c192208730089800bc060e093705d381f8a06330257082781dbc005606a9039581b341f96068b03a381d140f06074903fd80304122e012300978023c0fc2088d051881e2c104606a5083080c640e3202470648821cc046a030701828392c126d031983a381d140f06076f03a481fec0f1606a5062d8208c07560257035483f2c0d160347049a81ebc16d60319037481c140e0e0c910439820fc060e09370720833e20633074703a28208c04ae0201035483694126e0da900e581c3c169501cb83a381d14104606970809808dc16720247053080c1c161900c183a483f2c20d201ca8047c1d1c0e8a0123009582f8c0fc1002b882781b341f96074703a2800ac011e00c10248811ec20a6049703508209c0e52012307ae8245c20d2069305a78072e20c60c008060c023c0056104f036683f2c0e8e0745034881a341a8e00c1035081ca4024601b5055080b54029a0257048b82b4c20d2069308318072c101e048502388116c0d5a0827083c805ec0d5e01b303f182d7c07320b3d051d81ac40eba02df016781734151d02cf835881dcc1f96074703a280fc414ea03d706964072e011e06cd034881d1c0e8a068d06a3803040d4201230015806d4154209170827841a40d261063012b82b4c0312077307e581a2c0ece076b01678171c090a047901d6820a4104e034b049a80c64068606af00e5826e41c020887034c8151c0af2037b03df81eb407120d3f067c819440cae036f8586815ba0687069103a381d140d1a0d47048b841a40d2603ad02e38418c029a077307e5840cc02f60699049f82bbc0fc5031980c4805340d22074703a281a341a8e06cd083c8377c20f609388167c413c011e06cd034881d1c0e8a068d06a3803040d4201230015806d415420917083481a4c04ae0ad3014f80624029a06ad083c805ec0d5e0ddf02388209c12e60937059e81a6c036700b104b7405ee0e8a0917083481a4c20660f63020b40306011e002b082781dcc0e8e074502498123c090606ad0407804ac0ca600b3834881d1c0e8a068d06a38413c0d9a069308348032c12220907000c81ba41d99008f801581d1c0e8a008f0241812440181008f8015802cc0d320163035681b040d8606b9082781dcc0d9a0fcb034f81d9c0ed2069103b581a3c0eda0bc105a981d1c0e8a06a10394806cc011e0aa1014f8059c029e02570569805ec11f2047b02438209c101e01cb04b9824dc0b6a02cf03cd8357c1f8e0b4d057a82bc4174e0db301e081a6c1e7e017c8167c1d1c0e8a082301b683604102a0719071c810b41e75017b882781ae40d86002b03508058c0d5a01b305508095c15a60151014f80534011e00b3034c81b040e8e074500028203c090e04710413805ec1046036d017981ba40e32070f06938127c0d25017b835681dcc0e8e07450348817340f3607fb068080e7c02f603ef05018343c07820869034a8225c11a60f3f03848127a02f7074703a281dcc0f3607fb0680817340d4206ad006380bdc127e088103f1824dc16be0f9907e14023e005606a100b181ab403660729005981a64000e06c1035c8413c0ee606cd03a381d140d22093902e083d2c053e014f00a88095c15a6008f03cd80b5c0ff6017b018d800141a02080f01cf82cbc08e2054901fd82304018e0827034a821a408b6103d02c780a4409ca010f80878014a02f707fb034f81d9c0ed2069103b581a3c0eda0bc105a9823e413c20b4d057a82eda0167069f03b381da40d22076b034781db417820b5303a381d1400060009054c823e2011f06a10394800ac02c606ad07a580544209e074703a28208c011e03bf01e181a640d2a071506374023e0e8e0745041181a840e52002b00b181ab41e96025700a78413c0b8201b303b98023c0ec6078d083081a9419ba017b04ab81fa407e60937016181a6c07b20699005982094073e070f07664058e0e8e07450242812540183080f004cc00140d19008f83a381d14104606a10394800ac209e077307a58095c15a607fb0830833740fd20319034683404000602ce8015c413c0ee606cd03a381d14005606ad004781ae40d860647004c824e41eca0163035082a840e52016700a78095c15a607fb016b803041046106104a381fac04860b39045081c640e1e0e4f03f481a4c06860e268060c413c0ee6002b03568023c0c8e074503a380264127206b9036183d9402c60aa100a78095c15a602d7000381fec0d4206cd034f81d9c0ed2069103b581a3c0eda0bc105a98030400120005034c823e413c2103b05db40b5e0ff606b9034f81d9c0ed2069103b581a3c0eda0bc105a980efc07860699034a8000c11f209e1058b82d320183074503a3824e40b820773040781274099e0863035683d9415420257056983f2c0eda076b006082b641422058f029581a1c0f6a07b900f6c16640afd00c183a281d1c101e049d035683d9415420257056980a7c0d42072902708136c09ca0b690429807b408a6054b02a480a3c0d320de7006081fa2000f0fcd000381a3202c7104f03a281d1c0132093902e08191c011e06c1001581ab40ee606b703b681dac02c6000500018001c101e0c6d034c812740e5603bf02a48133c08a6045902c781644106e040303d981f0403d60fb703498032c06de02a10271833fc06f209a306cc834fc1406065b02cd815fa0543074703a28208c1c1602ff044c407ae0f0e077f040d40266011e06c3001581ab4209e06cd03a381d14013207e100b180014101e02a102e6816d41046072d016b81e0c15a603ed021883e0403d60b76816bc413c0ee60fb703498032c08c102a1804781d140e8e009903f08058c0006069900028203c0c8e06c3001581ab4209e0773036683f2c20ea043107db81a4c0196065f016b80a8407b5) (ReplayFast.packedGroup 2 0x76f03c181fec07560eb104ac80de20713074903b781e0c0ff603ab038a81c3c0e360695034b81ffc1d6203c301bcc3df40d59034381d581e0c0e8e0745041181dbc0686070f034b80f640395034383a381d14104602470121808d4060e0305072540c66209e076f001581aa40e560fcb034581da40e8e074503b381a4404ae0319036381b941a9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x92505118351c1a9a06a701a3824d4191600f504a7403c6071203ab03b781aa40e8e074501bc81c1c060a083d049c816a418a603c3007880f6e1362069481bcc0f640e92) (ReplayFast.packedGroup 0 0xde6104a06d30128809840d520fcb034881c1c060a))))
def a2 : List (Nat × Nat) := [(3,0x4a822c02a005), (21,0xe104581a009a005), (71,0x1b2099045813408a005), (76,0x98045815402a005), (89,0x15009804581e40d00580268110028005), (96,0x1820a904c822c04a005), (120,0x17c0b004b02500ff07003241820af0548264116071034016009a024), (135,0x2580c105602040d804101800b404800c), (177,0x1f20e106c822c02a005), (189,0xa483f41c20c1058022c08804000a0030010005), (217,0x8c02600f205802b80dc032014), (229,0x5c01fe0f006082f81700b0050022c0d8068030814009e02e), (245,0x1da0ea07203301820b1), (246,0x7d83c81de0ea06f836817407a), (336,0x5c01fa0f0076822c0f20680308140052006), (359,0xbf04001fc0e106e03401820b805b82c011608003c815c08002f), (363,0x9403f41a00c105e82c014008b03c81a002a005), (396,0xa4826411606802c0134028005), (417,0xb803fc1e00c1054826411606c03401840a004f), (439,0x8003dc1e40e606b03041700b605782800ec040), (444,0xb883801920b805802b81520a004c822c11008604201c40b0050027810406000c), (452,0xbe05802500ff064830415209904581c40d0031), (493,0x9602b011607102680f0060024)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x823082f811ec05d60123013083fa40fc1020787e58365c0d2a06a903a381d140d220e15027182db40d5e05610171815d40af2083d022e8151c040e0be70407401060d26069103a381d141a8e069701e983af4067a0043002081c640e2e00bb035581a640b8a089480d1c413c0d261069018c800ac0d52068d038280054012a069103a381d141a8e06cd07e583acc008e014d00fb8241c1e4209af01ee804ac0e320711034b8203c0d5606950244817140f320fdf07f4838d405ea06ae804ac1a440e8e074503468351c076a039d01d180eb40032069b034c81a4c008e0bcf0834826bc134a00410046827ec07ce0ebc800ac00ac0d520319034681c140d22074703a28351c209e06cd07b4806c4035a01a703f0813440eba075b03a681a4c20d2001501da80e740746069b034c8068c1222091505738269400820095034a80234078a008880d1c413c07760693083480c640d1a012f00d180a1a002b074503a3800ac0d5203190346806b40fc204d103a681a4c0eba0fe703ad8069c101e01a10353806c41ed2104f07e581a44002a012f014382ac408220413020b81714154e0a0d02b9820640d36053902a2814fc0d3200ad035782db419720695026a839a2082f06a5001581aa40e0a072b03a381d141046049d0175808bc082d0015882781d140e8e002b035480c640d1a01ad03f0813440e9a0693083481d6c0eba075903488351c0d9a091904888005410460719023d40056209e0693083481d140e8e002b03548069c101e01ad03f0806840d4e01b107b481a441a8e0fcb02e282a9c0ae60819000a835640e320e348268c413c1f9604d1083481a4c0f0603ad083180d1209a3002b035480c640d1a070500d8806b4034206a7023883f2c0e8a074703f08219c0d4a01a70407821441ed2069106a381cac209e06cd048c824341216049d02e28322413d2079905068100c084a0b6d062d82b6c0d2e0d9106ab813f40d2a04d105798266c093f01c1035741276005606a9038281a440e8e074506a381cac209e0823017583a74045e1061059c411c6005606a907e581d140e8e07e1043381a9403b2072b0827804bc050e0df704f48316c0ec60823083080bac045e0b39020bc096c04c2015980bc8056403e50319801581aa4209e06cd07e581d1c0e8a069103b780c6419be06ad07d88105c104600c1023883cec1a9a0719022d81ac408f60bb3048c81f84125a0c22822dc337c0d5a03b107e581d1c0e8a0a25022d8209c033e092c823dc1d1c0e8a0823039580bac10e60c2f0833411c6209e00c103a381d14082e0823018c8337c0d5a03b107d8800ac0d52072b07e581da40ece069103ae81d8c20c2045b035880bac08f60471037181b9419ae087303f08317c04c21001065a806ec090709390407811fe0b7a094a8060c41a401820692823dc00ac0d52074703a28208c05d6104f03b1841840e560fcb009180a1c0fc20c5f03c581a94045e0c5b059c8096c04c2017900ba805640dae10008238c413c005606a9018c81d7408b606b103a381d14082e082303b18418419be06ad01d881dbc0e5606cd048c8242c10e604310230c1c640d25045b866f81ab407620fb107e581d1c0e8a05af0512815d4104e055b00d083a120863074703a28208c0ec6106103ae81cac0ea202eb061782ce411420695011782704104206af05ec810b603820814820bc413c06320cdf035680ec41f62002b035481cac0d9a0fcb03b481d4c0e8e074503b381d540d22078702e2815d40ae607b701c481a8419ae012300cf806940d4e080f0553820bc0ace055f04a58150c0a7e069b035881abc1c2e069905b680b8c0382041703c781e540d4a0bd100ec81a5409aa0ce30734826cc104a00c1048282622082f0319066f81ab4209e03b107d883f2c0b8a057303a281d1c005606a901c481a84034a080f02a181a64129606af00cf81a9c154e069b029f815140246076703b481a4419ae078703b781b34169a0e110834802841972090b07ce40e260f0e079907c540c66209e076f018c80f740e960c93018c80f74209e076f001581aa40e5606cd03a381d1410460389035880bac082e0693079d81e0c0182078b083081a94045e01d9059c82b8c04b6026100bb83694107606e300ac82462082f002b035481d1c0e8a082301c481ac405d6031901ee81d2c0e56104f036683f2c0d220d4d083481c6407e6026105d9824641e3a0c5f036b8023c0e8a06cd048c800ac0d5202eb03958413c0e8e0fd303b181e2c050e106103528316c190503f3835481d1c0e8a0823035880bac0d160c91012280fb60f9e100481c4c1d1c0e8a0823018c80f740e96002b03548413c1f960389034981c6407e603ed035680ec40b5e057505128156c104e069b074282134008e0f2081f6c1d1c0e8a0823034981c64005606a903958413c1f96068b017f80fb40246012f021183244058e0261012683d9c1ef903ed83a381d1410460693038c8413c20d2069106a681b3412320911066a80fb41d9903f3882781a4c20d2074703a281a441a9a002b035481b34011e0499024582444121206ad040783b341a2a03ed87ab824e20713074703a28208c063203dd03a58413c0ede002b035481cac0f06038903fd841840932047f024581e2c0d5a0827040781a9405fe01d100dd82c64068503dd801581aa40e56076903a381d140ece069103508335c14910389882781d1c0e8a082303c1841840e92076f03fd803040756002b035481cac0d9a078b035280d0c058e026101268093c071200f101bc81ffc07ba0307017f80be40d5a09390837831bc0d3103dd882780eac0f06076f0366800ac0d52072b03a381d141046106103a481fec0f1606a501a180b1c04c2024d01c480304049e00f101bc81ffc104a023507e580f740dc60705048c804ac050e080f062d82b0c15ca069900e8831bc0d4e0f7d072c81ab207bb074503a3820940da60251013081e0c0d52072b07e581a44124a083d06a6824e4068e093504ac80f74129d037983a481fec0f1606a503a281d1c06f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x69503a381d14034607e3082781a4c20d20319001581aa40d1a0705000a802540082070b010380f9e0b8a05bd02e5811ec0d5e033d8130820f2040f0695034980c640d1a104f001581aa40e0a0015004a841a40e8e074500d181f8c0082070b04e381a640ea6074f01de80d54065e0e3907668030c0196069106a381cac1f960957053a81d84040e) (ReplayFast.packedGroup 1 0x209c413c20d20319001581aa40d1a0705004a81a440e8e074506a381b341f96004700fc8053c1222001901ee804ac019600bb040781a64103205bd02e58394a040f))))
def a3 : List (Nat × Nat) := [(10,0x7c822c0fe06802c8134028005), (32,0x12807c83041700b705802b415008b03400b8048019), (74,0x1f20c105c826011606802c0080028005), (96,0xc104c822c04a005), (172,0x2c014e070033810006e03081780a004f026811808a020), (209,0x1f20b0054022c0fe06802680dc028005), (259,0x4a01f20b0054022c0fe06802680b0028005), (396,0x13208b0340134028005), (414,0xb8838010007d030816009a020), (444,0xb883801920b805802b81520a004c822c0e2058028010406000c), (452,0xf1064830413208b), (494,0x52019008b034016009a005), (499,0x8083e41c00c104581fc0d006102c0134060020), (502,0xb803f81e00e0068022c10007f03881bc0d0030), (505,0x2e00fe07803801920c104581a00a0030), (521,0x12907c822c0d005802680a4028005), (534,0x14c06601f40e2061028013408800c), (536,0xb805301f20f006883041700a9050022c0fe068030813408800c), (557,0x1fe0c104c822c0c2059), (560,0x54022c0e2031), (568,0x7c83601ae08b04401fc0d004d0240114040005), (573,0x170078030411607f034018409a030), (575,0x7e83e41d00d506082e0132078), (577,0x1f20e806082e013208604201f00f0054), (590,0x170078022c0fe0680278134032005), (591,0xfc04581840ba04d)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74703a281aac0f3209cd045a81a941712082482bfc1d1c0e8a0015049b804b4209e002b035480c640d1a026b02098081c0e0a066702da819440f06069106a381cac0d9a0fcb006580064008e01f701258241c123a004500f7824cc02b60f7305b3801c410420d6f02bf4199e0e8e074502d7816a40b6606ad03578208c1f0a065f838c8196e04c207cc8328c413c005606a9018c81a340e8e0745000a824dc025a026b020981c140d26065102d7816cc0d5a0823032bc032c0e3206468328c1a4c025a104f001581aa40632068d03a381d14002a093701358104c040e070502da8191c019600ad0061802ec0d5a07e3034c8139418ae0e528323c1a440e8e074503468351c003200470766416d61f960719038581aac0d2e042783cc822d20827069103a381d141a8e0fcb03a981d3c1ed201b100d0806b4034e023d035681a9c0fc2080f0349816bc0ab2087b0427820d40af606af006681a640a8a053f00e08326c19fa069503bf80d5406a603c50112822b204d7074703a280054126e0691018c81a341a8e002b03548413c1f9605b7013583da4036201a100d68069c047a06ad035381f84101e069302ac821ec141a084f041a815ec0d5e00cd034c815140a7e0c9b017c81a540d56077f03cc8355204d7104f03a381d14002a093702db804b4005606a9018c81a340e0a069106a381cac0d9a0fcb01038044c0d26026b035581e1c0f3209cd0213822d40d4a0759041282d9c00320eb3006181f8c07aa00cd01f8409ae209e002b035480c640e8e0745000a824dc025a0207008981a4c0d1a0719017c80bfc060a093903568104c1e4209c703f18315c0d31011382db81a340e0a069103a381d141a8e06cd07e581e0c0e9a026b00898109c05f202ff0182824e40d5a084f0413816d4120e012b0552416d60d22074703a281a341a8e0eb304e5816660b3207e28213c16dc0e5606cd07e581d1c0e8a06ab03cc827340a5208b50352813fc104a06d3021381c2c124d026b83a681e0c0d1a0705034881d1c0e8a0d47036680eb4073e06ad034c80bd405fe0289049c81aac0f320c2502134044e0e9a078302db81a440e8e074503468351c0d9a0fcb01a3824d40226090700958203c04d6059b017c80bfc12720aa303564166e1f960747034881aac0f320bd30294409ae0e9a05b703a381d140672042703b081e641f9e09f68089c1e0c0b6e068d038281a440e8e074506a383f2c00320eb3008981f8c0b3606ad02ad8230c0aea0b2d024481a64101e026b05ee4166e022605b703a381d1405ea00bf049c81666168606988213c3f2c0e8e07450091804ac025e0df702138108c101e0827024482dd40d5a02ff02bfc27340d55012d83a381d14002a0937001581aa40632068d038281a441a8e104f07e5841a40d261063011e804b40b6e04d104f681d640e9a03dd00a6800641d66011302b7c27dc0fc504d1883481a4c20c6078303a981d3c0e8e074501d680e7c0d5a0699017a8009414f1023d87e581d1c0e8a0f6900d0806b40d5a06a703f0816bc032f03ad0427404b6209e106903498418c0f06074703a280054126e002b035480c640d1a070503488351c1f96075303a7802cc07ba074d01a280e7c075e0699000c8009403ee0a7d0729402ce20d20693083181e0c0d8a06a9034681c140d22074703a28351c0d9a0fcb00a68080400320eb3041e80ebc0fc6093904f6840cc0eb20b45034c40056005606a9018c81a340e0a069103a381d141a8e072b082783f2c03460015035683da405d2012d0362841a40166106300cb81a8407ba0df900a6808040fc60019083c83e1403de0399051d802fc127201bb01a581d640d32095901df8283c101d0197835480ba41ed2068d038281a440e8e074506a383f2c07ce074d00fb80d1401a200188096c00ac0d52031903468068c002a06ad017483da40e0a069103a381d141a8e072b082781b341f96069f010380f9c03ee02a500fd8082404c2090f000c800741d6610790091804ac025a00d10065802fc0fc6080f034981a6416be074d06fa80d1c068a08b9034a824d40672032b03848248408f606f7036981e641ca2082107f3837dc0ff20b7102078209c11d6027104778065c12d20743011e816cc167e0b4304da81aba047b0271036981a540e1201fb016d81aa405d2076d07a882d74047a073b061f824ac11ea0067035a8015c0e7e0bf481f3c1aa40e8e074507f482abc153901a3801581aa40e0a069103a381d141a8e072b082781b340de2078703c181dfc0ef20823023d81a4c0d2a0825017580874049a0925083483c7a002b104f018c800ac0d52068d038280054012a069103a381d141a8e06cd07e58068c09a203e703628418c13da075903a680f74029a0201075981f8c086206af0238c0b8c1079043180a681a440e8e074503468351c1f9605bd083d840cc20f20aef034c40f9e09a201a3082780c64005606a9034681c14002a0095034881d1c0e8a0d4707e58081c0e9a03e701a3810c40246012b00978203c0912028702388108c0f5e0bed0413413460346104f018c800ac0d52068d038280054012a069103a381d141a8e0fcb08348081c0e9a03e702188048c0256012f04078122413d20423041181e2c0e320e608218c0054040e104f018c800ac0d52068d0382802540d22074703a28351c0d9a091904878242c1fd2076103cc810c207cf072b036683f2c0e8e0745017180bac05d20939035582c941fbe0d0b051a81a5404520feb02448203c025601bb05ce4081e0d22074703a280c640d1a0d47036681a8407ba0123048b4068e209e0319001581aa40d1a0705000a802541f96074703a281a440d26106900d181f8c0826020704d281c440d320ecd00658030c07ce0d9702728134405c602eb049c81aac0a760a0702bc8149c0a1f056105c541396209e0319001581aa40d1a0705004a81a440e8e074506a381b341f960201048780f74025604d5840c8203a09a306a9039583f2c0e8e0745041e807c4127201d3029d8105e166606a681f3c0f9c0d51) (ReplayFast.packedGroup 2 0x12d0827800ac0d520319034681d1c0e8a0015049b809ac08260207038281cac1f96066702bf81ab4075a04e5041e807bc127201bb0552419b60e8e0745041081d440eaa079906e9413960e8e07450827800ac0d520319034681c14002a093701358199c0ca2057f035680eb41f96012d02098081c109e082700fb81394139606988334c1aa41f96))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd4707e580eb40a72048901a3815f4126a055b02ab815640b36069b067c8209c1d660a2300eb8092c104210090336814741ea9067187e581ab40aff03ad0551413960ca2) (ReplayFast.packedGroup 0 0x559833683ae41045051d82d4819c40d52068d0382807c40e9a0783034881d1c0e8a))))
def a4 : List (Nat × Nat) := [(10,0x11607f0340134028005), (89,0xa483fc1c00c104c022c1000580268094028005), (137,0xff064830415209804582040c20580268090028005), (150,0x1160680268094028005), (203,0x10007f83e41d00d70648304152078), (209,0x2c411607f0340134032005), (259,0x64022c0d00580268090028005), (286,0x3fc1820a904581840b2019), (309,0x1160810340134028005), (499,0x160070032411608003f816009a020), (521,0x3fc18208b04001a00c20590268090032014), (523,0x10007c83d01d00b705a822c0f0056), (531,0x4001fe0f1074032415e070), (536,0x14907e83e41820b805b82c01520a405002601160580220050018005), (568,0xb003800fe07d030816009a020), (616,0x30417208b040818404a005), (618,0x2000f907403241700b504302100f0054), (626,0x11606802680a4028005), (647,0x7e83e41ee0f207883b416e0a2), (654,0x16007f83f41f20e006a83241820a904c022c10006802c0140050014), (684,0x17007f83bc1bc0c90458218108080034014009c02f), (695,0x10007f83041520a00430210080036), (703,0x10007e83e41d00d50648304152078), (716,0x4001fe0fd06082c0116086042010006c034), (717,0x10007f832416c0b0053822c0e0026), (730,0x2000ff064822c062029), (803,0x30415009804581a00b00380180080028005), (808,0x15008b0340134028005), (811,0xc1054026011607903881a00b00290100064028005), (813,0xb083c010007d03881a009a030), (815,0xb083c010007d03881a009a029), (819,0x2020ff07003041160800340134052020), (820,0x4001fe0e0064830411608003801600ae0500180080018008), (822,0x1fe0f106f032411604e), (824,0x8003f41aa0c906082a4116078)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x389041180bfc01a2093900b08098402d600f10374805a403e100f180b580f0c0efe06a900b08093c049a0261016381d1c0e8a0389041180bfc0ede072b007883d9a02d706a900b08093c049a0261016381d1c0e8a0389041180bfc0ede072b034a81c54043a005307b380f1c0f0600f181d5803c406f207fe80b4c09640e8e074501c48208c0e96076f03a881dfc0786080707c58418402be078b03528336c02d20697049281c6c15d1016183a381d1407120823017f81dbc0e56068b061781a540efe0f8b083081e2c19220cdd035280d0c17d100d183a381d14209e001b01c48208c0e96076f00b8800540d86002b035481cac0d9a075100e0803441f0a02030130820541b020c1d034a403460e8e074508278006c07120823010b800ac0d5201c10366800540d860171006881d2c0ede072b03a881ba40026070701b680964049a024f040a81e44183a0f3b07c583d4c0d2a077907bf839b4093204ea8068c1d1c0e8a0389041181d2c0d5205af02d481abc01a206e901b680b1c04c2024d07be83d4c1efd00d18354816a40d5e01c103a381d1407120823017f81dbc0e56066707c283cec04060791040a4006e02e20015001581aa40e56104f07e581d1c0e8a068d000181c140d32001b02db816a40b66066703578208c0d260f8503a680e7c100a026106c081a520037001503468000c0d32074503a380014101e002b035481c1402e2104f07e58006c148a093102a481abc1f0a02f5015280a3c019600b1006381a4c0fc6078303a6828ec06e20b3e800dc1b34209e002b000a81ae4000e017103468001400060699006881aa40e0a06c1036183f2c0e8a001b0357805840de205b5034981d3415ae0347034a824d40e12071505af8166a02c30f850130807ec040606a900e081d140e8e080f034c8081c0e560fcb049080db40f0e079906af8057402c20a3900b5819a40fb606a7021a82b5202d70747051c83f2c0f320d5f034c81d14101e06910124808fc02d6052b06da820841eb604d3021a813740d2a08d3020682db408aa00ed061e4006e005606a9034681c14002a000300b88001c0d86072b082781b341f9601cb000d83e1403820203013080db40f0e079906af805740d020ab280e5c1a64077e0fcb02da81a4c15ae0695038481c4c0e2a0697068e81aaa0037001503468000c000e06cd0827800ac0d720171000281a6401a203bf01bb81aa40d86070503a281d1c101e0207039581a440036069703bc80f6420260507028b8146c10460f55013083d9c1726032b05fb4006e209e002b0354800540d7206c300b881a340e0a074503a380014101e0003034c8081c0e5606cd01408315c018e001b0352836fc0da601cb0353824741581001b8346805c4209e0015000181a6405020c57006381b34005606b900038001401a203bf01be80d8406ee06a9036181c140e8a074704078081c0e56031903698072c123a062d000d40c660f16002b035481c14002a06b903958413c0d9a0fcb03a381d140d220f5b020581034104e0669018c81e1c07030b8b059440c660f16017100638005400060699001581aa40e0a06b903958413c0d9a031907e0840241d9a0261080540c660d220bcd060880cac1ecd02818827800ac0d520015035c81b0c02e2068d038281d140e8e000504078000c0d320207039581a2c0ed2075103aa81a6c14d200b100e58208404d6078b0336810f41eb6082305e68102c04960ab48135c1a340e0a074703a2829b4096201f7055a4072e209e0015000181a64077e002b035481ae40d860171038281d140e8e000504078081c000e072b036681a441b7e06d303538247c124201ca8103c1cac1f96074703a281a4405ea02ff0181824e40d5609cd01df81e1c0f320a4105ff81a941a3a0bdf02c8820940d2a04a9036981c241a9100d183a281d1c101e06a9034681c140e560fcb034581da40d22039f006880e04072e0693034d829a40b6a0f21002380a5c03f2087d07c281a9c1272054900e580bfc060606ab04e6834740d4a0c4f04124072e08e6072b042d82e641726046d056a82f940b210171800a81b0c209e06ad02d7804b40d2605b5009781a34050201228097c1ab4000e076f03a58126407620123018e404b60d5a0007034f81d9c0ed2069103b581a3c0eda0bc105a981d34075a0123047c81dbc02570499018e4048e0d5a0fcb03a381d14000a0a45040b8203a002b002b03548413c0d9a0fcb03a381d140d22031903468351c0e0a0015049b804b404d604130103819440e9a04e50091807dc03f602610487800641d66012b01d781f8c1826080f009781ab40b5e0489045d404be1f9603af04f681e0c0d22074703a281a341a8e1079005f81a6418ae0df5035781a540e12036d04da816cc167d012382728413c0ca207830096800ac0d520319034681d1c0e8a0015049b809ac08260207038281a441a8e072b036681d9c107a01ef049c806ec038a05a90407819c40a3a059900978048c0732039f01d781a6c19e60019069380a540d4e028f00adc152c15a901238827800ac0d52072b018c81d1c0e8a0015049b809ac0d1a012d02098081c0ca204e50382820f4127201ef00dd8203c0a3a05a90338807c40f06069106a38048c08e6082706938075c0ab207e3012580f540032107905a083dd20247074502728413c0ca2078307e5804b4005606a9018c81a340e8e0015049b809ac0826020703a680d1c126a07050395807bc0d9a083d049c816a40376080f03388166402b6012f009181a441a8e017103528288c0d4e028706fb828c40822076104118336c1b5203f100e5819ce0496107882ccc16a40d22074703a281a341a8e0907014483acc20f2059880b8c413c005606a9039580c640e8e0745000a824dc04d6068d00968104c040e0651027281c14107a093900f7806ec101e051d02d4819c403e2074d03488351c0d9a0fcb03c5829b41fa605590353837dc10ce040b048b8052c02e20f5a82acc1d340d52068d038281a440e8e074506a383f2c1a4e0a230609815642011) (ReplayFast.packedGroup 2 0x104f02d48095c02a2014f000a81b040e56074703a281dbc01a2016103c180eac0e92106103fd8090c0492078f00b48239c158a06a480b4c0f0c078e03da80b0c1a4c1eae0ecc8078c1dbc0e8e0745072082c3407660ecc8068c1d1c0e8a070f038d81c640d2e0e4103494006e002a06c1036181ae4005606a903958413c0d9a074703a2805c40036))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6b703a38382c209e001500b581a340006069901df800ac0d520705017f8095c029e0201035c81cac0d9a0161047183fd4049201730292814841eb1016b801581aa405fe) (ReplayFast.packedGroup 0 0x2e7))))
def a5 : List (Nat × Nat) := [(10,0x8b0340134028005), (13,0x3fc19208b034016009a005), (104,0x4001fe0a004c822c0e2031), (120,0x4a02000ff06082bc13208b0340100060005), (145,0x80032417008b03c006402a005), (149,0x7c83241700a004c8250110018), (150,0x8003241820a904581e002a005), (151,0x80032418209904581e002a005), (173,0x7e83701ae0d506202500ea054), (176,0x2500ff07e830415008b03c81a0060005), (180,0x12c07e830417a08b0388134060024), (181,0x2920ff07e826411607903881a009a005), (184,0x3fc19208b03c01a009a005), (185,0xa483fc1fa0ed04581e40e206802f8134060005), (259,0x4001fe0f406a83241820b504582040f20610268110040008), (309,0x7f837c19e09804582000c205802800e006e008), (448,0x2000ff07e83c81e20e8073033c1600a2), (716,0x1fe0fd06082c013008b03c81600880240100050018005), (825,0xb882600f20580208064028008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b1000a81b040d72002b035481cac1f960b53034f81a3c0ed2075303a781d1c0e8a076d03b381dac0d2206ab03c380c94065e01c1041e828ac10760aed036b828fc0d4e01d900e7823fc104208f3035981e3c11e208e9079d838441ea208ed07668010c183e050b05b980ecc005e0825047b81f8c13560997018881a541f3a056d026f8410c0a4e03e901a840cbe209e002b035480054003606b1035581e1c064a0165010480f7404020007036181cac1f96074703a2824e404b205bf055980cbc0d320bb701df81c1c03e201ef00e9806ec038a06a70407815240395032f80b28082407ba014f000a81ae4209e032f01d580ecc116e06928197c1d140e8e001500048203c00260165010480f74029e029f082781dbc003606b1000380d04065e031d05dc81234104e03438138825d2065f0749061082d3a064b076f03a381d1405e202e9017180bbc0d5a093901d880c6614520341034c4004e02ca020901ee80804003606b1000a8001c0d86002b03548413c1f96074703a28001400060013040781a6407420319035580c9405e202e9017181ab4129609388192c1d140e8e080f035081aa40e560e910563820f4038a01d3049c81a9c077e054905db816fc0c5e01ca818cc413c002a0003034c80e840e8a074700028203c003606b100d18004c02ca020901ee8095c040206a10003800ac0d52072b017582c3c1d22083d0353807141272047701df8152406ee04530664810cc0c660c2f05e44082602ca001b035880054000e06c1035c800ac0d52104f03a381d1407120823017580824002601a301f383e2c04c2078b024e81a92041306a903a381d1407120823017581d2c0ede0217018c82ee41fc20208818cc1ab4073603ab01d981a6c0d260273038c830b2041306ad03a581aa40e8e0745018e80c941772048b049d8209c101e027100dd837c4054a0209059882592042f074b03b780ec402550165800a8001c005606a9082781a7c0ece0769034881dac0d1e076d05e082d4c0e8e074507b481ab41f62016503f08088407760217047c81dbc0e96031c810bc1d1c0e8a002b035483da40d5a104f000a805940fc2022102e28208c0b7a06af010b807040b96001b035881b0c0e5606cd038280684200206a7010180984102a049d059c81e44046610228110c1ab4025e068d00018048c0746069880b2c00ac0d520f69035683ec4002a0007082783f2c0d3e076703b481a440ed6068f03b682f0416a6074703a28067c035a01a50353823e4101e076f01d882ee40eba075b00b8805940427047f049c405c60d5a0fcb035582bcc0b8a0feb029340596005606a900cf81a9c0d3e076703b481a440ed6068f03b682f0416a601ad047c8413c0ede0015000383da40d5a0fb101d880c8c0622069b05dc82d3c0e92001b035881b040d72071900b2811ec049a0ecd00b5c00bc00850165834f81d9c0ed2069103b581a3c0eda0bc105a9800ac0d5201ad047c8067c0d4e001500038413c0ede0f69035680ec417720b4f038c8085c1f620323018881a6c0e8a093b03a481d6c0e8e01a504078006c0d6206b9036683f2c0ea205c50506815d40ae6056702af814fc0a8608a305b681a641b1200a100b28017c132a0f9d0556835140d2d001b801581aa4209e001b07b48116c02e200ff8346803c6035a06a0800dc00540d8206b9001581aa40e56104f036683f2c003606a101ee8059c04020257007880704005a02f9010b83a3415da01ef012181e54049206d703c3816cc0502023f06da805aa005b06a900e08080402ce06c1036181ae40e5606cd07e581a7c0ece0769034881dac0d1e076d05e082d4c0d5609cd03c3816cc050206a50369805ac1b1a015d06548088c044a021301108357c14120e3904ec81d740d3204fb0284813fc000608f9001681ba40e16070d07c281a4c119a06ad01d6841140fc9002d834f81db411e608f1047682dcc050206d303c38054c1f960b53034781da40e8e074503b381dac0d2208e30383828fc0dfa08cd047f839440d3606b305b8823a411d608f70477803fc11ea0079053b81ad4005a069305cb8240202d70151039581a7c0ece0769034881dac0d1e076d05e082d4c0d2a0709066682fe411c608d3034c81c1401da0af1047c403c6003603dd00a681a84002a002b035481cac209e06cd03a381d141272016b035683e8c063200f1037881c3c0e2a071b034b81a54043b03d90531403c602d606ad07e58006c07ba014d0827800ac0d5206a107d181d140e8e093902d48005406820699029d815e40aae0551036681cac06320151000381b040d22016901bb803c40d2a077f019783054179100f18827800ac0d52072b000a81b0c003603dd00b381d140e8e093902d4805ac0d5a06cd00a681a841f46031901a081a641f96053b02bc815440aae06c100a8805a4000e037d03b58230c1a7e034302b9811bc104e0dc5034d8157404ae014f035c81a7c0ece0769034881a3c0eda0bc105a9808741fa20247050383d6c046a0a27034b8003401e208f881a1c1d140e8e09390348809641716065504e28196413350341835683f2c0d3e076703b481a440ed6068f03b682f0416a6074703a28000c001208f904a58203a063306ad02d481ae41f96069f03b381da40d22076b034781db417820b5303a381d140d5609cd03c380964050206a5038481b4c11c606ef038281c1c168e08f9034c8252c0012080e80b5c1d140e8e0939000d80f74029e0015000381ae4005606a903958413c0d9a0fcb034f81d9c0ed2069103b581a3c0eda0bc105a9805ac0d5609cd0352809640502070903698058411c606ef038281c1c165e08f904f0823340d320fc701d5828741772093b067840a060f0e069701ec8405a04b30787034a8138c179101cb82c782b5402e704db05b4405ae209e074503a3824e40b52001b01ee808040d420015001581aa40e560fcb03a981d3c05fe016b03468001400060705074882b1c101e069900e280efc0a92058f00b981bc40e1e0715038c83dcc0d2a07c9034980d041be9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8008009c0594003606b1000a8001c005606a9082781dbc041203dd01008095c002601cf01cd811ec0dd20719058781a4c169e06a701ddc0eac1771039b835481ac405d6072b03a381d140f0e1061019782cec0492083d038a809641271032f835881d1c0e8a023f011784082039f0165010480f7402a6014f01008059c05aa06a1082781dbc0036) (ReplayFast.packedGroup 1 0x1f4c068c005606a9038280594209e074703a28208c05d6020901e1c098404ae03e701ee408260e8e0745041180bac0ea6074f023d830bc0e32069503498073e077a))))
def a6 : List (Nat × Nat) := [(9,0x9904581a009a005), (13,0xff04581a009a005), (22,0x2920ff070030411607d038013402a005), (120,0xc804581840b2019), (127,0xc804c022c0c2059), (178,0x8b034016409a005), (181,0x12805401a007203701800a4048008), (184,0x6c03401820b8058022c0f0070), (185,0x7e83c41da0cc0640314108044), (229,0x4001fa0f407883701ae0d5066032017809404201f00a8044), (231,0x6082d41600ad05502a411802c), (260,0x2e00f006082d416008b03f81a00c204d), (265,0x1f20e806a830417009904302100f8078), (267,0x1f20c90608264128018), (270,0xff07e83e41820b805802bc15a040), (272,0x4001920c104581e002a005), (300,0xfd078830411602c), (320,0xff078830411602e), (396,0x8003f41f20c105c02c014008b03c010002a005), (402,0xc1058026411608103f818402a005), (407,0x1fc0f1070022c0e206f), (416,0x8003f417008b03c00d402a005), (417,0x17807c02000fe07903401600ae035), (461,0x5c02c00fe078838018208b03881a00b004d), (477,0x6b83041520a004c8250110018), (481,0x2e20e004582000fe06802c0134040005), (500,0x7802d411607f0340134032005)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47d062683a9a0637074f03a881e1c000206a303ca81d940d2a06cb006083cec1c22031b00be8032c02e102e9817181a540d960001035181e540d3e076703b481a440ed6068f03b682f0416a6074f03a381d140eaa08f903b78030407120f3b0708805f40d420d4d038881cbc00a601fb002f8054400860ead00178203c0fc602e901cb8209c033e0d19078583aa2072f047707d240ba602a206a1000081a8c0e9e075502438126c1f4e0129021c404061f9600010351836340d2a0787055981abc05c60229036581e540a4e04dd029481ec4044e069f03b381da40d22076b034781db417820b5303a881d3c0e8e0745008081dcc0eca03ef058981b1c0e2602e9047c840d401820389079d824b402fa00530397803141f3e015107568203a05d30695035780b8c0452077301f780fec1a6a065d038981c1c1626069101cb80bc406fa0fb700af81a840026072f00d683eec018e011a8114c1d1c0e8a069101d0808a41a8e068c8080c04040f0e0fcb000081a8c156606af017181e540a520c1f06c681a540d960527026e81ec4044e074703a281a4405d2068d06a381c14072e03ef01fb81d641a7a059f021981a4c20d2071101ee82db40a060501041280fa40d490433838281a440e8e074506a381abc05c60c1f034a81b2c0f0e06a303ca83f2c078603dd05b681ea40a06050101a3820940d4a071101f4c1c9403b206d308148248c1236097681eec1a440e8e074506a381abc0d46074f03b681d9c0eaa0533029a814c4101e06ad00d580014037a087f0581834ec087103c387e5841a4004e09ec81cbc1abc05c60695036583f2c0d2200e1038980bc41df20397002983b6c004a002701a580dfc0f520ca081cbc1c140d5e074703a2804840582011b006381ab40a860385869982164101d02f1834a81b2c0d2610690061805f205d30fcb000081a8c1b1a0695036581e540f0e0527026e82acc0d5e022703a381d140ede00c101c483cec1c220af1058981a840e22017d038383b6c018a0f9f00fd80b361bda080e8080c3f2c000206a306c681a540d96079503c38149c09ba0ab303578089c0d3e076703b481a440ed6068f03b682f0416a6074703a28040411f2076f006083cec1c220af101d08353419fe0d6501bb404060f0e0fcb000081a8c156606af017181e540a520c1f0293813740f620d8d034a8089c0e8e074503488351c0e0a022900808000c057e06ad00b88004c1f62046f044882e0c104e069b06ae8003403a600a3000f80474059a0c2701648325c07ed02bf834a81abc01d20025000181c140d22074703a28351c0d960001035181e540e9e075507b4802fc02fa0fc7014480064057e0f9507618261a045303a301d280e5c073e06ad034d81a4c1ed2027308348080e0e220c2c8080c1c140f0e0fcb000081a8c156606af0171836340d2a06cb03ca8149c09ba052903d88089c0ed2074703a281dac0d22037701be8009c19fe0fc700af8004c1ed201a3034d802c404e60203055782084139a0a670412804040e1203e301fb83bf4181600528101c004c1ed20705034881d1c0e8a0d4707e5807dc054a0019044b800540af901a3838281a440e8e074506a381e1c16be0361038482db40a0206a50015c1c9400370afd0557400561ed20705034881d1c0e8a0d47036180014101e0489023a81a841bb6082706eb8050a00270fcb02bc81ab200030fcb03a381d140d22104f001581aa4002a0007000d81ac40026068d00018068c0d3203e901e18000405e202e9017180bbc0d5a093905038291407460af301df8149c06fa057900e2c1ec402cb04db00afc1e9402bb07bf05b640006078603e9000a8004c0d1a0003034c81d140e8e000504078006c0d6201a3001581aa40e0a0165000381b0c0e56104f07e58000407ba020100f8807bc107a01d300e2824e40d4e05bf02a480efc156601ca8000c0f0c07d20015000981a340006069903a281d1c000a080f000d81ac40346002b035481c1400020165000381b040d8606b903958413c0d9a0fcb034f81a3c0d12075701f381e6405b602a50101807ec1fce04330490808940446015d034980e7c0e9a0347040e837d4126a0053002b80f0402be094100e0817140b7e06ad020981abc1826006b03678019c16ae02cb0155824a410d901c1834c83f2c0e8e069102948149c156607a903d881abc16da0ccd029980fdc06fa038505194057e0d320fcb03a381d140d2201c100e2824e40b7e07d902a48149c0f52059106f280df202bb104f000d81ac40026068d00d180fa4078607990366800ac0d52001503618000c0d32070500b280f9c04060225011181cac0d7204330490807ec03f201f7000081b041f96068f034481d5c0ea6074703a2808a402ba015f066580704127205bf01108149c019604e305f782a4400a60057003181c740e8208308114c0fa40f3203c303a281d1c002a0013034680014101e001b03588068c000e104f07e5828e404520a4502e28122408a604350293408a6002a00130346800140e8e0a390219800ac0d520705000d81ac402ca03e700fc80a9403ee03e903cc81ae41f9606ad04b3836bc0d4e064103a68286a04470fcb03a381d140446022903fa824e2044b072b034a809641c7206af0112835f20867002b03548004c0d1a0705000d81ac402ca03e7010180fa4002a0003034c8068c0d8606b903958413c0db20433051781a5404b20e3903578115603820a5a8219c00ac0d520013034681c14003606b100b280f9c054a01f701f481e6407860015000181a640e8a074700028203c034606b9082783f2c0d22069301cf81d34068e081d06fa81a540e120697060980cdc08260a4502e28206409120af302be802c409fa087d05b68154c0d4d041384a881ab2078703e9000a8004c0d1a0003034c8006c0d6201a300b2800ac0d52072b082783f2c05d61061019780f0c07360249010081c540e3203dd034a81a4c0e9a0df481e1c00ac0d520013034681c1402ca001b01e181ac207d30015000981a3400060699000d80fa40d61) (ReplayFast.packedGroup 2 0x74703a28351c000206a303a781d5403f6015107568050c101e01290242810e41a720e9081f4c1a440e8e074506a381a540f0e0fcb03888032c015a0053035681f8c12460d9705af81b4c16da0501041040bc60e9e075103b281c140d2a0229036581d1c0e8a0693068080bc420d207110501805f400a6059f0065807ec0d5a0171024783ec40832))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1ad034881d1c0e8a0d470356805c407f60053038481c4c0d2e0b5f050180d640a060f9b034d80d2c16da001101b88004c08de055505138209a07f706a100d681cbc0d22) (ReplayFast.packedGroup 0 0x8c1cbc07d2))))
def a7 : List (Nat × Nat) := [(0,0x4581a009a005), (8,0x10007883bc1d40e807203401900c105e82e016a0b005602a414008b04001f40f007003601a00c204901e00e405a0240100064018005), (9,0x2000f607a02e0116078), (10,0x3e41c00d904581fc0f2068030806402a005), (13,0x7002000fe06102c014009e0300178080018008), (21,0x38010007f030816009e0300178080018008), (128,0x8003c41820bc05a825011607f03801a00c2005), (174,0x1ee0ea07303901660a2), (175,0x1ee0ef07503901660a2), (178,0x7e83dc1e20ef07683a81660a2), (209,0x1e20ef07503901c00c105b82d41660a904582000fe06102c00b403200c), (224,0x25810007883901aa0d006683041780b805802b014e09404581c009a03401800b404c024), (226,0x3f41ee0f107783b41660a2), (257,0x7c02a010007903b01a00b003801680a4048008), (273,0xf1068030416008b03801b409a02d), (274,0x5301e20c105a82c0116061026811005800c), (276,0x1820b905a822c10007f034018405a005), (351,0x1f80f1070030415808b04001e40d806803080d4032005), (358,0x2c00e006a021810808003e8184092020), (372,0x1e20c105c02b012808b03f81f40d806803080f0030005), (376,0x8003bc1a00c105a82c01580a8050026011608003f81c00d806803080f0032005), (397,0xf106082e01580a004c822c0e006c03400f0032005), (450,0xbe03f01f20f506a021810808003e81b00c203c), (459,0x6b83541700b70500264128018), (481,0x6082e015208b04400b404a005), (494,0xfc07a83cc1c00d005a822c0c204c0120064018005), (500,0x8003c41de0ea07203041700b505602a411606c02800f0072029012008003200c), (509,0x9683e41b20d0064022c10007d0340184032005), (521,0x17807c022c10007f034016006e019), (537,0x1fc0fc07a83c41de0ea07203801820b805a82b015208b04401fc0d806102600f8032005), (554,0x14c07883b415a07d0308134088031)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39f00a58019c0e5e0015007683bf4162603f703ac81dcc0786029f0081810e41b7a0f0a8081c1cbc0f2a078703b381d141f8e0cf301cf8052c19ea030f038281a440e8e0d47035783f2c08960d390223805c405ea0e9100fb83acc003207e30065836ec07aa0d1f01a38040c16d9029f835181e540e8a076707e3833d400ce072f03c3833cc073e014b018781c140d22074706a381abc1f96074f03aa80ff40872044b069c8111c02e20429017a81e9c1d220b6d00fb83acc003207e3006580f5406c208d90081c385c071a09fc8033c1a8c1f96074f03a381d140eaa07e103a680ff40fda044b021c40056000206a303ca81e1c0ece0011000381d141f8e0cf301cf8052c19ea0705034881d1c1a8e0fcb0293813740a5207b1055981abc1b1a0695011381d3c0eaa010103588385c183e02e3014f81c24002a06d304108140416da0067002e807ec02a20eb303f18339c104e01d300814019e0d2a0709035880e7c0d960fcb03a381d1400a600550362841a4004e03c3003380d2c0e9a104503508339c02860827016a8344c06370d970356400560d2a06cb049180052053f06a303ca83f1c0e0a069103a381d141a8e078703a781d540d2e0b5f028581a6c0d4a0eb300ec8053403ee010380f881dcc09360fb7021c83c2c0d410015834a81b2c11c600148080c1a540d960fcb0140827340e1206a503698238c12460015802981b140786074d014f400461f9600010351836340d2a06cb03ca81e1c0a4e04dd055981abc044e052903a381d140d220011049b80a04139a08b5028482e040e1206a5039281b4c002a068d06a381c141ada08e3048e8248c105a0101011e8040c00a606c100128009c145a0eb3034c80ebc0fc603c306ff81d3405e3080f0174c3ab40d410103838483f2c0e8e07450074803b41dfa0699059f80e7c0d361045058980fdc0eb20103053b80d1a02030695038481b2c0e8e07450349826bc138e0ecd083481f8c0d3203a5067f8014c06c203c101bf4005605020fcb04e681a940da60725000081a8c1b1a0695036581e1c156606af03ca8149c044e076f006083cec1c2200150074803b401c20af1034c400560e8e07450348835340d2a028103848014c16c6005f04918010c0e0e002f05da400461f9600010351836340d2a06cb03ca81e1c0a4e04dd055981abc044e069f03b381da40d22076b034781db417820b5303a381d140022069904308328c004a00e9000a823e405d2076f079d8384407660d4d05b1400561f9600010351836340d2a0787055981abc01d20025036581e540a4e022703a381d140d220d4703828000c002a0fc7008080c6c029602f1000c801741559031b817180e64075a069b035682614052a036a8178c1c140d22074703a28351c0d2a0fcb00a5827b400320759002e80fbc0e2600528080c0ebc017600b70554827b2002b0693005d805f20023078707e5800040d460ab3035780b8c1b1a0695036581e540a4e022703a381d140d220229008080f0405d20d470382800440ee6014b000a81a4c20d2071105b1804fc00a600cb00fd81ab402e201f107f380fea002b0001035181e540f0e0fcb06c681a54156606af0171808a40a4e0227008080f0405d2014b000881dbc0ee60759038281b2c09ba052903d881d1c0e8a069101e180054027e03e901a3824d40f520b6d017882abc03e201ef04108074c037a09cd053381a9c101e0e170673833e205e3069501e181a440e8e074506a381b2c1f9601f700fd8080400a607090609802c41d6606c3011080a7e028606a0809fc0b8c0d2a06a303a781d1c0e8a075503768376c00a60fe700fd83b8c1075001587e5800040d460d8d034a81e1c156606af0171808a40022075901e181e540a4e0227008080f0405d2014b03b781dcc0e0a069103a381d141a8e06cb03a781d54002a06ed06ed8014c1fce005d00fd80064107600050770400561f9600010351836340d2a0787055981abc05c60229000881d640786079502938089c020203c101748052c0ede077303a381d14002a07e107f3804fa02970f6900d8805c2027f074503a381f840e0a069106a381a540d960001035183f2c03e201f70152807ec00320053000281c440e12080f0609821440825001587e5800040d460d8d034a81e1c156606af0171808a40022075901e181dbc0ee6079502938089c020203c1017481c140d22074703a28351c0d9601ad014f83f9c158e01f70152807ec04020019002981b0c000a0221038881c2402960a390609804fc08520015020940a7e1f9600010351836340f0e0ab3035781a540f2a0527011380b8c0452010101e080ba4035a001103ac80f0c0ede0773038281a440e8e074506a381b2c09ba052903d88122c00a607110384827b4068e069701b881ea40a160f9b05b682abc040204448008c3f2c000206a306c681e1c156606af034a81e540a4e02270171808a4020203c1017481c140d22074703a28351c0a520c1f0365813740f62075103a781d94063602f103a681a840e5e01ad02438004409160053038881c240e260697014082d7c1406050b028183e6c0d360da301ac82db403b2034b01b88111405aa029f01648104c04e6027902bc411160d4201ad039781c140d22074703a28351c000206a3075680514028609e7040782a5402520019022282b5403ee0457025f834e415d9048b802e8054414a904878350806b40e5e0705034881d1c0e8a0d47035783f2c0d8206c5083480094004e014301a5805340f520eb305b681f8c06c20dff01bd8203c0a6a043580de829420023074f03a881e1c000206a303ca81d941f960d8d029482acc0d5e069502938089c05c603c1011480c6c05e2074d035081cbc0e0a069103a381d141a8e0c1f0365813740f6200110063802c4140607e3069e8167c16be0e1703848014c058202d104918211c1a2606d3040781a9c10420ce7020cc140416d9001187e5800040d460d8d03c381e540a520ab3035781a540a4e022703d8813740d9603c1038281d3c0ea2076503a6800440d41) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x69503a281d9c0e0a0015034981c44053e0cf3008183da4029603a3035640a7e0ea2074f03b7827ca02070693000381d1c0e8a07670348833d419e60647018780e94015a00cb03f181ab417060012800ac1a440e8e074506a380044000e0fcb000081a8c1b1a0695036581e540f0e0527026e814a40f620ab3035781d3c0ece075507e3833d419e6) (ReplayFast.packedGroup 1 0x81c38440eca06a106a680c5c062a072f00b882c4c1ed20fa906e682a0a002b00110003800040d46079503c383f2c0a4e04dd029481ec41b1a))))
def a8 : List (Nat × Nat) := [(8,0x100078830412808b03801a00c2005), (10,0x10007883041160700340184032005), (51,0x3541a00a904a822c098048), (128,0x7f83c41820b805602a411607003601a00b005001e0080010005), (129,0x8003f01e20d006403041600ac0510280132095047023011608604201f40e006c034018405a0290120050018005), (159,0x1c00d0056022c0fe07d03601840b005102600f004800c), (165,0xd006082e016008b03801840b2019), (372,0x148064022c0d006102a8140010005), (376,0x5201a80c804582181080680308140010005), (397,0x8003cc1d00b805b82d4116078), (524,0x3c81e20ef075039019e0a2), (538,0x7e035010007d03a01b00c205802a8110078014), (581,0x96832013006802c01400920380100064010005)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x773008183edc036a0b1300a18053403120151002983b7c0d820025001380d2c1d660699038280e7c101e082905c280d8408720d3900bf809a406f6001303d680572073f068d03a381d1415be0f910356806cc104d0399800881cc402ce069b017181abc000206a303ca83f1c0d1a076703a381d140ed20691066b81e1c1f96074f03b681d540a56043705668397c047e0129069c8203c0956000500d481dcc1f6e0e6700a181e7c029a0189012b83acc02fe09b9037481c0c04c60699050180e7c1c72001304f281674126d02e3800081a8c0f2a0fc7034681d9c0e8e074503b481a4419ae074f03aa8096409c202270365810dc159a0e5f0354804a41082080f00d681c14000a0eb300a6807dc120e014300f7841a4004e074d0268827aa02cf0001035181e541f8e068d03b381d1c0e8a076903488335c00220787034581d3c0eaa039905af80b8c0dde075903b981aa4035a016701e08190c0cca09eb046c8418c074a0939012c813841ede06cb0326810dc159a080f0414834ec147a0679000282c0c077e066105a08153411a903a58354800040d46079503a781d1c0e8a076d03b381d540cfa02f9075080e94086e0acd072f821fc147103a58130807ec0e1e073103b381d1c0e8a076903488335c000206a301168139c04920695036580e92078306a900d681c3c0e62076703a381d140ed20691066b800040d46079503a781d5402860ead036281afc0252080f07bd810e4045a04e702708220c0d2a06af017c83a441d8a024900fd80e961242038d80358015a02cf02e303b981d640dde078705af80e64000206a303ca83f1c0d1a076703a381d140ed20691066b81d3c0eaa0167049c81384071a0129021b4059e04ae020100b381aa4035a0011038781cc4000206a303ca81d1c0e8a069106ca80be4101e0eab05638397c080a022d02908134c15260249049b808d41f560dd9041040e360d46079507e381a340e8e0745012c813840d9603c3072f82adc122d02e3800881e1c16be070f01cc800040d46079507e381a340e62076703a381d140ed20691066b81d440e9e076503a6806d405be0143012b80e3405c606a881c6c1e1c0d460795011380dfe023606ae8171c00040d46079507e381a340e0a0011039881d3c0ea2078703b281d340ece074703a281da40d220cd700da80e6416be070f016f8050c040207550171824e404b204e10365810dc159a0e5f073381e8c1082080f00f78001405fe0431035640b8e000206a303ca83f1c0d1a0705000881cc40e9e075103c381d940e9a076703a381d140ed20691066b806d407320b5f038780b7c0286025701008059c1b2a02f9040783aac158e0e5f0202808b40a4204d30549824dc13ee066b07d540b7e0e620787035181e540e9e074703a281d540d8a06bf0092804a40206080f07bd810e40d52022d02738138411060695035782c4c05f2005300fd83a42036b01ad00da4089e0d460795027082f1a02370f4705af81c3c02020249010c8086c1d760695019482e6a0203074703a280b8405f600ed859e824da00230787000081a8c0f2a0fcb03a881d3c0e8e074503aa81a4415660d8d02948149c0d5e0695011381ec409ba0011040f81dcc0eca06c70076827841f8e0fb70350803a416260103014f804040d82106900128009c0d32034b03d482db405aa02e3082280c3c02360b3d035880b7c06e2080f05c28098c08720d39052840dc60d32074703a28207c0d46074f03aa8276c09360dff0226810e206c306a103a381d14170a0f96818dc1b5c0dd6007900a9c054c028503158360837f400320153042b401f600fa014d003c81b6c0285011b835081d1c0e8a07030063841e405ee011d00a68046c028600fb039183f0c126d030f87e580c6a05c7078707e5800040d4607950294836340d2a074703a280044103e0773055981abc0a4e022703a781d440eca06c70076827841f8e0fb70350803a402021069001380d2c05aa0025034c80a7c16260697014082d7c1f360359035881a6c0e460a030172803dc1f7600a9056440b560e120713034b80a6606b203f08080c00040d460787000881d1c0e8a081f03b9803b40e9e075103ca81d9413c2029f07db81a8402060fcb06c681a54156606af02938089c0d8e0fc7007482c4c0d96052903b481db405aa0005040782b7c1f220f8f024d80a6400a606e9037681c240202069703588142c195d029983a381d14104e06ad03508207c0ee60fcb03c3814a405a2029900a883724152a08e50533814340d620825016f822041a5a00c7058840b560d96091305238014a053f074703a28207c1f6e06a100dac06d41d810103835181d3c0e8e074503aa8049402520ce10407403a60d2a06cb01d680e7c075e06ad034c83d14004a00e900018099410560085037482cda01db074f03a881e1c000206a303ca81d1c0e8a0011040f81dcc0eca06c707e5836340d2a06cb055981abc0a4e02270349841a40e2201030346834041d920005014f8033402fa003d0074803b401c20047014b81a6412ae03a3034d81ab412fe01ab016f806cc1e85029f834981dcc0d2a0b1300be8032c0d5a048f00b84040e000206a303ca81e1c1f960527026e836340e8a06930834833fc0d2a071103a781d440e8e0011040f81dcc0eca06c70365814a40f620ab303578089c0eaa0b0b01c4824b4101e0b850092810e40206029f000481a6407420b1300be8014c0532005f00a882584005e07e3016a83d14092e0170816ac00240d32012503c3800040d46079507e581d440e8e074503aa81a4413ce0dc90391820841dba0fc302808373c104e06b105b68110406c204b701bd805c41c360535016f82592053f0695034981c4420d206cb03a28244412260ecd002980ecc16250103834a81c4420d206c7036581d14000e0315048980056162600528008c3f2c000206a306c681a540d960787055981abc0f2a0527011381a7c0ece0769034881dac0d1e076d05e082d4c0ea2074f03a381d1400220007000a823e40ede00c101c48040c1e75) (ReplayFast.packedGroup 2 0x3a5012480d2e0502032e80c4c1aa405f2070500d681cc40ece074703a281da40d220cd7000081a8c0f2a075103aa83b140492032f014084074078208210100829b40879015d8008800040d460399027381a540e2a06cb03988059c0d3602e3035781e541f8e076703a381d140ed20691066b81a34045a00e9026e8134c0f0e0fcb034581d3c0eaa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x74703a281da40d220cd7000081a8c0f2a0fc703468059c0d3602e3035780e64045a05210273803a40d2a06cb038a805740d5201ad038280be40312074d075080f0c04c2) (ReplayFast.packedGroup 0 0xaec1cc40ece))))
def a9 : List (Nat × Nat) := [(8,0x4001e20c104581c00d0005), (10,0x12c08003041700b005602800fa06c01800b404800c), (62,0x11906402b80dc06802c012408803e01800bc04c008), (116,0x6082e41580a904c022c0fa06c0248064010005), (118,0x70830416e0a904302100fc040), (128,0x70830416e0a904582040fa071), (129,0x3841a008b026012408a005), (141,0x17007083401900c105b82c015208b03e81c40d0050), (169,0x9783200d00580280124088008), (174,0x100078830415208b03881a0092005), (196,0x3c41dc0e0064030411607d03881b00d00490180064018005), (218,0x10006682c01520a00458164092019), (275,0xfd078838411604c), (332,0x10007783041700b0057829c140040), (335,0x10006682c01520a004581800b2019), (362,0x2000ef06082e01600a7050022c06202d), (367,0x10007883041700a004581c409804902280c0032005), (391,0x4001e60b805b82d4116078), (394,0x11806402b813006e034016009203e01c00c005e0260128064010005), (397,0xc805701b80d0058024811007c0300178098042008), (421,0x3c41c00c104581c40de02e), (432,0x2a80e406a034019008b03e81e4032005), (440,0x8003cc1aa0d005c02dc1480a00458180098034), (447,0x17007e03841a00c806082dc1600a904581c40d0050), (454,0x2580ac03781b006002f016809001e00c), (466,0xf1070032411607d03881a00b00490178090040005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd800081a8c0f2a074f03a381d140eda076703aa800340b9a05bf035780334001a05bf0357817140d5a05b30358817340d5205d103c3800040d46079503a881d3c0e8e074503b681d9c0eaa04e7026e8147c09d2069507a881b2c0e4a01d9000881dbc01820389079d838440eca071100ae8036c02a3080f05c28395a01b7069503b783cec0e22074703a281a441a9a06a10354807640e4a06ad07b48036c054a0f83062081f8c12f601b0806dc1a840d2a06a9035182d4c0d3e068f03b481d3c0e8a076d03b381d540ed6069100f8820ec147e01b900e4823fc11e604390359823c41e1608e904768054416e60053006d823da036302a5010083e0c1a220699009980c34072e06a680aec1aa40f8600cb00fc83b320023000d02e681aa40b6606b1000081a8c0f2a051f07a8807640e4a04e7034a81b2c0b8a06ad07b4816fc0d5e05d103c381d3c0e8e074503aa81a440d1a0d47038281f0c03ee02a501008104c0fc601b10407800440d4209e705d180dac087200cb025380572036306a900ec81c940d1a07c300fb81c140d22074703a28351c0d9601bd06d8805720023074703a2800340b9a06a902e281ab41ed205b3035881744000206a303ca8147c1ea201d9039281f0c054a041303f1816fc09ce04e9015f81a640e0a069106a381a540d9604dd02698385c0f0e074f03aa8203c1472043902538004416da0ce704138259c02bb069305af81c242051001183a381d14001a05cd0354817140d5a0f6902d981ac40ba20001035181e540a3e0f5100ec81c940f8602a5020981f8c09ce069502df813a4057e06990114807e40022082704b381a4c0e9a0dba8008c00040d460747051c81d14101e069507e5811cc0822056b021482d840e9a033b019f81a4c14be09608006c00040d46079507e581d1c0e8a069100ae81f840712068d000681aa4002201b100d3806841ed2080f051c81a9c0d5a0e5f050683394035304d30035c137416d9001183a281d1c02ba07e101c481a34001a06a90382800440e66069106a381e1c000206a303ca83f2c0e9e07550035824e404b204e107b781b2c0e2a043705668203c080203ff042080014035206b10175807bc03ee090f0759841a4004e07e3034981d34147501a983c383f2c0a560259036581a340d520705034881d1c0e8a0d47014082ca4170206a5036982474124e092107598009403de07e3034c813440fde030e8035c0034000206a303ca81d3c0e8e074503b681d9c0eaa006b034a8096409ce00cd85668397c00e30d390255401ae0e8a074700ae81f840712068d000681aa40e0a0011017c83a8400e2074d0130807ec03ee073303488351c000206a303ca83f2c0d960715010c824840492023f0197836d40502006b05a8820e40d82106901e181a641d6609788038c098403f20011000681aa405f2074503a3805740fc20389034681c140e66069106a381e1c0002069301cc81c640d96021904b0824840492007101a5400360e8a074700ae81f840712068d000881e1c000206a303ca83f2c0ee60fb7011383b240d26039903578001420d2071903658388402ce018900d4800340dd60241039381ccc0c8e0fc3067480334017600c300568032c0d620827058980fc407de069903f181ab407ae03bd02478014c110a09b7016881f4a03530745000081a8c0f2a001103c381dcc0e8e015d03f083edc07320e21036581a4c0e321069011381abc1d920389034680934049e099d076683dec019a04e7000a406260f0e075103a381d140eaa023f074483d1c05020f61034d81ac413f6022f06b482e7a001b077307db81a4c0e32068d03a381d1413ca0249049b80bcc05f202fb058381ab4104e0e6f034d800341e4200ad04ff4059e0d26071903b983f2c092601ab00d3806740d5a06a7067482a9c160e0727034d81ac41e4202e101178301a02bb001103c3800040d46079507e581da40ea2074f03a381d140ece0691066b81cc402ba0693083481c64073206cb00b3838840ee60103011381d940d5e01890680806a414e6014707a28125c027a06ad0353839641dba06b1082e80b8404761057059d840520353077303a2838840d260719039881d9c0e8e076903488335c0f0e014f00a88095c117e004301d9800bc162607e3002983d1c0c9209e5073540626044e06af035181e5402060399036581a4c0ece074703a281da40d220cd707e581d3c0eaa0e3f07648107c0842068d033b80014035204390488824241a7208bf00bf83e5c0cc6026901164059e0d52018901c481a34035a070500b3406260d52000103c380574073206cb000881a4c0e321069039881d9c0e8e074503b481a4419ae06a303ca81a7c0ed6068f03b682f0416a6074f03aa8062411f203a5049c81384086e0e5f0733804a4101e0ead00d28373415f60007034c80e84077e0c3a81d2c1a7c0ece0769034881dac0d1e076d05e082d4c0022015d0349841a40e32000103c380e64031208f9035481b2c0e62074703a28335c0d46079507e580be4043203a50124808fc065e0db501408116c046a082107ad8373c028a014f00a88010c00ca0b5081d2c00440002078700ae80e640432076f036581a4c0e321069039881d9c0e8e074503b481a4419ae06a303ca80934049e0257045f83ab40766080f058980e7e1cbe037b82738014a031306a90398800040d46079500d681c1406f606af017c83b1403110399835181e540ea6074f03a381d140eaa0691034a8139c06a60437071c8353a031306a9017c81cc40d96021904eb8062206f70001035181e540e8e0745012c813841cbe080f0171c00141b99016783548004402ba0693038c841a40ece074703a281da40d220cd7000081a8c0f2a0fcb03a781d540712068d00b3824e404b204e107b781b2c086e0acd0407834ec083a0841000282c0c122209070323819ec1b5e06630116c15cc0d59016781c481a340d520693038c841a40ece074703a281da40d220cd703c380be41d4203a500fc81a5c1e42004303f1818f407a60ebc80aec05740021) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbe101b540046001a069d035480c2c0e0e0001035181e540e9e074703a281db40ece075505668397c101e0dc30255816e40b4a06ad03588352c019a01ff015280044129a0693034c81e14207e0713071c403360d52074703a2820ec15fe0fe706ed40046001a069d038b81d1c0e8a069106a68379c000206a303ca807fc03f208db081f840c40d2d) (ReplayFast.packedGroup 1 0xdb836581abc01c206a9038381e541f96074703a28352c1bce0c65008e8048403fe02c5002982bfc1f2a06bb036081cbc1bb6))))
def a10 : List (Nat × Nat) := [(6,0xf1060822c0d0005), (8,0x4041e20ec070022c0d0005), (53,0x3c81e20ed075039819a0a2), (56,0x7e03801ba0da06a033413807d), (102,0x2c00e0068022c10007f03c81700b0041), (109,0x3f01e20e0066830015808b04001e40d805c02080c005a005), (168,0x3f01c80e006d03501a00cd065032013808c04302100fa04c), (174,0xe006082a011608003c81a00bc05001800a4032005), (179,0x2000e106803241820a804581f40e206c03401640aa019), (196,0x7883841a00c1054022c0e206f), (212,0x1e40f1076839819a0a2), (369,0x32010806802c01540a00490168090032005), (445,0x2580f107683340d803c01800b404800c), (460,0x1e20b0054022c09802c), (463,0x12c07883541a00cd04581b009803c01800b404800c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x707000880114060a02fd017780c0c1b1a0939049b81ab40d2a0a410270822d40d96071303c282764104a06930282835340d4a07250369820b4204a02b3071681f8c205e0699029d82322008b0011000681a740d520707000081a8c0f2a074f03a381d140eda076703aa8036c086e0acd072f8203c1b8604ab002280904009a015103508376c034a01ee80a8c1e540d3a06a9038381d3c0eaa0dc300a881d6c1f96074703a280ffc054a09d9018581ac420020a6b06f881cbc10420a7b035340c2e0d520fcb0348813ec0a0a0b8105bd81a940a5a072502bd83ec403dd02a583a381d140d2207850349835340ef6082503c081a540d3a06a9038383f2c0d3e076703b481dac0d1e076d05e082d4c0e66052300f784004034e019b049b823e40d4e082f0811837a407720cc3034c405460d520fcb03a381d140a4e052b0399807bc03e601a500cd82c040fc206a707f3840ac126d004d812080114000206a303ca8036c1cbe076703a781d540e8e0745056681db40d52080f06e1812ac086e0d3b0008800340d3a070707e581d4c03fe004d034a80c2c0f020d8d081780e641c7207c9053881c6c1df6069905c383fcc126d004d8100807e404820045000081a8c0f2a00db072f81d9c0e9e075503a381d14159a076d03548203c1b8604ab021b834ec0022000d034e83f2c0d3e0769034881dac0d1e0bc105a981b2c0e26004d03af81d6c0f0a02b30349840941ac2102f06a680084018607e3034c8243c11f20ef3029d8209c0ae6019b024c81a841bb609e68026c00340d3a0713036580984040201ff01208011402a20001035181e5401b60e5f03b381d3c0eaa074703a282b340eda06a904078370c09560437069d800440e0e0fcb03b481a440a4e052b0399808fc0492004d081780a94129207e3018981a641ac20025000483bec121e0937066b83fcc0fc1031387e581d1c0e8a053b0599815cc104e0e8707f28106c0ff502a587e581d1c0e8a0691006e8038c0d32053b02b98004c0b2607a5023781eec0f6a082705b680ffc1d0d004d834e81c4c03fe0fcb03a381d14119e0115008b81a640796004d069a814ec0b260031034983be410ea0597049b4090602a20001035181e5401b60e5f03b381d3c0eaa074703a282b340eda06a904078370c095604370008800340d3a070707e581a441a960de70120807fc054a01f9010080984061606cb03898233c05660115050f81a640a4e052b01e5834d4108a0733011f8164c0492004d001881a4c207e09370594813fc16f206a501ff83db20617069d07e581d4c0e9e074703a281a540f020d8d05388227a008b0001035181e5401b6074f03aa81aa40e8a0747072f8203c1b860011000681a740d5a0d4b012080a94008a094d034a81a640f020e388022c1ab4001a069d06f38352c000206a303ca8004401b6074f03aa81aa40e8a0747072f8203c1b860241015280a3c04c2020100fc807fc0ece0acd03b6812ac086e070707e581a440d960713046780454143e0699069a80acc0a4e052b0399808fc0492004d001881a4c207e09370594813fc0d4a0f6d01e5830e407fe0b788018c07e40e8e0745034883534007a00450490800c400da0ebc8159c1d1c0e8a069103bd81e14104a069306a683ee2048306a9038383f2c0e8e074500f7803340e660725049b827640a0a082080a8c00040d460795006d8397c0ece074f03aa81d1c0e8a0acd03b681aa4101e0dc3025580044001a069d0383816340482069500a881ab41a960de70624409061f96078106c68193c131d0151800081a8c0f2a00db072f81d9c0e9e075503a381d14159a076d03548203c1b8604ab02c481634086e0d3b0008800340d3a070707e581a7c0ed2069103b581a3c17820b53034a81b2c02a20b59015981d7c0eb6078503498353400420cc1005a83774205e00c3034c815cc11f20d7507d880c4c186e0b0280a8c1a740d2a00e1038981b2c0d460795072f81d9c0e9e075503a381d14159a076d03548203c1b8604ab02c481634086e0d3b038383f2c05a20151076d8014c04760693036080094004e0ddb07338348c0d320377040e815cc062e0cf480a8c1a7401c20713035481c1c1f96074703a28048403f6088f04a4837b41bba07e303f08004c10060565046483ec4104e0def03584036e0022000d034e81aa40e0e0001035181e541f96074f03a381d140eaa04e702708134c09ba04e9034a81abc01c200db0356805440482080f051c81224087204a70168808ec0ae602c1076740b460d3a0695038981b2c205e0b91044781a64024203a7015fc3b6c0d250241835681a740d2a06af007081c4c0d960241009080b141db6023b054f81a4c04d303a7034c409060d5e01bd035681a740d2a00e1038981c1c0e8e074503488223c1292102f03f1808ec058202bb054f809a40d32001301878386204770695007081c4c0d960edb002981a4c004e01af83a6827aa02a300010351813840d5e04dd03ca81d3c0e8e074503b681d9c0eaa015103a281d1c1bb606a1006d81ab4001a069d000081a8c09ce0695027081abc01c207130365813a409ba04d3000881aa40e0e079507e581a44035e088f04a4840bc0fc60d1b011683fac1706045d0009406be0ece074703a281da40d2206a1066b81ab40d3a0695007081c4c0d960fcb009083eec00a6102d00d78009404530a0b02b94036e001a069d000081a8c09ce0695027081abc01c207130365813a40d52070703ca81d3c0e8e074503aa8352c1bce00db0632806f4039201210407810e400a603fd035d81a841bb60fba8008c00340d3a06a90383800040d46079503b481d3c0e8e074503b381d540d22030b0008813e409ce051f027481abc0d2a00e1036581c4c045201bd00e48203c087203fd03508376c19ae022d02d581ab41a960de707dd83192045b076703a381d140ed20691066b81a740d52070703588407c1f5e0f508114c1a740d2a06af007081aa40616070703ca8036c0d5a05ab03588407c1ea201b186e0829aa01b7069d034a81c4c01b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4503818044402120d87047c80acc02c60e1d003f829dc0d3500db87e581d1c0e8a07e1024782c1c084a004d85ba8209a008b0693001081d1c0e8a069106a6800340d3a0713036581ab400220fcb034f81d9c0ed2076b034781db417820b5304168249c204a000500b181f8c1c3a08f88008c00340d3a0001035181e541f96074703a281a440d52) (ReplayFast.packedGroup 1 0x4585a981d3c0eaa0437072f8149c13b20889069d8203c0ebe075b02848141409fe069300108036c0e46))))
def a11 : List (Nat × Nat) := [(8,0xf1070022c0d0005), (24,0x16105f02c011606802800fc070030014809004000c), (34,0xb2410007f83e41e20ec07403841a00cd057022c10c08404081e00e0068030013c09804101800b401c005), (38,0x1cc0d6067031c10c084), (109,0x8003fc1f20e6070834019c0a004582200c0048), (215,0x1e20c905c02a4148028), (216,0x38018008003f81840b804f02080f005e020), (276,0x10007c83a01b00d505c022c0f0034), (278,0x7f03c41dc0e0068030011608002480f006000c), (285,0x2580f106482e015808b03e81b0082005), (308,0xf905c82a4116034), (345,0x9403c416208b03400e006002d), (351,0x2580ac054022c0fa06c02080c0018005), (360,0x1f20c005c82b011608003e81b0040005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x823018082964000206a307e58004419be023f03b88092404ce0c85039881c9c1c7a07e10496833a41d92049106c782f84104e000501318063c052a029d015180a5c18ca0115077b8045c02fe0695034980ad40eea003f059c801bc1049029583b88337c0e8e0745014780a4c04e2093702d68212a031f024b012e80a9c003e018100c780a4a04cf000d034e829640e8e0745041180004194a0695073d83bb4200e0255065f83b9a04930cdf034e8031c0e06074703a28208c06020733031b818d41dda100707c0408fe19be069d006381c0c0e8e0745041180c040d46074f03aa81aa40e660ca5034a8078c1dda0e0d031c836e4159a0bbf01474078e0d520733013083a841d890011834e8031c0e06069103a381d141a8e000d041180c0414b200010351800440d52073307b4832940d2a015104078397c09e60e0d08038092c049a0daf0349405461b3a012180fb836520023069d006381c0c0d22074703a28351c001a08230180829640002075303a7800440d2a0e7b00848203c1b3a011d00238092c052a0db7008a83bdc022e0eed04c081a6401ce0693039981cc4007a07e101988123c06aa075f0088c1dd41daa08248084c1d1c0e8a0823035181d3c0eaa0e5f024d813dc087203fd020381a840e620f4500a18011604ae0cdc8008c1a74018e0703034881d1c0e8a0d4700068208c06020001063283294023a073106ce83b1c0fc1000d800081a8c0e8e0745034881e54001a069d00088089c0d5e0091036581c4c01c2004502e181ab41a960de7008481a341a8e070306328047402420d9d000c8203c0d820e5f027383e4a0213000d034e80044008a05c303568379c0b6206b102e780004044e06af035181e540d16074703a281a440ee20111070881d6c194d0045800681a7400020011011381abc0d460091007081c4c0d96079507e581a7c0ece0769034881dac0d1e076d05e082d4c0d16074703a2801141a9602f706f3805440ebe075b03c081e140566069300848329c052e005f00a78353419820edf047c824dc1db606eb038383f0c164e04e905858209c13b2080f0282813fc04c60b65006d80a3a02a3000d034e801141bce0d4b000080044044e06af03518024401c20713036581e541f96074703a281a4416b2011103468351c0e060c65008e804841b3a0019040781b04073d0111800681a741bce000100088089c0d5e02f706a581a8c0122071303ca81d1c0e8a069103b8838fc169a0e1103fd81a841a9a0021001e833040206014f0375829ca00ff0703000183272008b000103518003400220227004881b2c0d5e069d03ca83f2c008a007f0088805440d3201e305ac808fc0d1a07030120c02dc1721023f83a381d140d22077105a6838441a9a0d6480f1c00040d46000d00088089c01220025035681a740d5e00e1038981e541f96069f03b381da40d22076b034781db417820b53034581d1c0e8a075f03ad81dec0f0a08250349804241ac20d4d047c8329c1a520937070e81f8a02a30001035180034002202270048801fc008a06ad034e81abc01c20713036581e541f96069f03b381da40d22076b034781db417820b5303a781d1c0e8a075500a881d7c0eb6077b03c2820940d26010906a68008411f20d2901d480c7c0fc6057302ba80c7406220e3302b0834cc0a820543000380dd4104e0c7d05b68134c086e0acd069d8128c031b0909076c4054602220001035180034002202270048801fc008a06ad034e81abc01c2071303ca83f2c0e8e0745034882d6402a2057302ba834cc0a82053100c683fac0a8604d302948203c16f60b6d03588407c0ac2056302af808c401f6069b0413808fc193201bd02518132413ba088b037781a3403c600a90565408fe046202c5016382cec11a1018d811381abc0d46079503a781d1c0e8a075505668128c05760e670160808ea02a3069d016880ea41e690111800081a8c001a001101138024400fe0045035681a740e2606af03ca83f2c0e9e074703a281d540f020d8d02738314416b2043705668397c047e04a30088805440d420e67039881e7c0492057b02b980934072a03a7081281a6a02a30151019981e04000206a3000680044044e009107e5838fc0d1a010903a6818fc02fb03a701a2405460eaa074f000081a8c0f2a04e7021b81e04001a00110113802440d3e076703b481a440ed6068f03b682f0416a6075301ab83fe40f4601090733838fc11f1011183a281d1c101e06ad034e81abc01c20fcb03a981d3c0ece076b034c80f44004a0267000480d5c115a07a308178362a012306af034e81d9c0ed6069503c08139c131e0fad071c80f4200ff074503a3800440d5a048504078123c0d420125000681a74092a068d038181a441a8e016307d88011400020227035781a8c1f9606cb03898038400fe06b1008483bec0122015705e1836320213000d034e81c0c00020011011381abc0d2600ef8061833020123076b000681a7400020011011381abc01c2076701e781ab402c6074503a381214101e048f0350804940d960713003f81ac4092a068d038181a441a8e0479041381a2c10520fb1002281a8c0f2a0fcb03c283bec16b2011d00ab8061c12060baf0168800741b920027034c8063406ee0d3300c0401fe092a068d038181a440e8e074506a38123c0d420479041381214101e0fb103a883f0c02660723057c835ac1cfa0697005481a4c0a0e0bbd03f1401160d5a000100088089c0d5e000d034e81a8c0f2a0fcb03a381d140d2202fb017283634126e0695045a83f0c0d9608250022812541f620479024781a34104e06a106a381c0c1bc10045800081a8c008a04d303a381d14001a069d00088089c0d5e02e5049b81ab40d2204dd05bd813a41f9602fb06c681a540e2606cb0077815d40af6102f069980e0c0d3200250029805f4012203b707e280212008b074503a3800040d460795000681a7400220227035780bec1f9602e5049b822d4104a0fc30369836340d2a0713017e81ab40d3e076703b481a440ed6068f03b682f040089) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1035181d4c0e9e07030063800440de6076303c981e440f120ca5035481a940d2a0f69001f801bc09e60db903e4838e4051e063b003f81a6200df074703a2800341046069d0180829641dda1007012683f6420b60692801fc1a840d52069d052c81d1c0e8a0823014e80a9c11620115015c83bb20023069d006381c0c0d22074703a28351c001a) (ReplayFast.packedGroup 1 0x3f8731824dc0ec60fcb0652800fc0d2a006f042d813cc1b72098f01478160c0b16102700c7c12040af9001183a381d14001a0823034e80c0414b2))))
def a12 : List (Nat × Nat) := [(6,0x78822c0d0005), (8,0x30011607d03c81a0032005), (31,0xf0070035c1a20cd064030013208b043021010007d03c81c40d006102c014009e04101c00c0040005), (34,0xa483c00f207103601a00a0041), (55,0x1f80c004581e40d005001c00b0040005), (63,0x30016807d03c81040700350180090032005), (72,0x1f80f1066830011602c), (119,0x30015008003e81a008202d0148080032005), (132,0x3c01c20d506802b41160790340130082008), (136,0x7c83c01b00d005882b41500a0045821810808003881a00c004101f80f4070005), (144,0x8c83800fa07103081600aa020), (168,0xe004c01f40f207103081600aa0380100064010005), (190,0x7c83a016a0b00548290110028), (198,0x6a02100e805c02b815408802400a0030010005), (199,0x8003e41ec0f4074035c170099), (241,0x2e20e0068022c10007d03881a00b0020), (288,0x1800ac04001b00820350168080032005), (307,0x1c20c004582000fa06802800e0040005), (330,0x2f00e1068033c19209904582000f207403401800ae038)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69103b581a3c0eda0bc105a98390c1b3e07e300628031c0d2608f903b881244107e0e0907a78209a01fb074503a3824e404ae0f4b0130809541046069d0180829641f96069f03b381da40d22076b034781db417820b53038383da404c606b107f3807d4036e08f30478823b416e608f7047481acc11fe08fd007e8045c015600c900628031c0d2608f9058d827841276096306094098e0d3a070703a281d1c1272025707a58095410460301052c83f2c0d3e076703b481a440ed6068f03b682f0416a605a707b381d3403ba01fb03528098c0f4e051704128336c1a8e0cd7055e823e204c701fb035281a740e0e074703a28208c06020a5907e581a7c0ece0769034881dac0d1e076d05e082d4c04920e43066d81f8c1a8e0b7d019c823e416c207710248820fc18b604cf063c8209a0493069703bb801d203f7075103aa812bc0a2a040d02214077616f20c4680c0c1d1c0e8a000d041181a7406020a59000081a8c0d3e068f03b481db40ece076b034881aa40e0e0f6900bf8098403de01f1039a823cc11e208ed05b9823dc11d206b3047f823f403aa01db00ee81be40d4e0821049b824940f120f5b066b8102c0fc1017f834e81c1c0e8a07470008824e4001a0823018082964000206a3034581d4c0ea2074f03b681d540d220ae1002c803541c860bab075c825740fc60821049b81e2416aa043f021b8397c1eb2082704078080416fe0e8701ff8103402130b7904d98310a01ab0001035181d140e8e0011049c800340d3a0a59041180c0415c20059012281a5c1e1200d5003a8410201ab0f6903a281d1c00220939034e800040d46074f03aa81a440ec60777056681a4c172a0d4d0062807e420610075834b81a7406021013071b8300c00d300ab034d401661ed2074503a3800441272069d000081a8c0ed2076703aa81a4402ae01ff002ac2e54114a0c6b03c881a8419ae0ba0801fc1b2c0e8a07470008824e4001a0823034e80c0414b20001035181da40ece0691001f81d8c0f26079103c481aa40d4206a5038383da41cc60cd7066d824dc0d2e0f73002a80914179a101301f08046403fe0bb10470401560d3a070703a381d1404aa0f6704a480cd40fc5003f83a281d1c0022093900068208c0d3a0301052c800040d460fcb034f81d9c0ed2069103b581a3c0eda0bc105a9800fc015600b9006480314018e07e3034c81a4c11f209e1060980154103e0e0905e383c6416420b2303b8813b415c2082705c280b7409220c2b0607812d41e9d0055834f81d9c0ed2069103b581a3c0eda0bc105a981a74007e00c7047c8337c01920747006281d141f96069304f0802ac182606cb0008824e4001a0823018082964000206a303838016404c2024f05ca831ac09ea0ba9002a81aec047d0059834e81c1c0d3e076703b481a440ed6068f03b682f0416a6003f0063823e419be00c903a3803140e8a0fcb03498278401560c130365800441272000d041180c0414b20001035181d3c0eaa0245057082b34172a01ff00fd8046400d20075002c801be0d760920801fc1d140e8e0011049c800341046069d018082964000206a3001f81aa40e0e0f69008a807fc04aa0b950570831aa007f06cb03a281d1c0022093900068208c0d3a0301052c800040d46069f03b381da40d22076b034781db417820b5305e38388415c20ba9012a8095c00420115043583d2c0d260fbd037781c1c0e060777047c8209409220c2b0704803ec181e04b5049b400460e8e074500068208c0d3a0301000081a8c0d3e076703b481a440ed6068f03b682f0416a60011047c8337c007e0249014a801bc0dde06dd03838207c01aa069504e980384130606c1036280084004a0255012e80a9c0d260fbd034c821ac0eee0de305918209404c6017f007d80a3c09460937024a82a0201ab068f034881d9c16a6069d003781bfc11f60769037d823f411fe06b3047481d1c0e8a0707040f81b8c0dde02950124800fc0d3e076b03b682f04002208f9066f8003410460301052c800041cf6010907768203c04ba02a701268098c051e0293014b83bf401aa0693047b800f416e606c10362823b40302017f047881cdc11e5029783a381d14103e049500068208c00020e7b07768095c049a025d0163809540d3a0a590351821ac052e04a306358132409ee05ad075180af2052f074503a38203c001a0823000081a8c0ea2074f03aa80aec04360437069d829cc02fe080d0360800f40d25006f814a80924007e069f03b381da40d22076b034781db417820b530008823e419be074703a2800341046069d018082964000206a303a781d5404ce0ca503548078c0d2a006f070683374159a02b7058f82e52052b0249001f81a7c0ece0769034881dac0d1e076d05e082d4c002208f903a381d14001a0823034e80c0414b20001035183f2c0ea2074f037381bac190a0733039881c9c103e07e10496833a40ee209ef0764812441b1e0be104138098c052a029d015180a5c18ca0115077b8045c0d2a0693073d81dd4007a0825036083b541db202a582518293a0493003f034f81d9c0ed2069103b581a3c0eda0bc105a98004411f2074703a2800341046069d0180800040d460fcb0055802e4019200c503f181a640d260b4f062e820141dfa0c13034a80864020e06eb064281ccc0e620727040f81f8419d2077106f182c8c1d12049106c783164104e0263059c8001c04aa025d046883b64126e04a3025781332020f074703a28003410460695010c81b2c0d3a0693077e829641f96098305d480944049e06bb00138015406920933011f81b5c0e0e0107040f83a2400f1023f812a82fcc0231003f83a381d14001a0823034e80c04000206a307e581da40ece0691037981d740f26079103c481aa40d4206a503838335c007e00ab005c80324018a069903498201418260e9b034a400fe0d3a0001035181e4c0d520707034f81d9c0ed2069103b581a3c0eda0bc105a98004411f20cdf037981d1c0e8a000d041180c040f2206a1066b81e240d4a0a05035382964007d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x69903a381d1410460301034f81d9c0ed2069103b581a3c0eda0bc105a981ac4036e06d703818042c1e9a08f9061a8382405220271013983f22036f06b103a281e4c0e8e0823071081a7406020a5900db81a5c051e0693006283d22051f069d07e581ddc1c7e0fbf0131c03141b5501b7835881e4c0e8e0745041181a7406020a59034f81d9c0ed2) (ReplayFast.packedGroup 0 0x5270c2b05fe81a3419560d470148c001420f101b783c981a7401ba))))
def a13 : List (Nat × Nat) := [(8,0x18008b03e81e40d0005), (31,0xc0056022c0f206802800f005a005), (42,0xb005201fa0ec066832814409e04e022c10c08403c81a00c20580280130082005), (44,0x141076030011607903401840a0005), (52,0xb604581e4082039), (55,0xb081400600250100038018005), (58,0x2800ff077030016008b03c81c40c202e), (106,0x170060022c0f2068030814005c005), (126,0x5a70b883c01d40e407083701a00c005e02d415808b03e01e40d006102a814007400c), (131,0x3401800b805702b011608804001f40d005001c80bc050005), (132,0x7f83f41dc0ec07303901a40ca05b82d41540a2), (191,0x17006002d411607903401840a0005), (192,0x169c1c00c005a822c0f206802800e8018005), (219,0x17e0bc05001fc0fd078038419a0c9060022c0f2068030014007a02d), (238,0x8003fc1fa0f007503981c80bc05a82b014407c), (253,0x3fc1ce0e1068033c19208b), (287,0xb8830010005002080f006002f0158080018008), (292,0x2800ff077030015208b03c81c40c202e), (305,0x1d00b004c01e4082039), (327,0x5001c20c906002bc15208b03f81e4060020), (328,0x11804c01e40b00550208064010005), (329,0x4602000ff07e83841b80d406803341920a204582181080790300154082005), (338,0x7e03e01e00e106c034019a0c005002000c005d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x823035480bfc0e66017f00008017c0d46075103a781d540302093900d582b8407e60bab075c8370c02c2082100fc83a94087901ab83a281d1c1f160779041281dfc0d2a069103b783cec1a9a0783037881d2c0d5202ff039981d3c0eaa02dd013080934049e0f67002182a5c0d6207e307f3808c412a6083b04138370c1a2604f504d3406061f16077f034a81b2c0e8e0745034881dbc1e760d4d03c181d2c0182000d041181aa40e660fcb074c8260c0d320f7f024c8363c09d6091880bfc000400be001103a381d14001a0823035183f2c101e0ceb07b781aa40d5e0733017a805fc01820f8b05f081e0c0efe0f7707bf83a640c620c55034c405fe0e8e074500068208c0002080f072f83dbc0d5e021b067581aa405ea0733002f800441f96069103468351c0e0a01e307508090c1eee0d8100fb81c3c0e320695034982d7c0e9a069b06fa83e241d65005f83a381d1400bd0051800081d1c0e8a017f00c08014400bf0cdf07b481a34103e01ab0764401460022074703a28003410460301002881abc02fe0181013881c6c00020293037081ccc103e07730764800fc052a078303bf81a4c1d9a069508348017c1c420a8c814ac1d1c0e8a000d041181ccc103e0773071e83edc0d1a0005032340a4e0022074703a28003410460301002881abc02fe01810138800040d460fcb03a781d540d22029307c581a3404c60d47014a833741b02021b056683dec1cbe0e39069c828e408020d93034c40a560d22074703a2805fc0302001107c581a341a8e0fcb01318003410460301002881abc04e2000101258078c1b3a0ec88149c05fc00a2074703a2800341046071b0180800440ebe078307bb800fc08bd027183a381d14001a0823034f81d9c0ed2069103b581a3c0eda0bc105a981b740dd60703047c803041f16077f04e981a520303017f002881abc0e8e074500068208c0602000103b481d9c0d2206a1066b81cc41e8a0181012b806dc0286070700818207a0303074703a28208c0d420731035780c041eee018080dbc1d1c0e8a000d041181a840e62076703b481a4419ae0001012b8078c0206014280c0c1d1c0e8a0823035081cc40ea6074f066e8360404360ebb034a83dec0f46035280bfc1d1c0e8a000d041181c6c06020011000081a8c0ed20767034881bcc0ec6079303c881e240d5206a1035281c1c1ed20e63066b824dc01aa06bf00a1803f604ae0bab05e68031617d606968028c1d1c0e8a000d041181c6c06020011000081a8c1eca0051035481c1c018a076303c881e241cc606a5049b803540d9600e3834a813cc179100d583b381d1c0e8a0769034881a8419ae0823035481ccc0ea60751066d81a5c07b2035d05e68098404ae092500f8805bc028900c583a381d14001a0823002881aa40e660707000883d940e360301000081a8c1f96074f03aa81a44018a069303c1803541ede0f8b040781a3404c60d470071403560e8e074500068208c00a206a90399800441eca071b0180800040d46076903a781d9c0eaa069103508335c01aa005583b381d1c0e8a0769034881a8419ae06a303a781d5400a900c5800883d940e8e074500068208c0e360301000081a8c0e9e0755034883534018a00fd002ac10ec00aa0438807ec03140d42074703a281a441a9a000d0411801440d520733000883d94000206a303a781d5401ab0acd07bd8397c172a0d3b06ea40316018a074703a281a441a9a000d0411801440d5207330383800441eca071b0180800040d46074f03aa83dbc101e00d507c581a3401c70d9d00fb8092c01bf01ef05708370a01ab00c503a381d140d220d4d00068208c00a206a9039981c1c0e360301000881e0c0ef20e9d076683dac104a01f901f983ae41eb10051800883d940e8e074500068208c0e360301000081a8c0d6e069103b981e4c0b820bc7078c839ec0d2a06cb001f801441a9a1069002a83b24080200d307c5830ac0f06073307b580a8201a70745034681c0c1bf50055827681d1c0e8a06a105c281cc4175a0f0a8028c00040d46079305e3813b40ee6074703a28003410460691034983cec0f06068d07db83c141a8e06a1012b8040c1785003f834f81d9c0ed2069103b581a3c0eda0bc105a980314018e0f3c8008c1d1c0e8a000d0411800040d460fcb034f81d9c0ed2069103b581a3c0eda0bc105a981a7406020011049c800fc0de60c85039981cc40e4e081f03f082f1c19d204f5041380144167202dd002a802ac019200c5006381a4c11f209e103b8812441c120c31060982a240d62098b01388232a00ab074703a2800341046069d0180800040d460011049c800fc0de60733040f82f1c09ea0051059c809541cf60695026b83c640e6207e101ff832140dd60a5903488233c022a0699007180154126e005982d3807ec03b9005583a381d14001a0823034e80c04000206a30008824e4007e06f303998207c178e04f5002882ce4049a0255039881f840dd606e7052c8319c0d2e028f08184014616a6069f03b381da40d22076b034781db41782074703a2800fc0de6000d041181ccc103e0727039881f8419d2082707078000400220939073d81a541e3206a30250832140dce069d0180829640ea20755074481a5c1c9a0f09035884104087e027103af81ddc082a0693026480084018a05bb0616400fe0e8a07470008824e4001a0823034e80c0414b200010351800fc0d2a0e7b0279801540d52005901228035402fe0707011a808e412ba06990410824dc01720789008a83d641fee01f9057581a4a007f074503a3800441272000d041181a7406020a59000081a8c007e0e7b027981aa400b20707002a8337402fe005107b881a6200ab000103a281d1c00220939073d81aa41ed206a3027981a740ed2076703aa81a4404c20257002a400fe0d96074503a3800441272000d041181a7406020a59000081a8c16a607670348800fc01be00dd00718034c11f6069900c081e4c09420bc7026b813b415c20255016e8092c054e025707a583b241ede00fd00db8169c0525) (ReplayFast.packedGroup 2 0x6a303a781d5401960db1006fc054403ee024b006f824e202c3068d000881d1c0e8a000d04118195c0d25015d83a381d14001a0823035480bfc0e660011034881dbc1f160f3b037881e0c0ef20d4d0412805840e0a00cb00ae83a741d9a0fe700fc80934126e0eb908044058600220f8b03bf81a540d96074503a381de4104a0783037880304001a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x705034881d1c0e8a0d4700068208c05fe073300008017c0d46074f03aa8037c06d501818354805740d1a0705034881d1c0e8a0d4700068208c05fe073300bf8000400be) (ReplayFast.packedGroup 0 0x1bf))))
def a14 : List (Nat × Nat) := [(8,0xc004581e40d0005), (31,0x3401820a004581e4082039), (40,0x8b03c81a0082005), (42,0x3f41da0d0064022c1000710340160098030), (44,0x3fc1fa0f007503901c20d006783241780b5056028811607c), (47,0x1a00c904581e40b204c), (98,0x1fe0ee06082c011602e), (105,0x26011607902a81100820380120030010005), (106,0x1fe0f007003201820b004582000d005802780c004000c), (111,0x1c00d0064826011607903401840aa0380180064028005), (113,0x1fa0cd06082c011602c), (126,0xa483fc1e00c1058022c100071034014009e030), (174,0x70034019209904581e40d0005), (176,0xa804c022c0f206802c0080028005), (191,0x34019208b03c81a00a8005), (192,0xe0068032411607903400c0052005), (219,0x2e20d0064022c10007d0340160040005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x700018279c11f2014f012b8323c019e03ab037482ee41f6500d583b381d1c0e8a0769034881a8419ae01550129805141e1600fc8058c020401b2076703a381d140ed20691000081a8c015e079103508335c001a082303c981aa405fe0f6903c481a940ec6075d037981d8400a2001105a981a3c01ae08e90359823fc147e01f106d28076c126e08fd047d8071c0dea0939066d803540b520697005882fa41c82024b00dcc3acc0d1900d7834c802940102076703a381d140ed20691000081a8c015e079103508335c0f2606a907b481d8c0eba06f300088003401ae093900dc810ac02520ba305e582f220373074503a381a64014a00d7049c81a8c094e0823017f81d54114a04f3027a81a540e2a024307968092c049a01b901d580daa010300d903a381d14001a0823000081a8c015e0793035480bfc1ed20081041d406e60d3200a5035183f2c0e8e074503aa8129c114a00d7049c813cc09da0695067d80d14069a09fb055d4035e0d32069f03b681dac037208f30478823b416e608f701328035c0109016f80f8805bc1249016d835480bfc1ed206a307e581d1c0e8a0755037481c3c0e2a07190576805841b4a069503498129c126e0df505af822941a1a0699034d813cc014a07c50357403f60d52074703a28208c0d460755006781ba40e2a0aed00f881a54094e016d0452829bc167100cf83a381d1410460bab006781a5a01b3076703a381d140ed20691000081a8c015e079103508335c001a082303c981aa405fe0f6903c481a940ec6075d03798004403fa020101308050c13ce0bab036281a5c016200cf812281f3c1e1200bf85f5824da0163074703a28208c0d5202ff05d583da41f96075303a781c540e320161034a81a4c20260df505af808dc0d32069b07aa82ce4014a06af027b80994142a03508040c1d9c0e8e074503b481a44000206a3005781e440d420cd700068208c0f2606a9017f83da40f1206a503b181bcc0022069f03a981d3c0eda01db00ec807341ca2093705b8823ac11de08f5035a802040402026100a18051417560127009a805b40d2e0f730122835ec1eaa0b3901ec81c540d2606af080981a54066e021b01088144417aa03528040c1a7c0eda00010351802bc0f2606a903c481a94039a08f30478823b416e6074703a280764126e000d041180bfc1ed20791035081d8c0de6001105a981a3c0ed2076703b581a4403de0e910576828fc11fe06b30474823dc01fa0011034f81d9c0ed2069103b581a3c0eda0bc105a9823e40182074703a2800040d4600af03c981aa40f1206a500ec824dc03a206a703c881a8419ae000d041180bfc1ed2076303ae81bcc0ec20051035b81a2c13ce01450756805b4101e0245023b8093404a60d0704aa81a640d3600a506388020407560089006c81ffa015f001103a381d14001a0823000081a8c0d3e076703b481a440ed6068f03b682f0416a6074f03aa802fc0d420cd7039883d14016206a9017f8032c04c2024d012b8050c028a0ead00948203c087204a700f783a4415da083b0377823e41e76017b00e881a9c08ee0e8f03fd81d241d9a0aeb00578033c0d3207e300bfc0c34072d017b83a881d1c0e8a075507874032e0d420f4503a381d1410460731006581bc40e1e0715034b81a5402f60f09080980f6402c20f5080bdc1d1c0e8a0823035480bfc0e9e076d03b381d5416720f55053781abc159a0e5f00e4812aa02c306f1038781c640d260b5f034d81a5c0dd206a9017f8325c07b206b1055780764045e027303e54032e0e8e0745041181aa405fe06a107a281cc40ea60751012180914017a00cb034b83c2406ba03d9080681ac20197074703a28208c0d5202ff035083d140e62076703b481a4419ae075103aa8360c1d720821021e810fc1ba20dd906e781e74146e0f5f075d81aba017b074703a28208c0d42073103a881d540ef20f770412801541b060eb90733820840f3a0dd08058c02fc0d420f4503a381d14001a0823039881d9c0ed20691066b801440022000100818050c029e0257005881a4c20d20719045f802f4015e00cf034c81f8c0196077f03bc81a54104a0e21033a4032e0e8e0745041181fdc1e8e06af0179809120163074703a280034104600bf035081cc40ece076903488335c1e8a000100818050c04ae014d000881dcc00a2075303a781e0c0ff6074904f0802c4019606e9038a800640d2a000300e781a620197074703a280034104600110028802fc0d42073103b381da40d220cd707a28000402060143012b802c40ee6078303fd827840e92014f03518032c101e0e5f00d5824e400aa04f3027a80b9c0d2a0247049b81b2c1d12017b034b80b5c15d100cb800881e0c04ae014d03a381d14001a0823039881d9c0ed20691066b80144000a0d9d06d681b7420c6017b035780bcc1b020243034a8086c173500b183b981e0c0ff609e1035081cc40e8e0745005880ebc0fc60f3901bf402fe002200bf03b98194c0e8e074500068208c017e001103b98057402fe0fcb034881a4c1a9a106900b083e2c0e96049103bf81de41b1e0695041281b2c1c420e890065809c412320247059c8392405ce06b08138c002409d606988065c00440d26106903a381d140d220d4d00028032c12220ecc80b0c00440d26106903a381d14001a0823005f81dcc02ba017f00008017c0d1a00050065805841d9a06eb06c38093402620f7b078c81abc035702f300c0c086c0485015d837881c641f6e0692805fc05fc0002005f000881d1c0e8a000d041181a8c0e9e0755034881aa405fe015d03468351c0e0a000500b081e0c017e070f038a82d7c0d2a069b0759802c403ee01510576824e401bf04f306e1402fe0002005f00ae81aa40d1a070500bf8001402c2074d000881e0c0e8e074500068208c05fe0733002881a8c1f96074f03aa8060401be00b1005f80ebc0fc6069904f6837d4065a069500d580984133a0e5500f7406ae0e8e0745041181aa40e660d8101f9824e40b520b42806fc05fc02ba068d00028037c0d51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd0008802bc0de60763035181e4c0f220789035281aa41ed2074703a28208c05fe00d9006a81d9c0ed2069103508335c0d3200a5006b802c40d8a00c100a18053406d500d783b381d1c0e8a07690348800040d4600af03c881a8419ae000d041181e4c0d5202ff07b481e240d4a076303ae81bcc0ec20011034f81dac0d1e076d05e082d4c0d16) (ReplayFast.packedGroup 1 0x3560ec20051000881a7c0ed6068f03b682f0416a602a7012b8050c028a0f0b035f82a5402da016f0382823e4016304770683402960002))))
def a15 : List (Nat × Nat) := [(64,0x8b03c81a00b8005), (82,0x35416808b03c81a006e005), (87,0xd004581e40d0005), (88,0x35c1aa0c105a8264110018), (94,0xb803c01a00c806082c41160800340160098030), (95,0xee06082c015e08b04302100fc02e), (101,0x2e00f007003401900c104581e40d004c), (103,0x2e00f006082c0116080034014009e030), (106,0xb885801c00d506883381900b5058028813c09c045822010c08404001e40e206803081600a004f0260124010005), (108,0x16104581e40d0005), (111,0xfd06803341940ad04601840ba055), (126,0xb805801e00e006a83101820b004582000d0058028013c098047), (174,0x1c20c9050022c0e2031), (176,0xe006082fc116079038816009e031), (182,0x1780b003801aa0c406082c014008b04401e40e20680278130080031), (183,0x1710b0038010006102c014009e0470180080018008), (189,0x34011606102f8138092047), (191,0x6b83541700b705a8280132018), (192,0x17007803b410007d03881a00a0030), (213,0x17007803b40fa07903881a00a0030), (220,0x8c026011605801b8080028008), (312,0xd8060828011608802a806002a005)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cd835181d1c0e8a082103c48208c04860245071083a240d2a0e4f027b83edc1ef603ff07344013e000206a303a381d140016082103c4801cc001a0823034f81d9c0ed2069103b581a3c0eda0bc105a981d440eaa004f037481c1404860245047c83e2c039a079d06e883ae403a30f09034b407360e8e0745041183aec1e0a09388039c1a7c0ece0769034881dac0d1e076d05e082d4c0ea2074f03a381d140d8e0d47075f81d92009f0001035181d1c0e8a000b041081e24002206ad00068208c1f96075103a781d540d22004f03f180e7403720073041281c3c12ba0eb90121824dc087a043f02d78230c07aa055b06ec815d40b420fb1022e81ee403e2080f010080ba4082a040d07bd835dc09e20b6c8039c0034002206ad000081a8c0e8e07450005820840f12004f03f1806e4073a082307e581d4c0ea2075501e9803f4048a0f0907a8810f400a2035f02d78156c1bb20073019a815d40d260fb1083482e34008500fd83a381d1410460715007e81a520373074703a28208c1e8e0245038781c6c137a06968027c00040d46074703a28002c1042078900068208c009e01b9041281c3c1d12024480dcc00040d46074703a28002c1042078900068208c0ea2074f03aa8036404860245071083c240d2a043d027b812ec1599004f800081a8c0e8e07450005820840f12000d04118013c0d2a07150122806e4039306970784801420373074503a3800040d46000b041081e24009e069500068208c0e2a0243010f8397c101e0983049c81d3c0eaa0acd0420800440d5a05bd03a8825741d7209370811810f4104e0dd90798807cc03ee0201017483e2c044201b88027c00040d46074703a28002c10420789000881ab4001a082303a781db40ece075500e4820940e1e095d075c8090c126e1023027b816bc104e0acd07bd8397c1a76080f06e18066c095601ef05e4808040d96004f017480884121d01c9835181d1c0e8a082103c48208c0ea2074f03b681d9c0eaa00fd01218091409ee0f0905668397c20460f51021e80144101e082701ec8370c033604ab05e4819140d5a0b090135834dc14c500fd835181d1c0e8a082103c48208c0e9e076d03b381d540e1e0715002883c24167204f705668397c179204ab0407802fe037a06ae8028c404c07b20f508005c1d1c0e8a000d0411800040d460bab0067805540d2e06e5037481c540e360719034d81a5401b206a900288002c101e0789072f829bc16720f090117802fa01b30011035681d1c0e8a000d041181c640d2603ad038a81a540e3606e90372800040d46077303c98171c02ba0e23081a8343c0d4201b5034c8040c0006009780a180226029a0eb28005c1d1c0e8a000d04118033c0e320693038a81a5402aa069b02f781c6c0dd206e505d581a5c0bd600110356800040d4600510407803640016079107c5833ac1ede068d035783ad41d6601f707504002e0e8e074500068208c175605eb034b8033c0e2a071b038c805540bde069b037281ba400a200d9040781a4c0d2a00110356800040d4606a1000581a341d6a0eb300a6807dc1e16014500a1803f40f2601028005c1a840bfe074703a28003410460bab02f581a5c019e0715038d81c6402aa05ef034d81b940dd20051006c81834101e0605000881ab40d2603ad02f2817dc0d2a05e9036c81b7c0c560625030f800040d460fcb034f81a240ed2075303a881d3c0eda0755034881dbc01820b4f075881234180209c10529817841bea0a6501a3818a40d620e1701948189c0d5e0617080c817b413260a4d049a80cdc155e01d90117822bc0c1606a702ed8291c0bc60f8d016d807dc040a01fd030a812cc0c3a0b390094817f402ee0d79027b8229416da03510253826cc078a0d2101ac817cc0bea01c900518292c0112000b004b834ba0393074503a38203c091a05f102ef80c7410e205dd00b6403660e8a07470407818240c0a0011035681a4c075a05f102f2817dc0d2a05e9031581894001a0823030f800040d46060307e5818640ea605e7034f81d9c0ed2069103b581a3c0eda0bc103aa8180416a6075103a783ec40c1e00af02ff81a84035a019f02ef823e413c2060b035381dbc01820eb1060080c741bea0a6501a3821c413820a5302f0818a40d620e1701948001c0bda0993049a80cdc0bba062703578185c03b2022f04578176c0bc60f8d030a812cc0c3a0b3902fe835e409ee0b6d030d80d44136603c501ac817cc0bea016d0204804a408a204490309817e401b1016d830d81d140e8e080f030481a8c0c060fcb030c81d4c0bce07550300817ec114a04a702278111c0c2200d98310803560c0e05d88057c3f2c0e8e079107c581d34147209cf034640146000206a3034f81d9c0ed2069103b581a3c0eda0bc105a981d1c0e8a005100d28069c0fc208f90052c1e441f150051800881ab40d2603ad034a81d1c0e8a000d0411800040d460fcb03a881d3c0d2200a5017481e441f16074d034681d9414ca0773052e807dc00a100a5800881ab4075a074703a280034104600010351805340402005103b981e4c1c4610350040c00141d65005183a381d141bd60d95049b808741271001183a381d14001a0823000081a8c0d22068b060d81da40ece0011005781bcc0ec6079303c881e240d5206a1035283da405fe0cd7004080144101e0dcb00de8095c12720bab006783d540d2e016107848404a00a300d903b381d1c0e8a07690348800040d4600af03c881a8419ae000d041181e4c0d5202ff07b481e240d4a076303ae81bcc0ec20051000881a7c0ed6068f03b682f0416a600d5005281f8c02aa02a7012b8050c028a0f0b035f82a5402da016f0382823e408ee095480aac1d1c0e8a082305d58033c01af0b5f0230403560e8e074500068208c000206a3005781e4c0d5202ff03c481a940ec6075d0379800441f9600d5006781c540e32069506fa81a4a01ab00d903b381d1c0e8a07690348800040d4600af03c881a8419ae000d041181e4c0d5202ff07b481e240d4a076303ae81bcc01a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x74703a28003410460001035183f2c0d2206e9038781c540e360719034b81a540d260b5f01d681a6c01b206a900dc81d640ede0a6503468000c14ba0eb30057803c2037306a901d681fec1382074d04f081abc0d42004f80d68078a00170011035681d1c0e8a000d0411800040d46000b041081e24009e081f03b9806e40d3601cd0387803640d2d) (ReplayFast.packedGroup 1 0x7360d5a074703a28003410460ea10759824e40b7a022080dcc1a3404ae024b0350806b401e309e707594036600e6000b0125800440d5a))))
def a16 : List (Nat × Nat) := [(5,0xb8030416008b04001a00a0005), (8,0x4581e40d0005), (39,0xb883801a008b04001f40e20680308124040019), (40,0xee07003401820b0057822c09c02e), (57,0xd006082c0116009), (64,0x11804c01600aa0370100064010005), (68,0xa482600b00370100064028008), (75,0x6402600d005802801240880370100064028008), (82,0x19a0c906082c013208b), (87,0xcd06483041600a904581840b2054), (95,0xfc04581840ba055), (106,0x8003fc1fc0fd07e03e81f00f707b03d01e00ef07703b01d60ea07383981ca0e407183881c00df06f03701b60da06c835c1ac0d506a034c1a40cc06583280d2), (107,0x30416e0b004581c406202e), (108,0xd006082c01160800340140062005), (120,0x14808c032013006802c01400920370100064010005), (126,0x17007803801820b0057822c1000680308138098031), (170,0x2e00f006082dc16008b04001a00a004f), (182,0x8003fc1fc0fd07e03e01ee0f007783b01d60e7072038c1c00df06f03701b60da06c835c1ac0d406983481980cb06501d80c404a822c0a804c), (220,0x5c419009804581a00c205001b8080010005), (228,0xe0068030416008b03881bc09c02e), (230,0xb004601c00c9060826011608003c01a00b00370100064010005), (232,0xef04581c40de02e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfcb000181dbc0762047f022d82d1c1382080f034c81a54001200a507a04000e002206ad00058172c0d1a070500d68000c1f46009500a68088413cd00038346806b40ece074703a281da40d220cd70000800440d5a000b02e58003410460305017c824e405d60937001781a6c0d46004103b081e24140e09c1058681a940d32069505dd820940da60003005181b2c145900418346806b40e0a076703a381d140ed20691066b80004002206ad00058172c001a0823018280be4127202eb049b800bc0d36004101ec820940e1e008307bd8397c1792005d00948203c0d960759020f8001420f602e88041c00440d5a0001035183f2c0e9e074503aa81a4409ae04ed021d82dec0872057502bc804a4083a053905b7401760d1a000103a381d141ef60e5f05e4834ec101e06cb000283acc008e090701e183c820083068d03b381d1c0e8a076903488335c002206ad00068208c000206a301fb8298c077e03c7034a81a640d9607150001800941d66005d04838014c025204f507bd400be0d5a0fcb03a381d14073a0b49046180f5407ee076102c38161418d5000b800881ab40e8e074500068208c000206a303b481d9c0d22000b01258093404ae002f03c981e440f1206a9035081a9419ae0fa3004181a340e0a01ad0043806e40286070f038a81f8c0d8a0b5f002081a520107074503a3800040d46002f03c881e4c0d52000b012b81d9c0ed2069103508335c05d2080f000881ab40f12009d023a8092c1f4606a503ae81d8404c2025b00068208c1f9600c1051281ac403b2022f075b8255417720083000381b7c0dd206d9048c822ac03e1009d83b381d1c0e8a0769034881a8419ae0827054a80216033e01448041c3f2c002206ad00058092c000206a3001781e4c0d520791035083e8c0e8a0747012b81d9c0ed20691066b80ba4101e069f03b581a3c0eda0bc105a981e240d4a0087047c811fc0d5e076103ae82174127605dd02468341c0d3205ed018e8001c0c1e00c102ef8094c049a0261012d80b7404aa000d041181a6c1d0a0083051281ac403b2022f009a822a4013a0919036a81b740d9201770535823ec0e720e95034b83a4c07f20ebd0075827ec010a0bef02a280a4c0aed009d835481a940d6201d900938050402ea0179036b81b4414d606b1034f81a3c0d12075703aa8071c1a5e009d013a822ca026b00010351800bc0f1206a503a381d14001a0823000881ab41f96069f03b381da40d22076b034781db417820b53000581e4c0f2206a903508335c010e08f9012583e8c0eba025701748203c091a0e85051281ac4045e01d9034d81d84063a02dd034481d5c0eaa0145078b8050c026a0707037e81c04024e027302de81abc1a62086d0050c027405950087812b809840e0a01ad00a28050c0d7e016e8041c002c049a076703a381d140ed20691000081a8c005e079103508335c0d3600d903ae8092c0f2606a9000881ab41f460fcb03b08095c05d2080f0050827b420c60347030781e240d4a025300068208c0d3e076b034781db417820b5303aa8177c11f20ac3018f83a14063a05ed034c824ec144a0007004f8020c0bba06b100ec809cc0b7a06af074c80ca4052605770227814bc0a8a0451004382294160a04d901fc82db4192e033701f140a4e005e075d00058092c000206a303c981aa4002206ad03c881a841f460fcb012681d9c0e8e074503b481a4419ae069b006c827b4001a1063041181d840f1206a5012b80ba4101e0a2503588076404e605bd035783a64065208af0313808bc0c3a061502fb8001c0bb6062904c980d1c13f605e302f0817940bde060902f8818140bfe0617016e818ac0c4a061f0301818640ea605e703aa818040d3e068903ab815c40aa6056702af811a41e2604630235818840c4609f5069882db40bfa05eb03038182c192e04d902fa80fe40c360e97007580d3c0bf205f302f48175a04e706ad07e5828940d62074703a28208c10f203f104a58159c192e09f50357402860d3e076703b481a440ed6068f03b682f0416a600a1005681a64158608f8806cc1a4c1d9a106900b5400be001602570126800440d5a074703a28003410460001035183f2c00e600d900178207c0ee605c700fa81a840206014300a383ec4027a0ec1035382a9c1dba0f37034d407d60e8e0745040f81dcc0ff6001103568171c049e024d00068208c000206a307c581d34091e068d034983b341e4209c707868030c1a6e07e3034c81abc142e01cd84dd82c141dbd002f806c8002c049a0261000881ab40e8e074500068208c000201cd03fd800bc1f16074d034681a4c1d9a0f2104e381c1401860d3703f181a6416920b47035881abc1fce0ffb013283a8403ea01bd0764409960d5a0fcb03a381d14034e01a10407835440d4d002f80e681fec01b2007300058095c049a024b000881ab4000206a307e581a7c0ece0769034881dac0d1e076d05e082d4c0e9e074703a281d540d4202e907d18203c1cbe0205047c8278401820f3b024683b340086002f03f180994033e06a702b280e5c0aee04510227810e204cb074703a2803640016024d00e681fec00020073012b80ba4101e0e5f0102827841d9a069f03b381da40d22076b034781db417820b53047c83cec01820043001781f8c0d420261000881ab4001a0823035181d3c0eaa014500a183c2c00aa0103021c81abc094e01e3041d81c1c02f60b49010ec07640d610205835081d1c0e8a000d0411800040e0a01ad00db80154127101cd806c801cc001602570130809740496074703a281bbc0eb2077303b781a34039a07e300fe81a84035a01430563805140d7e016f00bd407f6002206ad01ce81a340e8e074500068208c000206a307e581d3c0eaa01f300f883a8403de0f1d049c824dc0b7a084107b78213c11860221021c8203c104e053d000e834ec0ff901f387e581d1c0e8a0fb100d3806b4102101cd83b781a340dde00d900398002c049a02610125800040d460f2100dc80734034e00ae80e6c1dbc0d1a07730377800440399) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1035180c1405f202eb049c824dc005e069b000181f840f22022107b783e2c101e068d00d381c1401c60001035181e441f16068d003983acc008e00110356802540e8a074707b78203c001a082303a781d540d960715079081d340786005d0483810ec026204388001c1d1c0e8a000b00068208c05d60937017c824e4060a00110356800040d46) (ReplayFast.packedGroup 0 0xe0b96074703a2800341046))))
def a17 : List (Nat × Nat) := [(1,0x1f20c1058022c10207803401840a0005), (5,0x30416008b04001a00a0005), (23,0x2000ff07e830416e0b004581e0098040), (65,0x2000ff07e83b41a00b804581a0092005), (66,0x14806401a00c2057028012408c008), (67,0x1710700320100068030814009e0490180064010005), (78,0xa4035819c0c804581a00c2050), (80,0x17e07f02000fe07a03b81b80bc037), (108,0x12806082a011606801b80c0010005), (230,0x25810006082f416e0b5050022c0fa07102000c0052005), (249,0x7c833419208b04401840b2019), (250,0x2e20d0064830416008b0340180060005), (254,0x5802a811807003401920c105b826011608804001a00c20500180080010005), (258,0x5c41da0d0064022c10006803080c0032005), (270,0xfe04581840be04f), (306,0xd805c02dc16a08b03c01840b2019)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6b10744808cc20810047836081aec001a0003034e82964002206ad03a381d1410460001035181d3c0eaa06a9005681ccc0e0e05a3002b82b341b86004708178047c0d1a01a7044e80062008f06ad07e58020c0ae60095029d800940d31000980068000c0d3a0a59000881ab40e8e07450411800040d460fcb03a781d54008e06a9039981c1c060a0eed002b804341ede0acd020080ffc147208410024802b40b46011f02b9802ec0a760009034c4047e0d3a03a901db839940d3100bb83568168c0d520fcb03a381d14105e05730413814f4033608088056c1d1c0e8a0823035481ccc048a03ed035840256131e06948041c16040b0e05728024c00040d460747000181d14001a0823034e81aa4060a07330776804341472040103b481d9c0d1a0cef000281fec0e9a00488023c000c0d3a0011035681d1c0e8a000d0411800040d4606910764838fc0d1a0d4700028011c010605c9018280bec05da0939049b812841cf6104b05fe813240d2a082703658241c13bd008380238000c0d3a0e3f034681c0c00020ec90002800440d5a074703a28003410460fcb002481d3400ca005d08178030c015200b7060981a641d120805078d82ce200cb074703a28208c0d460eed002b82f1a00bb068d000281a440e8e074506a38208c1f9606e1064281cc4120e086706b38209a00af069d052c81d1c0e8a0823057083bb200930003034e81c0c0d22074703a28351c001a0a590411800040d46075303a781a4c0186003d008f82444022a06e10365829c41c1a06948023c000c0d3a0e3f034681c0c00020ec903a381d14001a082307e5804c41b1e0f7b078c81d340d5e0693017d8086c01860b390005c3a2403a20fe28001c00440d5a074703a28003410460001035183f2c0e9e0691000181bcc0dd606ed064281ccc0e620727040f81f8419d2077302e3808841d92048f041382b741e1a04c9072481abc094606b101708002c1c7a0fb700fa81a340d26019d0834802540c8e057302ba802b401760d3303db81f8c0d320c2907a3815840a820131059c835dc16d9000b83a281d1c001a0823000181ccc103e0773000881ab40e6207e10247839240d620001035183c340d5e02e1037983b240b8e0221037381b841f96075b03c181dfc0ef20d8f034981a54104a1069071083a2412320b388001c00440d5a074703a2800341046000103488000c0ec606f103c181dfc0ef20693034a820941a9a106903658002c00ba0047003283ec40092005700a78093401b20937007580be41272010d00418397c101e0d3b017480884122100838000804340e8e074500068208c0d4604f500418091c0fc202350093c10541eb5010d835181d3c0eaa094507bd403ae0e8a074703bc820940efe0695037881d8c104600bd01218360c043e0f5b020a83dea01b302eb04ae4015e001a001103568000c0f060693083481dfc0d2a06cb00058017400ca004907d88011c0e8e07450348835340ef20825037881d6c0ec6075f041183f2c01b20ecd002181f8c00520057034681c14138e00c3034c801840d6202eb04ae83c5c0496025d0130807f40fc1006184618156c07aa039301b180fd200af00110356801941f62000b000181e0c0d26106903a381d140d220d4d03bf81a540de2076300068208c0002048d024c8203c0d420dcd01748002404ae0699005e80c1405f202eb049c8315c126d004987d881d1c0e8a069103c181a4c1a9a0779041281dfc0d2a06f103b18208c0d3e076703b481dac0d1e076d05e082d4c060e05bd02d781abc1eee06b1010c8078c049a024f01188015c0e0a00430024823e400c2048107458209a00cb004700058000c0efe0695036581e0c0d26106903a381d140d220d4d03bc820940de2075b000881ab4001a0823034f81d9c0ed2076b034781db417820b53003280c1c0b7a05af035783ddc0d62021901268093c04620057006c8010c0092006303f180184124a0e8b038281a9c12aa08f88023c002c0e8e074503488000c0f06069306a681de40efe075b000881ab4000206a307e580ed4076203a301ce838140d1a0699034d8011c14ba0fa3053f8203a00cb005d000181dfc0d2a06cb03c181a4c20d2074703a281a441a9a0779037881d8c0ebe00110356800341046000107e581d3c0eaa057300328087c04320acd07bd8397c12720d3b03cf814ec1cce06990110831fc12220919005a835641cea03f28032c00440d5a0fcb02b9815d40f6e000b03a281d1c00060779041281bc4001a0823000081a8c0ea6075503488019404860247054980be404720937049c8155c0a6e0b6d05bc8028e09ae09b28032c002c0006077f034a81b2c0f060693083481d1c0e8a069106a681de4104a06f1000881ab4001a082307e580934049e00d900218015c0fc60061003282a9c0ab60569041381ac405d601d3064a401760016000303bf81a540d9607830349841a40e8e07450348835340ef20825037881d8c002206ad00068208c000206a307e581a7c0ece076903b581a3c0eda0bc105a98171c1c420e89012380934049e00d907668010c00a6005703f1834dc00c2010d0031824941ce6070500f4823e4092a0575070e815a4192a06b08005c000c0efe0695036581e0c0d26106903a381d140d220d4d03bc820940de2075b03b181d7c002206ad00068208c000206a307e58207c0b8e0e2107448091c049a0257006c83b340fc60d37059a8209c15ba080f074380884091e0d8f048c4000e002206ad0006800040d46074703a28002c0006081f03c9801740d4201030051824e4131a0bc7078c8121409da0b848051c1a840e8e0745040f81e4c00e6077303fd81ab40b96082307e580bec045602e1049b8028c0d1a0d0100da80eb402860b0d012b820941d12070f01234028e0ee603b104f8820cc092a0854802ec00040d46074703a28000c103e079303b98002c002206ad00068208c0ea60751034880574091e0fb700fa83c340d5e02fb011580b841cde0247049b83a240083069701ec831a20007001103568000c0015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4d7027681a5416f60025009ac15d40af60383034c4011e0006074703a280034104600470776832140e66081f009882ce4009205190799404c60d5e069d03a981d3c0e8e074503b381dac1c42021b071c829c4023f03d1004a4011e0012000303a381d14001a0823000081a8c021a03ff051c8011c00ca04a105e3832140e6604f5054382ce40093) (ReplayFast.packedGroup 1 0x23c1fec0e660305020d8015c1ef50009800181a74002206ad03a381d14001a0823000081a8c1f96069100048011c060a02fb018480bb4103e0939049b82f1c1cf6))))
def a18 : List (Nat × Nat) := [(1,0x60822c0d0005), (4,0xb803601a00c9058022c0d0005), (5,0x7083401800b0054022c10007103781a0070020), (32,0x7f830416c0b005502a014408e045821810802e), (35,0x5c01e00d906803341920c005802801160710340184098041), (36,0x7f03841a00c0058022c0e206f), (43,0x17007803b419a0c004582000d0050), (46,0xf006c032413008b04401540a204401c0090040005), (48,0x10007f83e41d00c105c02dc16a0a605001e0080036), (50,0x2e00f0070834018008b04001a00a004c), (65,0x7e83e41d00dd06c02f4170078), (74,0xec05e02c011602c), (81,0x3f41f40ee07583341940aa), (86,0x17007f03c01c00d004582000d0030), (93,0x7f83f41c00d806a02e013208b04001e00b80550280110040014), (108,0xb803c00fe07103401840a002f), (117,0xb803fc1e00d906082c411608003401600a004c), (134,0xfd068031011604c), (143,0x1f80ec06002e81680b004e022c07802c), (147,0x3fc1b20d0064831411604e), (152,0x7e03841a00c0058022c0e206d), (154,0x8003e41ec0e806c022c0f0034)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69d035683f2c0a76054f034c815d4016a055b046d81ac200b70749000181a740d52070703a381d14001a0823039982964002206ad07e581d4c0ea20691034b838dc18ba03350784835341de20a43075e8010c0d620d35077d83bf41fda093902a7815dc1f42056903f08317c0fe500238004804d4004e06a9009b8000c0d3a070703a381d14001a082303998095c049a0261012a82964002206ad000081a8c1f96069103498069c1a9a069900db8029c0fc600230086814ec0086057700148156c1f4206b103f083c7407fe0f228021c1d1c0e8a000d041181ccc002206ad024c8123405e10029834e81aa40e0e074703a28208c0e6606ad07e5815dc0ae6055b07d08400c0fc1002383a381d140006069d034980024026a00270354806dc014e07e301268069c0d32069106a6804dc0e0e000d041181ccc14b200110356800040d460fcb03a981d3c0d5e01e307d88016c0d2a0e39027781364004600e701aa80cc4008600630014801b401f201d982b08356a01f3057701b280e4a00db000d000181a7414b206930004809340e8e0745034883534034e0699009a8208c004e06a9039981c1c036e00a703f181abc00b6069503a981d3c004600e701aa80cc400860011009b81ab403c60fb1000081a8c1c7204ef026c8018c00520105012b809841f96076903b5801b407ca0b7b02ba815dc1cb6059502988203c16da02e9077a82d84082206a68036c1ab41f62069d035481c1c14b2074703a28208c06b603df07a881ac40ba60f2706f582afa00c706ad07e581a440d2e0e3700e382e0c07be05d302ba4008e0012013503a381d14001a0823001381aa40e660003034e81c1c0d2601b7005381f8c0d5e005b034a800040d46024d00d381a641c7204d90277829bc002206ad00f183ec40d220d4d009b80984058e0255052c83f2c0d3e075303a781db402320ee5069a823cc11e208ed05b98018c008606bd00118249406aa006d034b838dc1d7a07a905c1803ce16da00778298815da00db069d052c804641a6a074703a281f8c0d22069306a681ab410460fcb046882e9400ee093707ad826fc16f60e7102bb4018e0006069d069a8003414b20b53034781da40ece076b03488071c01e600f90036823dc124a08e90364825b200b7074703a281a440d260d4d01278093404aa000d000181a7414b2082303658086401c2002104b0824940232005b0031834d4038f0ed1034b406de049a069300d381a640006069d038381d1c0e8a000d041181ccc04aa0a590796804541c620fd8809bc000c0d3a070703a381d14001a0823039982964002206ad08178409c076e0f2d049c4009e00120011035681a7c0ece0769034881dac0d1e076d05e082d4c004e013700a2823e4076e103480a2c000c0d3a070703a381d14001a08230399804d404aa00110356806e4205e00b7034c8071c0d5e014507d88123c036d01c7809a800340006069d052c800440d5a000107e582f1c1c4a048f0102406e60d22074703a28351c026a024b000181a74002206ad00068208c000206a308268401c02ee010d0203834ea026f0003034e8009c0e0e074703a280034104607330004804d414b20693009b81a3401860f2d013381aba026f0009012681a4c034e069903a381d140d220d4d00068208c004e0733009a8095c002206ad000081a8c1f960771071f812540d420ead00818050c101e01a500cf8126c1c760543072d80c340d4e0463022c4009e00120135012b80934001a0003034e82964002206ad03a381d1410460001034f81d9c0ed2069103b581a3c0eda0bc105a98009c0d420cd703988040c0286014707d8804f40d4e01a5047c81dc40ff60b4d03a48069c0d3203a9009b81b2c204a002103f1824640622000701914069e001a0003034e829640e8e074506b081f5a026f0695034f81d9c0ed2069103b581a3c0eda0bc105a980024026a002703508000402060011035681d1c0e8a000d041181cc419ae025700a183ec4034a08f903b881fec0e9206a3070481abc169a0147009e81a9c1dba01370126809540006069d07e581d3c0eaa0e390277813641c2605ad03588069c1e5600a705c281f8c0872031102b2812e408d901a7834a800340006069d052c800440ea6074f0133800f4004603550073821ac01ee00fb082481a5a034b074703a2800341046073101268000c0d3a0a590381805dc0d2609c70061822fc0d320179801083f6202ef0255000881ab400020fcb03a381d14028a093902dd839ec14420175834a81a64029b06cb04cf405160006069d03818003414b20011035683f2c0e8e0745013383bf4205e00a9077d84042004f0009009a80954001a0003034e82964002206ad000081a8c0e9e074703a281d541d92048f071f81a340e060027021c83c640d5e014d07db83bf41dee0efb026083fc4126d0027800181a741c7e068d0381800440d5a048f000083b2400120135012a8003414b20fcb00a281abc004e069500a681d341dee00c3080d8053e074e080480a6c000c0d3a068d038181a440e8e074506a38092c002206ad00068208c0d2600c306b383b5c0d4d0027800181a740e060255000881ab41f96074504ce8223c00420027081781a4c0e9a034480a2c00040d460401071f81a34002206ad024783b2400120fcb03a2816ec09420e7b026481a540eb206cb04ce8267c00420027034c805f40d250135800181a74002206ad03a381d14001a0823000081a8c1f960691018280bec061202ed040f824e4126e0bc7078c839ec1c1204d7027681a540d1a0b7b036580504170a0d3b02478267c02690009800181a74002206ad03a381d14001a0823000081a8c1f96069100048011c060a02fb01768207c1272093705e383c6409ae04ed05bd82e1402830485042f4011e0e8e074500068208c0d42073103b381da40d220cd7000181a74000206a303a781d541dda0057003280434159a0e5f0354834ec1082080f03838069414ad0009800181a74002206ad03a381d14001a0823000081a8c0012048f07f28011c0d51) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x270354804dc0006069d038380034104607330163800440d5a000103b681d9c0d5e1007077e834cc10fe01bd00368041a03d3074503a38203c001a001100018002404c20135001381aa4026e025501268095c0046005b001481a740e0e024f0163829640d5a0823000081db40ece0063035783bf41a66087f00de83b7c00db0c6b053780aea00c7) (ReplayFast.packedGroup 1 0x6d80118016c00520749035683f2c0e8e074503b3807a4068e0c5d0036814ec0a9e069902ba82fec1fdd006d83a281d1c101e002303a480024026a))))
def a19 : List (Nat × Nat) := [(4,0x2e00d0058022c0d0005), (17,0x3401600a804c822c0d0005), (19,0x1c20d0058022c0d0005), (20,0x2c00f407803801b00d006002e016e08b04001e00d002f), (33,0xa4036413208b0340184010005), (35,0x5c01a00c804582000d0005), (45,0x58029014009403801700b705802a413208b04001a005c005), (49,0x14007e83d41b00c005c02dc11608003c00bc052020), (54,0xb0052028012807803801b00d406803001700b7058026411608003c01a0030005), (59,0x7c83d81e60e806c02e016a078), (121,0x3e41ec0ea07403981c80d805c02d4144078), (124,0x7c83d81d00d805f02e016e0b505302940f0036), (154,0x2e20d004582040d0005), (155,0xb882e413208b04001a00c2005), (160,0x7f83f41f20f607403841aa078), (162,0x171070834015208b0340184032005), (166,0x5c410804401a80b4032005), (167,0x3e41d00b505682a4110028), (186,0xb882d015808b0420110032005), (187,0x5c41c20d8054822c1000680280110032005), (188,0x17106002d415008b04001a00a00380148094040005), (210,0x2e20e106c022c1000680248110032005), (211,0x4a015008b03400d4052005), (219,0xb882a01160800340184070005), (220,0x5c41c20d0054822c0d005001c0080032005), (227,0x17c0b7058022c05c027), (236,0x1f20f7075039016e0a2)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6eb037381ab4092a069d07e58030c033a0d4103f1838740d620e03007d8236c023a018707778007c0316018280a1c001c027b0005062c404d600060017000881ab4000206a303a381d14001a0823034e8009c1c1206af003281bac204e0009002d81a4c0dce06e1024a83f2c0eb600e507648363c0ebe0a59034a8388402690129800b800440d5a049507e5800240eb600e5000083b241b1e06a3070481abc0e8e074500068208c0006069d001381d7c14b20c6b010d804a400ca005b059c81b840dce06eb034983a24204e069703ba81a54026b0edb001083304122600c3000380c720253001103568005c13ba05ad035881d1c0e8a000d0411800040d460e090357831ac043600e5000181a74004e000903ad81d7c14b202550127804a4026a077d071183bf41df60825076f81bac020e0c7a809ac093c0e8e074500068208c002206ad000b800040d460e090357831ac04360009000181a7414b20693009a81a5c0eea0695036583b6a026b0135012681a4c034e069903a381d140d220d4d012e80b7404aa000903af8005c002206ad024a8133413ba05ad03588262c000200e5008a83f2c0eb60ec906c781a8c1c1206af00068208c0006069d001383a24127a08db0468803ec0fc600c3016581f541de602ab01578001c1db20826809ac1d1c0e8a0691034983534002e00110356800040d460e09035780394001a082306358086c049e012904ee816b40d62049507e5800240eb60ec906c78000c0d3a002703af829640dba0703076d80c740eea0fd7000382094021609190744800d6006a0ed28094c00040d46074703a2800341046001103568000c0d3a0027052c840bc204e03b7036e83f5c057d0115835181d3c0eaa00f7824d83a7a01cb0017000881ab4092a0001035181d1c0e8a000d04118000c0d3a0027000481d6c0ebe0fcb03b481d3c0ece0755034881a84008e0cd703988040c049a025700d28051c0286013d03538039409360cc7021c831dc0d3200f701db8069c0d2500f7818e80c7c08a2046702bb40396002206ad000081a8c001a0003000481d7c0eb6001703a381d141046069d00138011c04aa049503508040c034a073103b381da40d220cd7012b8050c028e013d035383b74022a05ad035880b74058e0e09035783f2c16a6069f034781db40ed60c81034d803dc15a2069901d483114063a00070094815dc0ace0467066c83344099a01e505ad8128c11d206b3047f823f411f606ff007282caa0253076703a381d140ed2069103508335c0d5e0823035181d3c0eaa0d3302a082e141d76043902518326405760695077e81dd40d260c4b0412404560d5a0e090357812540e8e0745041181a74004e0fcb03b382c2c09960bc50640812b40d62069b066c803dc0ace0ad102ba80446075206988013c1d1c0e8a0305017d838bc103d0017800481d7c0006069d000881ab40e8e074500068208c000206a3000b8207c004e02fb0184824e415ba010d025082f1c099204ed024782e12004f074703a28005c103e0003034e81a340e06069106a3800240eb6075f000682964002206ad0411800041f96002700328011c190a073107648123c14f60d8f04138016c0d2600c3002e8359c0042011d034a8045402220116802dc1d1c0e8a0f7904114009e0e8e0745000b8207c0006069d034681c0c0d220d47000481d6c001a0a59000881ab41046000107e58095404960027064281cc40fc20a7b07648123c104e019d06b3824fc1c0e102f006181f8c0d3208bd071281a4c007b06b107fe81aba004f025703a381d14002e081f000181a740d1a0703000481d6c0ebe001103568003410460001035183f2c0032077d00dc81ddc1ffe102f0061802a4016e0825056e81f8c0d320107040782cd41272082707128123c1d0d001981268000c0d3a0703034881d1c0e8a0d470006829640d2601a7006181a6402f2003c800bc1a340006069d03a381d14001a0823000081ccc060a00170032805140045001783a381d14001a0823000181a74060a0733034681c0c0d220d47000481d6c14b200110356800040d460fcb03a781d54002e0eed002b8011c015a010d07b782b3403e605a3051c810041082000500f78202403ee053d000c83acc205e08c703f14005e0e8e074500068208c0006069d018281ccc0d1a070303488351c0012075b052c800440d5a0001035183f2c0ea207550125809840046077d03bb81a54104a06cb05d282084002e01f30750807c41e3a093906ec824dc021a044102d1828e4082a0a2104a181a62002f025703a381d14001a0823000181a74060a073303488351c14b20001002d40026001a0003034e829640e8e07450411800040ed2076703488002404ae0135001381aa40e6600170346833bc1a8e07fb001181d3400b706a1010283ab41cbe080e8011c000c0d3a06930061806da002f0003034e8009c0d52070703a381d14001a0823039980024026a0257012a8296400460043009481abc200e01e3077e8005c1292005b03f1404a600120257001381aa400860135009b8000c0d3a070703a381d14001a082303998098414b200110356800040d460fcb0086804a4147203ff00fe8066c030a06a70800824dc0b46084e80fec1d1c0e8a0823035481ccc0d5a0fcb03a781d540d2201ef078e8370c126e04d700fac168c03d30b7b02ba404a60002010d00048095c004e06a90021804d4026e074703a28003410460733000881ab40d460fcb03b481d9c0d2206a1066b804a41d5a014304078067c1cbe0539020281a9c09ae006d86a9815da00870011035681da40e8e074503b381a4409320043066b81a8200b70009012a80984049a0257009a8009c0d52013700118016c0006069d038381d1c0e8a000d041181ccc058e0a59000881ab40002002900368150c0a7e0545034c807a40a7206a103578401c03c60efd004f8067c1df60f01008c407a61cbe06a303a781d541ede03fd0357810e41dfa021b064f401b6001a001100018002404c20135001381aa4026e025501268095c00d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ad024a83f2c0012075b07648363c1c1206af03a381d14001a0823000181a74004e0a5903b48019400b606eb064281cc4204e0a8b02118209c085e013503ba83bac104a0b39071080844042a0143000f82c6c12760cf1070e81ac401f6011d046880ac4055a0147876c8051605b209c8808ec061c05a60ed9015482722003f074503a3820940d26) (ReplayFast.packedGroup 1 0x4d60eda076703b581a441d1200fb04e480b2416b602ab00f0823a411a206b3037f825aa003f00010351804a4094600e5008a8005c0022))))
def a20 : List (Nat × Nat) := [(4,0xd0058022c0d0005), (11,0xd004c022c0d0005), (12,0xb882a01160800340140032005), (15,0x5c01c20d004581a00c0005), (17,0xb882a01160800340184032005), (19,0x3e419a09904582040e2041), (26,0x17106002b810007f037010407803901800bc052025), (30,0x2800fe07e030015208b0400104060020), (33,0x5201b209904581a00c2005), (45,0x17007803841a00b1054822c100068), (54,0x1f20f407503a01c80d806b82e0144078), (114,0x3841a00c804581a00c0005), (123,0x7083541a00cd065032411804c), (136,0xf905c8264116034), (138,0x1c20d5068032411604c), (142,0x2820fe06a02000fe07d03701b40b805702a811007c014), (148,0x3841b80d004581a00c0005), (154,0x2be85f82800fe070834018009e04582000fe07d03b01d40e2057021010405e022), (158,0x70832417009904a015402a005), (161,0x708324170099045815402a005), (162,0xaa83f810007f03d01b80ae03e), (163,0xfe06a02000fe07a03a01b80b805702a811007c014), (244,0x2000ff07c83a81d00e406c02e0144078), (250,0x1fe0fd07c83a81d00e406c02e0144078), (254,0x2c00fd07803901c00d806803341920b804582000f006802c0154060020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d105fd80ce4126a07a106b8814bc16da0861077f83974131d000d8383840bc14b2074703a28208c04c2025507e581a34018600a9005b81a4c0fc6069902b2800340ff6074d0350806b4002e0aaf049b8007c08ea080f06f6824e4004305a3043a4007e1f96074703a2815d40aee05a302a1800660d5e0d9504074005e1f9604790008c22f41c4a003c8006c3f2c0ed2076706778131c16690009838381d1c0e8a08230399840bc0002028b052c83f2c0d22075d000281a341a8e00c30054802dc0d260345060981a64064e06d304af81a52000b075d03b0840bc14b2074703a28208c04a20fcb02408000c018600a9005b81a4c068a0347049a81f8c18260699066280c440aca0d71046e4000e0902075d03b081c1c205e0261012a81d1c0e8a031f018881a6c014e009f04a481a4c0d320efd07f682b0c127204c502d18203c1bd606b08000c1a7c0ece0769034881dac0d1e076d05e082d4c0e8e0745000081a8c001a0823000881ab40006069d052c800140ec206f303ae81d8c0f26079103c481aa40d4206a5038380c1419ae1019035380024205e0017012b8021c05d208f90407811dc18ee085d034c80c441e290017834e81ab4205e0a5903a381d1410460fcb0776809141b0607cf011b81a5c126e0e3702d181a6c105e00a90346400260e8e074500068208c0006069d000081a8c000a0793035480c140f2206a103c481a940de6070703b381da40d220cd7080c81a9c0ec60a59000881ab41f96068b060d800241dda024506c181f3c046e09370809821ec1806080f00ab83b2a0013074703a28003410460003034e800040d46000503c981aa4060a0791035081e240d4a06f3038381d9c0ed20691066b840640d4e0a59000881ab41f960255012b806dc022e02e908038403c101e087b049b400160006069d000881ab40e8e074500068208c000206a307e580024002e0027000c81aa40e660707000282094003e077d01db81a540042100706cf80434126e05a304a5820bc101e082700cd80094008e02570743400960e8a074707e58208c0d520733034e81c1c0d5a0027080380edc1296080f052c8126407fe01fd0510807fc119e06988010c007c0e8a07470002820940006069d000c81aa40e0e000d041181ccc000206a3000881ab4002e0027000481d6c0ebe0a5903a880084021a00250023802b419620d83024c80ffc0b460f5b041083fb4081a0f068012c0024003e077d034a81b2c002e0011035680edc003206a903ad81d7c001a0003034e829640e8e07450411800040ece024f012b8010c00520699005b82934004a00dd018e8014c1026021f072f400a6003206a9000b8095c008602610010800440d5a001f01db81d140e8e000504128003410460733000081a8c0006069d0013800240ebe0a5907e581da40ece06910510814ec0b46002902bb81ac40d3602790054830cc15860fe7040781a8419ae02e88010c005c002206ad000f80edc0012077d03a281d1c000a082500068208c003206a90399800040d460003034e8009c0eb60a59035783bb41dfa0107012783b7a003f0003034e800640d52070703a381d14001a08230399800040d46001103568005c004e000903ad81d7c0ed20693000f83584018600a7034c81f8c1de60827001081abc1dda0261012b83bd400860c7c8010c1d1c0e8a000903ad81d7c0006001f06b081a640d26069d0061800440d5a00a703f183bcc104e000d0002833dc003206a903838208c0e66000103518005c004e0a5903a781d5409e60acd072f82104101e019b00f78080404c2004300568168c0065001f83a381d140d22069306a680014104a0003034e800640d52070700068208c0e6600010351800440d5a001700138002414b2074f03aa806dc190e0f7700238015c048a0eb908118043414720dc307978209c03f20fd48002c000c0d3a0019035481c1c0e8e074500068208c0e6600010351800440d5a00170013800240eb6075f052c81a440eea0777034a81a4c0d96002106a68274c1272010d000f8011c015a0499051c810040b460033081882e3c1222069900038001418e90033834e81ab41f96074703a2840bc1ac205730011c14ec0d31001f800081d140e8e000903ba81a54001a08230365800640d520733000181a740d46001103568005c004e077703498008413a60939008681a441a9a075b03af8095c026e01b700118010c1e52031d069d8001c12310019800081a8c0e8e074500068208c002206ad000181a74002e0027000481d6c1f960019039980194049e0137000f81a5c0eee0179034983f6c036d001f800c800040d46074703a2800341046001103568000c0d3a0017001381ccc00ca013701268098404aa0707024a800240eb6075f07e581a44003e069300db8008c1a9a01a7072280c74127a0699035781f8c061a0e1d07798203c0d62082700de8066c1819001f8356812540d3a0a5903a381d1410460fcb001981f8c1c3a06b104688367c1dfa001e8019c1a740d5a074703a28252401ea0efd008b8007e127205bb07f640066002e0011035681254000206a303a381d14001a0823000181a74004e000903ad81d7c14b20fcb070481abc01ca0ec906c780454003e025501288093c02f20825009481a9c19d20727000c81df4076e0efd00bb83b7c1c3e0c8b0083800cc10d500198126800040d46074703a2800341046001103568000c0d3a00170013800240eb6075f03b381a440d26001906a6824f4190207e28094c1d140e8e0009000881ab4002e00010351838240d5e001f0127805e4104a024d012e80b74058e025500948128c01ca0115024a83f2c0eb60ec906c78003410460003034e8009c0d22018303be81a4c1a9a01a7049e81a640fc603a9070e8050c1db20d33009a815a40aed018383a281d1c104a06af0356812540d3a082307e581a5419ee0c9901db834cc0aee057302d681ac404ee013480bcc00340006069d052c81d1c0e8a082303ba81ddc0d2a06930070c03841dbd0135835881a7416a6069f034781da40269) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2c707e581d4c0e9e031102b2815d40aee054f0357834cc004a0e5b0407806f419320695071c8086c05760efd007381a4c06aa020f006180dcc125a03208012c40bc0516000d024083f2c0aca057502bb8153c0d5e0707052c81d1c0e8a0823012880984058e025503b381dac0d220699005b83ed4016a009f004581d24180a09d1051d8304c1df6) (ReplayFast.packedGroup 0 0xa60b46057703588159c114d00258145800340902102f03a381d141046))))
def a21 : List (Nat × Nat) := [(0,0x22c0d0005), (1,0x5c41f20d7068830013208b04001e00c204f02080e4060018), (2,0x5c41f20f006b83441800b004c822c100078030813c082039), (4,0x2e20f9078035c1a20c0058022c1000610278104072005), (6,0x5c41f20f006b83401800b004c022c100078030813c082039), (8,0xa003e41d00e106c03001700b705a82a411608003c0104060020), (11,0x5001f20e106b83001700b705a82a411608003c0104060020), (12,0x5801f80e006a022c10c08403881840b0020), (15,0x2c00ff07c83d81c00d805c02d411607803881840b0020), (16,0x7f83f41f20f607402d4152078), (17,0xfd07c83d4116034), (18,0x5c41f20f006b83401800b7058022c100069030813c082039), (20,0xbf04041fa0f907a03a01b00d705c022c100078038818409e03e), (25,0x8003f41b00c0054022c0f0039), (112,0x2580ac04581f40e204101800b4052005), (193,0x17e0be05001f80f007083401800b105702b013208b04001e00b8057)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x704138363c1db2004b00f380654027600538207820820097074703a28208c0f2e0e8903b8800ec094a04c902d381ac401f60036801dc1abc00730a9b0527400de0ee2079701648262c1092001786078175200130a5903a381d1410460251000083f2c0d3e076703b481a440ed6068f03b682f0416a6028b081780024103e00170349835841a9a020f00618029c006e0039034c81f8411f207e30247832ec0e960797062c8108c117a00070186834ec0d620919036a81b2c0d2a077504128007e046208d6800bc1d1c0e8a0009040f840bc0002028b052c8208c049e02510163809541f96069f03b381da40d22076b034781db417820b53001d8005c08f20011037781b740dc606d7038181bfc0df6010b047c827840fa208fb034d823f4013e08ff034c81acc1c4a014f047481abc0d2a0219002983c0c0d8a106303588411c068a09fb03bb80076113608248008c40bc1f96074703a2800440d36009f04a481a641dfa0e25049c4005e0e8e074500048207c14b20823012b8092c05ba025503a881d540d220827000b83ec4092a048f02428058c0d1a06a104078351c0e06073100928007402920133009c80644152a019303c683d6c087e06b1011983bec020a02c8800bc1d1c0e8a0009040f8000405160a59012a8005c0e0600a9000881f8a002f074703a28209c0002003b00048207c205e028b052c8208c049e0251016e809540d6e0fcb034f81d9c0ed2069103b581a3c0eda0bc105a981d4c11f209e103f3824ec19e208bd045c81ac4104a0231007d82724002206dd036b8042c10de0079003d81cf4126a0093038f82c5413a20349002581d8c0efa106306828388400a50011881783f2c117a06b1000883c441df5000988178000405160a5903a381d1410460261012a83f2c0d3e076703b481a440ed6068f03b682f0416a60733038380024104e001703f1803d4001e0699005b83584011608f904f083bec126e0e1d02ad815d40aee05a3035783bd4101e053f02978007c033e019903f082f84196a06a2800fc1a7c0ece0769034881dac0d1e076d05e082d4c11f2068b03a381d1403e20a23041e8075c104206a3060881e2417e1000f83a381d140fc60707081780a2c1046026107e581a7c0ece0769034881dac0d1e076d05e082d4c001e069306b08083c0186003903f0823e4020e0117049b838740ab6001e808bc1a7c0ece0769034881dac0d1e076d05e082d4c11f2074503a38083c0fc2074b041381ccc161e01d3072381dc41dd206af00de831f2020f069f03b381da40d22076b034781db417820b53047c81d2c0e8e0745041381c1c104607330130809541f96019b00cc8203c18fa0c8d077480c340a860e5b040c8220c0ebe077102298156c0722038b01c78100c0d6205d3075e8210c06fa08d101e6833fa001f074703a281f8c104e102f014583f2c0d3e076703b481a440ed6068f03b682f0416a6003b0007823e413c2010700cd8203c1cb60d0901c880d1c0ebe0c768083c003c04aa0a59038381d1c0e8a07e300088209c1046026105878026c126e093b00834003e04aa0a59038381d1c0e8a07e300088209c1046026100d082c3c0136093700078041e1cf2001e8008c3f2c002100f5800b81d1c0e8a0009041381c1c1046073308178000405160257034581da40ea20755034883ec400ca068d06a38030c0f8e00b7034981a64013604c30247812f4090a06a104078049402920133009c811041529009b83a381d140fc6082703838208c0e660a590130809541f96075103aa807c414460b0f00eb82084126e055b001081abc1dfa0ea1041e804640d4206a3046f81e2406720dc50220401961f620257013081da40e8e074503b381a4400c9001783a381d140012082703838208c0e66000101458296404ae0261012a81a7c0ece0769034881dac0d1e076d05e082d4c01520949047c8005c1f620065824681264092a01f10511807bc101e06a1003282082002f009f034c81d140e8e00a7034983bf41272053b034f81d9c0ed2069103b581a3c0eda0bc105a9802a411f20b4f004d8209c0e0e102f013080b741f960fed0712815dc0b46027b035882c3c03a6019b04d480b2418fa023303af841020013070708178000405160a59016e809541f96069f03b381da40d22076b034781db417820b5303a881d1c0e8a0755000481d7c0ec6075b000b81a6c015200a7004f8252411f20693034c83bf409020e23018f824e4104a053b02bb83c4c08ce046905554005e0012075b03af81c1c0e8e0745041181ccc205e000101458296404c2025507e581a440aca00e7034c83bcc1a8e00c3005481a4c029e0c13000b81a540d9609250369803740aea057701328153c003e05d28073c1a7c0ece0769034881dac0d1e076d05e082d4c0e8e0745005b8358411f200b5824081f420013070703a381d141046073308178000405160a590163809541f96069f03b381da40d22076b034781db417820b5300048208400520565006e815d40aee004302a781a640d5e00b707da802d411f20b2103a481f44180a05d301a281d8417f607a10811803960a5e0c10806ec1d1c0e8a0821012b809840ed20767034883ec408fa0479023a807c40d4201ef04078019619ae012500dd80524008f06a303c4805ea00870565081780a2c1f96069f03b381da40d22076b034781db417820b5303a981d3c0e8e074502ba815dc0a9e054302a381abc101e01bd064c81a541c72021b015d80f241dfa0355034980dcc041e00c303f0800f618c208f88014c1d1c0e8a08210383840bc14b20823016e809541f96069f03b381da40d22076b034781db417820b5303a881d3c0eaa069b00548029c013e0949047c81a4c169e034501a381a64090209ef077e80cac13f60fed049c814ec0b46057703588157c0ace0553067c82db40a26104107a8826840ec201df0622811a4112500098383840bc0002028b052c81d1c0e8a0823016e809541f960009000681204004a069b00538026c013e0949034981a641fda0efd049c814ec0051) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x707057f8371c03e207350479823c411da0b73047b823a40d6608ff003c823f411f601c300df81a8c00f70be10407401e60e8a074703f083f2c03aa01db060c81a9a0097074703a28208c000206ad010681a4c13c2069f03b381da40d22076b034781db417820b53047c8082c0fc2025f012e80b741f960c3503cb8316416420b2306f1824ec084a) (ReplayFast.packedGroup 1 0x97008b02488012a0117074503a381f8404c2025507e582d4c0d3e068f03b481db40ece076b034881aa40e66))))
def a22 : List (Nat × Nat) := [(4,0x17107c83c018008b0400104072005), (7,0x2e20f907803601ac0c005a822c1000690308104072036), (8,0x14007c83841b00c0054822c10007802080e4060020), (11,0x8083f81f00f007083781b00d00600280100060), (14,0x12e057021810807f03880dc04c00e), (15,0x12e05701fc0e204101800bc04c00e), (20,0x2e20f9078035c1800b6058022c1000780308138082039), (27,0x5f81fc0f807803841b00c9060026410007f03b01b80c003e), (28,0x7e03e01e00e106c03401800a004001f40c005d), (29,0x7e03e01e00e106c03401800a004582000c005d), (30,0x2c915f41ae0c905b82d4128018), (33,0x2f80f906c035c16e0b5058022c1000710348184082039), (35,0x67822c0c205f0270130092047), (37,0x5c41f00f006483001700b705a826411608003c81d80e807102c012008203001780b4030005), (41,0x1920c7043021009c047), (50,0x5c41f20d904c822c10006102b8140040005), (60,0x13208b030817c09001f), (61,0x74033419209904302100a8048), (69,0x2e20e0060026411608003c81c40b004802080c005e02d), (77,0x17107c83c01c00d606002e016a0a904b022c1000780308160082036), (90,0x3e41ae0b70548280132018), (110,0x5c41f20d906b822c1000610280138040005), (114,0x7f83e41ea0ef072035419e0a2), (115,0xf906b830016e0a00458104072035)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x970285013f80324018e00ab005c81a4c0fc208f904f081f8c0d320c1304028012c0d29
def a23 : List (Nat × Nat) := [(37,0x5922be85c41f00f0074030011608604202000f2071034816009004101c80c0050005)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2111 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2111 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2111 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2111 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2111 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 2, outRef (320+i.val) < 2111 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 322) : outRef (i) < 2111 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 322 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 322 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 322 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 322 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 322 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 322 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 322 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 322 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 322 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 322 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 322 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 322 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 322 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 322 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 322 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 322 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 322 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 322 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 322 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 322 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 322 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 322 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 322 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 322 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 322 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 322 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 322 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 322 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 322 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 322 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 322 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 322 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 63, newAt (2048+i.val) < 322 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2111) : newAt (i) < 322 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_16 : i < 1024
  · by_cases hp0_8 : i < 512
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
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases hp8_12 : i < 768
      · by_cases hp8_10 : i < 640
        · by_cases hp8_9 : i < 576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
        · by_cases hp10_11 : i < 704
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
          · have h := newPg11 ⟨i-704,by omega⟩
            rw [show 704+(i-704)=i by omega] at h
            exact h
      · by_cases hp12_14 : i < 896
        · by_cases hp12_13 : i < 832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
        · by_cases hp14_15 : i < 960
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases hp16_24 : i < 1536
    · by_cases hp16_20 : i < 1280
      · by_cases hp16_18 : i < 1152
        · by_cases hp16_17 : i < 1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
        · by_cases hp18_19 : i < 1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases hp20_22 : i < 1408
        · by_cases hp20_21 : i < 1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
        · by_cases hp22_23 : i < 1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
    · by_cases hp24_28 : i < 1792
      · by_cases hp24_26 : i < 1664
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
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
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 6659
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-6659 < 322 := by omega
    have rr := routeEq (i-6659) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 6659+(i-6659) by omega]
    change Replay.Sat f (wantedMask (i-6659))
    rw [ne]
    exact good _
