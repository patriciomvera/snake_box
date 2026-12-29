import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1dd8f387823f71f98fc8f303f543d9e4c7e14a8a498d586b03701af0e6c7323953a3d2310f0877a490a9054c2bc15620c8e887423c7070437c78d0dd1e1c1b074106a8350e7625712c09a84ba5b626491648b01a3264065832a1940c9918416046323102a41500a7 else 0x33dac71310add4b825b930aadb4b7a35d70261947398554e88e15362d551c0b3d2dc20d0b0858359316d0b648304179608b348182c0299d4cc59940b9694b488212c0ab48b4682052b96554ad4c5a4b2b709ac4d5269287a954a7653210b887a43650bd2de953494) else (if page < 3 then 0x6b80ff199b4eda71d2f295d4991bc32086f43861be8eac74c3a51d20e8e91ad6fa7152b69302e51730bb85d4d4064b3255992cc8646b2319161e666eb3483c21e00ef077598a1dc64983ed93a0f807bb2501eac9207a32459214d8a68531a9754aca4b99d4d0c683 else 0x6f9190dbf863e6fd3addd6adf377fb7e1d66daf30f39e9b46f146d5b9ddb44daa77e9720b8e5e169f9718bb45c42ecb4dcb8aeb22eeb4e8baee65a735271d60cb925ad3be9cb49b73732108f0477651b8aa9dd4e4a64d2f695f49a1ed0f707c83de2008ff99a6400)) else (if page < 6 then (if page < 5 then 0x70fb879fc8e1c7f32831c3afe57f1268536ae05701bf59c0900e494a445b76910805a495b74ffca513fa0f808434212155a9e852428b529f96854429b531fa950aa82d4029f34f1a73d36e9a74cba5fd2c693a6b73659b10d7c6e6374bb79e7863f320b7d1bf2eb4 else 0xa6152d2940b6d783add96e4b6e5b8bc6de32b8a5c63c7601ef025adbc12001096a8ad4469e74e95863b4d62cb0e59abfce16eaea57a3b0d5d2aee75cbaed5d0af275ec25150aa8b5483a0d51ee82a88542ea034faa7953a29b94cca6052ca93c9eb4f627ed3e09ef) else (if page < 7 then 0x3ef21be42686a9714bfe5f87ad97ccbe25ce7633b11d865cb2e48fd94b0a74533931922491124c7d442018aefab62ec1e18bf07e88c546aa2f513a875426a094fda7ad3ae9af4cfa5ad285e54bae5d62ea9750bbf79f2f1d791518a8b544a9f94f4a75537a9ad4ce else (if page < 8 then 0x5e6af2e688bd19a2af3e6ff3435bdade96f332f5c84cca718b195a32cfa4fb28498c49f25033159b7ca016812835a24c5e4f737c9414c5a6d727f989cdaa6faac155caafd5ecaf89b829064ab2f1928c9525df23c4a5a5352b09c74e1cc0515e8b09769fbcfb47e4 else 0x947ca227c742b9f14a2e84141fa163aa9d46e9f937c9c9d9b26e9ea4f42846e5b72c496a4baddc6eeb79dc253ce91bb631b1cd966e2370677ad1868a4865abf3b39e6b3b2792ceb9e34f1676ecb16584ef195f3b86574eda76b2a7601b025810c056372ed5768bb3)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x9a4c0be6a140d9a6502669d40b802c01202d33680dccf67fd3399fd515266b33b9fe3e1df18f8b7c4bef1f72fba7e14ae1f7f2b57ddbf0656f4347975019e94f46a03bd2285b405786bca5e4b3f8a124fd9dacef177a4a2a520ef3944cf9251b2879f0ca328453e0 else 0x9d1453229b1518a7454a2ab1508ab454e24938888ac43220d10a88444869070ba85f4e0e17b0bf9c14e1e86545f9c2d0c290309a9ba42aa1593739bad0966f14289bb509e6a5065834c19e10b089841c21e11d084844423e11b46e811408603f02c9a5503205302b) else (if page < 12 then 0x2bc91f88e148aa44d21e90948284e41da0474607d33cc9e1eedd757507a82b4006cd4fada56cbf9d9308976f39458dcde54a695e9944c926192f793a498249351e8bd4ea230b3a99d6512675b44a9d7d1328ed3aba25cec289b4779d8d13a8f14858b5c5aa2d33a0 else 0x20ac1e60eefb27d73eb1f54fa97a0383dc1ce0d6e036cdb62db06d2b56dab4d586a3b515a5cce7650b1798b4c5862a3135890c47617aef95cca7e4df26f53789b04d7a6b935a9a54c824b5244921432218d0c2860428213909a83a413a0510107fe3d29d64e9e5be)) else (if page < 15 then (if page < 14 then 0x5051b90dac3101868c1c75c3a11ca0c0080a3fb1f70e2c7f23eb1f486283103a01c8025812809218902103881a00cc86243080df05a02bc12a093048821c10a08301754f6a63158899c31e06cf5974a3939bb0d8969031fd7beab451c251d1547ee9179c68a9122b else 0x90f485e41e34291948c245522990b483a4191ce8d1b8e1456e3784ac24d1008826bb2205aea7a96713f55fa675a653bf31f950988013f65f9ad736b93865a6ada069637c1a60d9b5aca1f5404811469a5acdc05722b81840ac66342b393408d438c31db8994266f1) else (if page < 16 then 0x87a8f7e0cd0685b394c0ab65504f0a2c50bc5e05cda078ba83269b2d0766cd47ba3cd19a60b3089ebcc1e7ad2f297a4f0a8ab45ea27d03a7bd3dd9fa4fce7b5403a014f6e7e53569894c4665b32c986cd0668130f994cace4ef276919c8c645d22d8f54d5e5692ad else (if page < 17 then 0x3353e8c4c42f55a8a94051910f7cec35c5c09ed2610c9063a72057f3e39a36f9536314e53270f715d9278468d1a87d0afa1c872b5673c60d46ed0867c40c3fe5dc7482505ba6f583f5438574c37f2288dd1c8ef8d1da2f74fcec048f3b4587acd1929c1f9555ecff else 0x1d011008404101c811c07efc838798ccc185565a93be5df753ca9d54e6a71537a99d4caa60f947c20a4440a204550239440e6650f39be07967243332fa61e0ac04d48c7e1da7e9549c520868a5b6cca0a0836b005cbb0e096e67f1e4c1584e07726f59968cbad26))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x48c9230e8a59620f05fcb109020d52d9878e4ad2b996bc31c417252b01dbe2c012a28e9ca88b623bc4338ce238413e22d9eef2a6144a3f85204c0899455cf0c7ab2740cb90ec77b104880040220810307f841614a0a6051c28814b0a4850429c146022810007a03b else 0x5ffae88f445a10b79bbe2c24303692e9198018068a87a91a22b65392e78a8e2614f2aaa1ef83af598a5881791ef5d0872c34cba55fc202582c59b760a4683511136954c8d7f6f8208e07152ec8e273aa400c240c613c05a56d227a4ca3e49ef0f434bd0ef07ba575) else (if page < 21 then 0x451347071a80c4449b253ea6af8c694685fb0543d91ed0fcca1205943662bc1b705c25380d10fc376980195a7dd7268bc1d3c6f02a00a484802470262badc2f0cd4e643ecd5266f2b5a17043e2284249a44172d1360d8500b4110e01a89ac2cc16548c458c27813b else 0x2bbaff17ccf76784ae385c8038619bdd42c82aa10ea82c3d2eb61208a0e0bef7e4cb41b07c69d67cbb610ce64b130e0a3cd2025333f15b5d8016345db45c0ac16c15a0ad43decf326a07e82b66ac1b643cd4def22665a12d2ca9671f43490686f9c20e2b684cef7f)) else (if page < 24 then (if page < 23 then 0x63d00dd15264712130d053504072e83be5bd19396e4b6e5b4ec863c31de5aecbd10a8734630acf4a3260e3fec7558aa475b2ade691a0d646b47ec3f688d5804c0060c305e1d2c1160a9bb9fb50ec0f84414342ae39a88075df46990ec3c18d2ce8034c23a82b46cf else 0x22a0dc62c503d960c1419caae50d7074160cfc533e9f543d8f9b82e465952e4237e33f1118e71c2ff18ad91e02b0122adda464fb8fa84044a0f914fb22b5b14f6b7cfa21864e1811161c207a424c0f5a558a6423e5f4017c0bc0644cd8d9cff035d5f2a010a3072c) else (if page < 25 then 0x32b2dfe29217d0e405e95fa8f85e727e0392d1e0078071c485160b0319ca8282371d87392e4d8349f9990cb30437f3b78c2727c866b1582548ab64be0f40a6eb0742c20a815a76f7b1bfad21cf617b120f204f1f90362130cc716f76300c5280b0b3dccb490aef67 else (if page < 26 then 0x336320485034d33116521d49df25c1a2c5eca7993cafb57e27752a19bd58e801a8389d4e3167813c1cc2497d2737cd4cc1bae9429b6a5142fc15c61b90addf070b5bf0c3ddd49f10ecae64e4c3720ac86c657836d3520d162dc65f1be0c6c44065524b2004d9af3d else 0x61b3e617dea000ce88fcba65d826081ae554f859549b384f60fd826828cb4c9957f4a0f82f61680b1211c4b6c1d3c019600d4b1827e94414d4dbc014c27a2251148c88c2dddc21e776814031830595e8868536a1450aaf281fef2159daef614eba01372f699f4668)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0xb26d8eab65554aab57f2bfd558b5e5af6b51555aa85bf2e136eeb2f5582baf6f4aae5c32ca770aaa1d536da160eb4a565ec236d7aded756c1b5baaef09dcfd024a7331a781a4b2928610fc1d73ff5943cec5d6dce0ed33291e02df17685f0fd6654336cccc0ea784 else 0xbbbde8ae9d76fbfa5f56f2b87fc405c97141841bc35fc2fc3870b565ab6de16f6b1ed51ea95549ab3d5aadff569b5f5992abb570ad5d822c07566ad2d50ac0956dabad982ac35b0ab7d5d2d815b1aa2db1acb960cb85d72abf7623b19594acb3669b32d67ad3b55a) else (if page < 30 then 0xc3160d301985bc346226f53791bc85fe6f3d7f1c3f62b2f67772b916136f177bec0c5ec712d7d8c0e5ebeeb97babd35e6ef83865c20627ae8b82db98de0f02d71fc1dded2f737e8bf3e21efe7833be15d4f0a9721bb2e0870ad758bbf61daeed846b925c7aeb37bc else 0xcc7e63b1bb9c1cfa65b717b96fc8a632f3ef9f2c87e43b36d92fccf649f2858c7c9666ff3378eccf562eb2759a9cb065873879c5cd467133e7928cd1e51b245916cc4e1e310984cc21e192ffb7eabfde177025879bff61eafd384bc2bdedb0c77c0c2ce19b1177e6)) else (if page < 33 then (if page < 32 then 0xd7d6bdf633a6fd126ab753fa12d7eec2f61fab2d90e8df665a8cd1368974afa3ed5a6c33537a52d636bef669a8dd23ebe74578e1c6c63672cb8f7c6166532bf971cd565432f99e4cc9e6331bf931ca466d72e7970c6e66fb34596ac67e47f195936ca0e663265956 else 0xd626c5764ba7dd68eca7523a93d8c699b573a9cd196a075e7aabd6969e75ffa7ad39e953579aa7d826cc75fdaa5d5aebab5e5abdd58eaff5e3ab0d046a035b5b35d44eb9340ba9ed5168d758ba3bd61ec5f4eda59d4d68b74ebaf5d816c73463b1fd1e6843641aa4) else (if page < 34 then 0xdc870f388bc7fe21710f8ddc41e1eed3f769c5bdb0ee67787c2adac71478b1c3edaf70cf89fb98e206d8b84bbb0e446fab6ddb6ddbdedfb6dfb68dddef1f789c65ddc6df3831bcede7ef0790fb96d88eb7f4ffae9d69eb535abb26d6b69ab47fb0dd1c69a343faf4 else (if page < 35 then 0xdbff0d37b3c61de4efff713c37dff70378a7be6dfef003701c4be3471a7815c1fdd8eeab759bd8e196ddf86bbabe336ddb839beedfdf1af72fbf1e1cefcf90bc72e0b70538e3c73e386f537afc19e37eed7773b6adc16fcb6bfc4cdf2700f82fc01dfaedaf8dbc07 else 0xe45f0c36f5b72da9eda7891b78))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x2b43447a17805c0f4e303406a094508e00561a0010b10325141f87123a0c02c07d0f41007c8081246600783804826828182050000148492001c05d15b2d804c3907bb7c578220d59ca3582a02f2fe0100513f2247bc06822 else 0x2dc0b50c09e03a164ae8770bc15cb818a0361b4310ce1903683305d28e0d82784119200c1001c22e5cc1300c43c3d4259612c005c1d03c3124e4a184c2c433c5a837136270088100620ccac82c2048741915844664c2f806) else (if page < 3 then 0x1962440b03923610c8f8782aa1380c0b803409c978c50122540f8e83001344680e0902b01186008a494e804223824cdc1530543c44607e0b6328ff9fe17a39093047270414ab0d424e3747f87604267c728820e821009052 else 0x8e0a487c3c640c9704a1e63482307311e0782d1220d27989f0bc1d4540288011200ec0a97d27801c028f21c20f89e9b43106c08205c1b04807d1e90281b04b80b1d2340320ec4066b90d08e2da308cac67))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2dda3a58e259bc20506a37384a454b2a083b7e48339b191bb261361fa5008765adee7b6473b32fb55abde1cf12814d4c21a80160cc05af24de40dd066631e41a else 0xfb9828f81027fbb87888fb83f0112c16fbfb72cefbfbeb32fb6dfbc9fb71fba441776cd497ed7a2976fbfb09fb80e51d69b6aa545df418a790f1a30dbaa06826) else (if page < 3 then 0xfbfb93e8fb15fbb4fbfb51fbfbfb30fbfbfbfba6fbfbfbfbfbfbfbfbfbfb35fbfb7cfb4e4f1efbfbcdfbaefb9e23bee3efc4a999fbfbfbfbfbfbfb82fb84fbfb else 0x89fbfbfbfbd125fbfbfb5e3df3dc9afbfbfbfbc8fbe7cbacfbfb8592fbfbdb34fbfb8afbfb6efbd3fb0a0c8cfbf23eca5270fbfbbf96676ffbfbb0fbfbc2fbfb)) else (if page < 6 then (if page < 5 then 0x4e9d9dffbfb568ffbfbfbfbfbfbfbfbb1f5fbfbfbfbfbfb8b91a2fbfbecfbd2b9fb2b9fbbfbfbfb63fbfbfbfb03fbfbfbfbfbfbfbfbfbfbfbfb8ed5f647fb17 else 0x7fbe0fbfbfbfb3cfbfbfbfb62fbfb75fb7fc313fbfbfbfbfbfbfbfbfb535c5bfb0e79fb143f4944fb8db7fb9cfbfbe6fbfbfbfbfbfbf9fb6bfb2efb55fbfbfb) else (if page < 7 then 0xfbfbfbfbfbfbfb9dfbfbfbd8fbfbfbd6fbc6fbfbfbfbfbfbfbfbfbfbfbfbfbfb86fbfbfbfbfbfb22fbfbc1fb42fbfbfbfbfbfbfbfb7457d7fbfbfbfbfb1cfbab else (if page < 8 then 0x9594fbfbfbfbfbfbfbfbfbfbfbfbfbfb02fbfbfbfbfbd0fbfbeafbfbf7fbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfba1fbfbfbfbfbfbfbfbfb39fbfbfbfbfbfb else 0xfbfbfbfbfbfbfbfafbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb43fbfbfbfb5f46fbfbc5fb7dfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbc7fbfbfb)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb) else (if page < 12 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb)) else (if page < 15 then (if page < 14 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb) else (if page < 16 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else (if page < 17 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbc0fbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb0bfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb) else (if page < 21 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb)) else (if page < 24 then (if page < 23 then 0xfb0ffbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb) else (if page < 25 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else (if page < 26 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb) else (if page < 30 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb)) else (if page < 33 then (if page < 32 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb) else (if page < 34 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else (if page < 35 then 0xfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfbfb else 0xfbfbfbfbfbfbfbfb))))))
  (v >>> (8*(i%64))) &&& 255
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260076f01f80bc01f5e02f013803f780bc04e00fde03f017809f780bc05600fde03f01780af780bc056027bc056027007cb42532d08ccb00d803c01800b40540240064b015806c01800b40540240064b015806c01e00c005a02a0064b015806c01e00c005a0240066d01680ac01be80b405600db4056025006fa02d015809656115d602f01680afb01780b40572908cca015003801800a404c0240044a015006801800a404c0240044a015006801c00c00520260044a015006801c00c00520240045481a4072029a903480a404ba4072029012e901c80a404f9c06e027003ee02f013801e9c06e029013de029013801f701780a404fa80b404a005a501a80a404ba80a404a005b4052025002ea02d01480963009801c008003201600a00223009802c008003201600a00223009802c00e004001900b00223009802c00e004001900a0022640b203900cd901c806402f6403201700af201900b80565c0ae017003d701b806402f2e01900b801eb806402e007dc032017003fc032017003f203500c8056a80d402a0059501a806402b5406a01900ad500c805400ba806402a005e806402a005,0xe3f0ddb0d770d130ce50cb60c880c5a0c2c0bfe0bd00ba30b8d0b770b130aaf0a4b09e709b9098c095f0932091c08ee08c108ab084707e3077f071b06ec06bd068f06610633060605d705aa057d0550052104f404c7049a043603d2036e030a02db02ad027f0252022301f501c60198016b013f011200e400b500870059002c0000) else (0x140060020008203c01c00c00410407e03d01cdf81fc07e02fbf03f80fc06ffc07e037017fe03b01b80bff810407e02ffe04101f80de080fc06e02ffa03d01a80b6f40fa04101efd02080f403bf408203d016c101e80b403bf408203d01afd01e80ec05bf407a03b01afd02080f40770407a03b016fc82e40f2039b903c80e40337207901c80a6e407202900cf901c80a40337207902080e6e408203900cf902080e40337204101c80a7c8104072029820390148067c80e406a019f203901a80a7901a80a40337204101c80d7c81040720358203901a8066080e406a029b901c80dc033e407203700cf901c80dc053c80dc052019f204101c80de080e406e0198203901b80a7c80e406e035e406e03500cc101c80dc06b37097cdc233fc0ee03f01bf701b809c02ff80dc04e017dc06602700bf701f80dc06735094fd03a80f406b0407a03901acd016803c01c00d406402400a4d016807401e00e006a03200a4d016807401e00e006a02400a7603701a80ce5e12d9784a65e119,0xbcd0b690b3b0b0c0add0aaf0a820a540a2609f809ca099b096d093f091108e308b508870859082b07fc07cd079e076f0741071206e306b506860658062a05fc05ce05a105720544051604e804b9048b045d0430040203d403a60378034b031d030702f102c302950268023b020d01f701c9019b013700d3006f0042002c00160000)) else (if page < 3 then (0x6f02f813c0973c096047007df027812c08f4d0a4d342834d096d342534d08cd300d805c028013409404400653019806c02e014009a04a02253019806c028013409404400653019806c02e014009a04a00653019806c02e014009a0440066d02e813401b9a04d02280376813408a00dba04d02280366812c08a00da584575816c09e04ba4850692129a48466900c802c01400920460220022900c803401400920460220022900c803401600a00490230022900c803401600a00490220023240d2059024e481a4092045d20590248117240d2049023e902c812408f9204902381174812408e045b204902381171c0ae047003e3819c0ae047c702b813c08f5c09e047003e3812408e007ce049023801eb812408e007c7027812408f3c092047003d902a812408b8a04d0228017140aa04d022d5026811400b8a0490228017140aa049022d5024811400b8a04d02481166812408a005ca04d0248116a8134092045a084de82135a084be8212da084a682119a0020008203e01e00e0060020a0030010004101f00f0060020a0030010004101f00e0060020,0xcaf0c810c530c250c0f0bf90be30bcd0bb70b530aef0a8b0a2709c3099509660938090a08dc08c608980882086c085607f2078e072a06c606970668063a060b05dd05ae05800552052304f404c504970468043a040c03dd03af03810352032302f502c602970269023a020c01de01b0019a0184016e01580142012c00c800640000) else (0x2f816c0ae04ffe06102f807f7c0c205f027e102f813c03ffc0c205f027ef81840be057fe06102f815f0817c0ae04ffe06102f816f0817c0b604fc205f02d815f740fa05d026fd02e813403bba07d02e8157e81740aa04ddd03e81840bbf40c205d026fd03081740ab840ba055026fd02e816c09bf40c205d02dec8164092019f20590248067c81840b2019d90308164093840b204900cf902c8154033640aa04900ce102c8154033840b2055024d902b8124033b206102c815f081640ae019c205902b8126c815c0aa019c205902b8156ae141ab84670817c0b2057ab03580ec05e02c015c0a4046ab03580ec05e02c015c08c016aa8526aa141aa8467081740b2055aa03500e805c02c01540a4044ba0550228056a814c08a015ea0550298116d815c0aa053a785269e141a784be9e12da784a69e119a701b80bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ede05f027803f7813c08e00fde05f027811f7813c09600f,0xbfa0bcc0b9e0b6f0b410b130ae40ab60a880a5a0a2c09fe09cf09a109720944091508e708b9088b085d082f080007d207a407750747071906eb06bd068f06610632060405d605a8057a0564054e052004bc04580442042c041603e803840356032802fa02cc02b602a0028a0274025e024801e40180011c00b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x1e20710348146040e2069028f881c40da069e206d0348147c40e206f034f103781a4063c40de069028c081c40de069e206f03681a7881bc09e02ffe07103780bff81c40de04fe206f033813ff81c40de067e206f035813fc41da071036f681f40da02dfa06d02680b7b40e206d026f1036813405bda07d03881b7e81c40da02dfa0710368137e81c40da06bb48496040f2071034da01d007803481980c8048014790348124053c40d2049014f903881a4053e40e2069024f90348194053c40d2065014f10348194093e40e2069032f9034819c053c40d2067014f1034819c093e40e2069033d842af610aad8429f610a6d84293610a0d8426f6109ad8425f61096d842536108cd8010006102f01700b00500105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500106102f8164043840be05d010e102f81740b3c20df030817ff817c09e01ffe05f02b807ff817c0ae04ffe05f02d813ff817c0b6057,0xb610b320b030ad40aa60a770a490a1b09ec09be099009620934090608d808aa087b084c081e07ef07c1079207640736070806f206c3065f0631060305d505a70579054b051d04ef04c10493046504370421040b03f503df03c903b3039d03870371035b0345032f02cb02670203019f01710143011500e600b8008a005c002e0000) else (0xbe84b6fa129be8466f808003e81e80e806c02e00f2f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f406c02e00f2f80fc03e81e80e806c02e00f2f80fc04001f40e806c02e00f3f40fa06d02efd03a81b40bbf40f606d01efd03d81d407bf40f607502efd03d81d40dbf40f606b02dff03e81ec077fc0fa07b02dff03e81ec0d7fc0fa07b039de42e3790b0de4293790a0de010007903b01d00d005801c5e01f008003c81d80e806802c5e01f008003c81d80e805801c5e01f008003c81d00d005801c7c81e40d2039f207703a81a7e41ee07903bfb81dc0ae037f703f81dc06fee07f03b815ff81dc0ae037fe07703380dff81dc0ce057fe077039815fc81dc0ae037fe07903b80dff81e40ee057fe07903b81cfe81d40aa035fa07503280d7e81e40ea035fa07903a8157e81d40e6035fa0750398156e2161b8855ee214fb88536e2149b88506e2137b884bee212db884a6e2119b802000e206e03601a00a0030b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030,0xd000cea0cd40cbe0c5a0bf60b920b2e0aca0a660a370a0909db09ad097f0951092308f508c70899086b0855083f0829081307af074b06e706830654062605f705c80599056a053c050e04e004b204840456042803fa03cc039e03700342031402e602d002ba02a4028e02780262024c02360220020a01f40190012c00c800640000)) else (if page < 7 then (0xe805c02c01520a404400a2e41520a7014dc82a414e089a90538294053720a90538296fc16e0af053f382dc1520a7af054829c04fce0af054829edc15e0a9053dc82d41520a5b5056829404b6a0a90528096b41520a5012f282b41520a5b505682a414bb00b8050026412c0940446c028013209604a0220031b00b8050026412c08800c6c02e014009904a0220031ae0b704c825f5416a09500aea826412a015d505a826412b0207903881860208103e81c6040fa071020c081f40e20618103e81e40830207d03c81c6040fe079020c081fc0fa0718103f81f40f37f0bedfc2e37f0b0dfc2af7f0aadfc29f7f0a6dfc2937f0a0dfc26b7f097dfc2537f08cdf81fc08003f81e80ec06e02f5f81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f7f037817c07ffc0ee06f02fff03d81dc07f0207f03d80fefa179be85c6fa161be8536fa149be8506fa137be84d6fa12f,0xb640b0e0adf0ab00a810a520a2309f409c5099609670938090908da08ab087c084d07f707a1074b06f506c6069706680639060a05da05ab057c054d051e04ef04c00491047b0465044f04390423040d03f703e103cb03b5039f03890373030f02ab024701e3017f0151012300f500c600b0009a0084006e00580042002c00160000) else (if page < 8 then (0xff05f82bc07f7e0b705780fffc17e0b7057ff830417e03fff06082fc15f820bf05b80fffc1820bf05be082fc16e0affc06002f41740b404e00f3f01800bd05d02b013803cfc05e82e81680ac04e00f3f417a0b5056e082f415a03dfd06082f415b0107c8304173800b905b02d015009801c7c82e4152039b90548264073f20b90548267e41820b904cfc83041720a9c105c82a4133f20b905a8267e41720b5054fc83041720b5c105c82d4133720b704c80e7e41720b704cdc82dc152039f905c82dc153720b70548267e41820b905be082e416e099c105c82dc153f20b905b82d6e416e0b504cdc82dc16a0a9c105c82dc16bf20f705c82dfd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036b7053825c06f7e0b705380dfe41ea0b905afa02f01700b50520250069ea0bd05a8257d417a0b5052de82d414a095f505a82cc12bea0b50598297b817c0b005782a814c08ebe05802bc1540a604700bbb81600af055029811c02eee05f02c015e0aa04700bbbc17e0af017df82bc14e02fef05f82bc14f780b005682a814808c0167602c015a0aa0520230059da0bd0568297a01700b00548298148028e805c02a414c0a404400a3a01700b00548298110028,0xe580e290dfa0dcb0d9c0d6d0d3e0d0f0ce00c8a0c340bde0baf0b800b510b210acb0a9c0a6d0a3e0a0f09e009b109820953092408f508c6089708680839080a07db07ac077d074e071f06f006c10692063c05e6059005610532050304ad047e044f042003f103c2036c031602c0026a023b020c01dd01870131010200ac00560000) else (0x7c83641ae099d906b8324133f20d906b8327e41c20d906bf083641ae0c9d906b8354133f20d906b8357841b20d706afc83dc1b20d7f606f03601ae0d2063015bd81bc0d806b834812c056f606f03601ae0c604b015bdc1ae0c704bfb837c1ae097df06b831c0afbe0d7063825fdc1be0d7063ef835c1a60c7f907a83641abe80dc06c03541a409402a7a03701b00d506202500a9ea0d50628257d41aa0d304aef034019e0ca063023809ddc0d0067832818c08e0277703781a00cf065023809dde0cf063813fbc1be0cf063f603701a00cd0650310119b80d0066832818808c02676034019a0ca0620230099d80dc068033419408c02676837419a04ddd066831409bda0dd0668317a01b00d00648318110048e806c03401920c40440123641920c5044e4831c112049d9064831c18bce0d7067831f5c1920c7023f3835c1920c7cf064831c08fce0cf064831f5c19e0c9063ec83541920c5e5066831408baa0cd0628117941aa0cd062ea832418a045e506a832418b9a0c906281179419a0c9062ea83341920c580030417c0bc05c02c0141820be05e02e01600a00204001820be05e02c014004080030417c0b805802800810006082f01700b00500102020c10588107f81800bf05d02d813c03efe06002fc1740ae04f00fbf817e0ba05b02b813c03e,0xf1f0ef00ec10e920e630e340e050dd60da70d780d220ccc0c760c470c180be90bba0b8b0b5c0b2d0ad70a810a520a2309cd0977092108f208c3086d081707c1076b073c070d06de06880632060305d405a505760547051804e904ba048b045c042d03fe03cf03a003710342031302e4028d023701e001890132010200ac00560000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x1e20ef06782bffc1e20ef037ff83c41de0afff07883bc19fe20ef07382bfc41de0e7067f883bc1d60aff107783ac19ff80f007683a81c80cc0367e03c01da0ea07202b00d9e20ed06681b7c41da0cd056fe83c41da06dfd07883b415bfa0f10768337c41da0e5056f883b41ca0cdfd07883b41cbda0eb06682b7c41da0eb056f883b41d60cde106f03701b00d00500182000e106f03701a00a00304001c20de06c03401400608003841b80d806802800c10107082840c3c20d90508187841ba0a1030c041c20dd030c041c20dd050f083741b2061e106e8364143c20df0508187841be0dd030f0837c1ba0a1e106f83741b3fc0df06d035819c09e02f7f837c1ae0cfff070837c0bfc20df067817ffc1c20df067f0837c1ae05fff070837c1afc20df06b833ff01c00dd06d033013805cfd07083740bbc20dd0668177f41c20dd066fe83841ba0d5e106e835419bc00d906b035019009802c7c8364132059f906c83240b3f20d90648267e41c20d904cf08364192059e106c8324133f20e106c8327e41b20d504cec8354192099f906c8354193c20d906a8267e41c20d906af083641aa0c9,0xd250cf60cc70c980c690c3a0c0b0bdc0bad0b570b010ad20aa30a740a450a1609e709b80989095a092b08fc08a6084f07f807a107710742071306e306b306840655062605f705c805990543051404e504b604870458042903fa03a403750346031702e802b902630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x8083fc1be0bffd06e82f40fbfa0ed05e81f7f41da0dd03efe83d417a07dfd07a83740fbfa0f507681f6020fd05e81f6020fd07681f7f41f60dd03efe03ec1e40ea06d02e80f50007c83d81e80e806c02e2000f907b03d01d00d803c4001f20f607a03a0170078f907b03d01d00d805c01e2000f907b03a01b00b803c4001f20f407403601700788083e41b20798083fc1f20f7f706b82dc0effe0f705b81dffc1ee0d705bfc83dc16e077f907b835c0eff20f706b82dffc1f20f705bff83e41ee0d7ff07c83dc1cff20f707982dfe41ee0f306bc041fa0f907afe03d41e40e406a02d00e9fa0f506a82d7e41ea0b503afc83d41aa075f907a835416bf20f507282d7e41ea0e506afe83e41ea0b5fd07c83d41abf20f507982d7e41ea0f306ac001e20ee07603a01a00b0f107703b01d00d005801c2000f107703a01a00b00384001e20ec07403401600708083c41620718083c41a2071f107682c40e3e20ed06881c6020f107681c7c41de0b1038f883bc1a20718083c41de071f107783b40e30107883bc1dbfc0f007783a81cc0ce0377f03c01de0ea07302b80ddfc0f0077839819c0ae0377f83bc19e06fff077833c15ffe0ef075833fc41de0af037f883bc19e06f,0xe1c0dec0dbd0d8e0d5f0d300d010cd20ca20c720c430bed0b960b3f0ae80a920a3b09e409b409840955092608f708c80899086a083b080c07dd07ae077f074f06f906ca069b066c063d060e05df05b005810552052304cc0476041f03c8039803680339030a02da02ab027c024c021d01ed0197014100eb00bc008d005e002f0000)) else (if page < 12 then (0x7c829c13207901380678419a095030813402bf20a904a81e4052015804201ff07f7f41f9f907c7dc1edf503a7c40e1ef0377a41d1e103077c0bddd02e7640b1d702b7541a9d306973c19dcd02672c195c902471c08dc5062704081bf01f6f4179b901c6dc16db501a6bc05dad0566ac155a905469c14d9904c65c12d9504a4001fe0fe07e83f01f60fa07c03dc1ec0f407803bc1dc0ec07583a81d20e707303941c80e307103801be0de06e036c1b40d706b03541a80d306903301960ca4041fc0fc07803801800808083c41c20c18083e41c20818083e41c20c18083e41e20c18083e41e20e18083f41e20c18083f41e20e18083f41f20c18083f41f20e18083f41f20f18083fc1c20c18083fc1e20e18083fc1f20c18083fc1f20e18083fc1f20f18083fc1fa0c18083fc1fa0e18083fc1fa0f18083fc1fa0f98003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f7f83dc1be0bf,0xb070abe0a750a2c0a1509ff09e909d309bd09a70991097b0965094f09390923090d08f708e108cb08b5089f08890873085d08470831081b080507ef07d907c307ad07970781076b0755073f07290713051b04c4049404640434040403d403a403740344031402e402b402840254022401f401c401940164013400dd0086002f0000) else (0x8b009fe83e41e207d03c81c7f41ee0f103e81dc0e3fa0f907081f40f2061ff07883840fe071030fe83c41c207d0388187ec1e20e103d81c40c3f20f107081e40e2061fd078837c0fa07102fff83c419e07f038813ff41e20cf03e81c409ff60f106781ec0e204ffd07883340fa071026fe838419a07d0308137d41c20cd03a818409be20e106681c40c204de106a83340c2055026fe83e419207d03c8127f41e20c903e81c4093f20f106481e40e2049fd07083240fa061024f883841920710308127c419a0c90388134093fa0f106381f40e2047f106783140e204f022fe83e418207d03c8107fc1e20c103f81c4083fa0f106081f40e2041f707883040ee071020fe838418207d0308107d41c20c103a8184083e20e106081c40c2041f106783040e204f020f8833c17e07102780ff841820b7030810406ff20c105a81e4082035fd07882bc0fa071017fc83c415e07903880bfdc1e20af03b81c405ffe0e105781fc0c202ffd07082bc0fa061017fa838415e07503080bfc41c20af038818405fe20cf05781c409e02ff106082bc0e2041017fe83c415a07d03880b7f41c20ad03e818405be20e105681c40c202dfd07c82a40fa079014fd83e415207b03c80a7f41e20a903e81c4053f20f105481e40e2029fd07082a40fa061014fa838415207503080a7c41c20a90388184053f20c105481e4082029f905b82a40f2037014f882cc15207101980a7e415e0a903c80bc053e20ad05481c405a029ff060829c0fe041013f8838414a0710308097e415e0a503c80bc04be20c104c81c4082019,0x120c11f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 15 then (if page < 14 then (0x2880c6880871010d1004e2009840134401b880361006e80268803f1007c200ff006cf017803e7807c01f7807c01f3c01e007bc01e0079a02d006cd00e80366803400b6803400bd006801624013900480163809c00f1c02e0079c02e0078e00f003dc01e0078a025002c500a8016500a80162803400b2803400b500680162802400b2802400b500480178017811bbefd179ff811607efc04581f3e0116078f004581c380116060d6045815b50116054ce045813b3011604cc804581222c0878008b0205b022c06d6808b01a57022c05d5808b01654022c0514608b8b011cc022c0312608b,0x71e070a06f606e306cf06bc06a906950682066f065e064a06370624061305f205d105b105900570054f052e050d04ed04ce04b9049a047904580438041703f803d703b60396037503550336031502f502d602c602ae0296027402520230020e01ec01ca01a8018601640142012d010b00e900c700a500830061004c003700150000) else (0x1a2089b1044d082262c0179608bab045c7822e34117920a9044e4826411352099044c5821e2c10bec0e6053ee073019f7039814fd81dc0e7ec0ea073d604b015fb03580afd81ac097bc0d602bde06b025e9033809f4819c08fdc0d2067de069033e903280974819408bd40d2065da069032f981cfac0d7ce067d6065be05b025dd02d812f881840a3c40a2049e2051026d102681278814409f4409e049a204f026fb01f80efd01d80af88104063c4062029e2031016f101880bf08104043840420198202100cc10108076100e80660808403f0807c033f807c02fe807402bd00a8037b00fe88146c406342021,0x761074c07370722070d06f806e306ce06b9069706750653063e0629060805e705c605a50584056305420521050004df04be049d047c045b043a041903f803d703c203ad03980384036303420321030002df02be029d027c025b023a021a01f901d801b70196017501540133011200f200d100b1009100710052003f002a00150000)) else (if page < 16 then (0x10007f83e41e80e806c02dc0f17106701b80bc050027811801dfe0f107603a01a00b00387e83c41dc0e806802c00e17c07e02000fa07a03a0134079b00b7050026412808800c6c035c16e0a90500264031b00b7054828013209600c5c01e008003e81c40d004d0187e82c015a0aa05202300590007883b01a00b003c81a4053ac09e04c025c12408602b8066fc0fe04001fc0f206e02f015c07d7807c02000fa079034016006a029b0038010007903081780a0019ca035016809804b02100e803c01c009002bcc1a60b3fb079834fd41e60b3fb07a83cfdc1ea0f3ef07683af9c18e0a7f7073829fdc1ce0c7ef073829fbc1ce0c7e50628297b41ca0a5ed0728317d41da0e5f3073f38397c41c20d1f10688327841a20c9f10688337841a20cdd10668327c41a20cfe1068833f4419e0c9d10678337c41820b1f105882a7041620a9f105882b7041620adb105682a7c41620afc105882bec415e0a9b105782b7841820a1e1050826704142099db045dd822e7c1173a08bd0058028011c08c0446882c744143620a1,0xc3d0bd90b750b1f0ac90a650a0f09b9096308ff08a9084507e207710700069c061205f005ce05ac058a056805460524050204e004be049c047a04580436041403ff03ea03c803a6038403620340031e02fc02da02b80296027402520230020e01ec01ca01a8018601640142012000fe00dc00c700b2009d0088003f002a00150000) else (if page < 17 then (0x1f80c004001f40e806c02e01040700350180082000e106f03701b00608c038414205801c0064028008a403200d005802a8134092008c9462105d00eb541780b805a82c81480348c02600c205701c00dc032008ff07e83e41d00d706a81e2000ff07083701b00cf0304001fa0f907b03a016a0a903c7803200e206e03601a00b00500248118060008b803c00fe07103601a00a0030f906b82e0140099044006002ffc0fa07b033019008402200f007002400ae406a03301900b404201d008803c01c009002a580ac03600f005a02a01250018008002080f8078038ff07883841b00d70500183a01b00d70678324110048fd07083601aa0d00608182c00ff06f833c10006102c0140041aa0b8050026412c08800c53819c07102f014009e046017c001fe0f9074037c1b00bf05c01e3e015008003c81d80d005801c00c00520260044bc16c07601f00e006e02600b6603200d806802e01600a004d0248110018008f9074035419a0c90440122000ff07c83a01ae0c905c01e2e20a803400e00600290130022000f907403601aa0b805a81e2680b403a01cc07803801b80d40497807c02000f2068030815c070037fd06e81840bb6007002000fa06102c01340416007002000c205e02e0162000ff07c83a01ae0b804c81e2000ff07c83a01b00d705c01e252050018008001c00c0046a027013009504902100aa019d604302100ad5c08604200bb3810c084027700218108060f107282e016a0a904400a2000f907403541920b805a81e25e0fe04001fc0ec06e02f00fa980cc03e81c40b80500268110019a80b404e0254108014f006602000e206e03601700a004d02200c0019a80860420153f41e20e106c0354140060e006702000dc06102f01600a004f023008001d800860420103a01700b505682a4110028ff06082f01700b00500103401600a00458223a01aa0d00648318110048fe06702000fe07603881780a004f02300f801dd00d806a83341920880247c83241700a004c8258110018f907882e01520a604400a2d810c08401b640218108048,0x178916f216a8164415e015ae155814f4149e144713e3134c12e8128511fc1166110f10b81062100c0fb60f450eef0e8b0e1a0d830d1f0c880c320bce0b6a0b060a950a2409f50991093a08d60872081b07b80789075a072b06fc06a6064205de056d0524048d045e04080371034202ec0296025a0204016d011700b4005e002f0000) else (0x4a41080440120050018008002d841080440120050018008002d3c1080440120050018008002d341080440120050018008002c641080440120050018008002dfc1080440120050018008002d041080440120050018008002f0307503981c806a0330192f316f4144022b785a704f007ad315f413801cb2457d04c006326188c17403addc6c506d016b6383680b5bb8d8fb18d3fb10d3ba78cefa70ceb888bf7880bf37e0ba3fe0e106e033c1820608003fc1c20dc06782800c11804c01840ae04101b80640114902800c004000e006002282050018008001c00c0047f83d81700b7053025807e036be03f010007d03a018409a03c016d3c0a00300100038018008a0030010007f02080e005e020a703380dc05e028013c092007f603f01dc0e406a03301900ac04201b008a5c0ae03f813c08202f013003a580ac03e81340780300168092800c004001fc08203c0178083fc1e20c105b8264081fe0f907a03c41d00b805b81e3d81820b705782a412c036b803c00fe07d03881b00a002fbe03f010007f03e81b00cc06402e010807802200f007002400aff07c83a01c20d805c02dc0f1d00b805b82bc1520880144001f20e806c035417007d03a80d7f607f03efe02d010007d03a01b00b803c01c00d4048014a001fc0fa071030810406e035ec06e03341940c40267302d81500a7051021806e029c105a02a413809904b0210030014b8830010004101f00f00717e07f02000fe076037015c09e03eb803c010007103601a00a0041bf83580ec05e02c015c08c016a003000fa04101f00e00600209702b80fe07101b80bc04c00eff07883a01c20b005781c2300e1050816007001900b00225c0ae038813c07c02f01377037819e0ca063013a800c004001f40820380168082800c0040010407003701800bc041d00d80648318188048,0x14e71483141f13bb135712f3128f122b11d211a0116e113c110a10d810a61081106910511039102110090ff10fd90fc10f780f210ebd0e660e0f0dac0d3b0ce40c800c1c0b920b2e0aca0a660a1d09ba09640900083407d1077b070a06e7065005ec05a3054004d00479040803a4034002dc0278022201be0167011e00ba00490000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x5c01e008003e81c40d0050016c6013005802a80d405201900b5a829410c08401480963009802b815406e03500cc6013005802b80dc06a01900a5c414e08602300dc03200e003de01f008003e81e40d00550148066980dd06601f40d8050026811005b71043013c08c037014806400f7c07e037410007d03a01c409a03c97030417e0b705701b806002f013003aac0d603f81600ae052023005ade15f413c09c0108066f00f804001f40f206802a80e003371043011805e02900b001e3009802c00e003201600a4d816c07f03b00e006e02f014805bf41820be05c02c0140040fe07b03801b00d7067031813c09603f815809f0006082f016e0b00500103601ae0c105b8264110018a703380dc05e028013c08c00dd7064830416e0990440062f80fc04001f40e806c02a81340792e057021810807102780f804d0007e83e41d00d505c02640f140060020008203c01b80c00414c07e83841ba06c028013408800c8c02600b005502080d40400190047e83b016a0b005682a411802c8003e41c20dc06482800c10007f83041780b805b82c01411804c01840aa04101a80640114c06601b00b8050026811005b1804c01600ae04101b80640112e08400c005ff010c08403e7f021810807ea704200a004f520a7042009e6412e08400bd2c0b403a00f007002400aea06d01e80dc06c03581780b805b02901280557107301d80dc068033811804d7102800c004000e00600225a050018008001c00c0044bc0a00300100038018008b0814006002000700300114d02800c004000e006002232050018008001c00c0045f40a00300100038018008ab821808c02600b0038010007b8821808c02600b0038010007a4821808c02600b003801000797821808c02600b0038010007b0821808c02600b0038010007a7821808c02600b00380100078c821808c02600b0038010007be821808c02600b0038010007a0821808c02600b0038010007b8821008802400a0030010005a4821008802400a00300100059a821008802400a003001000596821008802400a0030010005,0x17a3173f16db1692163b15d7157315021491142d13bc133e12da128e121d11c6116f10fe10a810110fba0f640f000eaa0e390dd50d710d0d0c9c0c2b0bc80b710b0d0aa90a4509e109b209830954092508f608c7087007d90775071e06c70670061905c2056b051404b0044c03e80384032002bc025801f40190012c00c800640000) else (0x10006082f816a0b00500102fc0fe04001fc0ec06e02d80fa9c108037013de01f007d03c81c40d005801a8066500a801c00c005e029012002000f7007801f40e206e0340086000ff07b03b81bc0c105b81fa680b403e80e006a0320120053f015807d03d01d00d805c01e00b40480219783f80fe07d03b01b80bc03ee806c035c1a00c9044012008f61043015c08c037014803800ff20f106c032418808802452019006802c015c0a0049003dc00fe07d03881b80d005001800b6500a803400d40600290130022f80fc04001fc0fa07303600f006b7e07f01fc0fa07303881b80ae03ea90448062300e105082600ae03800c80500117007802000fe071036013c0610007c83cc1d00be05c02dc14c07801b4001c20d806a8334140060b803c41de08003881b00d000db805802a414c08803881a40737003f81c40d8068028010406002f8c02600ae0350148080032005cf06482c015e0a00460222fc0fe04001fc0f406e02b80fa5c0ae03700f806002f014801e5208602b811805e02900c801efc0fe03f81f40ec06e02f00fbf41f20c105c02b4140040c705702a014e0a204300bc053f20e106082dc15e040aa03500fa05c02c015408803500cc001f20e806c02e00fe07702bd301c20dd066032418a08604201c40a002d9402a00d003701800a40320078003f41f20f307403601ae078ed07403941b00c90630123e81dc0ec07583281550006082e016e0af0500102000e106c035c19e0a00305301c80d4066032010806c028013808800d4e06701b80bc050027809c00f7e07f02000fe07102f015c06e02fbe03f010007f03e81b00b803b016df01f808003f81f40e606c02e0156980cc03881700a004d02200b6580ac03e81b006002d0120076a80d403a01700b0055026806400b1804c01600aa03800e80640111804c01600ae0380100064010007be03f010007f03e81d00b605501e46013005802b80e003e01900453819c07f02f014009e046017fe83841b00d006683040c10007e83841b00d006682800c1c20df03f817efc0fe07782000fe07602f00dc05f2e05701fc06002f015009801d4e06701fc0a004f025011801d3405a01d00aa03c01c00d4048019,0x18f1189a183618071796172516ce166a1606157c151814b5145113fb1397132612c2125111e011be114d10e9106b10140fb00f4d0edc0e780e220dbe0d5a0cf60c920c3c0bd90b900b1f0abb0a3009cc0968091208c90872081b0791072d06bc064b05da0576051204a1043d03cc035b02f70293023d01d901aa013900d500710000)) else (if page < 21 then (0x1fa0b0055029011808604200b3e41d00d706783241100488c02600f2061014806402c00d9702b810c084037013c07c03701800a7b01600aa046021810804101e80b2c00ff06f833c10c08404001600a0020b803fc1de0cf04001c40d00500185801c008003f81840b804f0105b027813009704902181097e0b8053828013209404402100311805a026010c08403c81840aa0088003c41d00cf05802bc0e1d00b805802a414408801a00b8058028e805c02c015e0a9051022006802c0147883941700b005682a4110028fd0780300150031d805c028013208801a805400b0007c83d81e80d805481e2000ff07d03d81bc0af03f6402180d005802b812406e031013001e3005801c00d406201900b0017fc1600af055029811c02e8c02600b003801a8080032008002fc83d01e20e106c0324170078b7857d04f02700c2021c9857d05d028813c09c01d008803c01ce806c03401920c60440117a016e0b00548290110028cd064831410c054a403200f207102c01400920460047b03781ae0d506302580adc00c004c0086c915f41b00b805002581100188c02600f205702080dc032008b0814009a02d014808001c008b0814009a030016808001c0088c811006a02900a0030010005d605b029c13c097049015c06f6007001fc0fa06102e01600ae050ff07c83a01ae0c105c02640f14003e818408203e01e00e0061fe0f9078835c1920b803c5801c008003081600ae04f01050018007f03881040700370180082800c003e810406e03001780800330007883ac1a00b003c81a405341027812406002f010003001141038813c06002f01000300117807c02000fe07d03c81600ae055014fc038010007d03c81d80c205802a8140070020d105c02d013809904b021006a018002f4035c1a00c90620220091f20e106082f01700b00206402180d0058028012408c02600b0038010007bc03e00fa07903401840b003500cc001f20f307403601ae0d503c5a02100e804401e00e006a02400a0030010005a482600b0038010006402c0088c02600f205801b8080032008003c6013005801c00dc040019004001e920f004001f40e206802800b6000ff07c83b81c20d705f01fad810c07602300f8070037013005801c008003d702180dc04601f00c005e02600b0038010007,0x1a2119be19681904188618161798172716c3166d15fd158c153514b8143b13d8139c133912e2128b120e11aa115410e3108010340fb40f5e0f080ecc0e5b0e050dd60d700d0c0ca80c440be00b7d0b0c0aa90a4509ef098b091a08a9084507e1077d06ff066805eb0595053f04a8043703d3033c02d8026701f60192012e00970000) else (0x4d816c07902b80f80700370130066000ff06082e015e0a00207f83e41820be05802640810007f83841ae0c90500182e20fc06082f410007d03a01b00b9820bd03e80f6320c802c014009204602200235010807402e01600aa0440120050018008002d801c007903081700b0050020c001c20d70678324140060a804c01a00b003801b80c005202000c802000f28054010406e02f01480900119c07102f014009e04601800bc04000c0045801c008003081700b0031a403200d0058027812400fa00cf065031811c06102f815ee205002680b4052020007002230098030815406a02900c8023f41e20e807083341600708003e41c20d506682800c14e06701fc0c2050027811805ffa0f107603a01c20b003853819c07f037015c09e0490077e03c010007d03d01c40d806802e0140078030f907083781b00d00608183b01b80d0065023010c0840267f02000fe076037017808203e01e00e0060020ab03580ec05e02b815408c016be03f010007d03a01b00aa04100ec6013005702a810406e0190045001800ae043021010007f02080e00412805400fc07003001780a404800f0047f030010007f03b01b80bc04101f00e0060020b0038010006102f0124040019f906082e410c08403f81dc0af36094046016c0a804c00f807003701a80c005202000c802000fd80bc05682a814802cf9074035c1a00c906302200914102800c0040015007002000b9c08603701780ae0500278098032008003ca00d003801a80b40520260044a015003801a80b40520260045f82300fe04c02000fe07d03701980c805802b810807c03801100700320120050023a01ae0d5068033c19a08604201500917e07f02000fe06e02f00f806e02700be601b00b8050026811006002000700300119c08603701780a004f023009802c008003d801c008003f81840b004f0104b015807d03600d405a0290064001f20e806c035c1820b703c5f01f808003e81b00b805501e00d7841ba07d02eeb033810c084024811ef00f804001e40ec07402c00a6e007f03881b00d006102800c005f7007801fc0e206c030814006002f8c02600b0038010007c03200fe806b833c19209902450409e049018008003200e0067f83f41c20dc06c033c0c11804c015c0aa03800f80640297e07f02000fe07d039817807c0378c02600b205501c00800320160047f83e41c20d8068033c140060,0x1b231ab21a5b1a0519ae193d190e18aa181317af175816c1165d15d3157c152514c2145e13fa13a4134d12e91293122f1198114210df10480fe40f730f0f0e910e130d7c0d180cb50be90ba00b3d0ad90a4f09eb0987087a07fd077f06f5066b060705a3053f04ce049f045603f20381031002ac026301ff01a9014500d400630000))) else (if page < 24 then (if page < 23 then (0x6c6326810b3010806c02e014009a0440120050018008002f602c015a0a404580b300158080036013408203801a80b4052020c0040014009a04101c00d406002d01000380116007e837419a07903081600a0041c005402000d004101c00d405a0290100023fc1fa0f207883a01a00b005101c3f41e60dc06c035c1aa09402a7202d01580a5051021006a005fd07903c41da0e60517203501900c50430213fc1e40f10778390145fe0f907b83a81c80a2ff07e83ec1cc0e405173035819c0c704302100af9d8c9a042ce864b0217903a81cc0e405173035819c0c7043011a3205002780bc0520200060022500a803400e005e029003f203301900b404201d00bc05a02b01100780380120055e01f008003e81e40e605801c00df0416e0b0054822c05d7e07f02000fe07d035817807c02fd706a83041700b504c825811188c1b40ba03f81f40f6042bc03e010007f03e81e40e605801c5f01f808003e81e80e805c016f603541a00cd0650230099dc0d7068033c19408e02757c045cb015807d01800b40540240064b015807d01d80c005e02d012003264112028d0058028013208b0144b82500ae05401b807003001780b40520260070034011fe0f906082dc1600a00207e83e41820b505802800810007f83f41820b705a82c00810007e830417c0b705a82c0081fe0f907403841920b805b81e3fc1c20c105b82a4081fa0e106082e015a040b802000e206e03601a00437007802000e206e03601a2000f907403841ae0b805b81e23009803f81f40f606603201600aa04201c008804201900900280110007c83d01d00d705c01e29c0ce03701780a004f00b801efc0fe04001fc0dc05e02b810406f0007f83c41d80e806782c2480b505481900680280128088009c08d8a0da02d7f03e41ee0b704001fc0dc06102f01700b005001f0082900c802c014009e049022001ff81f808003f81f40f407603a01b80d805e02e7f02000fe07603701840b805802b814007c0208003e41d00d805c01f40ea06902aff02000fe07603701840bc05c02c014007c0208003041700b005001f407a02db0821808c02f0130058010007b003800fe07103081600ae020,0x18b7189217fb17b21728169116201596152614c31460141713ce1385133c12f3129d12781253121711ce116a111310630ff20fa90f380ed50e7c0e0b0da70d510cfb0ce30c7f0c0e0bec0ba30af10a9b0a4509e1097d091a08d10888083107da0776069d064605e20571051a04a9047703c6036202cb023401c3012c00c800640000) else (0x9b02d80ec03801b80d404c02500b0056e012c07802b0100071036014007e03c01800bc05a00c8003fc1f40ee06f02dc0fd0007e83c81e20e6072034019e0b005101c3c81e20ef073039015e0a2fd07883a01c20ad0387403601ae0d006482200d2047bf03f810007f03c81b80bc04101bc600c205802a80e006e03500c801fe015008003f81e40d005801c00dc060029003d001fe0c005f82000e206102080e37781c80d40660325c418008002080f00700300107403041520a404c82200514e06701b80c2057028013c00f0007f83841b80d70648183fc1e20e807082bc0e1c80d40660314109a80b404e0254108035c005a02000e804101c00d405a02901000538181c80d406603270307201c80d40660325c01e008003881ac0a003001780b65c12c05702b008203c01d80c005e02d0130092be83681740a204f02700b404201d008803c01cd8c5a705d028813c04201d008803dd00d806a832418c048022f802a01080790348013a019209904201500980480027f83d81820b7054829812c036e806a83341920990247e83e00fc07902c012406a018cf06682b41520a00470222980cc03601700a004d02480178010007d03081600a004d02080b401c008fd07083541920c10305c01fe0f007782000e206802800c3f41d80c1058022c059fa0ec070834011604c8003fc1c20d706802640c10007f83841b80d706a8183c416202e0166e01f00c005d02d015007401e00e00480152e05701b8082037017803800f49028013c08202f010003001164c1b40ba05102781380420114b815c06e035812c07c030017803ac20f004001c40d005002681140600200070022e20c803401600ae050024801ffc1dc0b705782a411c02ed705c02801320940440062a00a004d01c00d405a029013008001c008fd078830416a0990205c410804d0248090028008002d0410804d0248090028008002d0410804401a80b4028008002dc01e008003881a00a004f017f802b010007103601a00a003c01680900192c05601c409a03c01a80b40532c05601ac07803001680900190007f830416e0b004c81025c0ae038813c08203701780a7401700b0051028013208804302100313405a01e40e603c01c00dc06a024,0x195818da182817d1174616f016a7164415d3156214cb145a141b13b7136112fd12a6125d122111d8114e110f10c310520fba0f200ead0e570e0e0dab0d480cff0c9c0c460be20b580b0f0a9e0a550a0c09b5095e092f08a5084107dd07770706066e060a05b4055e04d4048b042703c3035f02fb0271020d01a9015200ee00710000)) else (if page < 25 then (0x1e00c004001f40e2068028010407002d0104001820be05802800fa04001efe030417a0ba05a02b013807da804301a008c03801b80c0052016007001eb815006e03400f807003001780a400f500860340118070030014809802c00e003fe030010007d03a01b00b804101f00f00717c07e02000fa074038817008202dc105f82d807f7007803441920c104902181080800340140061e00a804001c40d005002780e006002f014801fc41ce0d806b8324110048a204f027010c0840030013f41800b405802a0144092046021810808003400e005802000278033810c084028ec035c1a80b7050027013208804302100314e06702180dc05e028013c08c016004001ff81800bf05d02d813c041f906c035416a0a004c82200312e0570218108071027810406e029fd06803241820a004302100c0054b882a00d003801780a400f4006001e40c204101b80bfb01b80d0045821810804cff05f02d81600af05502a014408e043021005d4006001fc0f204101c00bc0414006001f40f204101c00b40410007e83c419a0c905481c3f41e20d005801fc0de069de06b834019e0ca064823809d8008003f814008203801800bc04000c004001fa016e0af04c822010c08401464831c10c084027811f541920c105a82640310007f83041780b80578283fc1e20ef07202f81700b705a828812c036ce06002000fe0610278118082038017e002b810006e02080f807603801800bc05a00ed805a82801320960440062c20ff06002fc1000710308104071e20d8068032418c08803c81a40532805a82b41500a50388124070029ddc57d05101680aa04201d008803c015002dfc1800ae04001b808203e01c00bc04dfe0fd070833c1920990306c03401920c605482200f2071034dc01e008003881a009a02d8003f41c20d00668324132060ff078838419e0c904c8182000fd07883401980c906302c015008804201e40d2048014f883bc0fe06fcd064830415a0a004702228208402200d405a02400c802000bfa0f1064826410c08403c81a40c0029fe06002000fe07a03881780820380178083bc1d40e606f833815c07fd606a03381980c70628218108057ce04201b80bc050027811808802400a0038018008002ff833c16e0a9043021005d7807c02000fe07903781a00be05801c7402e0152088043021006c02e0147f83c81de0e4067828bc41b00d0064831011007903480a7fc1fa0e106a8340132060,0x1ba11b171ab31a5019c6194918bf183517c4179516fd1666161015ba14ef14b31429139e134812e51274120411ad11561100106910050fa10f4a0ef40e910dfa0d970d4e0d050cae0c240ba70b100aba0a4909d9096808db085d08070797074006dc068605c70598054204d1045403ca03740304025301fd017f010f00c600560000) else (if page < 26 then (0xfc06001f40f206c02e010406a0300105c41980c803601a00b80580268124089c00d403e81e40c20550280110040014e004001840b805802800f003a0140067803000fe07103601400820380178082f007f03e81e40d004901c00dc06a019ff07c83c41d00d505c02dc0f17003f81f40e206e03401340615606b01d80c2057027812402d4003f81f40e204101b80d40414806401a00c205502681240117c07a83740fa071026810406bae0d506082dc16a0a904cc001820b505682a4140040ff07c830417c0a905001025009904481a00700300136c03541820b504c82200312a05501a807402e015808a940ca035016809c04b02145012805401a007002a004f107703a01c20c103854829410c08401a8097201500980448218109cc0b6054029c10c026e605b02b814e0860137803001620ae05602a35816c09e04b821802dc00c00508278138098ff07883841b80d70648183b01d00e506a831016a0ade106b834019208b0277f03c41800b605802a014408b04300bbe81e60d706a82dc16bfe0b0055029811c08b0175402180d004602080dc052019007001ef2086027812404c016004001ee00f003c81c40d80680280107f016808003e81d00d805c01c00d405a02400a6c506d01c80d4066032016ae815f414409e04e008a000c105c02c014007d02000f68813c09c0430210092009d6064021810807902cdc01e00d7068032811c08604202000fe07103401400614806401a00a004f024811000f7e07f02000fe07a03b013c07d2c05601f409a04101800b40494c06601b00b6050026811005a00cc0043020008c04101c00dc05e02000b002000f800a804001fc0d004101c00bc052020003fd03c81dc0ec07303901940aa0514b01da0ac03e80d405a0290065801c008003e81840bc04d0105c02980f006602000e206c028013c09a044018003c019fc0e106f83681ac0ce04f01fff818008003f81d80ae04f02080e005e020a603300fa05b028013c09a0440065f81fc08003f81f40ec066032017808402f011007803801200550409e04d01800bc04000c00466030010007d02e014009a04402080e005a020a082d80ec04101c00dc05e02600b7f83c41cc0b6054028412408604200b80536007f83801be0d704001840b80500107f037c0c205f,0x1a00198319051888180b178e171016ad164915e51581151d14b91463140c13b6135f130912b2125b120411bb1172112910e01097104e10050fbc0f660f100ec70e4a0e010dab0d2e0cca0c660bcf0b760b2a0ac60a700a270975091108ad084907d8074106b7064705e3057f04cd046a03e0036f02a3023f01a8013700ad002f0000) else (0x2c00ff06f833c10006102c0140083fe0e106f03601a00c10307f83c41820b705482800810006082e016c0a001f80c7601700a004c822006e017003d241800a804001a00a004101c00c005a02901000380116008003841b80d8068028010005c02c01400336004001fc0fa071030815c0aa019d805b82d4132094044006002f1804c01e40aa03801000640100058003841bc0d806a83341410007083781aa0d00500182000f907083781b80c90505801c007d03881840b00550106a02600f205c02c015408803801a8080032008e806c034019208802a811400b0007883a019a0ad0386a02100e805c02c015408802d014805000b5606b01d80bc057024811806e019a703bc19c05e028013c08c02fb0054829814808803c81c40d37007802000e206e02801240535007102b8124070029013005801c007c804c01a00ae05002480e0040019004001f2013006802c01400920380138080032008003dc00f207103701b00c2050014e402600b005002481180880380100064028008ff070830417c0b805801031c16c0a8053821804d4006001f40e204101c00b40411804c015c0aa03801000640100058003e41e80e806c03001680a804c01e0071b00a004c825011008604200d8031e20d806a83241800a80308164031800a804302100720358003c41d00d005801f40da04df907b82100ee0570024001f20f607403600fa07803aff83e41e80f107403601ae0788003fc1f20f407403601ae078c505a02a014a0a204302128810c0840148027c418007902cc001fe0f1074034019c0b002f014009e04601800bc04000c00478835c1aa0c003c81668208402200d4048019006002000b4104f01fc0bc041010007c02c007a20458218108019004c001fe0f207883a01cc0e406802c015a0a2c004001fc09e04d02080e006002f0100030011800a803e81a008203801b80bc0520200047902e81680b30197902e816c0b30196082fc0fe03fd4062811400bba0cd03e81770417207801cdf810407ff20f503e81d6fc10007f03841b80d005002000fe079037015c07d5608c035813005e02b815408c045010006402c0088003e41d00d806082dc1600a705001e00810007783a01c20d806783241880a00300123c01c008003881b00c205802b813c05e020,0x19ee197d192718d1187a1817176516cd165c15f91588153114da1483141f1388132512db125111e0117c111910b510380fae0f170eb30e1c0dc60d7d0d190ca80c1d0bad0b3d0af40a900a4709e30980091c08c6088a085b078f074606d50664061b059004f9046f043303f703c80399036a033b031902ea024501a00115008a0000))))) else (if page < 31 then (if page < 29 then (if page < 28 then (0x1780b0055029011808b01658822c05c02ca4032011606802c013c00fa00a004c822c10803701380129c0f906702bc13208b04201b80c20500138012800c003e810407c0300148066800c003e810407c0380180067f81f20d706002b813208b042009c009c20df04302100be04fb0053022c0e206f027d3821004e007f906402c013208804201c40d20490138012f80fc07c83d416a08b04202000fe06c033019007801e0027e83e41d00e106c02e016a078d005782a4140099045ff83a01c20d805c02dc116078e1068022c10807103680b7841a008b04201c40de02f0026f01f80c005f02d015809603a00f007002400aff07c83a01c20d805b82640f14c07883b41d608403e815409202d0027f03f01f608bf107582d411602cf106802a4140099045ca01e00a804201e407002901300200096808402a806402a004b2457d03c81640af40060020008203b01c00c004170076833415a08003881a00a0041fd07682180e206d0034a41e00e004001fc0ee07103401840b00300107e83e41c20cd04c81823009802c015408203500c8022900d4066032011606802c0124011fc0c003f81f40dc05702080ec05e020c004c01f40b004101f00c005201900b00225c0ae03f81b806e02f014803b7715f42fc11807f028813008003f81f40ec05802b810807c03a01c008803801900474030416a0ad054822005161028013408202d01000380116007002000c205e02e015c0ab6007002000fa06102a81240413405a01f40aa03c01c00d4048005f103c8104073c20b5054821810805400c5501a807d03c81600aa04d02200534a02d002fb41e20cdf107001e4082039df06781840bf6106401a00b00500248110011dc0e6068033c1940c8047021810804eff077034019e08e043021009c049023801f3c18e086042012408f7c07e02000fa07902a813408202dfc06402000fa07402c015409a049023010405a008a403200b0055026812408c008c804301a00b004f024811804c016007001fc41ce0b805b82a4110028a003000fa06102080f007002d01050018008003e81e40820350180082000f107703a01a00cd056c6013007902b81540820190040017fc1cc0c105f829c10c026,0x191518bf1890183917d6173e16da167615f915b01567153814ae13ef138c134312e0128a12271190112d10af108010440ffb0f7d0f340ef50e910e200dd70d3f0cf60c920c210ba40b1a0ab609a7095108ed0889082507b40785072f06be069b0678063c060d05a9052c04a2045903e8034402e002560200018f011e00c700560000) else (0xb8838019808b04001f40e2059027808001e00cb0038010006102e0140092019a6033011607d0388184092005a403701aa0d0066832811806802c014009804900470834011607103780bffc1e00c105f82b811608003881a00a004f014ec03581820b805b022c110018ff06c033c18208b0307f83841b00cf06081828813c09c043021006e02f0138012000ff07b03b41d60be03f7e838415a08b0267f83e41ee097045805a9c0d6067021810807102f014009e049017d301c20dd0648314116071028013405b6e09904b822c0add80e4068032011604cec06a834011604cf907b03a01b00d505a82640f1fe0f9074035c18209903c7f83e41e20e006c035c1aa09904581f40f007103601840b804101800b2900ff07c83c01da0cd064026411608403f01f40e206102c813c09204602080200091607d02d013008203d00f0034009f20f006c034019a09904582100f007103401580a804f022810403000d00278834019a0c804c822c10807102781040094e07883a019c0b804c822c108078037013c08c004ff07c83c41b00c905c02dc0f14e07883381920b804582100f006e030813c08c004f106782dc15e08b038813fc419e0b705802bc11602eb8034419208404001c40dc05001680126411608403881bc09e004f0064022c10007103601600a004f02080a400f0007f83e41ec0e807002e013208b04202000f007102780a40419302f80ff07c83a01b00d706482e011608003e81e00d805c026810403d7c0b003fc1f20c905b02c014e09904582100fa07803881b009804802080126c0ff07e83e41d00d806a82d813208604201e007c037013001e500a804201e40e204101b801c00992811601eb004c822c108071037813c092004e104c822c108004e106402c0116084037813805dc208b04201c40de02f00270832811c086042012408e007fd070822c10806d0260013841620990458210009fe0f007083601820a004302100e2051e806c032418e0b104302100d2047003f802a010808003c81c40dc06c01c0098010004ec070834019a0c90458152f80fc070837410007d03a01c408202da0030010007902080dc06002f010708324160099045ca01e20a803c81c40820290130023e41b00d505a828013209600c4b81820bf05b8218108071027809ad811607901c80a7b016a0b004580b2800c003f81f408203e01c00b6800c003f8184082038017f702dc1600af04580bbc41900a804c81e409e04902080c0052026004001ffc1e20e8070836019c0cd0638314132086038018008d820b1045821004e004,0x1d2c1c941c301bcc1b271ade1a4719e4199b195218e2188b184f1806177b16fd16c11678163c15d91583149e13911321122f11a51100109d0ff80fa20f4c0ece0e780de10d150c2d0b3a0a6e09fd09d80968092c08c90873081007ba077106f4067705e0058a050c049b045f03ee038b031a02de02a2023e01e7019e00fa00490000)) else (if page < 30 then (0x2900fd070832011606802c01422c0f2059024e8030414008b03c80e406ffe0ee070822c09dfe0f00770384116071028fe834419e0c104581c40db2806002a011608003781a00a003801800bc041b00d706a830015008b01c8063601aa0b805882bc15008b01c8062500c1054022c0d00380184a01820a804581a006e03000cdf81f20f706b822c10006102780bff41b00cd060822c0c1f60f207783981c80a28c035416a095045818409204101b8082900d5064031410806802c0140092008b8833819009904581c40d00610108013f41820b004581c40da04db883e41900b705a82a413208b04001f40d005402800800316007c83d81da0eb05f02b411608003f01f40415208b03e810407b4006002a411608003f80f0060020ff07c83841aa0b705a81e2800f907303901c20c005c02a413008b04001f406002cb0054822c0fe04101fd001800a904582000fa0380180083801ac0d0045815c08e007b003800fa071030815c0aa020a004a01800b7058022c10006801c00c005c0290105002500c005b82c011607d03400c005c02900cd501c80d4066032010807402c015808ae00fc078030011608003881a00a1f80ec05882b41160710378132000ff07b03c81cc0e406f02f814407e9602b011607d03880f0060029002f0835c1a008b027012408f2c056022c0fa06c02080c005200c002d501a807402e015c0aa04400a5f01f80f907a82000fa06c02e00f2900e1065032014409e04e023810c08403401600a00490040013841a00c9045815009960070035418808b04001f40c20590280138090020b883801a00c804582000fa06803081600a0020be058029811602ebe05802a814c08e04580bb901a00c804581f40e206db803c01de08003881a00a002f9804581840b2049ca03e81ec0ea066032013809604201a808ad810c07602300f806e035013005801c008003f7039819e0cd065032011c086042013ae0160078038019a0c805802a414008b04001fc0fa07103400600091804c016006e02000c8050011fe0f906082bc1520990458103bc1c00d6068031811604eb0038011608003e81c409c04700c801e5c0e0068031815c09904b822c0e204e014803ac00e006f833c10006102e0162900d1067822c0d006102a80234419e08b02660822c0520270025c41f20d806b82e01600a004581b80c2050027811805001800400130416008b014809c00f60070032411608003e81c40b0020,0x1bba1b561b271ad11a951a3f19e9195118ee187e182717c31752170916c0164215c4154614f014311399135d12ec129611e4119b112a10d410700fcb0f330eb60e450de20d640cf30c9d0c1f0bbb0b4a0a7e0a35099008f808bc0866081007ac077006e6064f05d204f90495043203dc035e02c6026201fe01cf019300ba00710000) else (0x2000ff07c83601920b0054822c0f004101cc001fe0f906c03581600a904582200f004101cd001920c0054822c0fc0790380134070005d0064822c0fe06102ffc83641920c0050822ff81e20c005b02a011602ef906c832413008b04001840b805001c0080010005ee05b82c011602e8003fc1f20e806c02e012e08b03c005b60140099045822010c08401b006002a005e9045f883401820a904c822e5c0b005702a411607f037010406002f013003aa0116068028013407003001780b404000eff078838411604ea003001600a904581fc0f204101c00c0041fc0b0054822c08203fa0822c09e04d01800b40520250106802c01160410140086580ac04581f409a04101800a4018005a0030015008b04001f406a0300107c8364116059ec058022c0fa04101ed20190068030815c0a0049003fe03e41ea0e406a034c16807d8c02600b003701a8080032008002d801f20f707002dc1160800308124041e20d10458132f80fc04001f40e805502680f005b7c07e03801a80d004582000fa07901e00b6000d706a833414008b0304001bc0d50680280116060e6067032018e0860278126000ff06b83541a00a00458183401920c1058026411740078830011607d03c80a404a020be03f015208b04001f40e806c02e0106f016a0b005682a811808604200b0052025a003401920a9050022c10007d01c0066f016007c032415208b03e81c40d005801b8062f00f803e81e40e206802c015406f7107c03801a00c9054022c0fa0710340162f816009403f01a20c904581e40e2068b005201a00c8054822c10007d03401600a004dec068031011604cb803f01e00b104582000e20680285001fa0f107602c011607903881b40c204d0187f82c014c08b0175c41fa0e006c02a011608804001e40d005002781340614807e834019008b03401600a004fb883f415008b04001c40d006101c4581e40c2059b883fc1fa0a804582000f20680308140061fa0c104581e40b3dc0b0053022c05d48064022c0d005802b814009bfe0d0063022c09d6007f83b81a008b04001e40a004e0105c01fa0f004582000f207103701a00a1a00a904582200c2021fe07703801a008b0275201fa0e1064022c0f206802870834016e0b004581c40df6e0b004581c40de02e,0x19da194f18b7182c17e3179a174416a0166415e6155c154714fe146613dc13a0131512cc125b12121194112310f410ab10470fe40f730ef50ec60e550dca0d730d1c0cc60c620c190ba80b2a0aa00a22098a0919088e08100778073c06cb063305f7054504d40463043403a9036d033102cd029102130195014c0103009f00490000))) else (if page < 33 then (if page < 32 then (0x2e00f006082d416008b03f81a00c204db805801fc0f10700304116071034016009bfc0f1070022c0e206ff9064830413209400c4001920c104581e002a005ff078830411602efd078830411602cff07e830416009804581e40b0044012008002800c002ff83c41bc0c9045813a000f907a03a016e0b504581e00adfe0c104c822c0c2059b803c018208b03f81a00c204d0187e83e41d00d506082e0132078c104c822c04a005f1064830413208b9602b011607102680f0060024f90708364116015002ca822c02a005b005302000e106c03541a00a004581f40f206c02801340880190066c031811604d0228016e00f004581f40f206802680c37c1a60c7045815af01680b0054022c05948064022c0d00580268110011f20f506a822c06970070830416208b0340137841920b005482801172c08003e41820b5058028011604d02000c00491804c01e40b004100c80500110007083601a00a003e817409bf20e106c030411607802c813408802500c8017841b0099045813408a005c104580a404a005a9052822c04a005ee058022c08203f0175241fe0f006002c0116068030814007000c0044601f20e106c822c0820380040017fc1e00d806002a411608003c01a00a004d01cd001b00c005c022c10007f03c00f8070030016ff03b81800b004580bae00fe07803b818008b034014009b700a003c01dc0c004581e40d002e0165001e20d006002a411607f03c80c2000fd07c83a01c20d505c01e3e417208b02080e6800c005802a411607f03e80e2580f1058822c0fa04d0208016800ff06002fc16c08b04001f40e206102080c00411607d02080f4051dc0d7068022c09dfc0f1077030011602eee05f02c011602efd07883841920c0058022c11008002680e006a030002ff83f41f20e806a822c0f0056b803c01620a904581c40d004d020f702e41600a9052822c05d3407f83b81b00c005c02d01600a9045822010003b01c00b8048018002c601fe0fd07083701920b00548260116079030010405c019a083841920a104c022c11004d01c0090032014002fe03c01800a904582000e206802800e004160070032411608003f81700a0020be03f01f20f6074036017008003e81e00d805c01e5001800a904582000fe07d02080c0041d80a9045810407a02c,0x1a161998190d18c4187b182417e817ac16fb16b2164115f81587152414e814ac144813ff13d012f712ae124a120e11c51161112510ce10850fed0f890f250e8e0e380dfc0dc00d770cdf0c6e0bd70b3f0af60a850a070996093208f60892082e0789074d071106c8068c05db0578050704b103cb030c026701dd016c00c700490000) else (0x3e417209904580d2e00f007083401620a904582000d10007f83e41d40e807203601700a203c5001fa0f506c03001700b704582000f002f0148083e41ec0e806c02f81700b705a829814a07801b7c83d81e60e806c02e016a078be05b82c011602e013fc83a016a0ad0548220051fc0e1068030016008b03881bffc1fa0e006c035017009904582000f005c02a814008802000a5c01fc0f0070034011608003400c3b01780b004580b3c01b00c904c022c11005502881100700240100017841a00c005802a011608003881bc0d00380107e834018808b0267f830416c0b005502a014408e045821810802ebf03f810007f03d01dc0dc05e01bec02e016e0b504581e00c205900cff022c0c205f027fc833419208b04401840b2019b883801a008b04001f40e20680308124040019d006082c0116009b803c01c00c105802bc116080034018409c04c018f703801a00c105802bc11604e0176683241820b0054822c0c205902a6683241820b004c822ee00f006082dc16008b04001a00a004fc105b82c011607101880bae00f006082c0116080034014009e030d004581840be04e024811ee00f007003401900c104581e40d004ce006082fc116079038816009e031b803c01a00c806082c41160800340160098030e10648280116071018e8032411607902c8133f41da0d0064022c10007103401600980309804581e40aa04402080e004800c0040016800e1064830015e0a904581fc0f20300107402c013007902080e7fc1ce0e1068033c19208bb883801a008b04001f40e206802c0082920f003c81c40d806802801075010807402e015c0aa0440120050018008002fe03c419a0c004580b2500f1058822c0d003801800b7e41800b9056022c10007d036008000bf20b9054822c0692c07883241700ac04581f40d8041002c001f20e806c035417008b03c00d3c41c20d006082a0116071037c001c20d0064830415008b03e81c40d806802c81540332c07883b419a06c01e00c005a0240067882c015008b02600b2000f106082e014008b0388130092045018006400b0006682c01520a00458164092019fd078838411604cb803841a00c806082dc1600a904581f40e206802870830416e0a904582040fa071aa03901a80d0064022c0fa07900c8016000f305c02dc16a08b03c70834011604c024811400b820b905602a413008b03e81b00920190040016000f607a02e0116078f1068030416008b03801b409a02d,0x1bf21bb61b451ac71a22198b192818df18891826175b16ea16ae160a1573153714a0142f13bf138313201288124c11a7113710c7107e10000faa0f2c0ed60e580de80d500d070cbe0c340baa0b1f0ad60a800a02099e090708be085a07dd07a1072306b2064f059d051f04d6043103c0038402df027c01fe01a7015100ba00700000)) else (if page < 34 then (0xe006402000c205802b813c0920440100023f01e20e0056822c099ea0ec06a83341940950267c83cc1d00d806b8354170078fc07003501a00c80458133f01d80e0068022c0996a0b004581f40e206df507003501a00c80458133e41ea0e0068032016a08b0265602100d804401e00c005a02400a002000bf80f907a83501a00c804582000e205c02c013008803c00a4001c20d806682800fa05d02ac001f20e105c022c0f001900a80178418208b004db022c08203900cc001820be05e02e0081e20d806082e013208b03e81c40c204d01a8090010005b805801e00e004001fc0e206c030817009fe80dc06c03541880b504c8153801a80d0062022c099e20b0054022c01a005ef06b032018e08602b8127c41de0e006b034019008b0275201de0e006b034019008b02c0110011b80d4068032011604c8003e41a00c105c022c1100780240114030005b0040017c0b805b82d416008b03881540814e06701b80c2057027812401df20f706c832018e08bd006082c013208b0145f829011807c83841a00c805c02a41160780308100050005b883e41900b8054822c0f006002000a000b7e0a403e41a00c105f82f41700b004581e00c004f002df82900f906803381820bf05e82e016008b03c018000b7107c83441900b8054822c0f00400140016e20f906883201700a904581e00c2040013009000bae0d105c02501160188003e41820b704581e00c205900cd801e20d105b82a41160800248100033fc0d0064822c0c205fb004b81920b805b822c10007102c010005002600c5201f20e106c822c09e005ff07c83dc1e20ea04581040734007883601800a9045822010007f03481040720360105001e20d8064830011608804001040720370105802000f1070036418008b0400104072019f907883641920c0054822e900c802c015c09e0490220023f01f00f007083601a00c0050022c10006002edf81fc0f807803841b00c9060026410007f03b01b80c003ea003e41c20d806002a411608003c010407203001067822c0c205f0270130092047b883e41e00d706002d816008b04001e00c204e02080e6e20f9078035c1a00c005b82c0116080034818409e04101cdc41f20f006b83401800b004c022c100078030813c082039ff07e83e41ec0e805a82a40f17107c83c01ae0d106002c013208b04001e00c204f02080e6e20f906b834418009904582000f0061027810407203000c4581a000b7e0be05001f80f007083401800b105702b013208b04001e00b80579602b011607d038810406002d0148016820fe06a02000fe07d03701b40b805702a811007c014e106482e013208b02a805400bc20d5068032411604c,0x1e5c1dd21d891d331cd01c7a1c311be81b921b2f1aa519e71983191218e318a7185d17ac172116be1675162c15d6157314f514ac14141389132512dc129311d4114910970fe50f5a0eb50e6c0dfb0d7d0d340c8f0c380bd50b230a8b0a0009aa094608af07f0074b06e80636057704b80455039602d702b501dc015e00ac00490000) else (if page < 35 then (0x1160790308016c41160790348126c00ff070032411608003081700b0020d0064822c0fa06102ecc822c11005a02080f407402800f5001fe0f106002c0116079038818405d61028013c08202f0100030011a00c904581f40c205d02678838018208b02700baf80fc06082f410007d03c81b00b8035ff06082c0116071037813e000ff07803801820b8050022c11008003c81b00b00500278100051dc0e0068030416008b02700baf816008b03881bc05dc208b03c818400bc20d0064822c0ac04ee1058028011607903881a78416009904581e40d3fe0e106002c01160318003f41f40dc06a82d40f803dff070822c0e206f025803e980cc05a82c011607102e014009a04400653019807d038818409a0440065801fc0d0064822c10006102e01600a0020f107783b41d40d806682501160540268123c41820b0054822c0f2040002ec506d01c80cc06402781340974c07e83c41da0e106e814009a0440067883841b80d706082800c116039002ff83c41600a9053829414008b04401e40736008b03c81c40da04d01c80b2e00f004001c40dc05002680b7841a208b03c81a6900cf064031c10c08402c01400920440046082d41600a904580b3c41aa0d004581b40997007803841a008b04001c40a003001780b7841a00c1054822c111fc0f0077839415c06ec90458224082039bf03f81f20f706b822c10006e02f01040737008083fc1f20f0060022c0e206eef04581c40dff80e0068022c0e206db003fc1dc0e004c822c10007d0388138090020b003fc1dc0a9045822410006102801380416007c83801800b1057822c10007d03881a40730107e83b011607d03881b7f81a808003f81f40dc06d02b815408803e01e8053e416e0b5050022c11005600c5f02580fc05c028411608003e81c40d806102a80f0060028002c041f20f1060022c0e2005fc076030016008b0167e03c41c008b0068017641ae0d0067832818c08e02b813be41ee0e005c022c11007102c015c0820360147f022c08203f017db026011604101cdc01f20f007083641a008b04001c40d8030017df02000fc070836014008b03a01c40aa04101e00b6580b805a828411607d03880f0060028002fa83c81a00b404581f40e8071036dc02020f9070034018208b04001c40d8030,0x19ed19be1982190418bb184b17cd1769171316ca164c15f6151d14ba1471143513ec1396134d130412a0124a11bf115b10d010460fe30f7d0eff0ea90e870dfd0d9a0d360cfa0c6f0c260bdd0b520b090ac00a8409f9098809590910087807ed075506fe065a05f7052b04d4048b044203d2033b02ff02c3022b018600fb008b0000) else (0x1f80d506082d416008b03c81c00a004d002df82000fe07083641aa0d0058028013008b04001e40dc041fc07983541820b5058022c0f207002680162c0f20700188017e013007f03e81e40aa03801b8080032008002fe03041680b0054022c1000790360170058024002c001c20d0064828011607d02e8137c41600a904581e4080005,0x411038702c8023e0202016b00c700560000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2248 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (7308+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7308 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7308 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7308 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7308 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7308 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7308 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7308 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7308 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7308 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7308 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7308 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7308 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7308 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7308 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7308 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7308 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7308 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7308 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7308 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7308 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7308 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7308 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7308 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7308 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7308 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7308 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7308 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7308 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7308 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7308 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7308 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7308 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7308 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7308 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7308 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 8, refAt (2240+i.val) < 7308 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2248) : refAt (i) < 7308 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_18 : i < 1152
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
    · by_cases hp9_13 : i < 832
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
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases hp13_15 : i < 960
        · by_cases hp13_14 : i < 896
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := seedPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
        · by_cases hp15_16 : i < 1024
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := seedPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
  · by_cases hp18_27 : i < 1728
    · by_cases hp18_22 : i < 1408
      · by_cases hp18_20 : i < 1280
        · by_cases hp18_19 : i < 1216
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases hp20_21 : i < 1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases hp22_24 : i < 1536
        · by_cases hp22_23 : i < 1472
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases hp24_25 : i < 1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases hp25_26 : i < 1664
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := seedPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases hp27_31 : i < 1984
      · by_cases hp27_29 : i < 1856
        · by_cases hp27_28 : i < 1792
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases hp29_30 : i < 1920
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases hp31_33 : i < 2112
        · by_cases hp31_32 : i < 2048
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases hp33_34 : i < 2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<7308, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2248) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7308, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2248
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xecd008581a1c1a420d2b00838008c0d7a06b7016281e24167e0001047581afc065a0157034a81a140f16077303c781ddc0f1a06a9076780194105603fd04178264411da08ef03558235c055e0b49019080c7c18360989022640ff60ed20767041581dcc0eee0cc3025481a5c08a2072f089d40b160d321137072e8406420510065835480cb4060e06a7034a81a140f16078f03c681a1c0e5208c90370823b411de06ab046b82d24194a02c503fb401460d4e008500ce81a4c068e108b03b481d9c22fe082908ae81a0c0e2e06a3069581a1c1a421189089e845141ed60689086b8092404820239040084204071a0023035e8000c0002068f023181fac0ff61115029483d4c0b4a06a9012e8312c0212010b016880cb4009a0f59003282d1c00a2068d027980ff408e30419066240146065a06a901a381a0c0e2e068703b481d9c1a420b3f034a81a14191600f300288014c19860bd7041781ab4055e0db48231c422c0ed2076708bf820a422ba068308a281a1c1a420085034981c5c0d460d2b08c481a9c21ae019d089e81a2404920801084080e3400460001011c80904068e06950342819fc0ef2077303bb8118c0b2e0511017081aa41f36032d068e820ac1f3a044d041782624132202af06464118e0f120b3f084581da40ece117f0414845740d061145034383484010a0693038b81a8c1a56118903538435c033a113d0344809241002108101c68008c000208eb000181a3c1fba06bd035f800941ada0481011c80904068e0f6b034a81a140cfe0779029382894229e046300848042c065a004d07ac8138407fa0c8b041583d8c198605010354820bc01e60aaa81fec1a9c0d260347035183dac0ed20767034381a3417be04f7027f8140c0d520dd5066082d6c0d360cbf0839820bc07fa02af044b4118e0d120693034a81a140f16076903b381e3c0f1a0687008083724062a0d0d038681ca411da08ef03558235c11ce0b5f046d8237c11c60c8f00b98247c009a06e3004c80e4620e6080281c6c1a240d260347035181d9c020e004f0080803fc1e72004d068683d4c05c20315039482d5c1d521073019fc27ec0d210315834981a8c1ed6076903b3820ac1ec60a69056181aa205c3069302cb814440d5208c107cd407fe05ee0315054a406760d260347084581da40ece117f0414845740d0607170351834ac0d0e0d2108c4845141036000506b68041c03520ecd06258405c01c3012106d2402160d0e076903b38422c22fe082908ae81a0c1a4206a70351811c4103601cb015280014010a06d500f18048413320af100d483efc1f8e114d0344402162116076903b3845fc1052115d0341811c41036000500e581a8c227a0f6b02d6814940f2a080f0343834840d4e0699026f8021420160cd300d483f1c2301008587b581da40ece117f041481a8c0b5a069906af81a2c2116113d0292813ac1b4205d70353811c4103602a502f7845740d0601cb02f081a040f12083102d9800140bba0cd703ea81e54101e06870690816dc231205ed02f3845140d2a0685033f81de41f9605bb0344809240482023902e9810d40bc60d5d020b8173c010a04d10681822040bb2069b03e5837bc187e05e502e882d6410ba045f02318117408c205f70354817c40bbe05db02da8306c067e0c1102f5803840b82019d017f8019c168a0b1f06b6406760d4e08a507df81a2c1b4606d302df817e40bea114502e383dac0bd2077502de81ddc0baa0eb7064c8017c0b9a05c3034782bd4160a09ff02e482564079e0d1501c6817140be605cb02dc816c201c3069b034581b4c0ed2076708bf820a40f2a06870845845740d060d2108a280e4401c20eb7064c8056613fe068e8070c019c032a0d6d037e83562010b076903b3845fc1052079507e581a241f7e108b011c809041ed606a302d68357c0d1606d3089e8149409d604df0353811c4103602a508ae81a0c03960cd703ea84624167e0695034281e2c0f1e078903c681a1c091a0477041781cac0dce0967038781c4c11de06ab046b82194126a088d07b183fd409fa0b6703a08056411be08db05af8239c01c20b3b00288021400fa072704f74056611c208e30356807fc033a0bd701708056400a6092a8432c1a9c054a06950342819fc0ef2033f04328287c06230311017b41cae0d120fbf07b581da40ece117f041481a8c0b5a0d5f034581b4c2116113d0292813ac0f2a068708ae81a0c1a42118908a2835b4009e0067002683adc00be0af504ac81a44006a118707fa824d2086b069903b881ddc153210e9021a8111208e306a3084581da40ece117f0414844f41ed605ad029281e540d4e077103bb811c40d321137024e811141abe04df07a18107c2102068103c581da42116076708bf820a422ba0683041781fa4227a0795040783dac0d460cd703438348423121145034b8334c200a0cab08c083b5c0e2e034704d783f1c11a201070395804141ec60f5e84d7c1a0c0e2e068b036981a1c0ed207670690845140d7a0003002f81a3c021600670082824ec1a1a0ecf0401830e4126908d1834181c5c0ece0769065581a5c0d0e0d21041483f1c1a960107054b8041411a20f5e8238c1da40ece117f041481a8c0b5a07950845844f41e82080f07b58335c0d0e115d0341834840d4e118908a281b541a7209af034780a9c00060a3704e981a5c19a60efd008b846041dae0fc7038b80d1c020e02fb00b88086c1a960105017783f6c1d9e0a990238824d4119f08cf054b4274e22fe108b03b481d9c1052115d03ca844f41e82068f051b81a0c000606a7015381a1c1a42114507b583f2c0902118303448274c04920fbf05be804941fb20d0303e581a6c187e0b59079e81aa4067e0cb508c242df60daa0b7c851bc1a0c000606d5034381da40ece0d21041481bf40e52072f04158200415da044907e581204105e0fd903448272e146e09ca84d7c1da40ece117f041481a8c0b5a07950845844f41e820f6b066b814940faa068708c58463c0e52072f04158200409ea04490240826bc16b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8e9049a812141786059707e083f14127900518353846240d46108b03b481d9c22fe0829089e845141ed6068708ae81a0c1a4200850349834ac0e2e034700ce801441d9a0ed700838042c004606bd035b80b1400ca088d07b18322c10590065884581da40ece117f0414844f40d461189004281a9c033a0693002883b5c068e115d034181c5c228a) (ReplayFast.packedGroup 0 0x6583c782e94167e0fa3012e8042c05fe0175007f8217c1b2606fd038b803cc1036))))
def a0 : List (Nat × Nat) := [(40,0x1f80b004581e40e0005), (50,0x1f80f107403841a00c906002e81620a2050027813808b043021010007d03c813409004202080f007003001780b4044005), (112,0x15406a01f40f205802a8134028005), (172,0x80030417c0b0050022c080034), (255,0x2f817807e03e010007f03e81e40e806c02e016007e029), (354,0x9603f01e20d5068030011604c01e00c004800c), (368,0x28010107883b41c20c00458200070020), (392,0xbc83f010007d03d01d00d805c), (394,0x5002000e106002c01160800380138070020), (415,0xb6053822c108027), (454,0x4641c20c005802a011607d03c81c009a0380180080018008), (456,0x5f02c011608604200d805c027), (538,0x4001c20d0064828011608903e81740aa04c), (568,0x3b01d00e506a832416a0ad), (1127,0x4001fe0e106e03581400860420180092047), (1253,0x2600ae04401a80a404001900a0030010005), (1470,0x33010806c02e014009a0440120050010005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a90349803cc0ed207670414839dc091e07230460833dc065a0a2103988330c0d32082f06e080abc2139009f8354800040ed2076708bf820a4211602450344844f40486080103b7844cc0d26072308a281a0c0e2e009f0083840d4189a082c804fc1da40ece117f04148422c000202450344844f40486080103b7844cc0d260683038b81aa400a207230126845141ed6077503b8835b410360eaf0240820340daa0731021b80494013e069f0661810ac10b60d1d013481a340f32103507d880a540a1e113f03ea81a2c14fe094507de834940d1d009f800081da40ece117f04148422c227a02430400845140d060245034481dbc22660693038b835b41d5e073107b581a540f12078b034381e340d0a078f05d282cfc1b96093b07e38200c0006068f01db8204c180e008583458377c19ed0051800081da40ece117f04148422c048a0689089e8090c1002076f089981a4c0e46024d08a283dac0d0e027703d3834ac202205a1006d83e5c1eb6068303478348400a206a907d583b3c020e032d06b683f1c10360fdd024f81204101a053f043e8116408ba098903f3820ba00a3068703b481d9c2116117f006d81a0c1a420829089e80004048a06890121820040ede1133034981e9c1eb605a1013f81c8c049a114507b581dd40ee6005103468295409f60b9d049983e640a56069106868139409c60101034580194020e0177034f83e34136a0a188032c28f4013e0afe8028c1da40ece117f041483d8c0d0e108b006d81a0c1a4211450000809140d12113d0121820040ede1133034981c8c049a101103d383e5c0d1e06d507ad8168404fe06e30645824741c320ecd007f835b41006081b01db8127c22b20d8b041382d8a0003108b03b481d9c22fe0829089e845141ed606950342819fc0ef2068703518462400a2101102d082fd40daa068b000082f7c1ec6082d03948036c0d060d210032820540f2a07a9078a84004101e0adb05b8846040e8206890669809040472002d057c8315c105e0121000283fc411ee0901047c843b4150e07130031832840e4a0b528032c1a1c0ed207670845845fc0d460051006d81a0c1a420829000083d8c1ed60bdf041681b8c20220729036a816842312113d08a281a540f12078b03c681a140f1e0ba5059f802140e2e081b05d38322c123a049f05d7820bc1b960fc7035f80194049210a1034482ee41f560f7a8032c1da40ece108b08bf81a8c00a200db00428206c0002082902d08127c175e082f08c481a1c0d060d2107b582f7c105a1011036a83d8c0e2e0c8b0394844f4228a0801003282ee409020c4d040c821f415120f7b03bd81e041bde0689060e804d41a5100db83b481d9c1052113d03c9845741ba2117d0344830541001008583b481d9c22fe08290351800041ec60f6b05ef820b40dc60051080881ca40daa118908a281a1c0d060d21038b824741ad9000183b481d9c22fe0829035180144202206d502d0846242116113d08a283dac0f160789034381aa4010a06970656809240e5e117d008b81a2422ba0ad50623846040d0604e707ad80d0c1d9e000106b68041c064a017107d5825240f2a11470684820ba0003108b03b481d9c22fe0829089e802140d2e024908be81a8c0d12118107ad801441ed60ad50273845740d060adb077e81e240f160687065682fd420221189040d8127c01b601070000803960d7a0fc6806dc1da40ece117f0414801441036049f0845802140d2e117d012481a240d5206a308c083b3c0686113d07ad83dac15aa04e708ae81a0c188e0adb08088045c0e5e0efd03c481e2c0d0e0cad05fa81a2c0daa05a108c4845140cfe077907d5804140f2a0859076b8039401b6114708c6820bc064a033104c882ef419420baa8000c1a0c022e072f03c481da40ece078b0343832b40d1606d508a2819fc0ef201070085805dc172608c906518017c177a0ca1000082a3c01b60baa8042c1aa40d460f6b03b481d9c22fe0829002882fd40d161011036a816842312108b089e845140d0e0085034481e9c1f96076f08ae82b54188e1181038081e540d0604e701a1834ac1f560f9706908041c0216032d034783f1c1ada06bd07ee8206c1946005f02408127c0a7e1159043e81164131207dd05f882dac100603b706c54021600ca06a9035183dac0ed2076708bf820a400a20bf50345840440daa05a108c48422c227a1145034a81a140cfe078b03bc81e3c0d0e0d2d0120808e4182a002d0341806740396012100028021411ee0901047c820541ada0997043d8335c0f5206fd038782b54200211490650805ac09ba10ed00318134c228e075b03928324c10c604f503a082fe2033b076903b38422c22fe06a30028830540d060f6b041482fd40d16002d012481a1c1a5a06a9080881b540b42113d08a281e2c0f1e081b02408127c1032087d03bd81e04101a0c03056a81fe40f960449009282dac19260b6f07ee823dc17720d27043d402160daa11450090840da00cb06a307b581da40ece117f04148014417ea068b080881b540b42108b089e845140d0e0adb027183124184207a9070e81a240d2601210696800b4206d005188c481a8c2116076903b3845fc1052113d08a281a140f160b3f034381e24196208d3046a81a540ee2078f03bb81e340d4e005103d4845f40f4e079d03d181a4c1a5608010344820b40d1603470120808e40da600e70016801940d321081075780a94010a06a900798382c021601ab018382cec1712005f04c9821dc04be0b5d056683c9c11b204a3068982374034a0b45047281d9417d1008583b481d9c22fe08290845844f400a2117d0400801941d5e0699034381a8c0f4e0689069681e8c0d1607a9034981df40f0206a708a28165c15f2082f004281a0c1b06071700838312a010b076903b3820a40d460f63089e83dac091e0c1f06178300c187e0e028032c1a8c00a207a9034981a9c0f46068b007380d1c0ece076903ce820b42116117d040081e042312117f0414844f4228a0f6b034a81e240f16068703c681a1400c9) (ReplayFast.packedGroup 2 0x538028800040ed2076708bf820a4211602450344844f40486080103b7844cc0d2607230126808cc04761145035781a540d0a06a9004f81e4c22ba0de303cf820b40d160e77007981b4c1bbe00db037381bf40e220c35089a80a5406760291042f801f400f611770029824cc13fa02ad01588269a01b7))
def a1 : List (Nat × Nat) := [(0,0x4581e40e0005), (40,0xfd078822c0f2005), (41,0x1fc0fd04581e4010005), (50,0x2d813007902b810407c03801b8098032008), (66,0x1e00e1068030015808b04201fc0e205002080e005e020), (114,0x11804c01e40b00410128064010005)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x108b059f81a540d0a019f03a18095404a2068b03cf81e5c0d12082d011b8304c11820dbb007982f5c05ba08c9084281ab40dbe0c2a8029c01440d4a108b03b481d9c0e0a07350399809fc0e620c63040081a64091a005303c0801f40d4e0a810033401f60b3a098a8033c1aa40de60705037c81bfc2116027d039a809e404e60767013f81da418c60733040081cc40d321081075781cb41986082f00298019c0d2600510352812341ed6077d021c8109c086e0415037581bf4228a068503c582cfc0d0e078906588234c11aa069503c781e34033e059d011c820b411820dbb007980434060e032d043b806c413ba007b003e8271c16ba0abf04fe81d440eb20b49046c8081c11ae08dd03558239411de06ad047682f5c11d607450563408e60d26114503cc81e5c0d12068b075b806d60216088480d8c1da40ece0733040081c140e5a0cc3041781aa405760803015a8422c0e9a06f3037c81bfc04fa0735013c809cc04fe0c63039881a6421020eaf00298019c0d260f6b002881a94091a077d06b081bf4228a068503c582cfc0d0e078906588234c11aa069503c781e340202032d04e380b7405b602df043b82d7411b208dd047281ab417ae023f03a481a2411e6106701e28420a033f06a9034981e0400a206a508a283dac0eea076903b381ddc0d0e04cf026881284087604b1022483754135a0b5b00cf80404157e010704db80aec100603c906a181a0a033f0693002881a941ed6076903b3803cc01e2068d040181e5c0a8e102502b04019e1ed600510352812340efa0d6103c081d9c0f4a0e7102d482b3c1dce07a1034481aa41fee04cf025881a9c0d160fbf0120823d403ca10ed019180b9c2055005383b481d9c0e660801038281cb41986082f002881a94091a0731075781a642116027f0631809cc04f20735013e81bfc0dfa06f90379845141ed60e170341800141a8601bb008380bec064a004f00da8014c0d1201ab03538019c0f2a0e7102d482b3c1f7e06a90874812c411ee004d020b82204085202390120806c40636019f068a831f405dd024187b581da40ece0abb04db408e60d520f6b03b481d9c163201cb040182704078209b68033c1bcc0e0a06f9039881d9c0ed20733040083abc1c2e06830002845140e5a0cc3041781bf41a8606ff0845809f40e6a027f063181a64020e00530344806ac0d4e00670027801440d4a048d013c83dac0eea07710349803fc02020eb706a283d5c01d6068f01c580da411ee004d020b835840ef601cb049a83bdc0b260d0280e5c34340ed207670079803c4072101ab834c81d9c1cd2106303458105c005a08f68029c01440d4a048d08a281da40ece076f089981a4c1d9a0101049b83b3c0b3a04a10437824d200a31145084581dc40ed2076703bb845fc1052113d0000809140486024d0344820040ede1133034981c8c00a206a7076b8014c0df206fd0396809e404fe027303988318c1d9a0cc3034c83abc020e0307041780a9405de0a990628811140f8a01ab08ae835b40d0501ab834981dcc0ed2076703bb81e7c0f3204ed041681f541df2044d0354806760962019180798036e055e0abe8029c422c00020245034481da40ece117f0414844f40486080103b7844cc0d260051035383b5c0e46024d08a281a540f12078b034381e340d0a078f05d282cfc01b60701037781c5c1eb608e903d381e7c0f32048f002981a2c105a0295018780a3c1bbe005f042f800cc01e6068f049a8369c054a0c7108838164c213d00db884580004048a068903b481d9c22fe0829089e8090c1002076f089981a4c00a206a7076b81c8c049a0233011d845141ed6069503c781a1c1d9a01070085805dc052a02d1002981a0c1a420d6d040d83abc09020809036a8094c086e08c9020d805ac010a009f0142834ac1f8e0025054781af400060e3307f081a3c16ba0361083882364149208dd03488005c16a2069f08a58330a013f11570837402160ed2076703d381e64050a0e7704164014e048a0689089e81d9c0ed20243040081dbc226606930391809340f26115d06f1837440f3e082d089a81a2a00a3076903b3845fc1052108b0000809140d12113d0121820040ede11330349845140d2a078903c581a1c0f1a068503c782e94167e0051002981bd40df20d21047481e4c22ba009f06f181e7c0d52008504164014e0ed2076708bf820a421160001012281a24227a0243040081dbc2266069308a283dac0eea0771002981634013e0683038b80644086e00db034f8330c17c20af9039681284093e078105ee8206c0f920d6d053f805c4136900db88458000404860f6b03b381da410020245034481dbc22fe0829089e80644086e113303498014c013e0683038b81634228a069503c481e2c0d0e078d034281e3c174a0b3f06e58036c19860be1057c81cb40942049f025281e040d32081b06898358c0daa0d6d0347805c422a9019183b481d9c22fe0829084580004048a0689089e8090c1002076f089981a4c00a6009f034181c5c00a207230126845140d5e0481040d835b4020e028b007f804041a1a0121009a80a140e5a07310787810c420c5013583b481d9c1b8a0ddf07c0404861cee1129034681e641f3100db83b481d9c22fe0829084580004048a0689089e8090c1002076f089981a4c00a6009f034181c5c0b1a005108a283dac184a0437006d81284148e04cf0544821f41ada0781034d8318c16c20def00c8830fc0f9607d3042983c4a01b70001084581da40ece117f0414844f404860801012281a240ede0c25089981a4c00a6009f034181c5c0b1a0723034c81b540e6200db024f8133c1512087d03c081a6c16c20def061f81f2c0fa60ae707894036e0002069903988422c04860f6b03b381da410020245034481dbc22fe0829089e810dc184a1133034981a0c0e2e072301268451410360bdd06b681efc0f8a010700b882d8401fe086f073183e02013f076903b3820a40b1a02430400809140d12076f089e83dac17620c0106138123c1842082f06128303c086d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8eb0476823bc0d5608d705a4809240652033b0142809540d16079f03cb81a24105a0db70079826f41006040301e482752049306a907b581da40ece0b1901918200c036303c904db4019e0d260687002881a940f0a0781003e81344095e0dd503bb8133c087607750224826b416b60741035480d040962076703b482b6410360a9903818014c228a) (ReplayFast.packedGroup 0 0x124c1e3c174a0b3f03b481d9c0dce0717038a81c4411d2))))
def a2 : List (Nat × Nat) := [(40,0x22c0f2005), (41,0xe104581c40a2005), (51,0x2000e607203841b00cf066831c18a0c0058822c0fa07103701800ae0440100030010005), (62,0x7e83e41c20d80680334140060), (66,0x5c01c20d005882a411608003881b00a0030), (79,0xe1068030016008b03881bc09600f), (109,0xfe06002000fe07903701780ae04101f00e0060020), (144,0x3841a00be054822c0e206f), (154,0x1fa0e106802a4116071036810407a006), (200,0xfe06002000fe07903701780ae04101c00c005e020), (206,0x3f81c20df067830010007f03c81b80ae04101c00c005e020), (207,0x10007f03981c80e106c034019e0cd06383141800b104582000fa06e03601800ae0550180080010005), (213,0x8c83f41c20d0064822c09802900a0030010005), (216,0x10007c83a01b00b704c81fc0ee057), (218,0x96830010007d02080e005a020), (229,0x16008b03f810407e027), (284,0x3001620af04582000fa06c0180080018005), (288,0x8003e41b00c104581fc0ee057), (292,0x10007f03e41e60f0074036018e0c005d02c414409e04e022c10007f03e81e00e206e02f015c0a004202080c0044021)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0346839dc04fe0253012a8095c0d16044103cf8131c055a0107008480434065a02d9001781aa401e60f79018e80c6c0ebe02488017c1a340ed207670343834b400a206a507b5837640d2200ef0574829e4005e069b077c81a3c0a0a03d3083d40b66228a0683000280ad6038e00228156c1a4c0e3600510352845141ed60f570080838240d1e00ef0150c09c40d51000b83cb81e640015027f802981a4c069600510352845140e06078507b5839dc19ee0285035480a541d9a0f57008081a3c01de0271813e81a4203d3005308458091c1ed6077d03c281a5c086e069301a581c0c0d320125012981b5403d2071b08a9808e40532068d073b80a1203d30699036a8094c2116024707b581df40f0a0697021b8049400a6023f011b81a4c06960051035281c0c0f020207046c823740f1e027103cb81a341cee0285019d80a6402d6016700f1807a41f8a0737034e813540b2608e5020c81aa40d5a0989007982d34063a031b03af82f5204e30201034c81b5404a6108b012383dac0efa0785034b810dc024a0053021c81da40ece0687069681a4c0696070303c081e2c199a068b075b808e4005a0175048081c5c136a0fdd034180d7409aa07f504978118419950207810381a5416b9025d83c781a140f1a068703c581e240d2a0ba48100c1a4c06960197003381a6404a6070303c281e0400a600510352845140ed2076703cf81e9c04ba0085076b81a2c126a02990147822e40b2606c104b88133a032f070303c28014c00a206a508a28422c0ed2076703438124c091a0683034b83484048e068903d281e7c0f3207a7034981a2c105a034b07db80a2c2269006783be81e1400a6005103528451421160f6b03b481d9c00ce05a9088b816ac0b2606a9012e81a24048e0237011f8200410920437040d8105c001607970416839dc032e085b04178080404e20279816c8092204e306a9034981d9c0ed2082d00798206c0e06077d03c0845140d2a078903c581a1c0f1a068503c782e94167e0c1304e381b9c0e2e032d019480cec11d2085f06db80a141eda111c8124c1a54040e0b5d046c823740f1e02dd0104c0b6c19650207834281e2c167e068703c4832c411a608d503c6821dc0e0e0e328100c1da40ece0f6b03be8422c228a00530354809740d12024704008216c105e0785021c8109c0d26081b000581e5c105a00f3073b808fc046e070303c081a540f12078b034381e340d0a078f05d282cfc0ee6077704c480804040a02070226813541c66050d054c82d740e7e08d9046e823940d5a0bd704ee80a84065a0335061483ad41bea003507ee834fc11d10197802881a9400ce05930354816a40d26076703b48422c228a0053088b809740d120247040083dac0efa0849040d81e14086e0417000581e5c105a00f3073b810540872023f011b81e0400fa0dd502d581c0c0d2a077503c781ddc0d3601970371830fc09aa043b01248080c04120205071981a7c16ba042b046c8142c11ba09ad047281ab411e20251014280a6c05220ba304c14092601e6085300cc80ccc0536085f018e8065605d202848033c1c0c0f0a07810029845142116076903b38134400ce0697012381a240f4a079f03cc81e9c0d26068b04168097406961135049a80a6c095e04b30255839940d35006783b381da40f020051035282b641036078502688133c0efa005308a28422c1ed60d6100ca812bc00ce06a9021e80d04086e0247032981a240492025c80cac3dac0efa076703b481e0400a206a5056c8206c0f0a0d6102688014c2116069b06f78065421ca07a903d281e840f360ff7012481a240d16082d01388091c1f7e06d30371810e411f6027280cac1d9c0ed2078503c0813440d360def026782a6400a206a5056c801f40e06005308a281a540f12078b034381e340d0a078f05d282cfc0d26034b00ca8065c0f3e0799012e81a2c105a0935089a82be4052a030f019d820bc1e66108904744065e0d26034b03b381da40d360def07b581df41036078506b081c0c00a60051035284514211606890123810e4187e000b03cb820b410a6019900cb8316410060279038b823041eae09350347809f6077608aa813cc1d9c0ed2069b06f781df40f0206a507b581a540f12078b034381e340d0a078f05d282cfc11d20dd90630812da0017076903b381a1c0d120d2d034980d2c0e06077d03c281e0400a206a5034a81e240f16078d034281e3c174a0b3f0345833340da60ddf0073800b4047210ed038b83f74001608e9083f80d62032b0693034d81c0c0efa0785084583dac0ed20767013b809ec0f4e079d03d1840a40d12082d03698091c0dc60eb7021c8065404e70c3f00c44019e0f0a07810268801440d4a007d0381845142116076903b3812bc0d5203410033809ec0f4e07a903ce81e8c205206890349820b40da600e7007983adc04bf010b042f4019e0f0a07810268812bc0d52034103b481d9c15da082f07b581df400a206a5056c8206c1ac2005308a28422c0492025d03448091c086e043902138105400cd025d834980d040e06078503b481d9c0f3e0799076b81a2c105a11350126c03cc11310249838181e1400a6005103b481d9c21ca07a503d081e6c1fee06890345820b41f7e06d30483844d200cf078503c08133c087604d1025781aa406820a99002881a9400fa0703084581a540d0a067f03bc81a4c00ce074b073b809bc1d7e068d034581e640da600e70344808e41d76023f038a81c44033f02ff04564019e0d260687002881a940f0a0781003e81344095e0dd503bb8133c087607750224826b416b606a901a0812c40ece0769056c8206c0e06005308a28422c1ed6069503c481e2c0f1a068503c782e94167e02490033834841a5a08e9034481e7c1d9a0ed701ed81a2c060e0b0908834019e0d26078503c081344095e06a901a081d9c0ed20051035282b64103604cf054c81c0c228a019f0033809540d6e068b03cb820b4118200f30842409260d2606a901a081c0c0d4a0f6b034a81e240f16068703c681a140491) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x299034681e8c00f301010017c01e40509000b88458091c1ed6077d03c281a5c086e069301a581c0c0f02076903b38014c0016079d03d181e9c0a46027b034681a2c0da60eb70085805d4055a006704da8133a0017108b012383dac0efa0785034b810dc047e023703b481d9c0d0e0d2d034980d2c0e06077103bb807a4082e041505238019c0e36) (ReplayFast.packedGroup 1 0xf4c14bc156e1127026d82d6c08560427034f81a6c03720d0080bac1a4c06961145038181a64024a0253036a83224154a0167011c81a2c02ee))))
def a3 : List (Nat × Nat) := [(5,0xe106c030016208b03e81c4052005), (23,0x2e00f004001c40d805001f80c005e00f), (51,0xe106c033416208b03e81c40c0005), (60,0x2e01400780300100071036014008203801800bc04000f), (186,0x6603141800b104581f40e205c0280080010005), (202,0x2e00f004001f40f6071037014007a030), (203,0x3841b20b104581f40e2005), (207,0x9683f010007f03e81b00cc06402e010807802200f007002400a), (244,0x7e03e41ea0f007203801a00cd064831c1780b505682a81480a204582000e206102a80bc058020), (256,0xe106002c415208b03e81c40c0005), (259,0xce808b), (260,0x6c506d01fc0fa07b03901980c805a), (292,0x22c0fe07d03d81c80cc064), (294,0xb8830010007f02080f007002f), (302,0xb2608b), (303,0x4b418008002080f8078038), (312,0xff07c83a01c20d805a822c0f0036), (313,0x53819c0c9063821810806e02f014009e00e), (316,0x11607f03e81ec0cc064), (318,0x7f83e41d00e106c02dc16a078), (336,0xf907403841b00b504581f80f0036), (346,0x11804c01840aa0380100064028008), (364,0x8c026011606102a8080010005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78b00058319c0e06077d03c283dac0d0a06a1071281a0c1a42002d034980d2c0e2e006103d381e640f3e0ed7034681a2c0db6025500b581bcc0e5a073103998015c0d2e0eaf066181a7c002601bb00e48041c021602950013800941b7e005f083e83734019600cd01b381d240d4a0383058a844241266024f021c82424026e024a80e4c1a4c1dae071707b583b34116e094b0065803340d520691059581a9202d70769034381e240ece078b00058319c00c20799034681b6c0f3e068b001681a4c1dae07a70350838940d06071701a5834840e06078507b5844d4052a030f049383b34116e094b036c8032c019a00b9035481a440d4a068f02c9815341da608ab08488400c091a053d070d8433a00c30767000581a841c4a0683001681a4c0e2e034b034381da41a42078903c58319c0e06068900628015c0392068b012a822140212010d014a80184050a079d034681b6c006e0b350464401860d12002d034980d2c0ece000b0350838940d0600c5002b807240d160255038b82214021202950156809140d4a0247034b81e140f020061034f8330c04f6015b813481aa200c30689001681a4c06960767000581a841c4a068300628015c0392068b012a81c5c110a0109014a80ab4048e069707b581df40f0a0245035281234086e017700858041c01ce068703b4834840f12078b063381c0c0d2a0777000980094005201bb075781a74148e06d9065182de4083608210650801841eba068f00b58079c0eaa0355066d8056c19b102ad83818409c050101c983448015c0ece000b0350838940d06002d03498031406960769034381e240f160c6703c281e8c0f2e068d073b807240d2e0247062a8355203930769034381e240ece078b00058319c0d1207970346800dc0db607a3002b81a841c4a0683001681a4c018a071701a581c0c0f0a0781013f81a7c00260d5300368072204ff0769034381e240ece078b063381a240d1a0037036d81a4c0d420cc3063582f240d4a027b035482304021a08ba813dc164c15f101c983b481a1c0f12076703c58002c18ce07970346800dc0f0a06a1073b81b6c0f460057071281a0c005a0693006281c5c06960d2103818004c122e090d01428009404a601bb0757401b60e06077d03c283dac032e069f009c801b4101a069c80cbc1df40f0a047704f5401b60d920693034381da40ece06830690806ec0266013906dc83c3c2219005783b38002c0d420e250341800b40d2600c5038b80d2c0d0e0769069081e240f160c67038181e140dd6072d039881ccc0d360697066183abc0d3e001300dd836e4004a0107044281a2c0f2e068d001b803cc121a06a9021483c3a005b068703b481d9c001606a1071281a0c1a42078903c58319c0efa078503c083dac0f3607a103d2838040f52068d034581a240db60e77012a801b40d4a05a9001681cc40e660c63034b829f4091a0eaf034f82b3c1c460439009c8004c096206a9048c809041591002d835081d9c00160e25034181a1c0ed20d2103d2838040f52068903c281e6c0d1a0e7703d081a2c04aa006d0352816a40f12078b063381b6c0e06077d03c083dac005a002b034780f3c024a0acf0267837940ac2055f054c814e40a7a069d00cb8015c048e0439022f81f3c1c42069f05ac8004c1a6e04b1048c82b2200af0767000581a1c0ed20d2103448095400da06a503c481e2c18ce068d036d81c0c050e030f014680a441366007b003f81a4400ae054d017880bbc062606a880cbc1a1c0ed20767069081dcc0eee069707148091c0392086a8092c1a1c0ed207670690811e41eaa048d034f81a5c025a00130038c091c1429006d806880d141c3d002d83d081a2c04aa0785035081e6c0d1a0e7703d281a240f5207670005838040d0e0769071281a0c1a420703003382f24048e06a5034b812340d42076703d481e9400160703034381da41c4a06830690838040d12078503cd81a341cee07a103458095400ce0bc90352816a4048e069703c481e2c18ce077d07b5810e41c42002d0026802bc01a60691045582a740d52069f04578004c12c5006781438018e051a004a8016c1e840d16025503d281a240f36068d03d481d9c001606a1071281a0c0ed2068703c481e2c18ce078101468270c115e069f057c81aa20017077d03c281e041ed6076903b381a1c00a2108b03528002c0f4207a5034581a24005a025506968091c0d2e006303508014c032e006702d4810dc0d320ff700928460c16f9006388458002c0f4a0689012381a5c0ed207670343834b40f42068b036980954005a079b034681ea400a206a508a281c0c0efa078507b581cd40692006b038c81a0c1ff2049501ec83f74086e0063014782404226a110108664018e21160689012381a5c00a206a5034183fe41fba076903b381a1c1a5a068b036980954005a1145003182a7c0d1e0c3d06898241c11fe006c8035c01a400c6006b0493820cc00db028500368013200d7006b0038801340473028d0142401a600d2028f04928013400eb00750142408060ed20767034381a241a5a068b0369800b4228a00e7075b81c6c021600690492807a615820a2e8005c01440d4a108b08a281da40ece0687034980d2c03d2068906968091c0016069702438065c092a069d03508290403ba073507b9407a60d261145038181e9c0f32079f076b81a340d1601e9010081a8203d306d3012a80d2c0e36073506c48042c052a005f00bac0184050a06b30038823220017069301a5801440d4a108b038181df40f0a078107b581da40ece07890343834b4048e0697021c810dc001606a108bc81c6c0e6a017504048291c03d20107008580434044e02d9074083b2420b2069f0212831840d360691062c81e5c210e068a80f4c422c048e069707b581df40f0a043703b481d9c0d0e0d2d000581a8422f20693038d81cd402ea0a47020a810e4069600510352845140e0607750766803fc110a0f570080803ac0d16068f068681e8c0f2e068d0460826f401de06a903488153407760563083b841e403d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1129013681aa41f3a069b078781a7c089a0139002b81a0c00c20227010f808a40206094b05fe801cc0d2206ed036c82444127207f100e0805ac1d9a03c7042a405ae0d3a10d9021881a5c026f011d00a8401860d360349039a8215c037a1124802bc1b6c0d26076903b381a1c1a42001300df835fc044e091100398040a005b0769034381e240ece) (ReplayFast.packedGroup 1 0xe0c1a1c0f12076703c58002c18ce070303be81e140f02077303bb81e9c0f4a079903cf83c240d26068d034583b5c0db60255089a80a141522))))
def a4 : List (Nat × Nat) := [(5,0xb104581f40e2005), (22,0xb104581f40e2060), (43,0xff06f833c18008b04001bc0c205702801180780300178080032007), (48,0x16007f83b81c00df04c822c0fa071030815c09c020), (49,0xb882a00d00300148098048008), (51,0x7802a00e206e03601a00a00300148098048008), (52,0x4b41e00a804001c40d805001c00c005e0290120080018008), (53,0x7802b015008003881b00a003801800bc05a0290120080018008), (54,0x7083241800b104c022c0fa04802380bc052007), (56,0xc804301c40b0050024811805202600b0038010007), (58,0x2e00f004001c40d805001800bc04e00f), (146,0x3e41c20d904581c40a0029013006401c007), (155,0x14806403140b0055028012408c008), (173,0xfe04581c40de04f), (181,0xa403801b20d4068031c116058028013008c008), (186,0x1700a084b01e00ac04001c40d805001e00c005e02d0128080018005), (203,0x3a01c20d706482c4090047), (224,0x2e00b1054822c10c08003e81c40c2050), (228,0x5001c20c906002a411608003e80c005e019), (244,0x28012805401f40c204101e00e006002f014809001e008), (256,0x2b015008b03e81b00c205002080c005e005), (284,0x9483c010007103701b00a0030), (317,0x3fc1f20e106b8324140060), (319,0xf006b83401920c005702a014008b04001c40c005001c00c0040004), (342,0x5c02500b104582000e206c034014007002d)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db801681e140382068900f58091c0d2e1179012281a9402720769034381e240ece078b00058319c0e6a0349002081a7c00be06dd001f81c641a5a070303be80b6c0d1602550142809b40d1a079b034980314110a022704648084c0db21059034c40b6e0ece076900e081a2403d6024703be81e141ed60697002081a7c048a06a5023d810e40d0e078903c58002c18ce0e21053e804e4005a073501a48017c007e070303b881ddc0f420797034981a34018a026d061b80a140d520253012b8449c0a96112b034c8110403eb057502b3407ae0016002d039a80d2403820041034f8017c007e07190344807ac12fe0b8f06fe407ae0e0601ea809cc00b4007e071900e081a2406920703009c80bfc03d707a903d181a4c0d1600c5044280424204d013983b481a1c0f12076703c58002c18ce002d039a80d2403820041034f8017c0dba003f038c81a241a5a0703009c807ac0f52079d03d1809dc0d26068d034580314110a0037008480434166a0a20809cc01040d3e01c103448091c0d2e0477012281a941ed6019703c281df41432003f001680d240e6a0769034381e240ece078b00058319c0ee2077701298389c04ae06990840804e408820415000880054097a04c7034882c840a9e03bb02b383d3c08d501eb802081a7c03820689012381a5c08ee002d03c2845e4048a06a5000581cd40692005f001f81c0c0f020f6b03b380a1413ae0ddd089481aa40d1a059302558152c0f2e079b052d8211c1ace0a0502b381a2c0d26056d0069834341a1601a98073831ca0273047703c2845e40d4a0767071281c640ed20687069681df41ed60699084083abc082e1059009c808641ef206a902c98152c108e0567006980e9c004a068f0036c06a4137100418016800fc0e3201c1034480d240e6a0769034381e240ece078b00058319c0e06077d03c28081c11b208dd07b581dcc0f1e07770009806fc008202db0173845e405d2006d0122808dc047e06a50246810e4086e0e21009c8086403ea01eb00f883de411ca069b035481ab4089a042707b1814240a0a028501288094c11e20415034c401b605d20769034381e240ece078b00058319c005a073501a4807040d12003f038c806fc008202db01738004c0e0602ff03d481e740d26068d006281b6c006e006d063a40bfe005a0349039a8002c0e060767014083c940fde0e268174c1da40d0e078903b381e2c00160c67001681cd4069201c10344800fc0e3201bf002080b6c05ce0247032a8195c1e4902e783b481d9c0d0e0d2d038181e140d2e024706a8803140d2607a907e6840fa05b700410016800fc037e0769034381e240ece078b00058319c0026071900e081a240692073503be81e1400960139074080854145601f5034b81cd40f0a077303b481ddc0d36005f0570843540899013983b481d9c0d0e0d2d03c481e2c18ce021b0012803140d26079b070082c0c0d19005f834d81a240e06077d03c283dac0ece0f9d08948146405060d5505e481a5c14fa06a48025c3dac0ee60777009683b2c02660139034b81a6c222204388020c1da40d0e078903b381e2c00160c6703c28389400820133017381a6a00830769034381e240ece078b00058319c038206890016800fc037e00410346800dc0db60e25000981c641a5a0349039a81e140ee207770488824541076021306b283a040d320d11034e81a5c088a02470770401060ece000b0712800b4007e071900e081a2406920735038181e5c0f3a079b034581a4c04aa00e7006280a1401fe0e41011380b6a007f076903b381a1c038206890696800b40692073503c481e2c00160c67038181df40f0a07810341838940096068d03cb81e740f36068b03498095412fe071b007380a14179202470894839040d4a069707ce83c1c092a069f076584494044e021f07ab803fc0d1e003f0020830cc00be092f03728244200970767000581a0c1c4a07690343807040d120d2d001680d240e6a078903c58319c0e06078503b881ddc0db6004b03d481e8c0a3e0693034581c6c01ce02e9034f83b2c05e20699087a8110416860575017f83b240d3902ff834981a24006e06db03b481d9c0d0e0d2d07b58089c043a09e9007f822dc1c2a069101e581aa4116606a48178c1c6c14760c9700d982eea05d3004b03d181a2c04aa07a903498039c005a071b02918147c0a320769034381e240ece078b00058319c0db606830712807040d120d2d01a481cd40e06077d03c281e041ed60f9d013680a241a9a0247035281a5c1432047f06348092c177606d9069e8232418c202df84a581a42049706a507b581dd40ee20777034381a6421ea0441020a826c40ada0c9a8025c1a0c03820689001680d240e6a078507b58012c0d3e024b034d83e741d460247016f4092e0ece000b0712807040d12002d01a481cd40e06077d03c283dac0eea077103b481ddc0d0e026d05c780a141aaa0bc901298095404ae1127034b828640d4a0699034581104223e049502ba815f40abe0ab701e9834ba00970767000581a0c1c4a01c10344800b40692073503b481a1c0f12078b063381c0c0f0a0f6b0125807c404da013301428355400960253089381a5c05da0daf05e34092e0ece000b034183894005a0349039a81da40d0e078903c58319c0e06078507b581a6c05ce004b0125806e4037a01b3034b845e4178e0217012981c6c1522069307f581aa205cf0f6b009683b2c05bf0a8d034b4092e005a02db034581e840d26071b012580b76160206a8816dc1a6c03820689001680d240e6a070303c281dcc0eee025504bf80a14048e1129034b8113422f20e8c8125c1a6c03820689001680d240e6a078503b981ddc0e360d7f0740811340d2e024707514012e0ed2068703c481d9c0f16000b0633807040d120037036d834b4005a0349039a81c0c0efa078103ba8087413d209110348824e4049602810792825fc13c2004b012b81a2c0d1e03690127c0fa4156d024b834181a240ece0bc9012381a940d2e03c9040340706005a0349039a81da40381) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf3035281a5c124e06910354845e400b210b5003f8377422f5004183d481e8c0d26068b006282212007f002d01a481cd40016070303be81e141ed6076903b381a1c038206890696800fc0e320041034f8017c027201eb0123809140d2e0a190352811ec0872042b016d814640f52079d03d18147c0a460693034681a2c049600c5044281b641441) (ReplayFast.packedGroup 1 0x4e61a5a0291014680a7c0e6a078903c58002c18ce070303c28039c110a0a2f03cd81e941c020eed020381a341b9e004d012381b6c01de))))
def a5 : List (Nat × Nat) := [(31,0x170058822c0fa071), (32,0x14007882c411608003e80a4040019), (37,0x3801a008b044015c08e007), (47,0x2e00d705882a0116080038814009c004), (54,0x11906a01f40b805802a811006a019), (156,0x2e214007802c414408b043021010007d038818408203801680a4040019), (212,0x3f018008003e81d00d805c02080f807002d), (250,0x10007e83e41ec0e806e83600fa078), (295,0x3f41d80b505682a814802c), (366,0x16007f038011607103081600ae020), (367,0x14006002d811608002080f0060020), (376,0x7002000fa06102b814009a04101680a401c008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd8f00a9806b4045202d904dc8086418ce068f010580d0c0d36044d0894844fc050a1139039181a4a06870735036e807dc02fe08cb0354844fc2272115a819ac1a0c0e3201c503c481da40ece078b0343832b40ee6077707148319c05b2021b010c805ec20890331834181c640d2e01c503c481da40ece078b0343832b40ee6077700b8805e4062702d900a880bfe1c520c668174c1a240d060697034e8044c0f12076903b381e2c0d0e0cad07b581dcc0eee06d5036c8319c0d160e2906c78055c035a09b9034780f441c1a113901b0813840d260ecd076880e14015603730348407ae0f12076903b381e2c0d0e0697065681cd421160fd100bc808a4052e021900f5819841096016d037880a241bba017f0716407ae0ece0281059181bc40e3a0e2d00bf805ba023b0683038c81a5c0d3a011b0089807140f12076903b381e2c0d0e0cad01a481cd400160f6b03528458c04860c6707e88054c05a602970505825cc12ca0691008e81a2202370697034e807140f12076903b381e2c0d0e0cad01a481cd400160f6b03b981dc40eee10cf026481e1c05b60683066981c64023606a508af8458c18ce0e2905228054c05a602970505825940d22011d88198403c0d25011b83b481d9c0ee2077300058433c09920787034b80b6c19a60699025081a74038a078903c581a1c195a0349039a81ddc0236115f08b1819c418ce0e2905228054c052e0a6b04bf844e41d81011b83b481d9c0ee2077300058433c09920787034b80b6c19a60683034c81284098e04c3034e8071403ba078903c581a1c195a0349039a83dac0eee01eb034980f5c0812040b02b08157c15ea07d706858046c18ce0e290174804740886025703e180bbc0a820309018580c3c227203a100a681c7c048e03850499834140fa20ccf05ad83604071e0dd7035480a1413ae0e2c8174c0d240d3a01dd034b8071402360d0b03c481da40ece078b0343832b40e6a000b0875805441b9a0309087980bba0237069d034b8046c000a10ea816dc1d9c16720e2f01238422a03d7071b039181a5c038a078903b481d9c0f160687065680d2419a601eb01e280f7c07ae0691002c8041c1d9901eb876b81a0c0e3601dd01a48002c1ed6056102af81f5c1a16002d0348802ac00b202fb0177843cc22050059834181e2c0ed2076703c481a1c05b20025001fc004418cd002d838d81cd41ed60f0302a682c840aa606a9034f83b3c1615000b87b581e2c0ed2076703c481a1c0f0a077d03818002c18ce002d039a80d24007e0295002c81a240f4a079903cf83c240d26068d034583b341dae06db04a583b540d2206a901e3807ac1c4a0683069080724019609270352822ac0db2048302618433a03d700590344800b4069207a5001f80a540e06077d03c283c241d9a0693076b8252c0d2203c7076a81aa40f3e068b018781e041ed6077103bb807ac0d4a054d016d83d540ac2056302c48342c118a0c71034c8077422e201e1034e81a5c088a01cd022a80b9e06b20682816dc1df40f0a002d002c81a241e12003f014b80a7c0692073503b481a1c0f12076703c58002c18ce077103bb83a040426083b06b2808540d2e01e1034c81a74195a0445020f80544161e104480f5c1df40f0a002d002c81a241e12003f014f80d241e32102f0740845f40d2d0059801f80a5c0522029f016b800b40692073503b481a1c0f12076703c58002c18ce077d03c2834b400b206830712807ac0d4a0245078c81f94205e068f037383c240e360f2d034981a5c029a0dfb04f281e6c079a0131082281a7c1d1e083905a5807740d3901eb83b38002c00b20683071281da40d0e0d2d001f80a5c051a0295001680d240e6a078903c58319c0e06077d03c281e0404ba0b3f00e08092c147e01eb012283c64205e06e7078481c6c0d260e010776804941c1d01eb802c81a0c0ece025d03c081e140ed2068703c481e2c00160c67001681cd4007e0297071280704167e077d038180d24052a024b051f824bc1a5a029107b5807ac05b6068d036d800dc024a069106658223c015206a9072c81a4a05b70703001680d24007e0295002c81a0c0496078503b481a1c0f12076703c58002c18ce0735014b838940382029f03be81e040f32079b077781a4c22420d3b034e81c6c0152102f0347806e42236069080f5c1c0c005a0349001f80a5400b20683012581d9c00160e2503b481a1c0f12078b0633807ac0d1a079703cd81a2c0d26071b0442407ae04ba078103c281cd4052e068300e082cfc0efa0a3f03b481d9c0d0e0d2d014880a540e0606db001b807ac024a06a90348809ac1b6e00f703cb81e6c1f66068a8125c0f4c07b603d9034781a4c0e360f5680f5c1b6c0d060295012e83dac167e0767051f824bc1cce012502b081a440b2a0693038d8220a0383076903b381a1c1a5a047f024a812640d3e0ecb034b804e6048e014c8092c1da40ece092f01ab8245c1d96069e802cc1da40ece06870696800fc051a029f014a800b40692073503c481e2c00160c67038181e140e320041002c81a2c0f3e07a103cb81a4c1bea0f57034680314144e00f3034781b6c006e0dcf05aa81a440d5206a5012380eec0d2e11790092845ec092e105c8092c1a941ed60125045540166007e029f001680d240e6a0769034381e240ece078b00058319c1ed600590062802fc01a200af006981a4c0d1e06a5034881e6c1c02068d036d804e40b52012505908157c1156069f029c81aa41ae2069c809cc00b40e32003f039a81da40ece0687069681e240f16000b063380164018a069303cd81a340db60adf034c803440d4a034903c2804e40d2e0247082b404e6005a0719001f80a7c0692077d082c83a0200b3002d01a4800fc052a0719002081da40ece0687069680a44051a029f039a81e240f16000b063381c0c0efa0785009c81a4c0f3607a5070083bb40d1a0dcf00268091c0db606a5034b8249c15be1179002c81a6400fe0985082c8377422f606a8809cc00b40692003f014a81c640082076903b381a1c0271) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x683038c807ac048e0689008e81e240ed2076703c581a1c195a073503ba81dcc0eee01ad037281bc40daa02e9063380a141c520ddd0781844a41b1e068d01ca81a4406e20331800882452035b0735034e81a5c0236011301988002c069201dd00e28094c0d06071900f58091c0d12078903b481d9c0f160687065681dcc0eee016700b781984066a) (ReplayFast.packedGroup 1 0x23b076903b381e2c0d0e0cad039a81dcc0eee0683038c80474051602970189404760d2e000b01a481a7403ba01c5008d8094c0226))))
def a6 : List (Nat × Nat) := [(5,0x58822c0fa071), (22,0x10007c83dc1c20d005c02dc1600a904582000f007103081700b0041), (31,0xa204f027010c08401b806402e004), (44,0x23009804581840b005501c00dc040008), (141,0xe106a034019008b03e81c40c204c), (142,0x1c20d4068032013809804581f40e206102c0154092044), (146,0x5c41c00d005b826412e08b0130038010007), (156,0x14806401c40b00500248118052008), (224,0x5201f20e006c834013208b0388140052007), (293,0x14007c82e413208b04001f40c2030), (365,0x1c209904582240e2049), (371,0x3601700a004a022c110018), (383,0x3841940a204f027011c086042012408e004), (408,0x149043011806e02600c8038010007)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25705a14082e02e20795034b8002c023a068300e681c640f12076903b381e2c0d0e0cad01a481cd40ee60777010581a24068e0247014b8422c1d61020b83bb81dc402e204c90105811140cca0661000581a5c023a011b032f8077c0f2a069303918132c0d0601cd038c81e240ed2076703c581a1c195a0349039a83b5c03d60107014a80c1c050a02ef07818198c0d22045702fe83a5a0417017103ca81a4c0e4604cd034b8002c023a068300e681c640236078903b481d9c0f160687065680d240e6a077303bb8107c0416034700f58041c02ae0ee100a88090c1c5206a5063380d74004610e700018408a068f06930391804740d06068901238031420ca02888105c1a4c0e4606970341807340e32078903b481d9c0f160687065680d240e6a000b014a80a5c03d60ee100c2c091c0d110171834b8002c023a068300e681c640236078903b481d9c0f160687065680d240e6a0f6b03b981dc40eee07870669805c4093a018501a381a94090605a901eb83ea41ad6056102af8082c0fae0d0b029a814e42206068f01e980f3407be0b43022280e44083e03a100a880a2c1c520c6701f4c451414a503df800581a5c023a011b034181c64039a076903b381dc40ee607870669805c4093a018501a381a940b5203d70241835ac1ed6056101058157c0fae053501e980f340a720d0b088180d240e6a01df033080864053e03a081e6c1e240ed2076703c581a1c0d2e0cad01a481cd40016077103bb81c8c0e3e071d0390810240816068b034682d3c18de0581034881aa4057e03cd02208111c03be0ee1013a82c1a079b0f6b034380f3207a7000b034b804740236034703528120c030a05a907b581da40ece077103b981e1c19a603d702af815840fae053906858440c0a6a0fa900b880d240e6a0777034380c24052e033500ef82d0c072203a1039181c7c0e3a0721020481a2c0d1a03cd81c38136c070a03c781b782d6a074307670142839dc1c5a116b04eb81aa20723000b03c481e340c8204e9063d8102207070289059181c7c09d2068a81a3c06140ed20767000581a5c023a077103b981e1c19a6068300e681c640f12078b0343832b40e6a077708b18090c18ce0e2905228054c052e0a0b01a1c403c0d21018583b481d9c00160697008e81dc40ee60787066981a0c039a0719008d81e240f160687065680d240e6a0777034981c8c03d6015701a18002c06920697008e8046c0d06071903b481d9c0ee2077303c38334c0d26072300f580a540e6a0185033c819c404860ec080c2c002c06920697008e8046c0d06071903b481d9c0ee2077303c38334c0d26072300f580a5402ae010700b8807340f12078b0343832b40e6a035d00118009402c60c67000181afc0d6e068f00a88232407a20347073b806141c59016380ab812740f12076903b381e2c0d0e0697065681dcc0ee20777071481b0c02a208c9020f8058c08890347824180d240e6a000b07b580d1a06e305a5014240d7600160697008e8046c09060723034180d240e6a0f6b0055802e4019a0691034783c0c068f0539087980a140b4a055e80f5c1a4c1dae068307b583b3412960ed5005c840cc0d2206a9034783b4c0d49017183b481d9c00160697008e81dc40ee60787066981a0c039a0719008d80d240e6a069901298077c03d60295018780a7c052e0f2900b88090c0d4a0483019a81a4c21360ecc819ac1a9409060f6b02d480f5c1f52055f068580bbc1dae0cae80f5c1da40ece000b034b804740ee2077303c38334c0d0601cd038c81e240f160687065680cd402a60179073d8319c03d60723038f81c740d26113905a781a3c0d2201f380528282203d7000b03b481d9c0d2e011d03b881dcc0f0e0cd3019a805e41cf601ad034381e240f160c6700a9807ac0d3201df012981a0c039a0719008d832b40692073507b580c4c051205ad00f98090c0d2206a500088120c07ae002502af802941f9d033580f581a6403be076903b38002c0d2e011d03b881dcc0f0e0cd30341807340f12078b0343832b40e6a077700b880c4c03e60691019a80d0e0d4a1163017f82912066b05ad032081da40ece000b034b804740ee2077303c38334c0c26067500ef8094c0d0601cd038c8046c0f12078b0343832b406920f6b0241819c407ae055f02048342c0a720af5017781a3c05f6033d0052800942186003e80f9c16b40c82076903b38002c0d2e011d03b881dcc0f0e0cd30341807340e32011b01a481cd41ed60f0301de8403c1af6040b012181aa407ea06a505908120c0d3e01f3012082c1a0627069900ef8094c0d2e000b008e81a0c039a011b01a481cd41ed60693076b80ba40d220f0301448090c0d4a048302d280f14005a05608174c1a4c0d0601cd038c81e240ed2076703c581a1c195a034900558252c020e01770012839ec007d01eb834c8077c04a6076903b38002c0d2e011d03b881dcc0f0e0cd3008d81a0c0692073507b581dd403d60171014080a1404860f03073b844a402420e2d035281a440d1a039504eb8120c06f606a908b580ffc0b26069307d48157c1dae00ab0685831ca02e3069903b481d9c00160697008e81dc40ee60787066981a0c039a071903c481e2c0d0e0cad039181c7c0e3a0693089c82d3c0d1e069101748319c1cf6000300b883a5a05d3000b034b804740d06071d03b481d9c0ee2077303c38334c0e46069305a781a440e3e11390347802940d1601df00e681c640236078903c581a1c195a0349039a83dac0eee0e29000882914004a06a5017d8086c090603d702d4826fc142e0d73045382bd412d901eb834c8077c04a6076903b38002c0d2e011d03b881dcc0f0e0cd3008d80d240e6a0f6b0184805e41cf601ad089f80a141646068b03918090c0d2606a501eb816a4081203e70241826fc1d66055e80d6c1ddc0ed20773034b81d9c0d0e078903c58319c1c52011d0341832b40eea0ddd0781844a40d1a0395071681a4406e206dd0198404760ee6077103c980b6c0f0d011b834b81a740236011300e281e240239) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x683038c805c40f2a0693010581a6404a6011b076b8038c01d600e7034480d1c0d1e068b006280a34185a038a808dc082c0d32025300b881e540d260723000581a5c023a0683038c8046c06920735017481a441e06039100f580a540626028481c8c1a4c0e46011d034181a24068e00c505f34082e00160697008e8046c0ee2077701058094c06bb) (ReplayFast.packedGroup 1 0x7ae0d1600eb01c580da4009a004700e5809140d5206a50246809c402e3069306fa834340eea07730513800e41d4d011b81a481cd40016077503b881a5c023a))))
def a7 : List (Nat × Nat) := [(141,0x3841a00c804581f40e2061), (142,0x3841a00b004c822c0e2049), (177,0x14107083541a00cd064022c0b0050018008002e007), (184,0x5001800b004581f406e030014809c040019), (194,0xa804581c40d2049), (214,0x2920e106803201600a904581c40de004), (245,0xa004a01d00e1064830016a0b005502a011808b03e81c408203f01e80e006002c0148080032008), (249,0x11804c016006e0350100064010007), (372,0x33018009804581f40e206102480f006e030), (410,0x17c07083541820b0054828011608003e81e00d805c), (417,0x17007083401900c105802a411607d03881a00a0036), (419,0x17007083401800b0054022c1000710360140092020), (430,0xd5068033419408c03e81c40da04c), (440,0x2e010107c838410007103701b00a0030), (449,0x2e00ed066822c10007103701b00d0050), (456,0xe106803001600a804582000e206c0280124078020), (464,0x17007803841a00c806082c011608003881b00a0030), (483,0x3c81d40e405782a414e0a2), (500,0x11804c022c0b00350100064010005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7900408028401060923055c8435c18cd0099839a819dc0c6200f7018980a1200ef000b001c8046c0f2a0fcb01a4845e403a2009d007d810640d120735081e8385c0d06068f005f80ffc047e0237034880ff40d4a048d01b481a1c0ed20767069081aa41ef2043b034f8330c007e01c70757801dc0132009b02bd80a3c17690099835481a440d12034903b481d9c05f6030101878026413ae0035007b818ac129d007783548002c013a0349034481a0c0d1e00bf034880da40f2a0719034381da40ece0d21039a81e2c0f1a040d07e9831bc080206d901478026c05f602fd048d8026400ee0aac8147c0d240e6a0675031180a1401db028f05c5402760d1e0af5007683f4a013306a9034881a240d06068f005f81c640d0e076903b38348406920735000581e2c0f120099063383a1c002206dd001482e640d160fd301f282bd4013602fd018280134013a0ab8804dc0bcc13be0248804cc1a340d520691034481a0c0d1e00bf038c81a1c0ed20767069080d240e6a000b01038236411ba077503b981e3c00060fbf036a800a4012e004d0193805cc051a08ff04eb83f640cc20d4700b480e5c22960c6f05424025e01320097004d80c6c065609f0822ac1aa40d2206890341802fc0d0e076903b3834840672021d01128000c1f7e00290223c0134087b0099055340896043a0225034881a240d0600bf034381da40ece0d2103c581e2418ce0e87000882ae4009a0029004ec027417fd003f834181c640d0e076903b3834840f160789010c8086c0046002507fb800fa0877071900df821cc0863021b010c410660d22068903ba81dcc0ed207770343839dc2252068d013880e540d52089d01348101e0fa6044f034d40ffe1dda028d014484074050103fd834481a0c0e32068703b481d9c1a42078b03c483c6422c6024501efc2bac18cd0369834481e2c0ed2076703c481a1c0b520599035281aa41e321163012282fb418cd00fb83ca83f2c0d120e170341807440d1e00bf081e81a1c0ed20767069081cd41e0603690352816a401f50369834481cd422c60d4d012283a1c108900fb83ca8385c0d06071907b581a94091a09bb059980f04216a068d03548102c0ac20f79007d82c4203a3079507e581a24207a0e17034181c640e6a0f6b00e880da40432021b010e8087c053e03df034883c0c076a028506a6816b40d4a09ff024681584166603f502a982c1c0d5103df870b81a0c03a2079507e581a24207a0719034381da40ece0d2103c581e24015e0059074b83bac004a0eaf0122800440d4a0c6702d481af41f91036983ca83f2c0d12103d070b81a0c0e6a0f6b07bc81aa40b3209ff01f9831bc07ee06910138802bc1cee0035018980a141a9a0f630352807c4079e0847034f40c4e0d0e076903b381a0c1a42028b0148821cc129e116080e4c002c0236003903ca83f2c0d12077103b981e1c207a0e17034181c640d0e076903b38348422f20349039a81dd40c82112f00e482bd401c600e7034781a2c0716036900e880c4c0d220f0301da80a140516029f01468008c04320eed002683de4048a0e87035481a940b3210e68189c19040f2a0fcb081e8385c0d060719034381da40ece0d21039a818ec06260271035483de40432021b014f8233413ae116080e8c3dac03a201c7035281a740b5203cd81e78209206270689073b808e415d1027183ba81dcc0ed207670343841820393077103b98002c0072079503c38046c225e0fcb081e8385c0d06071901a481dd40ed207670343804141a1a01c90348803bc01e203cc80e4c1dc40ee6000b001c81e540f0e011b0897819140c820fcb0344840f422f20349039a83dac1e060285018780a3405de02f3077681d140c86075d0122808dc049206a50354816a4091a07fe801cc002c02360e17034181c6406920f6b03b481d9c0d260723001c83b5c0ede02710189803fc0392094b00668301a06270693001c83b5c0e46011b08bc80d240e6a000b014a80c1c065a03130354841bc1d9e0f79014280a240636031d033a81d340ebe02ef03a28092206270307014a8042c04e2000b008d800e41f9604cb025f81324099a076f034983b5c0e461179070b80d240e6a0f6b03b881da40ece0777018981a441e060a490142819d40c0a06770179819cc17f605130566844540c420fe08189c041c0d060719034381da40ece0d2103c581e24119a069f018980c1c020e0ed7034381da40ece0683069083dac0d4a084702a580f4414ba068f0685824fc05de03d3843881a7204e3000b008d800e41f9604cb026681a4c1dae0723070b81a0c0e32117901a481cd41ed606170309803141d9a0f89014a80c1c048a0285017781a941cee106f030a83c8406fa055e801cc1a4c0e46000b008d8385c0d06071903ba81dcc0ed20767034381a24018a027106fa83434007206910513828a4079b068d0105c313c0d51003980058046c1c2e0683034981a24018a0349038c809c4110a068b039183d5c0d1e00ff007581dd40ee2038b01b4800e4043a02fd00f581cd40415027181a48046c00160e17034181c6403d60689039a8089c060e02710105c3c0c1a9a020a8138c0434020e068903498385c0d060719034381da40ece0d2103c581e240d2208cd034f8330c18b20271015080c4e1e32116305058319a05430477034181a4c0d1200c507b581a940b26054b04238159c074e03e08138c1a4c0e460769034381aa413ae062b0660400e60016011b070b81a0c0d260689006281c8c0e32068703b481d9c1a42034903c581dd40ee6078d00268011c048a06a50246805c4044e0307010581a4415d20039034680e5c1e420c5c8105c046c0d4a048d01a48002c1c2e0683038c807ac0d260689006281c8c22f2073507b583c0c050a067502d28082c0d1e0d41007183aca041706a5038c80eec20ba0e4b08a8405c60d4a0689034983dac1eae0df500b881a3c039602a080f5c002c1c2e0683034981a24018a0723034381da40ece0d2107b581dd40ee20295014683d5c1bea0885007f807ac0d1d) (ReplayFast.packedGroup 3 0x60300bf034381da40ece0d2107b582b7410e6069d034f82844140a0d330149c14d416cd0031834481a0c017e03fd035281a1c0ed20767069083dac0eea0771014580a3415ba0873002682ab40d3a069f001881a2c10e204ab02a58281407120d6b07358159c0a2607c3027740a3e0d4a068703b481d9c0d060d2101a481cd41ed6062b031780a14061e028b0177821cc0c5a0d31034f4020e0f2a0fcb034481a4404e20035020c8385c0d0600bf081e81c640d0e076903b3834840e6a078b03c48020c0c560285014580a4c051a004d055c802861f7e0c668041c1a240d220035070b81a0c017e0719034381da40ece0d21039a81e2c0f120313014283d8c0dc6))
def a8 : List (Nat × Nat) := [(24,0x5c42000ff070836017c0b0054028013008b03f01c40d806101b80d4060026), (28,0x70834018008b03e81c40d8061), (31,0x2000c9060826011608003c01840bc05c02c0140070037), (59,0xfe070834011607d03881b00c2040), (65,0x1fe0e106803241820b6058022c100071036018407c035), (75,0x1fc0b404001fc0fa06e02f00e006e035013809002e014), (76,0xff070834019209804582000fe07103701b00c203801b80c005e026), (77,0xbe03f011608003f81f40d80660320170078035), (78,0x3041680b0054022c0fa03d), (80,0x1820a204f027011608604200a404a006), (118,0xb882b00e204d01e00d405a029), (125,0xe106803241820b7058022c10007103601840b8040), (184,0x2800e106c03001600a804582000fa078018009c040019), (228,0x140070834011607d03881b00c2041), (232,0xe106803241820b5058022c10007103601840b8040), (245,0x2e20e1064830015008b04001f40e2020), (261,0xbe05b02c015e0aa054028811c08b04302100fc02e), (274,0xb084601820b6054026011607f01a80c0040004), (312,0x3fc1820b605802a011602e), (327,0x4001fe0e106c02bc13008b03e81e00e206e03601840b803c01c00dc06002f), (329,0x7f83e41ea0f207883bc1aa0a2), (336,0x1fe0e106b83241800b60540260116078), (384,0x11808003fc1f20f1070836017c09804581f80f006101b80d4052019), (436,0x4041c20c1054022c10007103080e006e030), (486,0x8003e41d00d5064830416a078), (489,0x7f83f41f20e806b822c0f0054), (495,0xa8051027813809804302100d005801c00dc0600290100064010004), (510,0x1c20a804c022c0f207103080e006e030), (511,0x7083401820a804582000e206c0340140070030), (515,0x77039c1a00ca053823811604e), (524,0xe1068030416c0b0054022c0e206f), (536,0x8c82000c205e02e01600a0020), (541,0x26010006102f01700ae05001c00dc032008), (542,0x17e07f02000fe06e02f00dc04e017), (547,0x5f82500fe05402000fe06e02f00e006e030014809002e008), (554,0x2c211807f030416c0a804c022c10006e02f00d4060020)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10703b481a1c0f12076703c58014418ce0f6b070b83f2c0f2a0693081981c8c0e02076f0341834840cfe07790014834ac1116087b05058004c0d8606c7000781b240d22069f046483c0c198607090144809140486081301bf8301c1152085b034580d9c10a608bb05e8806341bde073906ed400a6052a0769034381e240ece078b00288319c1f960795034981c8c0ede0e170341834841ed60281014280914184a0f030894841bc07020691077c824c4002206dd061f82422003b0007000583f2c0f2a069301a581c8c0e02076f001c81a1c0ed20767070b81a0c1a420f6b03c581e24076e00cd01e880dac0d220ecd03528041c052a0051051e8319c0d3e001105058330c08ee0d2b039681b7405020d5705f9824c41211000987e581e540d26072307b581a9407a205390412829440b26106f01424001e00160fcb03ca81a4c1dae034b039181c040ede068703b481d9c1c2e0683069083dac0f16077103c481ddc0d1e00b907668041c021e0009004f800740d320eaf02228105c05560007004182f6417220029066a8319c14920033800881a42003b009f00058385c1f96068f03ca81a4c06960701039181a0c01720ecd0083803d40012076f001c81a1c0ed207670690800c40f16078905bb800742252106f077c81b7418ce0003001983e2a003b000b070b81a0c1f96068f03ca81a4c069607010391802e41d9a0107034381da40ece0d2105bb80c4c0602032d014a806641dae076f014480a141a5606a502d2821f4023606a90767826241382031d03a681d7c04920749000e8052413cd001d834281a1c0f1a078f034a82d2411ae06ab047780c1c02ee010f0347802e40696076903b383484167e078b03c48048c051e01e7047580b9401120c17000e8319c1a4608ec8189c1e540d2600b9034381da40ece0d2103c581e241116087b036180c1600060c668180c1e540d260701034381da40ece068306908120409220947034e40a3e0ed2012304ce8199c15360a468091c106c0246069c804fc002c1c2e0fcb034781e540d26034b038081c8c0d0600b907668041c01ea0009018380a5402ee0ed703b7800e41ed60a9902608027c0512028501478398c086e01470329825c2051f0eaf080882a6a01eb0795034981c040d0e076903b381a0c1a42072d03988330c1d5e069f00dd8251a013f0a9900048002c1f960795034980d2c0e020723070b81a0c0d1e00b9076680c1c02ee0ed7001c81a1c0ed207670690844a40242106f068683be40e5a0267007a80a3c18e60bb3025081b6416ee009f00b440a3e040e08d9046e81e3c055202ab015183abc1c3a06d9004c403d615320207046c823740f1e0579017780aa4055602a3075781b64087e009988a5805a20013000b07e581e540d26034b038081c8c1c2e06830347802e41d9a0307014a8043c021a0ed7001c83dac0eea077303b881da40ece078903c681a2c0012009901f780e2c0f8e0cd5004183abc0d3a07310240803d4153204c5025d833a412da0cff015481a940abe0a5d01e280ddc051e0e77065e841ba051f0691034980d2c0e46000b03c581dd40ee6076903b381ddc0f1a0687014480a140a2604d9078982d9401de06a902028026c0732075104a780766089a069a807ac002c1c2e068307e581e540d260ed70347802e406960701039183b34021e076703b481a2c0eea077103c681e24013203ef01c5833540106069d024083abc0e620009019680c1c052a0199008381dbc0072003107b5803d405120285028d8144c10fa011b035483ec41d9e09df04c482b2c063a074d0124807240476069f03528268c136e01d181e281a420393098907b58330c17e604a904c74046e10fa0795034981a0c0172068703b481d9c1a42078b03c483d8c198e086f025981a7c13b200030633803ee134a0ab0807ac002c1c2e068307e581e540d260ed70347802e406960701039183b34021e076703b481a2c0eea077103c681e24013203ef01c5833540106069d024083abc001207c7014a8041c0072003101038236411ba077303c783c0c1cee11290090841bc0d22068d052a83be406ee02670131803d40a36059303f781a9404760cff05c082f5403b20b12807ac1a1c0ed207670341834841ed6087d05f0816040d3e0a3d02b081a920133000903458002c1f960795034980d2c0e020723070b81a0c0d1e00b9076680a54021e0107076b800e40062077503b881da40ece04e502b7839a40fda057302bc81cc419aa02850041802640902069c8004c1a2c00160fcb03ca81a4c0696070103918385c0d06068f005c83b34052a019900878041c1dae076f001c81a1c0ed207670690800c41ed6078b03ba81dc40f12111501c4841a41766057702be833540ae20731004181a740902087d004c80a140a56066f032d8203400120f970224800a418ce0b1b034d400261ed6069d03b78002c1f960795034980d2c0e46003903808385c0d0600b9076680a54050a065b0406812040f16076903b381e240d0e000300048319c08b200f5000983f5201eb000b07e581e540d26034b0391800e40e020ecd014a80a140cde028900cc8041c0ede068703b481d9c1c2e0683069083dac111601490406811240ca20c5f034d4026610fa0fcb03ca81a4c1c2e0683073b8048420de0f8d02c0829740d4900838155826020073000b03ba81dc40ed2076703bb81a1c04a6025508798095c0d320443034582ecc222a038903ca800e20063000b03ba81dc40ed2076703bb81a1c0236003101298095421e60257034c8110c0d160acd01c48132400730fcb0697400c602360349039a8002c00720795081e83f2c0062064100e480a54050a00778781810620063000b008d800e40f2a0fcb0344840f41c2e068308bc80d240e6a0695034281dd40f12078d00e881a3c017e00fb034880da407fa06a5024680ffc046e023f020c8027400ee0271001a80264010603f9007a81034051e00310142819d41ec603eb037181884060202fb004080bbc05e6007f015181d641d850301835280c040d05) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf6b0009800440d3e069107818079e06e20b20804fc0074000e000b07e581e540d260ed701a581c8c0e020039034381da40ece0e1703418348400620f6b03c581e2400a21033063383b34020e028f004f811dc092201e68147c1da40d0e078903b381e2c00a20c67069081cb40e620cc3081d8079e0d3e00f580098222a013f029500cc804340216) (ReplayFast.packedGroup 1 0xb110506b0800141a860247002183aec0d3e0437021c83e2c11e60361021581a640da60389020a8136c16b60545083a40c9e0e020a83044540b960d4a))))
def a9 : List (Nat × Nat) := [(2,0x14109604601f20e807083601a00c905c02d41600aa0548288142098046022c11008403e81e00e206902a80f00700300100064010005), (3,0x7083401920b4054822c0fa071), (4,0x5c01c20d806a83401920b505802a411608003c01c40d8050), (14,0x7083401920b9054822c0fa071), (20,0x5041e00e106c03401920b805802a411608003c81c40d8050), (24,0x1c20d004581f40e2061), (25,0xb6045806402e007), (28,0x3841a00c904581f40e206d), (59,0x7083401820b0054022c0e206f), (65,0x13405a01f40aa03c01c00d4048019), (76,0x6c50a6036819807203601980c805c028013c09a00c), (79,0x7083401920a904581f40f2071), (122,0x11807082840b005701c0064010007), (125,0x53819c08603701780ae0500278064010007), (141,0xa704602000ff07883841b80d8064828413008b03701800a0035), (145,0xc9062822c09a045), (228,0x14e070837c1b00d7068032411608803f81a40a002f), (232,0xf905c82a4116036), (236,0x3b81bc0d0065023811604e), (243,0x2e00f907403841ae0b805b82000f007103701b00a0030), (327,0x4601c20d006482841160790388144070019), (370,0x5c01c20d005c02c011608003c01c40d8050018006402e007), (384,0x8c03841b20c90508260116035), (386,0xa204f027010c08401a806402a006), (393,0x8c038414208b02c00d403200f), (403,0x118070828413005501c006402c008)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39001881e2c0ed2076703c481a1c0f2a007701f180f3c07820acf04a181a3c013a0691054c8013c0d520989005f8319c03ca0dcd01558022c012a0237011f809e2012b0093000281a2400160e1703418002401a60721001c81a1c0ed2076706908406c07fe06fd05754022e05f20303019e8022c06460095018e407960d52000b0002801dc0f2a009303448385c0d060009006981c840072003103b481d9c1d5e0c57039880ffc046e023f013c8026c067a018b882f80c8a017f06a9054c8002c000a009d0347801dc0f2a009303448385c0d0600090069800e40062108b00298000c1f7e0237011f809e4017e069f00c98062c19850193804180aac060602f880c5c2a640d1e079501038236411ba076903b381e3c1d5e069d062b81b54093a02f3045180c2c05460098805fc1aa404f2068303b481d9c05760323019e80c9401360979062b4013e0d22000b0002802740d1e007703ca8024c0d120e1703418002401a60721001c81a1c0ed207670690800c4040e08d9046e81e2c0f1e0789073782be404e204b3034d81a7c006a072d055881b8c07fe004f06334024e000a068900058385c0d060009006981c840d0e076903b38348400620207046c823740f16078f03c480d04068a034b01a681aa40d4a0693024680f040f2a007701e782b3c1cde0691013882be40d1e009d025981a6c006a069f039682ac40dc60c6708458013e00060fbf011b808fc009a004f00c98024c12f2018b004483abc003b02a308a5400260062000b07b5800240682034501a580d340d5206a5034983524091a0851056740026000a06890390800e400160e17034181e2c0ed2076703c481a1c003a005100688091418ce002b034981c5c03d61065059180a241a5606eb039681cc419860f6307578405c0d3e06a9015283514055e00130168800240599002b83b481a1c0f12076703c58014418ce0689012281a0c01a20721069080ffc1dda06fd039681cc4009e0cc3081d826540d3d001d800281a240e42000b070b81a0c00620f6b03c581da40ece0789034381a94091a001d08a280314015e00bf063381a4c0d22068f03ca816a4159e00770599826ec13fe0561035481a341a2a055304c4827b41389001d800e81a94091a0005034481c8400720031000583dac0056079502d482b3c07fe04cf02af81584046e023f054c815d41a1601e5003b80a14061e02f70177809e415ea06a902c08104203cb06a5024683dac005605a902af8342c006207950267815d4153200050344800740072072101ff808fc046e056105678002c1c2e0683080e807940d360cc307b1812c40d3e06a9015e80d8203cb06a507b5816a40abe0d0b02b081e540016076903b3837bc03ca0a17020582bd40b0202ef035480cf404f20369868a80c7203cb06a507b5816a40abe0d0b02b08191c03ca06a901b0c09e4161901e5835283dac0b520561032381e5410ba08ab07fa81a7c0d220627000b803bc006a084d05c2400ae003a06a50246800140d120721001c8002c1c2e0683034981c5c03d6002b034d80d84051201e5014240d860d4a068907b581da40d0e0f030837837b40d220593044e81f440ac101e5800281a24047e023700058385c0d06072103528123400860693038b80074007200310528809dc1a1601e5034783d5c01c60199018380b940ae6101102bb841a40c4a0b788172c1694091a02ef017a82a6404f20943008d81aa203cb06a50246829441ed605a502b081f5c1a16000b070b81a0c000a068903908010c003a0693038b800e403d60347034381da40ece0d2103c581dc40f12077706f2814e40a6e069d01b08039c1a8a010b0183831c4220e0f4700f280c9c0d320acd0172813a420420c6681b0c3dac0ece068708148374c17ba0b5b0195c1f3c1101002b800580074000a0e17034181a4c0e2e003900f580d1c0d4a048d034481c8400620f6b03b381a1c049202850528816940ac20289011b808fc0fae002b0299814e40a6e036900848221406c1002b86858002c1c2e0683034981c5c091a0005034481c8400720031034783d5c01c6010f0183800ac1d5e069d0674814c410de02fb017a400ae0d1e032b0041815cc0aee002b083440da60d4a048d05288342c0b4a0693070b81a0c1ed60767034383794013e0307029c814bc0d3a053701958039c06c3102906e982f7416b60427044040cae05de02f500f2821bc05f702790354409260d12077503b981da40d0e0f03073b844a420de0691034680e542062089c80b8c1dd40ee200eb0073837fa013f0693038b81a240d0e076903b3834840eea077100b882214013e00fe8021c1a4c0e2e0689034381da40ece0d2103ba81dc4020e004f0124400760d4a048d000281a240e42068703b481d9c00160e170341834840062078b03ba81dc40f1206fd03758014c0e5a0731063381a6c19860699075781a7c03760013000480074004a02fb00278010c0d26024987ab805c401fe088503478027e009a00eb079a81a2a0087048d000281a240e420039001883dac0f2a05a90737826341dda10e90354808dc047e0b09017b8267c0491001d839681a6c0ed2068703c481d9c0f160053063381a940e420f6b0062802bc017e0693034881a3c0f2a05a9073782b3c1e0609bb04ff815840d5204b1034680fd40aa6082304e2400260e42068703b481d9c0d060d21008380434044e097d001281a3c018a00af034981a441d0e05a90781826ec2196096b0346400160d0e076903b38002c1c2e0683069081e2c0f120fcb03b781c040f2a0693039180d2c003a009f035281234000e0ecd00028041c00a6072d03988319c19860eaf034f8004c064d0007835281a4c0e460f6b03c581da40ece0789034384514018a00ab084d8319c07020c0703488043412620e77036d822ac06da0f67035440016013e06a5024680074000e000b07e581e540d260ed701a581c8c0e02076f001c81a1c0ed20767070b81a0c1a420f6b03c581dd40ee2078907668041c02160295000481a74064e02e50633800142115) (ReplayFast.packedGroup 2 0x71707ab80c1c055600e300f5800e4006200bf054c8078c03ca06a9004a8275c202202f480f2c164c17c100bf866181cb40d4a004f02468024c0072003107b580be405de059d004a82f840a9601f4804ac024c000a000b070b81a0c0d26071700f581a240e4200390354841bc04f2023f01444013e091a0093000281a2400160e1703418002401a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1bb034f8330c0e5a00bf011b8099c051100bf80058385c0d06068703b481d9c1a4206a5002781a4c000a068903908024c091a000900698010c1b7e01bb034f8330c0e5a) (ReplayFast.packedGroup 0 0x2fe0d0e076903b3834841b7e))))
def a10 : List (Nat × Nat) := [(2,0x3841a00c9054822c0fa071), (3,0x3841b00d006002e01600a9045822010007803880e4040019), (4,0x3841a00c905c022c0fa071), (14,0xd8a0da03e81d40cc0640278134096035), (21,0x3841a00c906082a013008b04001e40e206c), (33,0x11907083601800b0054022c10007d03c00e0060019), (39,0x7c83841a00c9060822c0fa071), (69,0x7f02d010007f03e81e80e806e03601780b803c01c00dc06a014), (73,0x3841a00c904582040fa071), (74,0x3f81c20d0064830011607d03d81c40cc050), (79,0x5002500e106c030016a0b0054022c10007d03c00e0060019), (95,0x2e0118070834019209804582000fa07803881b00aa04101a80c0052019), (184,0x1600a404581f408203d), (197,0xbf03f810007f03d01b80bc037), (201,0x5a02000fa07a03601700aa03c01c00d4048019), (242,0x3fc1f20e106e035c192060), (292,0x1c20d006783241800b0054022c0e206f), (370,0x17c0a704601f80f9078838419209804582000fa07403701b00cc0640300140078035), (381,0x1fc08b03e81ec0cc064), (405,0x3dc1d00e706c0324188048), (432,0x1fc0fc04582000fe07d03b01d00dc06c03301900bc05c), (436,0x17e07f030417e08003f81e80dc05e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed7057a8285a01270697039980c24067a09e504e3808f404f1008180458010c0d4a000b000281a5c023a068303c481da40ece078b0343832b40ee6077103bb8024c0d3e01c3000b802d40f2a05a903c38334c07ae00f1020580204228a0c670714803dc0d5200d3015d803e403d601f584c480814034101eb8449827020343069b034f81a5c0ee6076903bb8113421aa0450807bc1e540ed20afd01fc81a341cee06db001d82802010300810005802d40f2a00430352816a40ed20767000281a5c023a077103b981e1c19a603d700788102c0d060093034f8005c0386008b001c81ccc0f12078b0343832b40eee002504b081b9c21ce0c670714803dc15fa03f900d081a34074201bb801d8245a0343076903b383fd41ec6003b0093c244c129d00f7834281a1c167e07890005800140d2e011d034181e2c0126069f00e181da40ece0cad000b80204004a0967047781aac11ae077703b98010c0d4a00b503b881e540f0e0cd301eb816a412c210e70633838a401e2040b0399800c40d2a078f03c681aa401a602bb007c82d240642032f019b8054412d20d5b00d0826241ad2069c8040c002c016a0795002181a940b52076903b3800140d2e011d03b881dcc0f0e0cd301eb803c408160093034f8022c00720733001880c9401020153014580e8401ee06a9006980aec01f202890190808f4046a0278807bc1e540d4a05a902058285c0f16076903b381e240d0e0afd01fc83fd41ec60889085f839b201e3076903b38001400160697008e81dc40ee600b503ca81e1c19a60683004981a7c0386008b001c81ccc0f12078b0343832b40e2e093b005583b5c020e028b008280e8401e200ef07fa81aa2016b0005034b8002c023a0683004981a7c0386008b001c81ccc0f12076903b381e2c0d0e0cad034981c5c127600ab008380a2c1d9a03468049c022c008606a50002800e400620f6b023c8024c0b2604ab02a582b3c09a2087d02b08159c0d260701054c815d41f4e03a706858025610fe068e8049c010c0d4a0479000583dac0ee6077103b481d9c0d520093007c803c401ee0f99075481a4c0f9a09fb03ca816a4153a0787020580dec19a100938005800140d5200d3002181a9408f2008b001c81a5c023a0683039981e240ed2076703c581a1c195a077303bb8024c2116000901448319c052a030f07148053c029a0127034e80254016a0df30349402d6000a0697039981e240ed2076703c581a1c195a000b08458022c0072000903bb81dcc18ce0e2900a68053c024e069d002181a940062079501ff816a4099e0a99019a402560d4a0f6b005580294016a06930347816a4108500938005800140d5200d3002181a9400720697008e81a0c00620f6b0123808f4046a0689013c8024c012a00ab03494034e0ece0e770134838b2012b06a9000281a5c046a023d013c8091c0d1200430352811e4011600390399800c400160f6b004981a4c1f4a0ed7014a80cb4050a0321018e81694057e0989052e821f41a160a9902ba831ca0127047903ca80f5c0b520acf02678157c0ac204ad054c815d41a1602bf05864022e008606a50002800e400160697008e81a0c00620f6b03c581da40ece0789034381c8c0e3e071d039081a4c0d16068d034481e5407ae05a904dd8339415fa0a170348835e40d1e06a9057a80294012a0275011e808d404f2009306338000c01a6069f023c8157c159e04cf0685812b41532008a8069c070c138e032504bb4024e0d060723034981e540d4a05a9038f81a2c0e420689067281a3c0e3a068d04dd81a44014a03d7057e81aa41af206fb039981e240ed2076703c581a1c195a077303bb838a400220093034f8070c138e00bf81928009201270723034981c840d1206a501eb816a40e3a068d03ca82bf40d5209bb06bc81a440dd20f6b0049402560d060723034981e540d4a05a9038f81a2c0e420689067281a3c0e3a068d04dd81a44014a03d7057e81aa41af206e9037d81a5c0e66078903b481d9c0f160687065683dac0ee6077708458319c1c520d51034f8024e08f209a902b082b3c0d3602bf02568202a00870005001c8002c0d2e011d034181ccc0f12076903b381e2c0d0e0cad03b981ddc00a2034501218074c18ce0e2900a68054c052e0009037d81c8c0e420a0b034980d0c0d110039800581dc40eee0253012a8095c1d4a0699034582dec0f9204428004c0a5c02aa0769034381e240ece078b063381a5c023a0683039980a241e0601ad0348826cc0d11000580058385c0d060039000281a240e42000900698024c00860245001581a4c0e2e01eb083282c8c05120d2b039681cc419860f6307578405c0d3e06a9015283514055e004f816880b3a00870043004a806ec0d3d0043805f83abc0e62069d004981a94009e000500058385c0d060693038b807ac0d12072102468002401a60043001c800c41ed6068f01f083d5c01c60f0301d980664060e02890142808dc047e05a502b38342c0a6202e480ddc02fc1d5e0731004981a94009e000500058385c0d060693038b807ac0d120009006981c84007203bb03488005c0376069b012480a141ec606a907ba828a40576011104af406ee001206a501dd81a44074e00bf075781cc40126004f00028002c1c2e0683034981c5c03d6048d03448034c0e42003907b581da40d0e01bb0142841bc1bda0593044e81f440acd01bb83488005c0d260717035281a241ed607690343816940ace02c100dd81524113a0f21001a8321c144d01bb834981aa419220f74805fc002c1c2e0683000281a240e420093035281234001200d300278010c0d26068703b481d9c1a4200bf034780eec0d220095056281a7a012b0009035280eec0d2203a700498013c000a000b070b81a0c0d26071700f5812340d1200d30390800e41ed6076903b38330c0542072d0354841bc13ae0a29007880a240b4a0f75008680cb414f2023702b3818cc012a0ca4805fc024c0d4a004f00028002c1c2e0683034981c5c03d60689039081234001200d30021800e4017d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x697008e81a0c0e6605a902d281a4c050a0e3f038b80a540d120ed700814034e0d2206a5034181e240ed2076703c581a1c0d2e0cad07b581e34016a0693020181c5c1b720375034480f141dae056102b280e14075e0ed5024180e6c020e069d06df81a3a016b06a507b581dcc0ee2076903b381e540782078702698159419a60a9902ba8342c05de) (ReplayFast.packedGroup 1 0x1a7003100f580adc0aa600930078802d401a60693038b836e40d1203c5076b80eb41daa0deb0484403c600160081034883c0c011600430352800140072))))
def a11 : List (Nat × Nat) := [(2,0x1c20d0064822c0fa071), (4,0xa483841a00c8058022c10007103601a0060004), (28,0x1a00c804581f40e206d), (33,0x1c20d004581f40f2071), (39,0xa082000f207603a01a00b0038), (64,0x3841a008b04001f40e2037), (69,0x3841a008b04001f40e2031), (73,0x2fa0fe064022c10007f03e81c40dc06602c015c07c007), (74,0xfc06002d011608003e81d00d805c02080e0060020), (90,0x17c08003d81c20de06803201820b7058026011608003e81e00d8060), (95,0xbf82600b0038010006402c008), (105,0x1fc0f907083781ac0d006402dc16009804b022c10c08404001fc0fa07803881b80d805e02c015c09e04601f00d806001900b0038010007), (120,0x4041c20d004582000fa07102c013c07c007), (123,0x8003fc1c20d006082fc17008b03881180800370180058010007), (147,0x570218108071027811807c02600b0038010007), (208,0x1bc0d6068032011604e), (221,0x171043011806e02f00b0038010007), (245,0x7f03580fe07d03b01b80bc05802b811807c016), (250,0x7083581a00c804581fc0be057)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76903b380a54050a09d70894809b41bda06a90346837ac173a003304844010e0f12076903b381e2c0d0e000503dc81a5c195a07b5034c8094c0f5e069b03de81dfc0e0a078300058451421160117036a8091c0d120043034981c8c06960ed7004081c5c1d9a0177014a8325415150081834981c8c211602470344801440d4a06d5008b845140f12076903b381e2c0d0e0cad07b581a0c092603db01ac80dfc1fba0fbd05ca823cc050a085f0894809b41f7500438344801440d4a0f6b02d480f5c06fe0043087383f741fbe02e68021c3ef400a206a501eb816a40d3206d508a283dac0ece068705be82414120601e3085681a740abe0535029c8342c0d1e0b6d0044800c607ce0ed70204400160016078b03b981dc40ed2076703c481a1c00620005034b81ccc023a0683001c8010c0d4a008101a080d2c069a06a9034981e540f0e0b33066981a4419c603d7050b8022c18ce10e7007e806dc002e069f023c8070e09560d7c80dbc1a5c01261145035281da40ece077103b981e540f0e0cd301eb81a0c0f12078b0343832b412c201a301928054c217e10bd075c812bc034100fd83ca8404c01fa069880d1c2bcc12c100fd804981a9407ae10e703ca81e240ed2076703c581a1c195a0f5507e18404c01ef0fc505be4024e022e10068045c1a4c07ee068d038e81e240ed2076703c581a1c195a077303bb838a4002200f68040c010c0d4a0005001c8002c0d2e011d034181ccc0f12076903b381e2c0d0e0cad001883dac01160081034883c0c01260c6708a28422c048e023d011a81a24078a00fd03ca816a4016a0b4f087381a7c038601a30205826ac166610c101fa81aa40742027904e380c9406520023037781b9c00f6093101c283ef411ea0117080a4068e000a06970005804740d060f6b002181a9401020691007e802d40d3e01c303b481a1c0f12076703c58024c18ce108b012381a24078a05a9087384514011600390399832b40e2e0ed700118041c02a6028b008280e84047e06a90455842b41ec500fd804081a44008606a5000281a5c0ed2068703c481d9c0f16009306338422c048e068901e2808d4047a1145000583c0c01160039008e81a0c0e660cad07b581a4c0e2e0ecd008380a54065a0fb70142822ac0b4a06a902b0809e41d9e00f182a980c820127000b004081a441e06008b002181a94000a0039034b804740d06073307b58024c0d3e0479005a81a4c0e2e00f10590822ac0b4a06a9014280a54051a0f83034981c5c00160689012380314193a0ec48078c002c000a0697008e81a0c0d260717004081a44008606a5001c81ccc078a03bb01c88038c0d1d00b5823c803f20127008103488010c0d4a000b000281a5c023a077303b881da40ece00930354803c40f2a07870599802d419a500f1800281a5c0016011d03418070c00720733034981c5c016a068901a38091c173d00b58005800140d2e011d034181c5c016a00430352802040d2200930354815340b26001300e181ddc0ed2077303b3838a41e06008b001c81ccc0f12078b0343832b41ed6068101e283b5c164208ab02b281fa409060d0b046381a741bd6036d034681b6c121a0915048b8242c004e015106c780a14034610110177402d6008606a5004081a44012606a902a68164c00160005034b804740d06001300e181ddc0ed2077303b3838a41e06008b001c81ccc0f12078b0343832b41ed602af005a81a4c0e2e010301c88041c02ae0295018380f14004a002700a880a140aca00b906798342c0d1e069d04368068c05dd00b5835281a440a9a059303418004c0eee076903b981a5c0ece0e2903c481e2c0d0e0cad07b581a040ee2079501e081e1c16420cd303f482d3c11620bc5036d837ac140100938005800140d2e011d03418004c0386008103488010c0d4a003907b5802d4012604790078803f60b520a9c8078c002c0102069107818022c008606a50002800e40d2e011d034181ccc0f12076903b381e2c0d0e0cad07b581a4c04ce0717008180e44052a03c500f34034e0b4a0b20805ac1a5c023a0683039981e240ed2076703c581a1c195a023f012481a4c040a06e70767803f40d12024706a84024e016a09890005800140d2e011d03418004c0386077703b481dcc0ece0e29004081a441e0600430352800e41ed600d303ca816a4078200f1050b82ccc15ea01eb015b8154c0482009302b2812e409060d0b02bb8433c12a2069c8078c1da40ece0005000581a5c023a077103b981e540f0e0cd304c481a0c03860081034883c0c011600430352800e40e660717076b803c4020a00b90347844e4036e01af00f580a740c9603a080dbc1a94078205a903c481da40ece078b034381a5c195a0f6b02a9809040aca086d025c8120c1a1610cf06c881a7201e305a9034b81a0c0386078903b481d9c0f16068706568041c02ae01b700a8806bc1a0e0241024181a7201a700b504c48002c000a0697008e81a0c002601c303bb81da40ee60767071481abc0102069107818022c008606a5001c81ccc0f12078b0343832b41ed60693013381c5c0206039100838055c036e029501838348c078a002504f2806bc050a00b9011e808d40aa605a503478159410da0de6805ac002c000a0697008e81a0c0d02078b03b481fa4002601c3004081a441e06008b002181a940072073303c481d9c0d0e0cad0018806840dba024900788034c055e00b5034981c5c02060199014a82b4c0cda0284805ac1a940d22054d03bb81da40ee6069703b3838a40f12078b0343832b40f2a03c1005a80fcc166603ad03038242a055f026703ca80f0405570af504a04099e0d06069306dc83e7a04930697008e81a0c0026023f0349808141d9e01cb007e8354c0d11023f83b981dc40ed2076703ca80f041a2a0787066983b3c046f05a9020540816023a0683039981a4c0e2e0ecf01c84034e000a01a1010281b7400160697008e81a0c0d02078b03b481fa4002601c303bb81dcc0ece0e29004081a441e06008b002181a94007207890343832b401a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6910066c0a54051a0ec68045c1d9c00860e2f034181a4c0e2e034b039181ddc0ed20773000281ee40d2e068703c481e2c18ce0e29065681ed40d32025303d781a6c0f7a077f03828002c1ed60681076b802041d9a0ed500818252c01721033006681aa41a1a0691034781a940b26054d0590815940d3e07e9006280dfc073603b08040c1b740ee6) (ReplayFast.packedGroup 1 0x8b834381e240f160c67036e81ddc0ee607b9034b838a40f6a0699012981ef40e0a000b034981c8c06960717004581a24048e00c5065d8225418d6))))
def a12 : List (Nat × Nat) := [(2,0xe1068022c0fa071), (24,0x2000c105c02c015a0a9050022c0fa03d), (33,0xe104581f40e2005), (64,0x5041e00b0054822c100071036014009e0460180064010007), (69,0x3841a20c0045821810807d038813c032004), (73,0x1c20d0045812408a005), (90,0x3e41d00e106b830416e078), (102,0xb8830016e0b004582000d003801800b8052020), (105,0x7c83c41d00e106b82e016e078), (120,0x2fc0fe07c83dc16e08003f81e80dc03e), (123,0x8003841b00d0066028010807d036014009a0440120050010005), (209,0x6402600b0050024811808803800c8058028008), (225,0x3fc1c20d806b8340182060), (283,0x7c83841820be05c02c0140040), (287,0x3e41c20d0064030416e0b004c022c0fe03f), (341,0x10007f83041700b705802800fa03d)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13034f80054053e0221011681cd41ed6001b01eb80e0406fe0c07023d829f40a9e03730093810dc0d3607c907088214c15ae03b100fd81aa408d6059503ef83af2034b0ee502c1401fe0d0e076903b3834840dba06db034d82d3c0f5a0691079d8282a0037000b000281a841e320769034381e240ece078b08bf8319c0e320349002181a5c1d02021b0059809140d12076f006880a7c1a42073507b58248412220013000881a7c0d220b4f00938286400360f3b003f4006e0d42071903b48030c0036068f089c81b640d320a4702098105c19f50127800281a840692073503d681ecc0f76069b034c809b401b302530142401fe01660245034481da40d0e078903b381e2c000a06a108bf8319c1a420719078c80d240086069707408002c0436076f0068824440022069101de8004c0d3e0015039a824840466023b0110808ac05aa0207046c823741ed6078f03c6845e41432007f0347829ac054e069d052380b2c0846041b034c8156410b60253034d805b41c22114b01d881d040ec60d18803fc00140d421179012281a240d2203bd07b581dbc1152000b05a781a7c0466023b078c80d241d02029f0110808bc061a0735034a81a140ed210f3089c81b640d320a4702098105c054a0a1d00d2815640ec2005b054882f4c1179005b812281a240016113905a7800140d420349013b801fc00f6005b01fa83d140b4606490596403460d12068703b481d9c1a420f6b049881b1c070203d5006b8009201670005035081c641e320349002181a5c1d02029f011880b540436068703b481d9c1a42078903c5845fc18ce0735000581a04024e00b304fc81a3c21e60281014481eec1fc60ffb08948282c1fea116b07f783e740d2206db034d81a7c0fd2092106ce8004c035e0a7b04888155c0d12093105e2402ce024e0005035081c641e320349002181a5c1d02068703b481d9c1a42078903c5845fc18ce000b07b58079c016600d9006881a440d1201b705a781dbc0db6038106f58244203cf0127000281a840e320f1901a48010c0d2e0e81014f808740e6a068103b481d9c1dda0249030c8187c03cd02498093800140d420719078c80d24008606970740808741dda03d703b78086c0d0e076903b3834840f12078b08bf8319c00160f6b01c0837ac036e0911001281b741e7601d383d681a6a036f03d7034b81dbc000a06a1038c83c6406920e81014f81da40d0e078903b381e2c22fe0c67039a8002c1ed60013000881a7c180e0a7d034d8411c04da07bb033e806da024f0005035081c641e320349002181a5c1d0202d5010d81a1c0ed20767069081e240f16117f06338002c1ed606e9038e81c8401160689034782d3c0ede0a13034880f5c00220a0b01c0817fc12210043800281a840e32068703b481d9c1a42078903c5845fc18ce0f1900058090c0086012703478030c142601d3037481c8c0e3a0721034681a24169e06910008833d40d520f21074a837ac121a0a0a80e9c00140d420f1900218090c024e068f050981c6406920735034081da40ece01d30740819640cba029f00f3c0a0418da112680e9c00140d420f1900218090c024e068f050981c640d0e076903b3834840692073500058291404520297041d81f8c0426069900f080574154210470354819f40f6e116b00dbc449c0511015d834c81a840ee6077103bb81a6c0f560d9d0821811040a26044c8093c090c000a06a1038c81a1c0ed20767069083c64069207350005843cc011601270522808a4052e083b014080a240d320ffb089481edc22d60f0c8093c002c011610f30121800140d420719034381da40ece0d2103c481e2c22fe0c67078c80d240e6a0f6b07408086c053e0281014481eec1fc60ffb08948282c22d60ff5034883e741e1e06db01da81a7c086609210009829ec122206890082c24c40701008b838f81c84227206888021c00140d420719034381da40ece0d21078c80d240e6a02d3016a83a0404090005800581e2c0ee6076903b381e240eee0687000281c140f7a07b503d781ee40d32069b034b8094c195a00430633838bc1c5206dd03418022c036e0105037d81c7c0e3a113905a781a3c0d2200a500088049c0d4a113d00e98353c1b19012783b481a1c0f12076703c58010c18ce0e2f03418022c00160005038281ef40f7207af034d81ed40d32025303bb81dcc0d2e0e2900db804140e3a0b4f0348800440e3e11390347802940d1a068b039081c8c0dba0cad03bf81e0c040e08d9046e83dac0f1e05a901eb8285c15fa0d7901c082c9c15ea06a906f5825d40682026904878242c140609df0591806340572023d08a54041600160005038281ef40f7207af034d81ed40d32025303b481a1c0f12076703c58010c18ce077703b981a5c1c520e2f03418022c036e06dd065681e0c1ed60127018780a6c052e01e700ae81aa404d20ad300c481a7c1bde01f70082808140d4a05a901eb811e4142e055f043e82bd41a16057704b64081603a60a4480eac3dac016a06a48082c0a540e2e0ed707678249c020a06d9005c806ee2272068e80aec0a5c0536069b036e81ddc0ed20773034b81d9c1c52078903c581a1c195a0f6b08b58063403760691059480ef40e2e092700ae8053c161e115f00ea837820377076904ba8004403760f2080f3c002c000a070503de81ee40f5e069b03da81a6404a60769034381e240ece078b00218319c0eee0773034b838a41c5e06830045806dc0dba077f07b580d14201a06a5034880f5c12ea096f01c04049e00160005038281ef40f7207af034d81ed40d32025303b481a1c0f12076703c58010c18ce077703b981a5c1c520e2f03418022c036e06dd065681dfc0f060f6b007e8457c048e06a502d480f5c07020deb00f181aa422d6028501a58403419c60afd034880fe40022012680f1c0d0413ad01b7836e81e240ed2076703c581a1c0d2e0cad034481c84048e0e83000f803f6050e086908b581aa2003f028d014b8245c0092001f00a64022e0ece0043071781a0c000a07af034d81da40115) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6990094830fc17961152800dc00140d420719034381da40ece0d2103c481e2c22fe0c67078c80d2400160043034b83a04043600b3012281a240ede00d1003f8244400220691000d81c74169d001b83b481a1c0f12076703c5800140d42117f06338348400160f19038c8010c0d2e034907408086c016602450344801fc0ede00d10488800440d22) (ReplayFast.packedGroup 1 0x21c006c0d920d21000583dac0de2071d03908022c0d12068f05a78030c0d22002505f783cec0d3a07ad03d9812240d36))))
def a13 : List (Nat × Nat) := [(2,0x70822c0fa071), (13,0x30411607d03c81c408c019), (15,0x5c41900a804301a00a004902300c005202600c8038010007), (33,0x14c08c03241820a2045821810807d03c81c40c20580188080032007), (45,0x2f812e07883501a00c105b82d415c08b03e81e40e2069018009801c00d), (63,0x8c03241820b0054822c0f2058010006401e007), (69,0x1820b5058022c0e2031), (104,0x8c030416008b04401e40b00280138080032007), (108,0x17007802000fa071037014009a030), (126,0x5c01e00c1058022c0e206c034014009e030), (130,0x7402e01600a90440210050027), (147,0xb8034419208b03e81c406002f), (174,0xb803801b80c8060822c0f2071034017c09c04c), (210,0x4001fe0f607903bc1cc0e406f02f814407e), (221,0x1820b0054822c06802c), (233,0x68832411604e), (234,0x1c20d706082dc116078), (241,0xb803c00fe07d03881b009e030), (258,0x14806401e40e20500248118032008)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf3b03b683f8c0f5a07b3034d81a641c82025300ef802c4048a0bc901ea80e041bd600d90059844fc0e46071d082082b9414ce040f04ae80c3422d900d9800281a840d3201df012981d9c22fe0683034d839040ed2068703c481e2c18ce06dd03b683c6406920735014c80a6c053e029105f183a0410720aef085781a7c0dde06f50348811f402d20d7700bd8245a016300050350800ec0016001b034183cec0f66069900ef8094c0ece117f03d681a6c1c820fe303b681e440ed2068703c481e2c18ce0f1901a481cd41646030f016b80a6c053e028d05f182b941e560839057781a7c03ee047d04a981aa41e3e069102c780f541e62061f08b4400ee0ed2068703c481d9c0f1600050350845fc18ce0f19039a81a5c195a0243006c800ec0452029f00a1400ee01b2069701218006c0d06079103b481a1c0f12076703c5800140d42117f063383c64069207350005802c413b603d5001d8203c0d220b4f036d806dc0d36026d0094837ec03360297056b8432410a60283035481a7c03f6051702908079e0aaa09f280dbc1a5c0d060769034381e240ece078b08bf8319c1e3207b103d581a641fae0297006ac3d441cc202328058c036400860697012181e240ed2076703c581a1c195a001b034181e44000a06a108bf8319c1e320349039a8002c0ee20777034483bb401aa00c70058803040d22068f0879806dc052e0a4507a8837ec0d3e069b01ab808cc208a01e7041c8077c03c20249881c82b320467078903b481d9c0f160687034b832b40d06077f03d5821541b7901e783c481da40ece078b034381a5c195a06a103b881ddc208a083900ef807840d320e79087b406de000a06a101a481cd405020289045a83fea00870697012181e240ed2076703c581a1c195a00050350845fc18ce0f19039a80554051a0142801dc0364036e069701218006c0d060791000281a841e32000b012e83dac167e09db01ea800ec0086038101d580ea4147e0855034e835941e5e071b02ae8102a008700d900db81a5c0486001b0341800140d420f1901a4802c40c1e083f079781f940d3e069d067381a3a0077001b034180f5413b600d900db81a5c04860791000281a841e320349000583dac0ece0789011981a741aca02a5079781c6c007600b1016780b0c056202b3035481a7c0b2a081105cd811fc0bf6056901d18207a00770005035083c640466069d06b281c6c0dde0697012180364036e0f2f00218006c0d0603d504ed81e4406920735000583dac0d0e0be501c0800ec0c6a038f00f38180c081e068f053282bd421e60db305c6400ee003609db07b58002c0d0603d501c082f940d2e0243000281a841e3200d900db81a741e5e02a503b481a1c0f12076703c5845fc18ce003b036d80d240e6a0ccf03e081efc0fa2024901678029c0d1e10f3089c836cc06ce0267035482a4c050f029104474099e003609db07b58002c0d0603d501c082f940f220005035080d240e6a059508a182c1417190249834e80a940d0603d504ed81e441ed602b1015981aa40d3e0595040882e6c08fe056902bb80e7c0a81023383b481a1c0f12076703c5800140d42117f06338010c007606db000d81a0c0f22000b04ed8203c07aa00d900db81a5c04860f1901a481cd41ed608550117824bc1996068f05cd811d4054e00a7016780b24058602b1015981aa40b2a05690296814c408a60535011982f94070201e7066781f4c08da04b5034d808ee02520d8c8119c1aa40b2a001b034180f5413b600d9034b8090c0f220005035080d240e6a000b03b981e240f1a06870305818640c220afb0408839d415ea0c7b034d82efc180a04b5034c8161c04a601df030e82b420087001b034181e44001609db040780f5401b201b7034b8090c000a06a1078c80d240d1a02330058808ec0d3a022f034780a9c0fca06110021408ee01b201b7034b8090c00360683000281a841e32034906b280a940e3600428119c1a340036068303c88002c13b6080f01ea80364036e0697012181e240ed2076703c581a1c195a0005035083c640692073507b582f9403ce068f0533808bc0d3a0d650797807740e360e95041c81aa403ee069b08b78281c1d15022f834181e2c0ed20767042a80d44125e10b706654079e0d0603d504ed81e440d420f1907b581e240eee078d01538029c059e02c9002180b0c056202b30577819340c7206a9034f8077c03ba059505cd811fc0d32069d02b4830ec21f60387063d406de0d2e024303c481da40ece078b0343832b4000a06a108bf8319c1e320735016980b5c02870a4506fd804c401ad00d9834b8090c0f12076903b381e2c0d0e0cad000d81a0c0f2200050350845fc18ce0f1901a48002c1ed606fb039181c740e42008b034681a241672068f062080f54070202a70348837ac014e0a59034f82e6c17b6085504978010c05aa02d7065c820ec22de10528021c0b3c059202b1074a81aa200370769034381e240ece078b000281a8422fe0c67078c80d2400160d21038c8006c0d920043034b8090c0252013107488086c05aa029f006b81c8c0e3a0721004581a340d12068f05a78030c14260691001283a5419ea06a8806bc1a6c000a06a101a48035c0f5607b103f781a6201af0005035080d240e6a0039078780a0400b70ffb01444010e0ed2068703c481d9c0f1600050350845fc18ce001b036481b140e320d21078c80d240e6a000b03b981ddc1d02030d010d80884053e00430490802cc14160025053d81a4401ae00c30347843cc0d120b4f002d8049c02860129009880a040d3609d102274016e0ed2068703c481d9c0f1600050350845fc18ce000b07b581dbc169e08a90093844e4009606d9034f81a6414320413002d844a404da0f9c802dc002c21e60769034381e240ece078b000281a8422fe0c67036581b140692073501428016c051100b3800281a8406920735000581d9c1e760fe303d681ecc0d36069907208036200870005035081c641e3203490740808ac04360769034381e240ece078b08bf8010c18cd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1139038e81c840d1e01f30603400ee0f66069903d681dfc0f06022d011581b740d5e001b0352800140d42073507b581da40ece03d9024a8390401660be3037881bdc0e3a0721034f8454c0d1a068900a38048c1bee0c070440835dc085a0910800dc00140d420349039a8002c1ed6078b03b481d9c0f12068708bf83c6418ce001b034181e440076) (ReplayFast.packedGroup 1 0x58c1a0c0e32068703b481d9c1a4207b3034c8094c0f76077f035780d240e6a000b07b58390c050a))))
def a14 : List (Nat × Nat) := [(13,0xc104581f40f2071), (29,0xb805841a20c9060826411607d03881a409e007), (33,0x4a419008b03e81e40e2030), (45,0x5c01fc0f1070022c10007103601a00a0030), (88,0x5c02300d106483041700a904c022c0fa07103701840b0007), (89,0x170064830413208b03e81c4060004), (106,0xa4034419e0c805c02dc14009904581a00c20580280124030007), (107,0x170064031811607d03881a009c030), (219,0x1a20cf06402e016e0a004581f40f20680308140060018), (243,0x8003fc1dc0de06b830416e07e), (279,0xd506882e016c0b5050022c110018), (281,0x5201a20cf06402e014009604581a00b0018), (285,0x190086034016009e049013005801c007), (292,0x3f41b80d0065032011808b04302101000710340160098030), (323,0xb882b80fe07101b80bc04c00e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cd034183fac0d5201f70005803640ece0247034483dac003606a501eb8276c0702093107aa807140d3a0cdf034781da417ca0cd503c8806f40d3e0867059b805040f12078b0343832b40692073501298325c0df6071b009980a140f6210df05518319a02670767034483dac13b60381049881a0c166e078903b481e2c0d0e0697065681a9421720e84800bc006c0d4a0005035080d240e6a000b07b581da40ece0017024b80524026607ad03d981eec0d360699006c8094c03be027502ca81aa403ee02bf07c3843740dde06e7014c80a6c057902bf834c8094c0d360005035080d240e6a0f6b03b481d9c0456022d014f80a140de206e9015ec454c031202a58091830fc11010275800281a84026607b3034c8077c04a6000b03d681a6c01b207bb03c18006c0d4a0017024b80d240e6a0f6b013a815840abe02a50354807dc057a030d0115808b4053e0285089f81bc40dd20723004581a2c22a60189020481a3c137e074703a782bd4013502bd800d81a941a160005035080d240e6a000b07c381c6c08120577057b84372054b0feb02a581a0c037e069e813ac006c0d4a0497000281a8406920735000583dac07b203d701e781a0c0d12009d038c8071c037e0721034e81a7c050a030f014f83e1c0d52087102a5809d20267001700a48006c0d4a0497000281a840692000b07b581dcc0ed2076703bb83cec0d06071900e3806fc0d3a069f0099842d401f20d0f01eb80f3c013a068f001a81a6c1f3a0aa90212844a40d320f0f022880a9405770c81064b400d60d120721000583cec0ece078b03b481a0414de0691034f8006c0d4a0f6b0508800140d420683038c845e420aa0349039a81a1c01b202a5010b83e1c03f606a904388152c04e2112702b3811a4006a0d0b029a810ac05de02fd018782ab4050a0d1f034540a960d120721000583cec000a06a108bc8006c0d4a034907b580c3402f6087102a58449c04eb0d350177405ee04360683038c81aa41ef20454807cc006c000a06a103528002c1e760683085a81a44037e069f024b83dac038e069d050881c6422f20349039a815840abe08250423815441a160531088181a3c0d520f8707bc8089c061a0339011580a7c19da02ef057a8027421c2104f007c80a9401b2031a8099c00140d420017000583cec0d0601bf034f8071c0e32117900a48006c0d4a049701a481cd41ed603e302ca81aa41f0e0f79019c808ac045a029f00a381ba40e420275034481dbc209e0bf3042d8062405490017800d81a94000a06a101a48002c1ed6078b03b481d9c0f120687000b81a6c0f5a1055079d81a0c0e320e81010d80a7c056600a500a381c740e42008b034481a3c0ede00b1060383d3418cd00a5800d8002c0d3607ad082a83cec000a06a1034181c6406920e81010d80acc053e033903c581da40ece0789034380adc18ce028b00128009c001a068f08798022c0576069f076580294026606db048883a1c02f606888052c00140d3607ad03b481a1c0f12076703c58006c00161055079d81a840d06071901a483a04043602b7063380ce4053e02b3014580094004e000d0347843cc011602bb034f83b2c1ed606a50412808c404520735035483c1c014a0f790749806bc02d60240815dc1a6c0f5a001b0352800140d420f6b023d8211c2162029c815bc1a0c228a0ff7001140ace0d0606a503c581da40ece078903438343c07c602b180128008c05160ff7063340abe000a06a101a481cd4225202a7827c80a120267069b03468141c20a100a58129800140d420349000581a6c0f5a0f3b034181c641d02029f010d84154003606a5039a81e2c0ed2076703c481a1c0d520f0707bc844a4014a013300a380a1418ce028b08b78144c004a0027036d800341242068f036c83832014b000b079d81a0c000a06a108bc841540692073507b581da40ece071d03908022c0d12068f03b78301c014a043a8152c1a6404a6069b03d68006c0d4a0005035083dac0ee60777023d810941e1e0451064080a740de2072108a981a240ede0a4a814ec1aa41f3a1129000d81a94000a06a101a481cd41ed60147014281584153a116f02a88261c0d210017800d81a94000a06a101a48002c1ed60017014f83a040e32068301ec83cec0f66069900ef820e404cf01f100fb800ee0d3e0a3103544005e001600d9000d81a94000a06a101a481cd41ed6078b03b981dc40ed2076703c481a1c00760c67013383a0404560133037881bdc0dd20723038f81c740e42008b034581a340d12068f03b780f5c169e037f060383ef4002e068307fc81e44092a0e95052f82f6c183209c9073981aa411fa041b073d807dc053a0880800bc1dbc0dd206f703788086c228a06a103b981dc40ece0003052b8008c11fa001703c8812541d2a069f060c827240d52069900fb83f64053b042d040b404ce000a06a101a48099c1d02021b08a28006c0d4a0735000581da40ece0687009981a0c1a42002307fb8000c028e05210347843cc05090133800281a84069207350005804ca04cf0005035080d240e6a000b037d81c640d060133879d83f8c0f660285012981a6200770005035080d240d5e003b074081bec0e3200b30341400ee003606a5001d802bc0d1203d700ad402be000a06a1000583cec0d060719082a8086c0dba001b035280d241ed60769039083a0c028e028b048880094026600af013340a2e0d4a0f6b01454056e00160f3b0341841540dba001b0352800140d42034907b581da40ede014300bd81c841d06015a8145c004c00220267834f81a44048b047b054e405ee0ede000503508002c1e760683038c841540436001b035280d241ed6076903b380e041bd600b100adc244400260011034f81a4408f60a9d00a3c44040b3e112680a1c3dac0ed207670094804cc187e0ab5034f402c60d060f6b03b481d9c0d0e071f038e8301c03e60a66801dc086c001600d9000d81a94000a06a101a481cd40f6607bb034c8094c00760285039081a2407ae00b0806cc45ac02b500b18002802c40d41) (ReplayFast.packedGroup 3 0x275834f8337c0f220b3707f583f9c17ca038101ac8219c0d1e06a9066a824c406a60275034d81eac0d32025300ef82df418ce009b01858242c058706e508a94026e04f2009b0048c024405ed02c1837281ba410390275800b81a5c046a023d000281a84039a068307f581aa404f2024703448276c003606a507aa806f40d3e09570348807140d3a03d703c880d6406a6076707b58002c07020931066f81a3c0ed20be5066a8219c166e014500a081e240f160687065680d240e6a00d900fb8062c0582033903d5809d40d3102c1819981e2c0ed2076703c481a1c15460c6704aa823d2057b06ef03738303204eb000503508005c0d2e))
def a15 : List (Nat × Nat) := [(11,0x1920c104581f40e2069), (26,0x8003601aa0d0064830416c0a804581f40e205602780f0070035), (29,0xf9074030417009904581f80f0056), (72,0x17c07e02000fa07a036017007a035), (77,0x5f01f808b04001fc0fa06c03301900b8035), (82,0x80032418208b03e81c40b004e), (87,0xb805841a00c9060822c0fa07102c013c052007), (88,0x2300b805802a413008b04401c40b00310140080010007), (108,0x1820b004581c40de04f), (124,0x10006803241820b804581f40e2059), (153,0x2e20d806b83201700b0050022c0f006e030814009e04602000a0048018), (161,0x7c834019208b044013c08e007), (163,0x2e010107c83801a00c104582000e2030), (173,0x1700b083401920c105c02a411607d038816009e007), (189,0x2c20fe06803241820b60540260116080037018406a030), (290,0x8003e41d00d7064830416e078), (307,0x1f20e806082e013208b03c01840be04f), (314,0x7c83a01b00d506082e01600a90510278138099045822010c08404001f40f007103481980c806102c81580a004602200a0030008), (325,0x80032418208b03c006402e007), (334,0x5f82e00fe06c035c1a00c105c022c0fa071036017809c030), (338,0x3a01b00c9045821810804f026812008e045), (339,0x2e00ff077833c10007103701b00a0030), (343,0x17007f83bc19e08b03e81c40d8030), (344,0x11808003241820a204f027013008b04302100f005801c0080032008), (345,0x2300c906082e413008b03c0160040008), (347,0x4602000c9060826011607802c0080010005), (349,0x16007f03801be08003e818409a020), (350,0xce04201b80bc05002781180880240108050010005), (351,0xb083c01b00ce066032411607d03881b80bc048), (352,0x3c019808003881b80d805c028013408800f), (353,0xa603300fa071030813408800f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x791059b82ce417ca07ab002a81a6c04a2025508798095c04de06dd037081b8c0d16068f08348319c180e0365057a845141b56069d02458297c0112008d01518229c05d602e300438165419f208630354804ae0406018a808bc00540dce021b013a81e240ed2076703c581a1c002e0697065681a0c022e068f0013800340d860c66808bc1a0c002a06e9037380a7c0452021b000181a6404ea001b03528005c0d2e0247034480f5c0f12076903b381e2c0d0e0cad000281a8406920735000583dac0ee60777087980154028e10ef008b815940abe114502378431c0046069f035f8054421fe10d1022782a5a00ab0005035080d240e6a000b009540056000a06a1002a81a0c0e320055014f8000c0d320017034b8091c0d12078903b481d9c0f1606870656800140d420349039a8002c002a068f08798022c2272092103698045c025707ab03db81a6c023300d901424045e053e0769034381e240ece078b06338045c0016008b0341808c400060275000d81a94002e0697012381a2407ae0005035080d241ed6077303bb8051c21de056502af811bc093610c7034f80a741a6e01af067782b840d35011780058022c00060699000d81a94002e0697012381a2407ae0005035080d241ed60129009681a6c0d3e07ab00a3843bc16390055811680ce400060699000d81a94002e0697012381a2407ae0235011e800140d420349039a8002c1ed6078b03c882cdc0f56069b006c843240d3e047f051881aa404f201f701918062c031205510348804ac06ae095a800ac086c04ea078903b481d9c0f160687000b81a5c195a068300068009c18ce06c9000a4009e07d20682800ac1a0c053e0003000d81a94002e0697012381a2407ae0005035080d2400160f6b03638005400260011034f81a440a9e0b4f038e8009c053a0147087881592004f0017034b8091c0d12000b05a78006c0d4a069f02a781a0c0442022d010d8000c0d32027501eb81e240ed2076703c581a1c195a0005035081cd41ed6078303bf81eac0702069b056b80dcc01b2018900fd838441e7e06a905218338c1b7e069c8001c09d4002e0697012381a24046a023d03c481da40ece078b0343832b400360005035080d240e6a000b01298077c00aa013d008b81a0c00060719073e8319c04360229014f8363c0d3a0119034780034053a078303bf805e2001b002700068009202330005035081cd403be0349000b81a5c0016001b0123808f4046a0275012980154027a01170341839f40e32068903c481da40ece078b0343832b40231029d800d81a94000a06a101a48002c1ed60013000881a7c0d220473054e82d3c0e3a014680bcc09d4002e069703c481da40ece078b0343832b4027a0005035081cd403be034900058006c048e023d011a8094c00aa01170341839f404520d8f034e80a7c04360003063381c640d4a068901eb83dac101e03810058824c412220013000881a7c0d220c07023982a740a420595054881aa2022f06a100ef81a940d1203d7034b83dac0f16076903b381e240d0e0791059b82ce417ca0381049880a7410760e7d041c81bbc02f20c67008b80b2a02f3079100ef81e240ed2076703c581a1c0d2e0cad035280b340d3a011306c7805e4122a0167043381eac0d3e01f1034d40b360f2206a507b581da40ece0fe702458316c10aa068f04978242c013606a902ca83dba053b079103c481da40ece078b034381a5c195a06a5012e83dac167e030d0114805441b1e0117034e8319c1fce048b0488824bc147e035f000980d440d3e068f0518805f6013606a8809ec00140d4201df0129809d4003606a5000b81a5c048e068901eb81e240ed2076703c581a1c195a0349039a8002c1ed6013d00be81e44166e0b3905f280e04053a0c67036a83f940596022b014f823f402ce07ab03db81a6c152e00d9023f80a14227e0a5f038e8299a05970fe503c881a8403be06a501eb81e240ed2076703c581a1c195a0f6b0340820ec1cfa0839038d80b2c0d520595067183964170e0811053681a7c0d22039f07ee828d4113502cb83508077c0ece0a3300fb81a7c0d360b9b03d583f7416f9029d80be81e44002e069701238002c166e013d000281a8403be0253013a8006c0d4a068901eb80d240e6a0f6b03bb804a4025a0131034d81a7c0f5607b1051881aa4053a1153011580a6415ca083901428320422520886814ec005c0d2e0247059c81e44000a06a100ef8094c04ea001b035281a2407ae0235011e80d240e6a000b07b581da40ece06ef036c8084c0d161139011380c34053e068f04578026c180e08a104df405f600aa000503508077c04ea0017034b8091c0d12078903b481d9c0f160687065680d240e6a000b034181c641cfa021b00018319c0d9200270012800340d1e01198045828e422710003800281a840e6a01df01a48005c0d2e0683073e8086c0e320055013a81e240ed2076703c581a1c195a000b08a281b540046092100018022c0d1d0055800281a8403be0253013a8006c0d4a0017034b8091c0d1203d703c481da40ece078b0343832b406920735000581dcc0eee06e5037381ba404260339010d808ac0452029f002a81b14027a0c6708a9805bc02fa069b06ca81eac1e1e10c502278411405b210d1014e811cc0d390055800281a84069201df013a81cd40dce0213014f808a4043e022b010d80c340dd206e501298006c0d4a0017034b8091c0d1203d7011a808f40f12076903b381e2c0d0e0cad000583dac0d0a077500a88363c022e0119034e8319c0dba06c3036d81a6c0d1a116f05a780a140d221129082883e640f06077f03d580fdc06fe0169035481d4c05920683001380094001a00ab03478299416620db301b380d54167a09a104cd8337400aa0cd88164c09e40d3a06a507b581e3c0f120fe702458129c013602f703478342c21b50275800d81a94002e0697012381a2407ae0235011e81e240ed2076703c581a1c195a0005035080d240e6a000b07b5807141eaa01cd00de80504028a069d03418276c04e9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x83900f08077405d6089f034e8047c09160089852f8283a010f0767049781e440d4a0f6b03c581da41cb20b330665400ee0d4a06a107b5828ac1542003a800ac000c0d320275000d81a94002e0697012381a2407ae0235011e800140d420349039a8002c1ed606950342819fc0f16077903b481d9c0f120687019c8088c053e0015037281ba4022e) (ReplayFast.packedGroup 0 0x8d88a2842ec14360055012a8095c20d20af5004381aa403ee))))
def a16 : List (Nat × Nat) := [(1,0x18208b03e81c40d204d), (6,0x8c02600b0035010006402c008), (10,0x2c20c104581f40e2069), (19,0x8c026011605801a8080010005), (29,0x5801c00c105c026411608003c016009e020), (42,0x170068833418208b03e81c40d8030), (67,0x7f830416009904b822c0f0040), (68,0x6c02e01680a004c822010807402200f00700350120030010005), (70,0xb003e41c00d106683281900c105c02d01600a9050027013208b044021010007d03c01c40c2058027813009204001a80c005002400c0030010005), (140,0x5c01e00c1058022c100071036014009e030), (149,0x17e07f02000fe07a037016c09e037), (190,0x5f01fc0fc04582000fa06c03301900b8035), (314,0x18208b03e81c40d2059), (356,0x17c07003301880c105c026411608003f81f40f006c03301900b8054)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x78b00018422c18ce001b035280d240e6a005b08bc80234016605a7007c8084c014a00af00ad81a2201670003000281a84069207350005825fc01660b230140844a401b2071d08b3402ce000a000b012b82ed4224d008d800281a8400b61179000a81c640006001b035280d240e6a029f081783e1c01f2059503544016e000a06a1000a81c640ed2068703c481d9c0f16000308458319c003606a501a481cd400160f6b03d681ecc0f76069b034c8036404a601df059180a6c053e0be307c381a7c0d52003d82ca8211a002b001b0352800140d42000b03418005400b60f3b07f181254209a07ad034d800f401b20017015f4016e002a029f011481a0c0ed2068703c481d9c0f16000308458319c003606a5000281a8406920735000583dac0ee60777034b83d440d3e0a31035480234007210c503908016c1951008d834b800f4003606a507b581a0c002a022903b481a1c0f12076703c58000c21160c67000281a840e6a0f51034f828c40d520cad014f808ac061a0349000581eac0f620e8b034c81a7404a601df07f483ffc1fce0b23037881a3c04ca1153008a8026a007b0015011681a0c00360005035081a6c002e00b2800ac1a0c0f2200030845800140d420349039a8002c002a0feb0354800f4011a01df00d381a640d3a104d034b804cc037a069f009d81edc0f560e99034d81a240e421046809dc002c0d32104d03548000c000a06a101a481cd40ee6077103b481d9c0eee0039086282d0c0e42038307fd832a20267078903b481d9c0f160687000581a0c000a06a1000a800f4011a01df034c841340d2e0cad00d381a7403c2001b035283d540f22000308458319c0e6a0f6b03b981dc40eee029b014680a5c1ea2069f005981eac218a0b83022281c841d0e076b020f82784029e0ca70347804c41c260e5b02328114201670769034381e240ece078b00018422c18ce0005035081cd40016069b006c822fa011b001b035283d540006108b000281a8406920735000583dac0ed20767010b81bbc0dce06fb0046802cc1e760299014d81eb40f66069b034c8454c01b20189009f80a92011b06fb000281a841fd6001b035283d5400060349039a83dac0d2e01c500de81a740d3e0fe70046804cc05020ffb0592404ce00060005035080d240e6a000b01298449c01bf069903db81eac208e069a8046c1e340f1e06a9034a81a140d0e078b000281a84167e07890527823bc0d5608d705a481c6c0f22000308458006c0d4a0349000583dac1dbe008d012983a24224d008d819d80c3c05e602f7057a8342c081e0563068a81544063d003d800281a840d06001507f581aa4003606a507aa81e440006108b01a481cd400160f6b03c581dcc0ed2076703c481ddc0d0e020d00d98084403ee0c81034f83e1c0d3606970656807140d3a003d001c8431417060451022681c841d0e076b089480a24051a09e103478384c08ce0e5a801ec3dac003606830352800140d42069700e281a741fce078903b481d9c0f160687065683fac0d5201f7034d806cc0d3e01fd00f7832040422020d07aa81e440006108b063380d240e6a000b03bb81dfc0f5607b104338255c18b60699034881a3c04a6003d014082c8c0dd20721089480c64062e068901c08221c12620131074e400f60d320253034b81da40d0e078903b381e2c21160c67000281a8406920735014c800f40276008d03788059a007b029701878094c0f12076903b381e2c0d0e069706568422c18ce0005035080d240e6a014f008a8026c0e7a02b9001e809941251008d814c80c3c0d32078903b481d9c0f160687065681a540cfe077903bb81b14025e013b04938026c02da06d7039d80aa419b602ef006f824b2002b068303c881da40d0e078903b381e2c0006108b06338006c000a06a101a481cd400160015034d802341b3a0133010982b940dea071b00a381eb40f5607b1034b81a640fde0253018780a5c19fa0dbd043c805341dc20233008a804bc0592008703544051e0d360769034381e240ece078b00018422c18ce0005035080d240e6a000b03b981ddc1e7600390228811340d2e013108948015402990133834d800140d420d9d000180d240e6a000b03b981dc40ed2076703bb8077c03c2020f034c83a040f560039086282b34089a0eab03908144c0501008d8341800540d36079100018422c003606a5000281a8406920735000583dac0ee2076903b381ddc0d0e0839010a8077c03c201dd037a81bec0d32069d03d58122c22f210c505c1811140d2e0e8703b583b8402aa029704f08051c203d001583b481a1c0f12076703c58000c21160c67000d800140d420349039a8002c01b2003b037d8005c107201df000a81a640f561179001c837ec00ab029701444005e0d4a0f6b0133400560df6108b000281a840692073500ef81a64002a1179001c83b7c051100158845800140d4207b303db83b7c13e90003800d81a94000a06a101a481cd400160f6b03c581da40ece078903438005c0d2e0247034480f5c04ea0003034c80054035e068304ed81e44166e0be5004681eac21e6008b01b381a6c00aa00d9001d80a6c0dce071b0864842ec0d3e0c67023f804a4026501af800a8000c0d320275000d81a94002e0697012381a2407ae0005035080d240e6a0f6b03b981dc40ed2076703bb81a1c0e320e7d055e8359403c2069d009e81a6c0f560d9d0566811140342045102268107408e6042f03ea805e621f20b5a809ec1a940d420f6b051582a840d3e06a902398047e0b2a08348046c005400060699013a8006c0d4a0017034b8091c0d1203d703c481da40ece078b0343832b4000a06a101a481cd400160f6b03c882cdc167207ab01c081a6c126200d9001d81c64011a0c6700948099c0d3606a103b481d9c10720aa300ee824bc022f0855034e40236000a06a101a48006c0d4a0017034b8091c0d1203d7013a800540006069903c88002c166e07ab034d800ec0e32071b037d81bbc0ece068f03b482ce41ed60be5066a81e240f160687065681ddc0119) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x78b00018422c18ce0349039a81dcc0eee00390755802cc011a069b08b781c74051200d7089483fec0262044d00a6808a414e9008d800281a840e6a0015002d81a5c039a0349000181c641d5600b3001c81da40d0e078903b381e2c21160c670005803641bf60289011481c7c1076068b07f9843f200b700050350800540e320769034381e240ece) (ReplayFast.packedGroup 1 0xa583d881a640d36083b0114837ea011b0015000281a8400b6069700e681c640d0e076903b3834840f12))))
def a17 : List (Nat × Nat) := [(1,0xc104581f40e2069), (10,0x1820b804581f40e2018), (11,0x6082e013208b03c01840be04f), (30,0x7f83e41d00d70648304170078), (42,0xa482000e206e03601a00a0030), (45,0x1920c105c022c0fa071), (70,0x1a00c105c022c0fa071), (82,0xf107003441980c804582000fa0680308160040007), (111,0x2e00d106082c01160800340140098030), (139,0x5c028013209604582200a8018), (143,0x7f83e41d00d806b8304170078), (158,0x5801c00d506082e011608003c016009e020), (188,0x3e41d40e807303901b00d706a82e0144078)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf990093c144c0509003583b481a1c0f12076703c58005418ce1145000181a4c0e460005035080d240e6a000b03d981eec0d320253036a800d4024e0285089483e64025e0c3107d8404be000a06a1034c8077c04a60003034981c6c06920735010b83e1c0d52017f00b4805dc17d50035834c81b54000a06a100ef8000c0d26071b039180d240e6a0299073f8249c0d6a0820800ac00140d420f19035283d5400060693038d80d240e6a0f6b034a81e3c0d5e001503d981a6404a601df001a83e9c022a030f014f8085c1f0e01b300f6807e40d52069f047182dfc1c75011583d981a6404a607bb000181a4c0e460005035080d240e6a000b03b38049c050a068d0894839041c0e110a801ac1ecc0d32025303dd800140d420003034981c6c0e460349039a8002c006a0227014f82244024e02850046c343422c90035800281a840f66069900ef8000c0d26071b039180d240e6a0b3f034a81a140f16078f03c481e340d0e021700f6807e411c608df046d82d7c006a0005035081cd4069207b3034c8077c00060693038d83e1c0d520217012981eec0dba06af03918002c0ed20767034380a54024e0285034683c8422520e4100c18381c1bd60683034883484003700110484400560d5e0005035083c640d4a0f55000181a4c0e36072301a481cd40016068103c581dcc0ee2076903b381e2422f2001508948390404d2026d06f681a0c199206a9034683e641bd601bf03c38381c1a1a069f03b7844bc14de0d4700808152c08d20227064140056003600d7000281a8422f2001500a481b741e3206a507aa8000c0d26071b039180d240e6a000b07b580a14011a112f00108050c087206a907c3807dc044e022d011080624214e044b0348842a41f620e47007cc1a2401c70037045d40236002a0149000281a8400060693038d81c8c0692000b03b481d9c0d0e005b0113808741d9a0891007f81a241eae0d0d07a9805c41a5a068f0289825ec13ee0f98802dc035c000a06a108bc83c640d4a0f55000181a4c0e36072301a481cd400160f6b034081da40ece021707c3806cc0d52069f0516834cc00b603a7068581a740d1e01c7007181a0c01fe076d01ed80f24021a03070407831a40d120691064280bbc0c6e0c58800dc00140d421179000181a4c0e36072301a481cd4167e0695034281e2c0f1e078903c681a1c052a029f010b807b403f208e3046f8236c16be001b001ac03fc1b9200e905264006e0d2a078f000281a8406920003034981c6c0e6a1179014f8085c03da08e3046f8236c16be01b3034f83e1c0d5201f901878035c002a0149035783c640d4a0f55000583dac0ece0fa7089780084212a0e3b084981a441c7200a904e781a22002b06af000281a841e3206a507aa8000c0d26071b039180d240e6a0f6b03b3800540d060e41000d845e401ae0035014480714037a0295018780a7c0d3a069f012583e1c0d520a2d04388152c011a056307788342c1e6d001b83b381abc0d060e4103528000c0d260723000281a840692073503d681ecc0f76069901418077c0536001b05f1842340d3d003583b381abc002a0683072081db40dba0005035083c640d4a0f55000181a4c0e36072301a481cd400160f6b08bc810e40286003500468035c05120295014d80a341d9a08910125839240d12063d022582d541f3100d780028002c0ee2076903b381ddc04a60255012b8449c159a057d083440236000606930391800140d420349039a8006c0505003583b683dac000a06a1078c81a941eaa043908bc8000c0d26071b039180d240e6a0695033f81de40f1e077707d3800d40506030f014d80a7c042e0f8700d9807b403f206a9034f8238c108e0a8d02a58237c0b12018d02b18236c224e0d0b05af80bbc05ee0e3b006e803a40eae07e0801ac00140d421179078c81a941eaa0003034981c6c069207350005800840d52008d07c3807dc0d3a022d00c4806e4084a069e8010c1a941f4e059107bf8392c0d1200a90348400560dba00030349800140016078b03c480054006a112f0010802561992080e801ac00140d4206dd000a845e4037e069f00e381a741e3206a5001a8023400b60a2c8046c00140d421179000181a4c0e360349039a81aa41f0e029f000283fec0d520003034981c8c0d420349039a80a2419e21136802dc00140d420f19035283d5400060693038d81c8c06920f6b02c8834cc10e20a1101d38342c22060094801ac00140d42117903528000c0d26072301a481cd41ed6001b0760821c420d5001b800281a8400060693038d81c8c06920735000581dd40ee6076903b381a1c052a029f014683b3411220f870344831ac1a1a06a9034683b1c189d0015800281a84037e069f034381da40ece0d21078c81a941eaa0003034981c6c0e460349039a83dac167e0695034281e2c0f1e078903c681ecc0f76069901298077c0fde0295018780a7c124e0c9707c381b5c03da01f90354823ac11c608ed046f823bc11b606ab05af8235c1c7608e707d38372200070005035080d240e6a000b03c581da40ece078903438006c0d4a000308458319c002a03d9068780f8c07ae03cf01e081a0c0d12068f004e81a441a4207190390826cc15d6028d07aa80734038e01bf034b81a7400b6104703dd800d200b7000503508006c0d4a001501ec81a0c07ae0769034381e240ece078b00018422c18ce0d0f034481c641a4203c1034881c8415d601bf034f8071c0d3a01cd034b826cc043a0173000880d240e6a0f6b034d83a441d5a07ad0554831e4083602c3034c400560ed2068703c481d9c0f16000308458319c003606a5000281a8406920735000581ddc002a0d21038c8016c0d2e01cd004681e0c014a00b3034d81eac0d32025300ef820ec061a0229014f83c44029a014b03f78308c16460895034f804bc02620115004581a2c225209bf044381a3c096a017c8059c1a5c0ed2068703c481d9c0f16108b063381a841bf602290057c04f41b5a069c8052c1da40d0e078903b381e2c21160c67035081edc0149) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11290136805fc030e0f9905f5805dc119206b500b7404be0ed2068703c481d9c0f160015063381b54006a00d7000281a8422f2108b00a48451400060693039180d240e6a000b00998016c050a11290136804bc1f310133836a84514000a06a1000181a4c0e36072301a481cd40016022701158224401fe01690410834341ea606b50490845cc0302) (ReplayFast.packedGroup 0 0x13b884580524228a0003034981c6c0e460349039a8002c042e0f87002d81aa4050a))))
def a18 : List (Nat × Nat) := [(1,0x60822c0fa071), (10,0x32411607d038816409e007), (13,0x141043011806e02600c8038010007), (16,0xff07883601920b004581e0082039), (26,0x34419208b03e81c40b204f), (45,0x5801e20d0064822c0fa07102c813c090038), (70,0x2c0116071037810407e02e), (74,0xe0068030016009e04e0260116088), (82,0x1e20e0068832011608003e81a00b0020), (87,0x160070030417008b04001f40f006102c013c092020), (89,0x7003201820b804582000fa078034016009e020), (107,0xd004581f40e206d), (113,0x12e05701fc09e04101780a401c007), (124,0x25c0ae054022c0fe04f02080bc01c007), (138,0x170068832411607d038813c072004), (147,0x17007783b410007103701b00a0030), (151,0x170066032411607d038816409e04d), (153,0x5c02c20cc04581f40e206c02e013c09a005), (157,0xb805801c00d0064822c0fa07103601840b80590278134018005)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73503c581da40ece078903438422c18fe02890633844a41ea2069f002dc01340d3607b107ce401360ed2068703c481d9c0f16108b0633800540d2e000503508002c1bf60e310750401160d1a0005035080d2400060693038d800540d2e0723002183b34044e0dad034e80a5402120107076b81e240ed2076703c581a1c195a0735000581e34048e108b06338011404aa0c7f030480a241ff6061b01f6844a41e420e0706f580de406fa0691055781a3c1dc6087501d281834008f07db068b40116002a069701238000c0d260723000281a840e360349002183b3402ae073503b481a1c0f12076703c58422c18ce0f51034f81a34052a0ed7000581dd40ee2068b0022844a41e260e0701bc81a4414fe03890760840a40a3a02e9072083e72008b0015034b8091c000606930391800140d42071b01a48010c1d9a0295039a8002c1aaa0289030d8095c2229004383c481da40ece078b0343800540d2e0cad000281a8400060693038d81c8c06920735000581a24048e108b06338010c008a00ff008480a5400920deb079083c4c0d52112906788278c202e0d548022c010c002a069703448091c0f12076903b381e2c0d0e0cad000281a8400060693038d81c8c069207350005803ac01ce0f5300b883f4c04ae097b002380424051a0891004680a2200870769034381e240ece078b000a81a5c0d12024708458319c195a000503508000c0d26071b039180d240e6a000b07b582d54193a0d1b00848087402aa028d002181aa40d220885007f83d5c1b5a0f51035282fac1e96068b07a9805c40d1e069d034f83b641b8e025703e380eec19e60871027740056000a06a1000181a4c0e36072301a48002c0ed207670343803a4044e021d002d803bc002a0ecd0448803fc0d120f570039805c41a5a068f0010c25ec009900158077800540d36077303d681ddc00b611290227810a4089a00050783803a4043e0227006b81a8400060693038d81c8c0692000b07b581e2c0f12112f04078332401520ed701ee8040c00de002101bf801140d4a0d8703478204c06ce0861034540116000600e90113800140d420693038d81c8c06920015034d81eb400b61129078381dcc0eee044d0227810a401de000b08978203c0f12078b0664802a41dae094b034880f741f3a029f01868035c22f2073507bb81534008a0d9f016380a02008b0ed707b583df40ac60589075940086000a06a101a48000c0d260723038d803a4002a069b03d68016c22520f0703b981ddc089a044f0214803bc0016112f040781e240f160cc9005480a7c01ae073500228031c112a06a508518008201530769034381e240ece078b08a28319c0db6069308978089c1ed6068907ab834b4018a00a900648031c006e068f034881a941222054d07bb824bc1ade056102b180e740afe03b08077c00540d3607ad00028016c22520f0700748089c0d420003034981c6c0e460349000581a341f320e0707d04016e01d2029f0113800540d3607ad006b800140d420003034981c6c0e460349039a8002c050a005b0346813fc1c0e0f0707d083e6200b70003034981c8c000a06a101a4800540d3607ad006b81cd401d2029f01428089c0e36000b03438016c110a0ecd0448803fc1c12068b034483d5c01de0f5303548136409c20d4d034781a440a360f0f035280eec201200f9821382d6a01d300050350800540d3607ad08bc8000c0d26071b01a481cd40ee6077707408085c03660d9d062281a7a00b70015034d81eb4001600030349844bc101e0769034381e240ece078b08a28319c01ae0005035081c6c0e460349039a80884053e02890142836a40d4a0f770853800840d520f070854803cc09fe09c5034440056000a06a1000181a4c0e36072301a481cd40016078b03b481d9c0f120687000a83a04044e022d011080a7c00b6114508978045418ce080f006b81b7419920e41014480a141b5206a507d38050c1eee0e490853800840d2206a90723842a401f2068c802dc0a7c043a0227000281a8400060693038d81c8c06920735000581e2c0ed2076703c481a1c110a0ecd0448803fc0d16068907ab834341ea60171069681a3c04ae097b0026804bc050a051302748405c1f3201df001b804cc18cd0035834a81a140f16078f03c681a1c03da01f9008540056000a06a1000181a4c0e36072301a481cd4167e0695034281e2c0ed2076703c781e240f1a0687000a8319c228a003508bc8016c052a029f007f83724042e00e900f6807e4179d010b847182f3200b70035006b81da40d0e078903b381e2c002a0c6708a2800140d420003034981c6c0e460349039a8002c0216005b011383b34112210d7068680a14025f1129013683e6200b70789059f81da40d0e076703c58005418ce010b0368823ac0d7606b7035c81bb4025e0699001a8035c000a06a108bc8422c02921145078c81a941eaa0003034981c6c0e460349039a8002c0d2a068503c781e34042e0f87002d806cc03da01f9035480a140d3e08e30476844a404da0ded02a58237c11de068d07cc8236c0d560e0705f582d7c11ae0691008480c1c11ce09fb006e804ec009a0688809dc1a8422f206a5034981c6c1ed6078b03b481e240ede080f021b8202419920a4701ed841b41f09010b809781a64006a00d7000281a8422f20769034381e240ece078b000a8319c2116014908a283c640d4a0f55000181a4c0e36072301a481cd400160f6b009d8085c1f0e005b035480a142252026d00c383e6417d6010b0183823240d9e0d2d035a81b340d62080f021b820240d120683052383b5c07b6106d088c404ee000a06a1000181a4c0e36072301a481cd40016076903b381a1c044e08850766822440d1210170686804fa025f0035006b81da40d0e078903b381e2c002a0c6708a2800140d420003034981c6c0e460349039a8002c0daa012f009d8089c110a0ecd0448803fc0d160689068683d4c09d2013f869680a1422e61164809dc1da40d0e078903b381e2c002a0c67036a800d401ae00050350845e40275) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ad02b18396c1f7a0bd7029d821040d1d00c983b981da40ece0777074d81a6a015306af000181a4c0e460005035081c6c06920043076681e240ed2076703c581a1c002a0697065681cd4001601290718802040d05008d8113805dc0d42069900ef820ec028a093c8037c0954000606930391800140d42071b01a48010c1d9a029500ab800540d2e) (ReplayFast.packedGroup 0 0xd7810b806f4039e068304ed8075c0d3e03db04728152c06fe))))
def a19 : List (Nat × Nat) := [(10,0x64822c0fa071), (16,0x4a016a0a8052821810803801800a404c008), (26,0xb4e08b030817c09e03a), (33,0xa804581f40e2038), (34,0x11607d03880e005c029), (35,0xf505d02d8166032), (38,0x52011607d03881bc0d004f), (45,0x14807883b81ae08b03e81c40de068), (55,0x11607d03881a007002d), (70,0xa0838019808b04001f40d8069028012405a020), (84,0xf004581f40e206f036013c070007), (100,0x1dc0e6066832011604e), (107,0xd8a16009a03fc1f20e807003681aa0b0054822c10007d03c01a80cc06403081780b205002480f00700370140080030005), (124,0x3c81d40e4067832418e0a2), (151,0x17c0b004581c40de04f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd9f012180182008b0015034b81da40d0e078903b381e2c00361145063381a6c0252003906568000c0d260005035081cd4008a0f1906cf80b1c00c3102d05224011600060693000d83e9c0efe0783034d80134002a069703b481a1c0f12076703c58451418ce0129036e832b4000a06a1038d81c8c06920735000583dac008a006103418122c06b60c5b02b0824bc0d1e0e67069d8023c016e06a907678040c070209330484401860ed2068703c481d9c0f161145063381a6c025206dd035081c6c1ed601cd005c802ac102e068f0348807c40a720fec8026c006c228a0015034b8000c0d26000b03b3844a404da0e31009781a3400c20fb08022c01140d36001b08a2800540d2e00030349800140d420349000581d9c0a4205af0026809b41c62012f0346801860d0603fb0871401360a4200030002801140d42034902d78156c0d26001b07d381da40d0e078903b381e2c228a0c67034d81b7400720015034b81c8c0e6a000b07b580a14053610c9034f8423c08e6068302b1802e41f9d004583bf800540d2e0769034381e240ece078b000d8451418ce069b009481b7400720003034981c8c000a06a101a481cd4008a05890354809a403ee052103fe8275a008b0531000181a4c00360fa7000283dac129a056502af81a0c08de0f550062802ac0087110f034f400e600360015000181a4c00160f6b03b481d9c0eee0253012a843cc04ae0699034582dec20d2068f088a815c40aee0d3b005c802ec017a057d01b181a0c0d4a055f044f8122c16d1001b800a81a5c000a06a1000181a4c0e36072301a481cd400160f6b002183b34044e0dad034e80114048606a5000d8094c04aa0257001c81a64222a07ab017681a6c0426006f00de83e520037004d000181a4c0e460005035081c6c06920043076680a540e6a0285000d81ec400c1001b8026800540d2e0003034981c8c000a06a1038d80d2400860ecd00228090c0d4a001b0113836b40d3a032d00cc81e240ed2076703c581a1c195a0f6b034d81b8c144610c9034f811cc1dd2006f02c8821c40ac2111301e280f6c18ce06910341804a400230011064f401be000606930391800140d42071b01a48010c1d9a0045000d800540d2e0235011e801ba00c30003034981c8c000a06a101a481c6c00860ecd014a81cd4009a0285000a81a5c008a024303528006c046a023d0113836b40d3a010d03c481da40ece078b0343832b41ed6077303bb8016c00c20b4103718288c0cd6062908898319c1752069101e2833cc00df06a9013c807dc18250061800281a8406920003034981c6c002a069703918010c1d9a022706d681a74008a0243035281cd400b60473014a80134050a001b011a808f4065a0307076b83dac0d0e0513027a81454055e04f1072e828440d5201df05ad803cc04f20535019080bcc0cf60566802dc1a5c0d42069f00de8085414560d9d00d040136000606930391800140d42071b01a48010c1d9a0045000d8089c0e6a000b03c581dcc0f1207770894809b404d6069b03548448c009a080f07ce8113419920061034f40136000a06a101a48000c0d260723038d8010c1d9a0045000d809b4225207350113809ac0d521123034d800540d2e02430352805dc0f12076903b381e2c0d0e0cad000581e0c0f560699073d8077c10760c67073e806f4028206db034181a7c07b60de9043382422008b029500ab800540d2e0003034981c8c000a06a101a481cd40f16076903b381e240d0e108b063383d440d3e00450144822542252005a8022c0a5402ae0015000181a4c0e460005035080d240e6a0253001c81a640f5607b7034d801340505001b800d800140d420349000181a4c0e360015034b81c8c00860ecd0113836b40d3a0735000583dac048606a500228095c222a02ed02988447c04260e7d00e781a0c07b6055e8022c00540d2e02430352808d4047a001b002281a34000606930391800140d42071b01a48010c1d9a029501138041c0f12076903b381e2c0d0e0cad039a8002c00de0285089483c4c1c0e036f0348802340192026300548319c01ae068300e682af41d2e018705594035e0d1a0e07034881a2c0d420693038d83b34044e0dad034e8043c1dae0207046c823741ed6078f03438122c0ed603db01bf8204c14ce0fbd006b8075c11ca06ad0084c2f5c01d302a304204035e1f620227008781e240ed2076703c581a1c195a06a1034981c6c167e0217073e8061c1f1e08c9001a81b4411d5008d83468002c000606930391800140d420349038d8010c1d9a0295039a800540d2e0243003780a1422520e07034881d9c1e26093103b981dd407260d0d07d881a94046a023d000d80114044e0dad034e80c1c02ee0111076b83dac0d2a068503c581da40f120777034381a641cf602e900ef820ec18ce0e41024581dac07b60e3700a28299c05de02f3074f805b200df06a5000d81a2c008a068d000281a8406920003034981c6c002a069703918010c1d9a022706d681a740e6a000b07b581a1c00de069900ef820ec1cfa01bd00e781a0c13b6069f01ed8201414c60e57087c80dbc17ee0fb08037c1a2c00060f6b081481edc0212059b06c24006e0d1a0005035080d2400060693038d800540d2e0723002183b34044e0dad034e80a540f12076903b381e2c0d0e0cad039a8002c04aa006f012181a94011a00d7014281edc02120fb107898381c0b22093101b781a4401d200c906338393c025206dd000d81a0a021307b7000281a8406920003034981c6c002a069706d681a740ee20777027d8144c09fe06a905a1803be03be0a71034d403a60f6e06a5034683dac0d0e0fb10789814ac1b0a036f026f8135c204a0b5b05b2814b40ac900d7800281a840e6a0349000181a4c0e360015034b81c8c00860ecd012a801bc011a02430352808d4047a004503468089c1b5a069d008783b5c0f12076903b381e2c0d0e0cad00058081c11b208dd07b581e3c2252027707d883c4c1c0e036f03488032404c600a9063381b4c11920187010a82af401ad) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf6b02c8820dc0ac205650341811cc21e210a5034e808a41b1d0045800a81a5c0ed2068703c481d9c0f16001b08a28319c0d360129003081a94009a00390656800140d420003034981c6c0e460349039a801140d3a0dad00e2808a4053e0d8f07a480a1200c30039000d81e240ed2076703c581a1c002a069706568000c0d260005035081cd41e32) (ReplayFast.packedGroup 0 0x6f83528152c0d260fa703c481da40ece078b034381a5c195a))))
def a20 : List (Nat × Nat) := [(8,0x60021810004602080e006e02f0100064010007), (13,0x4581f40e2038), (28,0x4581f40e206d), (33,0x7c83dc1c00d605c022c11007102c010406c028), (34,0xd1067022c0fa071), (38,0x8b03e81c40de04f), (45,0x2c00e006b034019e0c804582000a0020), (48,0x8b03e81e40e2046), (55,0xff07883801ae0d0064030011608003c016008c039), (116,0x13405a01f40e603c01c00dc06a024), (119,0x2c00e0067022c10007f03e818409a020), (132,0x38184d016807d03501980c803c01c00dc06a024)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb97034740116002a0003035381a5c069e0243000c81d9c22fe0683071781da40d0e078903c58319c1e320cad039a81e040efa0703003081a4c0f3607a503d4838040d1a06db003980a5c1e2e0125078e801140d520f07042a8418c04d6113105b4401ce0f42068b03d481c0c1846103e8030c1c0c0efa0781000a8000c0d4e069701a78090c0032076708bf81a0c1c5e0769034381e240f160c67078c81cd40e36001b0022808a400b60aef01ab8013603b601168022c1df40f02068303c481da40ece078b034381a5c195a0f51067581a7c0d3a003981ab8215200370697012183c64069e078903b481d9c0f160687065681cd4000606a703b881ddc0d321063081c8397c159a042106cd82dd20033068303b481a1c0f12076703c5845fc18ce0f19065681a040ee203c301e480f2c077203bf034481a3c0d260bc1038d8327416e6068d034581e5c18c9001583b3845fc0d060e2f03b481a1c0f12078b063381a5c04860f1901a7832b40e6a0003035381e140f6207ab034c8004c148a0005036580f0c079203cb01dc80efc0d12068f034982984109e004905e081c6c1b85001381a781cd4000606a7014b8002c1e16071d07804002e069e02970611808a41e320735000181a9c05020283076e84504225206930577805941f720fae8002c1e0c0d0600d5034b4000e000a06a1039a80d2400060693039181c6c002a0697000d800e4008a000b035283c641b3e00cb0067802b404860cb70348840bc0f0601b68005c00e400360015034b800140d420003034981c6c06920735000583dac015200130030840cc019600c70163802ec015a0cb7034481a3c0d22029f06d683b6a00270045000a81a5c000a06a1000181a4c0e360349039a81a7c037a0013002d820ec1d11001380548023c0ed2068703c481d9c0f16001b08a28319c002a06970096800140d4201bd00268000c0d260fa70022800e4195a071b039180d240e6a077303bb8089c0452029f07a880544050a02af012381a241dae094b008181a441816054d036d801cc12220013000c81a0c13b608c701b9803241b32069903c18044c022d008f800a81a5c000a06a100de8000c0d26071b03548023c053e0b008030c01340152000303498006c1f4e0015034b800140d42071b01a48002c1ed60061004780a7c212e0dad07a581a7408e600a382b08158c0a8605ae8047c1aa400720003034981c8c000a06a101a481cd4001602850457844a41f61006180268011400720769034381e240ece078b000d8451418ce0015034b832b4000a06a1000181a4c0e36072301a481dcc0eee04b5003081a741b5a01c5011480a7c055e0b41044381eac0262006f86c781a6200c3054b034983e9c1ed6077303b481d9c0eee06870239843e40ac60535029c830140d1e0b41069d802e401460783034181fcc0d21004d80548000c0d26001b07d3800e40ed2068703c481d9c0f1611450633800540d2e0cad000281a840e36072301a481cd41ed60b3f036e804a4009a0061014280c3c053e092706d681a74011e01df064b820ec0dae006f00f88073c11d606a9034f800d410e2054b006e83e12011f0005035080d2400060693038d800540d2e0723001c802a40e6a004d014280a7c1b5a069d014b80cec052a0769034381e240ece078b000d8451418ce0129003080114195a000b07b581dc40eee069903d582d0c00b604730849802ac0ade05af02a58396c0d1e0d3b00478028c1daa0691072a84254205d00ab87d383dac0ac20837082d844b201530045000d845140f12076903b381e2c0d0e0015034b832b4000a06a1000181a4c0e36034907b581dc40eee0da903d8802dc0d3200d70335802a41c9e10f500f081a0c0a36044500e6802e40156064f034781a4421fe10ef07f64035e016e0699002281ec400060693000d836a41f4e001500028002c1ed6077303b481d9c0eee00d7027c83c3c0b22052b06cc8138c0f9e10f70073c158408b60564806bc01140f620015034b800140d420003034981c6c0692000b035483c1c0a2604ff072e83d4c0d1a069d0062c22dc017b022706d6402de008a07b1000181a4c00360da907d381da40d0e078903b381e2c228a0c67000a81a5c000a06a1038d81c8c0692073500058077c015200b7035483fec1e0e0513027f8434c1ea6068d036d803cc116e010d0113801ec1cfa0df10341402de0f62078903b481d9c0f160687034b832b40d420f6b03b981ddc09f20f0f02c88365c16820d99034f8016c0f9e01bd0114815840aca0d8f022d81a720153004503d88000c0d26001b06d483e9c002a0697000281a840e360349039a83dac00de06a902c8802dc01520227002d839f4106e0682805bc164400060693000d836a41f4e0005035081c6c0692000b07b581d9c1dae00eb007381a241fa600c506e981a0c21560e3c8054c01140f6206a902c88002c1ed604f90295819ac00060693000d836a41f4e0005035081c6c0e46034903c781e340206094b068681a440a9a08b302c2839ac0cd2008d83ec815aa00df004d001c800540d2e000503508000c0d26071b039180d240e6a0a71011380a7c0512024707c181a22008b003903b481a1c0f12076703c58006c228a0c67000a81a5c195a000503508000c0d26071b039180d240e6a0f6b034d81b740252004d003081a941f4e00450037806f4038a01cd00e781a7c0d3a0683077883b5c011a0e4f072681a64033208c300ef81b641daa0e5703544023600060693000a81a5c000a06a10037806f40d3e01cd00e281a74003601cf077883b5c0d06004503b481a1c0f12076703c58451418ce069b0094801840d4a004d036e800e4195a071b039180d240e6a000b014280a54052e092704a583b540d2206a9084a83ed4194e0e51034c401be008a0015034b81da40d0e078903b381e2c00361145063381a6c025200610352801340dba00390656800140d420003034981c6c0e460349039a8002c102e01f100f6807e403ee069f0354801bc050a0295014f8249c205e083b07298425405bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x368047c39140d1900378344836a40e460697012181e240ed2076703c581a1c195a0c9d05aa800dc0d52021d0702829cc1e19007b83918000c0d4e063f08b783da41fe606db07b2401860d060769034381e240ece078b06338000c0d4e069303c8843141706095d039083a1c0ed603f301fa80fc40d52068d013581b6c00f60c770148803040506) (ReplayFast.packedGroup 1 0xa980b08052a006f0735034b8090c0ed2068703c481d9c0f16117f0633838bc0e360723000d836a400f6034f000181a9c1e36))))
def a21 : List (Nat × Nat) := [(1,0x22c0fa071), (2,0x148068833c1900b805b822c0d006102c0140030007), (5,0xa483c01c00b004581e40e20680308134060008), (9,0xa483c01c00b7058022c0f2071034018409a008), (10,0xd1067832016e08b03c81c40c2018), (12,0x1fa0b905b822c1000790340184092018), (13,0xd0064022c0f20710308130082030), (27,0x78834019e0c80540264116079038818408202f), (28,0x6b83541700b70500264110018), (34,0xcf06402dc16208b03c81c40c2018), (38,0x1700a004c8258116088030817409a018), (48,0xd005c02dc16008b04001e40e20680280100030004), (55,0x148066032011605802a812408c008), (57,0x2e00d0064030416208b04001c40d0058), (61,0x3c41c00d0067830413208b03881a00a004d02080e0040007), (70,0x3f01f60f5075036817407a), (71,0x1e20cf05b82c011602e), (81,0x3f81f20f607803a01c00d806002e0100078), (84,0x2900c803681a00b0050026812401a008), (94,0xa0838010007d0308154092020), (98,0x70030010007f03e81840aa04902080f005e020), (115,0x4001f20f60740354170078)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x297016981dd40ee2076903b38006c0e46071f038e81c840116068b07f9829fc0d12068f07858029c22520f9101f282044137e0c0903544006e000606a701a7808a41e320735034b8090c001e06910009800940426083d010a80a5c0f12076903b381e2c0d0e0cad001b83b740016001b0144400de0d2e0243034c805740f6e10468012c0a5c02aa0003035381cd40d2e0243000781a4400260f1901a7845fc0f12076903b381e2c0d0e0cad038081bec0e360719034981a0c01720015006f81c6c0d2606fb014b80d3c000606a7076e8002c164a001b83d8803640d35001583b981dc40ece0efb06fc833840f0d001383b481a1c0f12076703c5845fc18ce0f19034b832b41dfe0e2f00a981a0c0e320a0a8007c1a5c04860735000181a9c001e029707828030a001f001500228032c0e46071903b481a1c0f12076703c5845fc18ce0697012183c64195a0735000181a9c00260eff0717805541a9e000f03c28006c018e0023802481a22001f078f034a81e3400c20015038c801140196034f03918000c0d4e0f19039a81a5c04860eff00ab837240d0a068703b481e240ece078b08bf8319c195a0153071780094001e0b3f007f8008c0e1608eb0476823bc0d5608d7047382d7c11b608df0471804041a1a06c301148066c0eee0773071481dd40ee20037034d81ebc0012001b06ef8096c14ed0037878c80d3c0e6a00350097808640e6e018e8009c01140ed2068703c481d9c0f16117f063381a5c04860f1906568033c0026069b036e837ec006e1129013683dc200270013006780184002a0045006581c8c0e320769034381e240ece078b08bf8319c0d2e0243078c80d3c195a073503ba81dc40f6207ab044a81a6404b2025b0005829dc148a014b007f81b1402c208c88009c033c00c2001500228032c0e46071903b481a1c0f12076703c5845fc18ce0697012183c64069e0cad039a8006c01aa069b00098291402621045078781f8c0d52106b011383134011d00138067801140e46001b006a81a6c00c20015038c81a5c0486034f03c481da40ece078b0343832b40e6a022900098016c011e00ab07ce4035600c2004503b481a1c0f12076703c5845fc18ce0697012183c64195a06dd06fd800dc02ae00130136845d41ff500cf803080054008a00cb039181c640ed2068703c481d9c0f16117f063381a5c04860f1901a7832b40e6a0785000d8031c0d1200cf036e837ec006e015700aa835d422520ef305d683eb2019f078503b481a1c0f12076703c58319c0d2e0243065681a6c016e005f00988016c045202048063c1e9c1f2500b7834d81e140ee60777022783c3c0a32106a8030c1a5c04860f1901a7802dc018600b900304030e008a0723000a81da40d0e078903b381e2c22fe0c67034b8090c1e32034f065681cd4052e0a4500a582b8c0d8a00c2805bc01141e32034f08bf81cd40c8200a88030c01140ed2068703c481d9c0f16117f063381a5c04860f190656801840dba0dfb006c800da00c3001500228032c0e46071903b481a1c0f12076703c5845fc18ce0697012183c64069e0cad039a8000c0d4e00610102808a402aa0215073e83bb4107a0b4f00ae81b6c002608cb036c83fca00c3001500228032c0e320769034381e240ece078b08bf8319c0d2e0243078c80d3c195a07350364804b40d3e007303008283400c10073834d8000c0d4e077303bb83c2c018e08948022c00540ed2068703c481d9c0f16117f063381a5c04860f1901a7832b40e6a0003035381dcc0eee06930022802a4016e0a4507a88052c15c606c5034f81a6c00e600c1006183c2c050200c7889483bd4168100c3834d81c640f12076903b381e2c0d0e0cad014f8249c042a0e7d00af842620183071d0824401ce0d2e0243078c80d3c0e6a07850822801cc0177029f03f1402de0d260697012183c64069e0297005b802e60f0a0072805bc000c0d4e073508bf80d3c1e3206930022802a4002a06970114839f4107a0719010a80a5c0486078903b481d9c0f16068706568004c2096015c8054c1a5c04860003035381d9c1dfe02970785844a41c56068d03cd8381a008b0693034b8090c1e32034f08bf81cd4000606a703b381ea41fe6071f002283bfc0f7a0ddf000440116000606a7034983fcc0e3e05a303d4800540e320769034381e240ece078b08bf8319c0d2e0243078c80d3c195a073503b881ddc00c2022900aa801141cfa0b2f07fa820f40d1e06db00618232c1dda06d908598092200c30003035383fcc0e3e071903b481a1c0f12076703c5845fc18ce0697012183c64069e0cad039a829141ea20ae3036281b2c0262069f034d845bc0f62104507ce83c3c0fc604ff0354801760442029f04908261400ba0a928022c1aa40e320697012183c64069e0735000181a9c04520297010a839f415420ffd041e80572002b0769034381e240ece078b08bf8319c0d2e0243078c80d3c195a0735000181a9c0d060e2f000a81a6c0dba012906fd839040336029700c483c2c03ee06a9001b822d40d250037800181a9c0e6a034f014b83c2c04520f1903b881da40ece0777039181c6c15de02890465820f409ce016507a482b32002b0003035381a5c069e0243000c81d9c22fe0683071781da40d0e078903c58319c1e320cad039a80054008a0061039181c6c003600370009829141e3a014b03628411417420214801bc1da40d0e078903b381e2c22fe0c67004781b6c0e46001b038d81d9c22fe0e2f034b8090c1e32078903b481e2c0d0e0cad039a800dc053e0297049382bbc00f7015f00a5400de006e0735034b8090c0ed2068703c481d9c0f16117f0633838bc0e360723000d836a400f60f1901a7832b4000606a707b5802ac015206a902c582c5c04c204e5014481a2c1c620db10786402a60e460697012181e240ed2076703c581a1c195a0f6100548273201570da9038d81c8c0ed2068703c481d9c0f16117f063381a5c04860f1901a7832b40e6a00030353844a40a260a73014481aa41e4600a986218055c0151) (ReplayFast.packedGroup 2 0x6d907fa801260db608ca8022c000c0d4e077103b481d9c0eee02488005c1a5c0486000f03488055c052e0025001b8006c000606a7039a8004c0f12076903b381e2c0d0e0cad00058410a006f034f039a81a4c18a6072300568040414520d0d035483e6422ea0bb6800dc1e0c0e6a034f078c808a4000606a7034b8090c001e0691000980094042a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6828005c1a5c0486000f03488055c052e0025001b8006c000606a701a7808a41e32073500098084c107a0769034381e240ece078b08bf8319c195a000b07f9801141ffa) (ReplayFast.packedGroup 0 0x170025003080a5c02ae0243001b8002c003607210862401861416))))
def a22 : List (Nat × Nat) := [(5,0x14908c032016008b03c81c40c205802480dc010007), (7,0x1900b704581e40e2061), (9,0xfd070832011607903401840a0037), (10,0x9403401820b0050026411607903400dc060004), (17,0x9402a011606801c00c004c008), (18,0x52419008b03c81c40c2021), (27,0x5c02800c0058022c0f2071034018406e020), (34,0x1b80d0064022c1000710340160098030), (36,0xa4814006002f0100030010007), (46,0x2c20ae03f81c40d006102800c005e02d013008001c008), (48,0x11804c022c0f205801b8080010007), (57,0xb803c01ae0c104582000f2071034014009c041), (61,0x2900c803401740b0050026812401a008), (84,0x7803841900c105b822c10007903881600a0004), (91,0x2e00e006302c411608003881a009c030), (92,0x170064030416208b04001c40d0058), (93,0xb8838010007903081780a0019), (96,0x1820b7058022c0e2031), (99,0xb802c415208b03881a009a041)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0xdc1a4c018e0e348005c1e240ed2076703c581a1c0d2e0cad078c845fc18ce000f03488054c0015
def a23 : List (Nat × Nat) := [(5,0x5241900b004581e40e2061), (13,0x170094030016208b04201e40e206802680dc00e004)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2248 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2248 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2248 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 59, outRef (192+i.val) < 2248 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 251) : outRef (i) < 2248 ∧ newAt (outRef (i)) = (i) := by
  by_cases hp0_2 : i < 128
  · by_cases hp0_1 : i < 64
    · have h := routePg0 ⟨i-0,by omega⟩
      rw [show 0+(i-0)=i by omega] at h
      exact h
    · have h := routePg1 ⟨i-64,by omega⟩
      rw [show 64+(i-64)=i by omega] at h
      exact h
  · by_cases hp2_3 : i < 192
    · have h := routePg2 ⟨i-128,by omega⟩
      rw [show 128+(i-128)=i by omega] at h
      exact h
    · have h := routePg3 ⟨i-192,by omega⟩
      rw [show 192+(i-192)=i by omega] at h
      exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 251 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 251 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 251 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 251 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 251 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 251 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 251 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 251 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 251 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 251 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 251 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 251 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 251 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 251 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 251 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 251 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 251 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 251 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 251 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 251 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 251 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 251 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 251 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 251 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 251 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 251 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 251 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 251 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 251 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 251 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 251 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 251 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 251 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 251 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 251 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 8, newAt (2240+i.val) < 251 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2248) : newAt (i) < 251 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_18 : i < 1152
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
    · by_cases hp9_13 : i < 832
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
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
      · by_cases hp13_15 : i < 960
        · by_cases hp13_14 : i < 896
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
          · have h := newPg14 ⟨i-896,by omega⟩
            rw [show 896+(i-896)=i by omega] at h
            exact h
        · by_cases hp15_16 : i < 1024
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
          · by_cases hp16_17 : i < 1088
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := newPg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
  · by_cases hp18_27 : i < 1728
    · by_cases hp18_22 : i < 1408
      · by_cases hp18_20 : i < 1280
        · by_cases hp18_19 : i < 1216
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
        · by_cases hp20_21 : i < 1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
      · by_cases hp22_24 : i < 1536
        · by_cases hp22_23 : i < 1472
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
        · by_cases hp24_25 : i < 1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases hp25_26 : i < 1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
    · by_cases hp27_31 : i < 1984
      · by_cases hp27_29 : i < 1856
        · by_cases hp27_28 : i < 1792
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
        · by_cases hp29_30 : i < 1920
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
      · by_cases hp31_33 : i < 2112
        · by_cases hp31_32 : i < 2048
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
        · by_cases hp33_34 : i < 2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases hp34_35 : i < 2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7308
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7308 < 251 := by omega
    have rr := routeEq (i-7308) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 7308+(i-7308) by omega]
    change Replay.Sat f (wantedMask (i-7308))
    rw [ne]
    exact good _
