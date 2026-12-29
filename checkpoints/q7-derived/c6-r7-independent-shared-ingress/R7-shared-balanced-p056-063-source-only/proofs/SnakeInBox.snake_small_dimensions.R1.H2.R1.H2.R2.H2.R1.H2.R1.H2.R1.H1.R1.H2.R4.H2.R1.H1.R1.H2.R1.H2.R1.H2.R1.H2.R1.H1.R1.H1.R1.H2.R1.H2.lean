import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2f34bc72d043750dd83790df039c0e14b42274c9d128cc9c72718a37098825e097025b0968a30096025728909d7048411f047411b04649cf2738118272c11727243160c5c33a0c947561d4c5d0172c5ca19285c308e823308b822b08a422717b40fe03e40f503c05cf03bc0ee03b40ec else 0x3ae8c883f68c943ae4fbf1f14b461dc47c12d00b3d1dbc7a31e88b202c7c76b3ad47a02c787b11ec0b322cc476d3d18f451ebcb303a7079c2c74e9b7314612184c61829106642905cd573109b4167c58e16505db17a05e638adcd4139050013bc53814ddcc272c0ca011a446a1218471) else (if page < 3 then 0xf4528e465d19646551d947611d7461118346091df47691d40a8429d0a6c2970a542944744293474119a4648143468014004f413c04ed18f4639cc672d114823508d623708d9251093e401c940410d00235a088f35948923598d763d2cc8b322886032788613b04ec02190c893258c95 else 0x50e927c50e5d2a7479ccb18a863718ac633479d1e64fbd1e5527dd1d73a1cca72e117616c85ac4fb93e77471cc946f850f14445271470548150854147851db744dd0473f5cf37399cd97321cb612584a412744cc13244c846844cb13284c7467119b4b112c2731d2a60f1c3c80f303dc)) else (if page < 6 then (if page < 5 then 0x2e4129c74bdd2b7495d1f745dd0873d9cdd7331cba247c92224bc929249c94a253494f253894b534953c4eb53ab4ec54a54ea53b622693b522713aa4ec14a451493414d0134a21b1349513d44c4cfd34651294494cf93451fb47ec204128d1fad28b4a007e749f52841fa54a12029283 else 0x5318fa03e34f943ef0fb958c8f663d88f653d8cf643b64ed53b6145b3b5cee85164ed63b9dd3474b1d207461d097379ccd72ecdeb37ecdf337b4e1858a961a366cdac4f10d984f00da4333935d32f135832ed65333253573320a884a94b6f2e50b6e58a4b924a7cb8f4a6d29a2e4529d) else (if page < 7 then 0x67a460362cc60518119ea18058af62b99e8679d8ad41d912b575512357711305741146449d70444d15d244f15d65bf15df44a513657515dd5c09d2359f1d3c74e9d367489d0b73e5ce0733dcbd3fe0ff73fd4ff33f88fe074e5d3574c5d2d7485d197429d0173e1ceb737dcce72f0f8b else 0x6b859c46b8199e3134c4e3184c596b29ac96568abe2afcac12b38ac62ed0bb36b21ac52edcbb66b7dac16b759232954a596b799202961adc647dadb6b189f827f18cc27d98cb27ed8ca27e98c96b0d9501c3070d1c599eb209d9e6682da1019f067b6830678643590c19e9a08681d90b))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x6eed1b96341bb669f50cd43590d343450cf454d03b4141b386de5b346dddb9a4071023695501d6c910206da1a526c78fc83f01a353f0da3c6beda343f05a396bdda3268e1af668ecfc66be9a3368e9af93ca4f2a6859a1b6855a1839e4e8439fd9f467d8d2834a4d3d34d19c667159c7 else 0x53a5a406f95a456f914ea6905a476f99a446f8d4855229a20688da1f6f61a2150c542451799fd67ed9ff4e2539067499cf6f4d9d14c4d3144c6d36666c5bc14b6dbf348e523a490523e4addbe04ac9bbc6ee12b66f3d2b46f311f347c91f847c51f664a9bce47d59296f291b546e98d1) else (if page < 11 then 0x6d056845a1968a6d09c7b6d01c1959756615999b286cad6605995b2759a1b2e7031b2a71cd63b6bfdafe6c11bed6bf1bea6bf5bec6fada8156b15ad54d5a717049556553da6e5549a707111c547109c5b5419a59696d52569615276969c39700dc527015c37533d4e8690d4eb6909be8 else 0x19805f717c05e0616d85a616185e617dba861818636ea5bac71a1baa6eb58676ebdc6b6189bab6199bb171b5846611584371957fb604db835eb57a45e817a35e85b8a721573a5d39b7d711dc486df1b7e5c85b6c70ed7315cd9c3e6da9c3c5b9d6ee5bb16e9708dc816d256876cf1b3f)) else (if page < 14 then (if page < 13 then 0x2a54a6e29a182e266177126586d21b3982815a975915a044f11352aa4a9d2994a612974a592824a052664995264498d0fd43f10fb43dd0f643cced13904cb52f7cb852de4b782ddcb762dd0b722dacb662d38afe27bc7f61fd07f21fbc7e51f1c7a71e647831ddc7631d7c67119c066a else 0x8404d113044b303580d403440c6030c1fa07d826308d822d0850211083c1f907d412203e80f303540d303402ac054c136043c0d9031c04475cdd615f357555d516965a3d562558146b51a1407500d3794ddd2f94bd5216484d16d45ad08341f8f183c4ce633980d153448c3830b4a98) else (if page < 15 then 0x46b571b4fd12cf53f12d14fcd2d049d52732f68e3a2f50fdd2f60e392f5ce383f60e072c50b13321cc862bd8d613580b0231f09431d5c754217085a1d1888e223474921a04b412c885917595003f908a04f84954252493c100c3fc13144b614f452f0fd84af154853c14b852c0858212 else (if page < 16 then 0x6d1daf46bcdb1c6c6daf06cc9b316bc5b1a6a11a3068bda4d698d9c26701a1266f9a5666959f06685a7269a9a5c69299346d21a856a0d96966d59ae674d9cb670d9a067299c166fd90764159ad62958a36495911643d90664098cf62d18b262918a2628187739193f64b516402935602 else 0x6518ad336ad0ce49010e426e950e576924334d56ff435ca8c2b40126120142f1c5073f1cd4de13764b9e3a48b274739c316d71c307261b156c5dbfd6ff1c886ba5bdb6badbda6b51bc86b59bc771d1bc671d5c6e70b9bfa70b5c517079be26f840007005bde7041c0f6f7dc006c4db58))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x5d69111353da3e13e03423e58a086fbc8bc0e2925657315c154559360f9145d1954fd509756e631597f30d785862c94de637b0c271b889a33df55bc0d59a311c70d8b37503980e644b53e3057655e8fed1cf890632954c2121542642a10cc24002c10c6032f0cb94865e0049e16a45b9 else 0x660196068419e066819d068c19f06541a4066c0640198060017405b01680650188061019c063016405f155d71357fd60157d8881261073b6139d7575c5d7075bdd6e75b1d6b75a1d657591d6075717ae3178c9a2304c620838ae926988b22cb070f3cc87ac2680ad60eb16ba5b0d9e1) else (if page < 20 then 0x32413956240cc21ef54412d0cd02344199d3e286d13b70a0f2a844c239785b332c8fea1b8027866e07be048c2211be418943410ca1ca190a2b0c7272b2d87b4bb8d403b188d2127c62655eccad0d8064228846775ecd63e25f497725c096b00544d80b242c70b001a0068819c0664197 else 0x43150ba291895257010b455e4dd0470cac72b2123f5ca40fb0a8d3190e5132c5630de363ed59f5be047c3ed562d32cc10664e826f09150bb16849ae30058f02bc49aa4d0d08837198bc1d94e681c0987932bd40e21746990c713bf620c3b9042d8a736315c932dd8a85c144e6144cc54)) else (if page < 23 then (if page < 22 then 0x123d56503dd49757d59b65da149602f804934a8e995e5895027006f346e0ac53b1cc4435496b41c898ab61e063d0ad12524e293d0431866722516000dd1737370090f16d88cf16e95b34a84b9c2cb4f1b1bc0ce431690b90a4542346c90c342f07aa47c188201496c807650ea01b10c8 else 0x2750380429583004a153b75d042e05643d50a894a758e475a62fd41d43018e42becdf61b6d5a03a0d4213504ea056f85161d45592494d0d915c41e20e3c391245048358657933af55220ed461042b19ba42ac25350894c12e18d5e64f837e24585b5139c6d85b2907557795e0383594a) else (if page < 24 then 0x11fd7ee6101327256470451a859063981356abc8360541aa7415c98060891624585aa847211c609c82f1123038248743c1332ccc34c8446c69e851743750e042c42815b847401d0428f5158739530d0c156e493353410c456107ee40610bf01cc058442cea503fd94d59d09df05dd596 else (if page < 25 then 0x56dcc3d1ba83ea0a158c737e10684eb82545714831164904e010cc4121284e92a8ca7862792f74be0390131023c34ed1792a785b41b986e31b90e1d08ed316630c23d1a182661c558202bdd30a62990a942cd32d02388471a39aa03650af81c183a91c010a61a9c07b31b97d131902cf else 0x18542553e1d88c2a813ce0aac4b718b940b1ad096108f829246f0e352ad82a746258a94c0824028bc63852f027516ad21961d0a0520dcb221ae8eed26a0aa6048084932118e72a9cdd3129918b4f0841614a122916680d848a847d493922b037069d30c826905308345bdc2963c5c287)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x3dc8cba0e1093a576cd1f51bcb9701ac6fe640194b1a0869f40e1071269c08c1e993ac28d8e253474d271ae0aa91a2d8733d5082e13798df1a1d4bd0a7d06718c86e50a806c330d068909e86e760ed8b70ea96c647b09450064a9b30d8330467c8ff3e109b61adda80098162330c484f else 0x3298bf63df1a972fd599a1acc20709b06d921ec6dd562514101b86b50d145182af563422e56b32a90a71038924d2a5cc5b2b8d30507d06b61cc837a1ae47035c0074258843b269e591d637063425195311c69a3f051c4ab21d85ae20e4b3720cc146680c0fd043087c350c73c3a05743) else (if page < 29 then 0x26f8a1728658de18f18ac4b053e54f9175612b5223501038849509020cad82350594e237617b4323829009ecc50122c14f56745875204ea1338d4151154c8246cc6d72df490824e4f404118cde4e1c49c2951577550cc2908889a92ebd87a0bd02051b790723044dca0cc8c8d323c1ff else 0x363437d2d9d3a1080022307095bd6a980c866bc68423a90e728588b8028c2f61be0cb04d6935b52d887921f4bb1508011e257922c3484c1d6360bc527a5747333d5214840fbb45250470c457de41e46350f985af5b1d0b01ba0e6a5b64ab15ac803300c801f626d6f46394ae71cb89bd)) else (if page < 32 then (if page < 31 then 0x1f9123208c0261234d1130e057282a94185423157e63041162ab00791bac8f93ec46ff1bd05a34e4c3d3133c3d865006da6214e7546646910fac8b5428c86f02a80852ac10b22448ce72590d1a08c90a428600a60d2c148088018f5b0412506b8a9c2ff41c036ec0db18bc59d0390cbf else 0x7ab9ed57ba5e9677ec3d90adcc8313d81bc41481df5e89761075472437a033760e01d70de159c022ca1a12884a132e00bd04d008a514452332c43ce2b543da37d00571ccd1785d8d4250cb134d5edd6bf0b682a63260f612ccc5a8367c31f1d104791f985c63a7909f5a3968d561da5f) else (if page < 33 then 0x7759ee77ee5fa77cda0be804dfee831de988115f4982fde6077b201e824e0a58251f067c11e78797de4981e9dda7fb5f697c260ac79a9e537945fb682e5fbb7eddfce7f25d7d7905e4078fe0968112095830e0c183260b782e20a3761ddd9792e0c683020a282f20bd7c8a08a82c9e83 else (if page < 34 then 0x76c1dc27f51db5818dea57fa1e8277f5f808349e847d0df397b51f4778c9ec381ce0907d15e5c7609dd3785dead7851fd37941df3789dd9c79dde0a800e0927d21f277a5de8676f5fef7d060d67f69dfc7abddf0764dd948185eb37d19ebd821a09a7ff5da376d1ed079f5e317f65fd5 else 0x20d97e2204e7bb209f76f9de5))))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 2 then (if page < 1 then 0x31ef11e18d739c5743f0b24637b80d1790782e80c977bbe5246488809a1f44e8b83cc182920b516822cb1c321f24989112924641c3896b046098c8cf002800c4780f1b656c7690c1561d8a394227c33c7b03e0161e4ce82e else 0x2021a4318f719a2d80892a3926507e363310260099ba1c639c108ce0b21a8471c30642bc218bd1864bc2f8d3302118290dd12242c660d0a38429b102b03c1382c09c1b201c2613033c300b08811940fc638272702342386c) else (if page < 3 then 0x4413c490831521ec3708647e3501b0340e86c01782c1901cc6f1372ae4ac198681b42f825857366198050150020180d8040ea0b40c1e521e07c0e0a80f47481200e1364946113f2084240102a1201281d83504a22862010 else (if page < 4 then 0x3c23c4709210a00c4100e21443ec9415e12a6808c18e13ed84ed9082721c82112d34245c1d1bd93b26c960402f62947617808a3040e91d0c2530cf8823aa40c2a0e500a1682413339a0a40485d1262645d8370a671c24851 else 0x52c2e11f21c0a07d0bf08832c560a710a5d86b000344030e5158268154338771466ac749b20da434989061542b8d20d83c02980909a0f879d4e11b2404086f8a002e1900b03937c3fc7003d0b603458008)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x23012083342b96113b622d508b45499df53b5880134b02a22195362205906910bafcdaf94b14db2954e8d4629985c25401338c54f28008242052a01a859300272799e9c092253f2c else 0x9d8e455135d24c053b9202936b3573a8333b9dae63e409d9a8fca892a8a770a3ecedae2630ced913981b38d651524ee4cd16197580fb5f148564d52a1982cd20979b73332ba676e0) else (if page < 3 then 0x9a298c93b628ca76289d9e848239d8e277013346a773105c6d769498459bd3b91bde770c77cec525047c518c729dcede73b63af4b687089a4853b1120a762c9dae25f3b5e350913b else 0x834ee76757b4d43f3b3e016773b9dcedfd3b9dcec1add9dcee433b374eda13b37be1fb0586ab4b93b07a9c9f181e4b676b6304ee7658031b0f6599911c5aaf22cee768131a35b44a)) else (if page < 6 then (if page < 5 then 0x4601e773b9dcedd643564ee7727664ee3a4c314edd0e1551e038f59d8791d3b0d875f90f9c4edb13b884ee76f1734ee773b9dcee773b4bcde3c0c2d15914ec0d472768b69438ff3b else 0x9dcee773b6fcec68dc184ba773b9dcee773b9dcee773b0c4ee773b9dcee773b10cec933b9dbd0753b074ee772855cee773b9dcee773b9dcee76d69d4ec5d3b04cee773b9d822773b) else (if page < 7 then 0x9dc1dc93b9d9c2773b9dcee773b51c8276b29dcee773b914ee773b9dcee77199dcadcef26a92c033b9dcee773b9dcee76769dcec2b3b1fbc2773b9dcee76739dcee773b9dcecbf3b else 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b8909d313b9dcedff179dcee773b76cee773b9dceda73b9da4a773b9d8ed973b9dca4ef3b614ee773b344ee773b))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x5bcee773b9dcee773b9dcee773b9dcec6f3b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b) else (if page < 11 then 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee77119dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b)) else (if page < 14 then (if page < 13 then 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b3a155dd3b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b) else (if page < 15 then 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else (if page < 16 then 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee763e1ecee773b else 0x9dcee773b9dcee773b9dcee773b9d882773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcedc73b714ee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b) else (if page < 20 then 0x9dcee773b9dcee773b9dcee773b9dcee76149dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee76259dcee773b9dcee76579dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b)) else (if page < 23 then (if page < 22 then 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b) else (if page < 24 then 0x9dcee773b9dcee773b9dcee773b9dcee773b9d8da773b9dcee773b9dcee773b9dcee773b17cee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else (if page < 25 then 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b) else (if page < 29 then 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b)) else (if page < 32 then (if page < 31 then 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b) else (if page < 33 then 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else (if page < 34 then 0x9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b else 0x4ee773b9dcee773b))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x15606b01680afb01780b4057e40d2039014ca00d003801800a404c0240044a015003801800a404c0240044a015006801800a404c0240044a015006801c00a404c0240044a015006801c00c00520260044a015006801c00c00520240045481a4072029a903480a404b520390148096a40d2029013e9014809c04bc80a404e025a905380a404f4e037013801e9c05e027003ee02f013801e9c052027003e7014809c00f4e037014809f7014809c00f780a404e007dc05e029013d48294052025a501a809400b4a02d01280175016809400b4a0290128017280a404a005a501a80a404b9406a029012ea02901280169405a029012da0290128017501680a404b1804c00e004001900b00500111804c016004001900b00500111804c016007002000c80580111804c016007002000c80500113205901080666407202100ccc80e403201599010806402b6404201900acc80840320179900c805c02b2e05700b801e5c06e017003d701b805c00fb807c02e007ae01900b801f700c805c00f2a05501a8056540aa015002ca80d402a005aa03500a8017500e805400b2a03500c805654032015002d500c805400ba806402a005e806402a005,0xda90d7a0d4d0d1f0cbb0c570bf30b8f0b2b0ac70a980a690a3a0a0b09dd09b009810952092308f608c70899086a083d081007e307b407850756072906fa06cc069d066f0642061305e605b9055504f1048d042903fa03cb039c036d033f031002e102b202830255022801fa01cd019e016f0140011200e500b600870059002c0000) else (0x1f407a03b01afa03b01a80b6f408203d01dc101e80ec05b0407a03b01afc82e40f2039b903c80e40337207901c80a7c80e4052019b902080e40337204101c80a7c8104072029820390148066e407203500cf901c80d40337203901a80a7c80e406a029e406a02900cdc81040720358203901a8066080e406a029b901c80dc033e407203700cdc80e406e029f203901b80a7901b80a40337204101c80dfc81040720378203901b8066080e406e029f203901b80d7901b80d4033c80dc06a0298203901b80d66e1299b02d807c03801b80c804c0169b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016ee03f01b809fb80dc066017fc06e033013cd425b35094cd016807401e00e006a0320124d016807401e00e006a03200a4d016807401c00d406402400a4d016807401e00e006a02400a720350128057d01c80d402be80d4066015ec06e035019cbc25b2e05700f806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801dbc05e02b007fe02f015803e5a129968467e81b407a02d9602b007803001680a804800c9602b00d803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800c,0xde50db70d8a0d5b0d2d0cff0cd00ca10c720c440c150be60bb80b8a0b5b0b2d0afe0ad00aa30a740a460a1809e909bb098c095e0931090208d408a60878084a081d07f007c207ac074806e406800652062405f705e105cb05670503049f043b040e03e103b403870371030d02a90245021701ea01d401be0190012c00c800640000)) else (if page < 3 then (0x14806401a00b005002481100119206902c8127240d2049022e48164092045d20590248117240d2049023e48164092047d2059024811f24092047022e9024811c08b64092047022df02b813c08f920c7024811ec815c092047c702b811c00f8e04f023801eb813c08e007c7024811c00f9c092047003d7024811c00f8e04f024811e7812408e007ae04f024811f2418a049022d902a812408b8a04d0228017140aa04d022d5026811400b94092045002d5024811400b34092045002e5026812408b5409a049022d042534108cc04182081020d0010004101f00f007003001050018004101f00f007003001050018008002080f807003001050018008002080f0070030010608204082021c102080e40438208102080f70408203d010e0820408203f8102080fc07b7e03f01b80bff01b80bc03ff80ec06e02f8203f01b807e080fc06e02f8203f01d80be080fc076037bd01e80d405bf407a035016fa0350168077e810407a02d8203d0168076f408203d01afd02080f406b0407a03500ec101e80d405b7a03d01d80b7e80f407602d,0xc750c110be20bb30b840b560b270af80aca0a9b0a6d0a3f0a1109e209b409850956092808f908cb089d086e0840081207e307b507860757072906fb06cd069f06710643062d061705e70583051f04bb0457042803f903ca039b036c033d030e02e102b402860258022a01fc01cd019f01720144011600e700b9008b005d002e0000) else (0x1b205902b8156c815c0aa049c205902b8156ae155ab8536ae129ab03580bc05802b814808c016ab03580ec05e02c015c0a4016ab03580ec05802b814808c016ab03580ec05e02c015c08c016ee05f02b811fb815c0a6047ee05f02b814ef815c0a6047ee05f02c815eaa14daa84beaa129aa8466a80d403a01700b00550290112a80d403a01700b00550290052a80d403a01700b005502200534c0b6057029db02b81540a74f0a6d3c2534e06701b80bc050027812808d4e06701780a004f025011801d4e06701b80a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801dbc0be04f007ef027811c01f7c09e047007ef02f813c08f7c09e04b023d342934d0a0d3426f4d09ad3425f4d096d342534d08cd3019805c028013409404400653019806c02e014009a04a00653019806c02e014009a0440066d02e813401bb409a045006dd026811401bb40ba04d022ed026812c01b7409a04b006cd025811401bb409a04b022dd026812c08bac09e04d025db027813409749094f483240d2049a401a00b00500248118088008a403200b00500248118088008a403200d00500248118088008a403200d0058028012408c008,0xdd50da60d780d4a0d340d1e0d080ca40c400bdc0b780b4a0b1c0aee0ac00a920a7c0a660a500a3a09d60972090e08df08b1089b0885082107bd075906f5069106630635060705d905ab0595057f05690553053d0527051104fb0497043303cf03a103730345031702e902bb028d025f0231020301d501bf0190012c00c800640000))) else (if page < 6 then (if page < 5 then (0x1c40d2067014f1034819c093610abd842ab610a7d8429b610a4d842836109ad8425b61094d842336004001840bc05c02c01400416007001840bc05c02c01400416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041c206102c8087840c205d010f081840be02181030817c043840be05d010e102f81740b30207f030817f7c0be057027ff02f815c09ffc0be05b027ef817c0b6057be05b02b813f7c0c205f027e102f813c03ffc0c205f027e102f815c03f840be057027e102f816c09f840be05b02bee81f40ba055dd02e815409bf40ba055026ee81840ba04dc205d0268077e81840ba04ddd03081740abf40c205d02ae102e815409bf40ba05b026ee81740b6055fa05d02d8156e816c0aa04dc205d02d8137640b204900cf902c8124033b206102c8067640c2059024e102c8124033e40c2059024ec81640aa049b20550248067081640aa049d902c815c093640ae04900cec81840b2057c205902b8067081640ae049,0xbb10b830b550b3f0b290b130afd0ae70ad10abb0aa50a8f0a790a1509b1094d08e908850856082707f807c9079b076d073e070f06e106b306840656062705f905cb059d056f0541051304e404b504870458042a03fc03cd039f03710343031402e602b8028a025b022d01fe01cf01a101730144011600e800b9008b005c002e0000) else (0x17807c02000f207603a01a00b17807c02000f207603a01600717807c01e40ec07403401600717807c02000f20740340160071f208103c80e7e40f207501cc081e40ee069f703b815c06fdc0ce05701bff03b815c06fdc0e605701bf903b815c06fea07502a80d7a81940aa035fa07502a80d7d40f207502af903a815406bf40f207501afd03c81d40abd40e605501afd03a81cc06b710b0dc42ab710a6dc4293710a0dc425b71094dc42337007801c40dc06c03401400617007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e207103480c7c4102071034c081c40de069ef037813c05fde07103780bfbc0e206f027f1037813c05ffc0e206f027f1037819c05fda07d03680b7b40fa06d026fd036813405bda0710368137881b409a02ded03e81c40dbf40e206d016fd03881b409bf40da06b016da01d007803801a40cc0640147481e40d2049f206902480a7a40e2069014f10348124053d207903881a7c81c40d2029f20710348127c81a40ca029f20690328127881a40ca049f206903380a7c81a40ce049,0xcb90c550bf10b8d0b290afa0acb0a9c0a6d0a3f0a1109e309b509860958092a08fb08cd089f08710843081507ff07e907d307bd07a70791077b07650701069d063905d505a605770548051904ea04bb048d045f0431040203d303a503760348031902eb02bd028f022b01fc01ce019f01710142011400e600b8008a005c002e0000)) else (if page < 7 then (0xb905a826412baa09504280575416a095042ea826412a015b504c825402baa0b504c82566412a08500aea826412a085b504c825410baa09d04c8256d413a09904ace826412a085c0040010207e03e01e00e00408082040c20418082040e20618103881840830104081e40c3020790388106040f2071030c0410207d020c081f40c20418082040fa0718103e81c40830207d0388186040fa079020c081f40f20618103e81e40e30104081fc0c30207f0308106040fe071020c081fc0e20618103f81f40c30207f03e81c6fe14d8103f81dc0df7d0bcdf42e37d0b0df429b7d0a0df426b7d096df42537d08cdf01f808003e81e80e806c01e5f01f808003e81e80e805c01e5f01f808003e81e80d805c01e5f01f808003e81d00d805c01e7d81f40f603bfa07b03980eef2171bc8586f2157bc8556f214dbc8526f2141bc84def2135bc84bef212dbc84a6f2119bc02000f207603a01a00b0038,0xac40a950a660a370a0809d909aa097b094c091d08ee08bf0890082c07fc07cc079d076d073e070f06df06b006800651062205f305c4059505650536050704d804a9047a04640435041f040903f303dd03c703b1039b0385036f030b02a7024301df01b00182016c01560140012a011400fe00e800d200bc00a60090007a00640000) else (0x1de0af055829ebc1560a7047df82bc1560a7ec05e02c015a0aa0520232f01600ad055029011802cec05802b41540a404600b3b01780b005682a811802cec05e02c015a0a404600b3b415a0ab052de82b41560a5e805c02c01520a60520222e01600a90530290110028e805802a414c0a404400a3a01700a90530290110028e805c02c01520a604400a3a01700b00548290110028e90548294053720a905280a7a41720a9052dc82c41520a5e9054829c053720a905380a7a41720a9053dc82a414e0a5b905b82a414fce0af053821ea414e087013db82a414e027e705b82a414f6e0a9053821ebc1520a7013f382bc1520a7af054829c10f6e0af054829ee416a0a9052da829410a025b5056829404b6a0ad0528216a414a085012f282a414a085b5054829404b6a0a90528216b41520a5012d682a414a085b505682a414bb00b8050026412c0940445c028013209604a0220031b00a004c825812808800c6c02e014009904a0220031b20b904c8256e413209700cdc826412e095b905b826412fae0b704f825f5c13209700bdb826412e017d705b826412f32097043805f5c132097043db826412e0879f04c825c02fae09f04c825edc13e09904bcf826412e087,0xe090dda0dab0d7c0d260cd00c7a0c240bce0b9f0b700b1a0ac40a6e0a1809c2096c093d090e08df08b008810852082307f407c5079607670738070906da06ab067c064d061e05ef05c0059105620533050404d504a604770448041903c3036d031702c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x7283541920c5cd064831408b9a0c906282175419a0c9062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700a00204001820be05e02c014004080030417c0b805802800810006082f01700b00500102020c105c8107f817e0ba05b02b813c03eff05f82bc07ffe0c105f82bffc1820bf05be082fc16e0afc105f82ec16f0107e830417b7a0b505680f7f41820bd01efe830417a09dc105e82b407bfa0c105e82b70417a0b501efe830417a0b5c105e82d413b820bd05a82b7e41720a901cdc82a4132039f905c82a4133820b904c80e7e41820b904cfc83041720a9c105c82a4133720b504c80e7e41720b504cfc82e416a0a9b905a82a4133820b905a8267041720b5054fc82e416e099b905b82a4073f20b905b82a6e416e0a904ce082e416e099c105c82dc1537c0b805b82c814c09601b7b02e016e0b2053025806dee0b7053825fdc17e0b704bdf82dc14e097bf05b82cc12f780b805a82c814809401a7a02f01700b50590250069e80bc05c02d414809401a7a82d414a095bd05a82cc12b7c0b005782a814c08e0177702c015e0aa053023805ddc0be05802bc15408e0177702f81600af053023805dde0af053823efc15e0a7047df82bc15608f,0xe370e080dd90daa0d7b0d240cce0c770c200bc90b720b420aec0abd0a8e0a5f0a300a0109d109a209730944091508e608b708880859082a07fb07cc079d076e073f071006e106b206830654062505f605c705980569053a050b04dc04ad0457040103d203a30374034502ef02990243021401e5018f013900e3008d005e002f0000) else (0x6c8354132059d906a8324133f20d906a8327841b20d504cf083641aa0c9d906b82640b3b20d70648267841b20d704cf083641ae0c9d906b8354133b20d706a8327d81b00d7069031812c056f606f03601ae0c604b015bdc1ae0c704bfb837c1ae097df06b831c12fee0df06b831f7c1ae0d304bfa03701b00d506903100a9e80dc06c035418809402a6a831412a055dd06a831412baa0d30628257741aa0d304af7034019e0ca063023809ddc0de068033c18c08e02777837c19e08fef067831c11fde0df067831fbc19e0cb047ee034019a0ca0620230099d80d0066832818808c0267603701a00cd0620230099da0dd0668137b419a0c5046f6837419a0c5db067832c097d60cf066832f601a00c90630310110048e8068032418c0c40440123a01b00d00648318110048e806c03401920c40440123641a20c9024f483641a20c9e90648314093d20d90648317641a20c9062f4832418e049e906c832418fa20c90638127641a20c9063eb831c10e047cf063821c08fae0cf063811f2418e087023eb832418e047d7064831c10fce0d7064831f3c1920c7023e7832418e087d7067832418f920c50428117541920c5022ea832418a085,0xdbb0d8c0d5d0d2e0cff0cd00ca10c720c430c140be50bb60b600b0a0adb0aac0a7d0a4e0a1f09c909730944091508e608b70861080b07dc07ad077e074f06f906a3064d061e05ef05c005910562050c04b60460040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0x1fe0ef07582bfc41de0af037f883bc19e06fff07883bc0dffe0f107782bffc1e20ef073f883bc1d60aff107783ac19fda0cd05681b7f41da0ad036fe83b419a06dfd076833415bfa0ed07282b7c41da0ad036f883b419a06df1076833415bfa0f107681b7f41e20ed056fe83c41da0cdf1076839415bfa0f10768397a41920a9034fc83a41920a9f10748324153f20f107482a7e41e20e9064f483941920a9f90748394193d20e706482a7e41d20e7064f883a41ce0c98003841bc0dc06c0340141c20de06e03601a00a00304001c20dc06c0340140060fe06f83681ac0ce04f017bfc1be0d704fff837c1ae0cfff070837c0bfc20df067817f841be0cf04ff0837c1ae05fe106f835c13ffe0e106f835ffc1c20df06df0837c1b60d78083f41c20ddfc06e83681a80cc04e0173f41ba0cd04efe83741aa09de106e83340bbc20dd0668277841ba0d502ef083741aa09dfd07083741abc20dd06a8337f41c20dd06df083741b60cde106e836c1abf00e006c83581a80c802c6c8324132059f906c8324133c20d904c8167841b20c904cfc83841b20c9,0xcad0c7e0c4f0c200bf10bc20b930b640b350b060ad70aa80a790a4a0a1b09ec09bd098e095f0930090108d208a308740845081607e707b80789075a072b06fc06a5064f05f805a205730544051504e604b704880459042a03fb03cc039c0346031702e802b9028a025b022c01fd01ce019f0170014100eb00bc008d005e002f0000) else (0x6482a412e049014805f84192095030812402b920c104a8124082015c9054825409202900ac041fc0fc07c03c01c00808083f81f80f807803001010107f03f01e00e00600202020e10608206020f10608206020f10708306020f90608206020f90708206020f90708306020f90788306020f90788386020fd0708306020fd0788306020fd07c8206020fd07c8306020fd07c8386020ff0608206020ff0708306020ff0788206020ff07e8306020ff07e8386000ff07d03b81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fa020ff077837e000fd07a03b01b80bc03e7e83d41da07d8003e41ec0f407403601710007c83d81e80e806c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c4041f20e905cc041f20f5074ff03dc1e40e606b02d80edfe0f706b81dffc1ee0d705bff83dc1ce0d7ff07b83cc1aff20f706b82dfe41ee0e705bfe03e01ea0f207202d00e9fa0f506a82d7f41ea0e506afc83d416a075fd07c83d40ebfa0f907a8357d41e60d505afc83d41e60d5f107703b01d00d005801c2000f107703b01a00b00384001e20ee07403401600708003c41d80e806802c00e10107883b41a30107883b41d30107883bc163fe0ef06781bffc1de0cf057ff83bc1ce0af,0xf330eea0ea10e580e0f0db80d610d0a0cda0caa0c7a0c4a0c1a0bea0bba0b8a0b5a0b2a0afa0aca0a9a0a6a0a3a0a0a09da09aa095308fc08a60876081f07f00799074206eb0695063e05e705b705870531050204d304a404750446041703c1039203630334030502d602a70278022201cb0174011d00ed00bd008d005e002f0000))) else (if page < 14 then (if page < 13 then (0x3e01500780146002a0080028ae05400b8051fc0a303f7f01f8047f00a303c7c01e0047fc09803f0063e013007800c7f024c0fdfc07e009fc024c0f1f0078009ff01f8017f0078005fe83e419207d03c8127e41da0c903c81b4093fa0e106481f40c2049f907083240f2061024fb83841920770308127d41c20c903a8184093f20d506481e40aa049e106a83240c2055024c0419a0c90408134093fa0cd06481f409a049f106683240e204d024f083341920610268127e41920c103c8124083ee0c906081dc092041f506483040ea049020ef832418205f0248107741920c102e81240839a0c90608134092041f906482d40f204901afc832416607902480cfe41920ad03c812405bc20cb055818409602bf906a82a40f2055014c041920a90408124053fa0c905481f4092029f906482a40f2049014fb832415207702480a7c41920a90388124053da0c905481b4092029e106482a40c2049014e6832415204d02480a7241820a90248104053920ad054812405a029f906482940f2049012fc83241320790248067d419209903a8124033c20c904c8184092019dd06482640ba04900ce6832413204d02480672417a09902480f4033920b504c812406a019c9059826409203300cf882a413207101480672415209902480a4033920a704c812404e019c9052826409202500cfc832412e079024805f84192097030812402f920c104b8124082017,0x103a100b0fdc0fad0f8b0f690f470f250ef60ec70ea50e830e610e3f0e1d0dfb0db20d690d200cd70c8e0c450bfc0bb30b690b200ad70a8e0a4509fc09b3096a092108d8088f084607fd07b4076b072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x7c01e0078d006cd01680366807401b3401a005b401a005e803400b24012005a401200592009003e40120078e027003c700b801e700b801e3803c00f3803c00f7007801e3802400f7004801e2809400b1402a0059402a0058a00d002ca00d002d401a00587003c28016180163002cc00b6005e005e046efbf45e7fe07e01f80f9fc0f803f01e3f01f007c03c7f03c00fc070f807801e00e1fc0e003f0183e01c00780307f03580fc056f806b01e00adfc0d403f0153e01a807802a7f03380fc04ef806701e009dfc0cc03f0133e01980780267f03200fc048f806401e0091fc07e021fc01e0087fc0c003f0103e01800780207f02d80fc036f805b01e006dfc0b403f00d3e016807801a7f02b80fc02ef805701e005dfc0ac03f00b3e01580780167f02a00fc028,0x9370918090308e208c108a0088008610840082007ff07e007bf079e077e075d073d071e06fd06de06bd069c067c065b063b061c060705f205de05cb05b905a80598058005680539050a04db04ac047d044e041f03f003c1039203630334030502d602a7027802490227020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 15 then (0x1a40ca045f3039fb02d814ed814c097ec0be05bbe05b025df02d814ee816c097c40a2049c2051024fb01d80afd80ec067d80cc057ec07e03bfc07602bfc076033f407602bf4076033fc07a03be2041018f101880a6080c4053c406202d82031016e202d014f101880be080c405f880bc053880bc05b84082021c202100cc101080670808403b0404201d8403a019c202100fc1010807e100f8066e80f403b7403a00df403a00df404201d8403a015db02ddd80ee7c03fa2051a1010d1010e2021c4013080271006c200dc401f0803fc013e00d8f007cf017803e7807c01f7807c01f3c01e007bc01e007,0x74d072c071706f606d506b40693067206510630060f05ee05cd05ad058c056c054c052c050c04ec04cb04aa0489046804470427040603e503c503a50384036303420321030002e002bf029e027e025d023c021c01fc01dc01c701b2019d01880173015f014c013901260113010000ed00da00c900b800a300820061004100200000) else (if page < 16 then (0x3c41820b1f105882a7041620a9f105882b7041620adb105682a7c41620afc105882bec415e0a9b105782b7841820a1e1050826704142099e105082778414209fdf04f823efc13e08fdf04f825e7c12e08fdd05e82777413a08ddd04e82567412a08ddb04fdd827f6c13b3e09dd0058028011c08c0446882c744143620a1d1044e88236c411ba208fb1047d0823e3c11b9e0af047e7827c11f5e09f047e7823c10f5e08f043e682b411b9a08d042d6823410b8e0a7043e3825c10f4e097043e3823c10f2e08f043e2829410b8a095042d2825410b8a08d042d2823410b2a08d042c38217d81cc067dc0e6053de06b025fb03681af4819c04fbc0d2067,0x7de07bc079a077807560734071206f006ce06ac068a066806460624060205e005be059c057a05580536051404f204d004bb04a60491047c0433041e040903f403df03ca03b503a0038b03760361033f031d02fb02d902b7029502730251022f020d01eb01c901a7018501630141011f00fd00db00c600a500840063004200210000) else (0xd006682b41520a00470223a01700b505682a4110028fe06f034018c08e03881bc05ffe0c105e02e01600a00207403541a00c90630220091fa0e106082e016a0b00207e83c41da0b40528288108024fd07083601a00c10300177f41e20ec074034016008103c8187a01b00d50668324110048ff07703041600af053023805dc20dc06c034014008103c81c7f41e20c105e02e0140040f105c02a414c08803480a3e41e20b805482981100289402a00d003801a80c00520059602b00d803c01a80c005a0290066e03601aa0d206202d40a9b00b7050026412808800c6c035c16e0a90500264031b00b7054828013209600c5c01e008003f81c40d004f0185c01e008003e81c40d004d0184001e20ec06802c00f2069014fe83e41780b805a82c8148034bc03e010007d03c81a00b0035014ec035c1a00c90620220090047fb079834fdc1e60b3f7079834fdc1ea0f3eb06582afbc1d60abef075832fb41d60cbfb07683af9c18e0a7f7073831fbc1ce0a7ef073831f9418a0a5f50728317b41ca0a5ed0728317d41da0e5e90728317cc1cbce0e5fb06d834f7c1b60cbdf06d834f7c1ba0dbf10708347c41a20c9e10688327c41a20cde106883374419a0c9f1068833f841a20cfd106783274419e0cdbf05d82aefc1760b3,0xeb80e620e0c0da90d530cfd0ca70c440bee0b7e0b280ac50a620a0c09b6096008fc088b083507df0789073306cf066b060705a4053304d004ae048c046a04480426040403e203c0039e037c035a0338031602f402d202b0028e026c024a0235022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000)))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then (0x10007c83a01ba0d806a82e012a078b803c010007103601a00a0041ff06782f81600af05300bbe41e20d8068032418c0c404ccb815c07f03880dc05e0260074601c20a102c00e00320160045e01f007d03c81d80d005801c4b815c07102780f805e026ff07e836c1ae0d506550018008002080e006e0300178082e20a803400e00600290120023a01b00c906303100910007083781b80d80307883841bc0d80608183741aa06102ee8030415e09f0460222900c803401600aa04d0248023f01c00dd06d035013807d02acb821c032017c9462105d00eba01600a9052022005e027003fc83c41d80e80708340160070ec05d82c015a0a404600b2000fd07d03b01b80b503e46013006102b80e006e0190044d016807d03c80f006a0290120052f00f804001e40d005802a80d40537007802000e206b03401400617007801fc0e206c0340140061f80f007203301780b0056829011806c0166c03541700a004c822010a0189602b00d803c01680a804940060020008203e01e00e3f41c20d806a83401820608c02600c205501c00d4032008e806082a414c0a404cea82e014009904b02200314e06701c40bc050027811805f7007801f40e206e034014009a030f805402000fa07903401600aa03801800a404c008f805402000f2074034016007003001480980116007002000c2058028013408a020006ca41f007903b01d00d005801c4600c205701b80a40320148003841bc0d00648280132060be03f010007d03c81b00c205501e6b832416e0a905002640316007002000fa06102c01340417c07e02000fa07402e013408202db0038010006102f01700b12c05601b006a03001680a8019fa0f406c035419a0c904a0152000f906082f81600990204001820bb05c02c0140040b003800c205e02d81600a004d0104a40a00300100038018008b404c01d00b003c01c00d404802000c8050011680a803a01a007803801a80c005a02900a0022d015007403400f007003501800a40480140047f83601ae0d206302580ad0007c83a01aa0c905c02d40f14c06601f40e205c028013408800cf806a02000f207603a01a00b805802a8110029a80b404e0254108014,0x18cd185c17f817a2173f16db1677161315bc15731502149e1455140b13c21393134a12e612831254122211bf115c110610af104b0fda0f690f050ea10e170db40d5d0d060cb00c4c0c030bad0b490ad80a34099d091f08bb08640800078f073906d50664060d05a9054604ef0498042703d0033902a2020b01b5015100e000490000) else (0x97821808c02600b003801000794821808c02600b0038010007b0821808c02600b0038010007a7821808c02600b00380100079b821808c02600b0038010007a6821808c02600b0038010007bc821808c02600b0038010007aa821808c02600b00380100078c821808c02600b0038010007be821808c02600b0038010007a0821808c02600b0038010007ab821008802400a0030010005b8821008802400a0030010005a4821008802400a00300100059a821008802400a003001000596821008802400a003001000594821008802400a0030010005b0821008802400a0030010005a7821008802400a0030010005a6821008802400a0030010005bc821008802400a0030010005aa821008802400a00300100058c821008802400a0030010005a0821008802400a0030010005b24569049004bb51d041e4072e8471707503980d4066e80717073019b8b1bb41c8064ba05a5051027804401ebcc5bd051008ac915f4130018ed60fe03f76a3a1eee363eec362ec634fec434ee9e33be9c33ae4a311e222fde202fcdf82e8da42bef6b07c01e3b01820b505802b415208c0165f01f808003e81d00c204d01e00b6800c004001fc0820380178083f41e20bc05802b415408c01653819c06e02f014009e049007001fc41920b805482980512c05601b009a04101a80c005a024a0030010004101c00d405a020e405a02a014a0a204200d4053700b704f826412808800c7b030416e0af054825806d7807c02000fa079034016006a0199402a00e204901c00a4049d00b805b82bc1520880144a015006801c00d405a0290047f83f41e20e805802bc15a0708003c41d80e806802b40e1b80c1056828013a094,0x134c12e81284122011bc115810f41090102c0fc80f640f000e9c0e380dd40d700d0c0ca80c440be00b7c0b180ab40a5009ec09ba0988093c090a08d8088c085a0828080307eb07d307bb07a3078b0773075b0743072b071306fb06e306be065b05ea0586052304b2046903f80394033102db0285021401bd0167010300a000490000)) else (if page < 20 then (0x5f01f808003e81e40d805c01a80b7b81c20d7067832411c04ed506482d415a088042dc01e008003e81c40d0050016de01f007d03c81c40d005501c0066f00f803e81e40ec07103401600abf00b905a01e0072029bf03f81e00e606703041600af053023810007f03b01c40dc05e0177f03c01cc0ce05f02c015e0a604701fc0e202ee106a830416a09d0465e01f008003c81d00d005701c7f03601820b5050022010a07e00c5e01f008003c81d80d005801acb81f00ae03c01c409e03e0136c832418a0b805802a41100850147c03300f002d006fe03e01c80d405e02e016a0a404a01d00695406a01f40e805b02c015c0aa014a6037419807d036014009a044016df01f80dd04001f40e807102680f3601820b5050026411008500c4a015006801c00dc060029003ef02f814009f04b023af00f804001f40f206802a80e00332805401a006002d014809800b71043011805e02900b001f5c1920b8050026411008700c6b831814c09f044021c00dfa0c105f02e01600a00204001820bc05b82c0140040d806b830416e09904400632418c0af054825810f820b705802bc1520a404400a35c1920c105b8264110018c105a82b41520a604400a3541920b50520230110085fc07803b41c80dc06803341880ac04601b0099dc0c105d82c015e0ad04700baf00f804001e40d005802a810406b40060020008203c01b80c00414c07e83841ba06c028013408800cab03580e605802b815408c03700b4001c20dc0648280132060a603300d805c028013408802d8c02600b005702080dc03200897042006002f4e084014009e6412e08400bc0418208103cf883a40d38103901a80cc064021008ad207203501980c80420115140e406a03301900840228a81c80d4066032010804545046013005801c00680280094d04f017807c02000f805801d6102800c004000e00600229a050018008001c00c0044640a00300100038018008ab821808c02600b0038010007b8821808c02600b0038010007a4821808c02600b00380100079a821808c02600b003801000796821808c02600b0038010007,0x17ef177e172816df167b160a15991550147713e01397133312c3125f11fb118b114f10c510540fe30f720f0f0eab0e620df10d8d0d360cd30c7d0c270bd00b7a0b310ace0a780a2209cc093508d2086107fd078c071b06c4066005fc05cd059e056f053f051d04c6046f041803c1035d02f902a2024b01f40190012c00c800640000) else (0x4001fe0c105e02bc140040c105f02dc16a0ad05001029c108037013dc01e007d03881b80d0021fd070836c1b00d70608182000ff06082dc1520a00207c83841bc0d00608280132060b803c0100071036017c0a004f02380c3981be0c704b823c10a046e806082e01520a404400a3c41920b80548290110028f907883601920c404401235016807d03c81d6900c803401600a004900a8016900c803401600ae050024801fb01b60d0066831011804c9402a00d003501800a404c008fd07083341880ad0264001f20e106e0340132060b803c010007f03881b009e030d0058029c14008c043c001c20d806a83341400608003c41dc0ec07401c3c015808003e81c40d005002080b404800cb805802a414c08803881a4073d20a903881a6980fd07083740f807102a813409202d8c02600ae0350148080032005cf06482c015e0a004602225c0ae03700f806002f014801e5208602b811805e02900c801e000c105b82d415a0a00205501a807d02e01600aa04401a8052580bd05281f409a0300168093041780b805802bc15a0a705202801180400166b832416e0af044021ef01680b005682a81500a204a823006a02c014cb015807102680f006002d0127e03741b40d406602700aa04d8003741b40c105c02dc1600a00428103e01e008003c81d00e206c034015c0a00380186a83241620a404c8216500a803400d405a02900cfe83d01820b805a829013208501a6c02dc1520a004c821c031aa0c90520264118088042d3019807102e014009a044016fa03701b00d506482d410a0549602b00fa06c01800b404801dfe06c030414008804281f80680188c01600ae03801b80800320140047f02b80fc071037813f541920ad05482501100859402b414a08503400e00600290045501a807402e01600aa04d00c8017401920b0056828011c085a703380fe05e028013c08c02f8003f41c20db06c035c0c17007801fc0e2068028013405ba00cd06482c014008e042fe03e010207f038cb815c07f01800bc05402600753819c07f028013c09404600776030416a0b0056829011802c,0x17db1784172e16ff16a8165215fb1598151a14c4146e141813c21386132212be1268120411bb1164110010b7106010160f8c0f290efa0e7c0e180dc20d5e0cfa0ca30c320bce0b370aee0a5709f309900912087b083207db076b071506bf065b05f80594052404b3046a041403a3033202dc0278022101bd0167012b00c700630000))) else (if page < 23 then (if page < 22 then (0x1f80cc04001f40e806c02e014009a04401e0033f01f00f007083701b00d00600280100060d805c028013208801a805400bfe0f306f035c1aa0c9063015b8b1bb41fa0ed0568193fc1bc0af050027c12c08e8003e41e80f306b82e0132078f607983781ae0d506483180ad4806401a00b005002681240100059804201600880380120080032014006002000bfe0b005782a814c08e01750018008002080ec07003701afc83d01e20e106c0324170078b7857d04f02700c2021c505a02b014a0a201270835c132094044021c031d00d8068032418c088022f402dc1600a905202200517807c03d41000790340160082035ec05e02d41600ad04280b3c419e0be057829805dfa0f10770324152070b2457d06c02e01400960440063441880a404a021710148094046022010bac0b604b824811e0169802c0140070030010006402800e0060023e41b00c90630310152048de06d833c19a0c6047013ac00e003f81f40c205c02c015c0a1fa0f906082e016a0b00500103e41c20b804c822010805701b805eac0d603b01600ae04f02300dc03fd08e2e0f3035019bc010007103601a00a003801800a404c0240047f03dc1e40d6053825c0ed4003e818408203e01e00e00616007002000c205802b813c041ba0d405a025412408400a50018007f038810407003701800835017a0a504a8248029fe0fd070835c1aa0a00305c02c01520a404401e40d20498003c41d60d005801e40d2029c505a02a014a0a201a80a7d81820b805b82bc12c08701b6b835414009904a022010e018ff07883a01820b005782b40e00400177e83c41820b0056829011802cff07e830417c0b00568280081d00d8064831009e048023801fcc1b80d806a8310128054d505682a41320880428117fc1e20c105c02bc140040fd07883041700ad0500102f00f803e81e40d006102c00d4033ae0b70578298110087023e202b41520940440216d010807402200f00700350120050018008002ff83c41d80e806082c015e0708c02600f205801b8080032008003c001fa0f9068830416a0408c82100aa0490120050018008002c001820be05a82c0140040,0x185917c2173816d51672162615d0156c15091498140113ab134712e41298124f11f911a3114d10dc1086103d0ff40f8e0f520f090ec00e360de00d8a0d190cb60c460bd50b960aff0aa90a4509e1098b091a08d1087b081807b4075e06fb0698061b05b8055504f2049c044603f0039a032902d3028a01f30190011f00c800570000) else (0x3f815a0a503f00a404b28054010406e02f01480900110006082f016a0b004c8103f81de0ea073033815c07e9402a00f206801a80c0052005fe064831c10e07e030817fb51c0fb5021c0aa049022810804401200576a0438154092045021008802400a0035201ae0c704381a00a00490220022900c8034016009e049003e8033c1940c604701840be057fe07481f80d3680a803a01a00aa03c01a80c005202400cfe835415a0a004e8217f41b00d50690310128054ff07e83041780b00578280081ae0d505c0280132094044021fe01e007d03c81d80e206802800d405a029b803f41da0cd04001c40d00500185c029414009904b022010a018f907883841aa0cd0500183d01820b505682a4128034f406e035c1aa0c404a0153fc1d60be05802bc15a08e01750018008003e810407c03701afc83841bc0d806803040c14e06701780b6050027813408c00eb0038010006102f0124040019fd07883841b009d0307c83601a00c906302a409146040bc05501f00d404001e40e805c02c015c0aa03800b80533810c06e02f015c0a004f01300640100079401a007003501680a404c0089402a007003501680a404c008b0038010007f030816009e0209602b00fa06c01a80b405200c8003c41d80e806802c00da0698003f41f20e806a8324170078be03f010007d03601840aa03c01af083740fa05df805401f40f2076034016006e02f01480226c0b601d80e006e035017809802df20f106082f8132040de06b82f814009f04c823be41e20c105e02640812803400e005e029012001fd01b60d806a831012805496838010006102f01700b17807c02000f207603a01600537007801fc0e206c030814006002fcf064830415e0a00460222500a801c00dc06002f01480900116007002000fe06102e013c041ba0b404a82100aa0149702b807603701800bc05a0260075f82e014e0a004c825011008400c4001e20e806782c015e070f807803001020610207f03f01f008103f0186020f807802040c3e00c002080c78419a0b0056828011c088,0x175e171516b1165a160415a0154a153214bf143f13ce1377131412e5125b121211bc115910f6106c0ffb0f980f420eec0e960e330dcf0d790d080ca40c5b0c050bf00b3e0ab40a5009ec0988092408c0085c07eb07bc073206c10678062205d90582052c04d50471040003aa033902d5028c021b01ab0154010b00c2008500560000)) else (if page < 24 then (0x2580ac038813407803501800b405200c8003f41f40dc06a82f016a07c8003fc1f40ee06b82f80fdfa0ec068033418809d0267701f80e407003781a80cc06402100b8045ae0d505c028013208700c7f036419209903f015a680b402080ec07003701a80900298c0af0548258110087e405a02b014a0a204200d400bfa0f207883b41cc0a2ddc57d051016808403a0110078039c80d406603140aa005ff07d83981c80db0517f03e01e00c103401800a00480206ee2c98288084022fe073035819c0c704301fb3b19340859d0c96042f207503981c80a2e606b033818e0860237303381900c7043011a500a803400e005e029003d602a00d806801e00e005a02901200300114c07f03300fc07d02e014008802d0064a015e0a704380e006e0300148090011d00d5068032413208804281229007902c014009204602200a4011e20ee074034016007d03680b6f80fc04001f40f407402e00b7b01aa0d0066832811804c9602b00fa03001680a804800cff07e830416e0b505802829c0ce030816c0a004f026811801dfe0e106082dc152040fd07083041700ad0207e83c41820b505482800812805401a0082037014801ff41f20f10740334160070e106a82d415209900c70835c16e0a904c8062900c802c014009e049022001e000f9074036017007d03a81a40abc20c905c026412c018b8838010006102f01700b1820bc05c02dc15e0a00207e83841b00cd0608182c00e003f81c40c205802b8083e01e20e006c83581a80d102c4001fe0c105c02bc1400408003841aa0cd04c8183e01c005902480670417a07d01eff83c41820b505802bc140040d405a82a414a08403a01700b00550220050018008002ea02100e805c02c015408802400a0030010005b003800f206102e01600a0041bc03e010007903401600aa03701aff026412a07e00a8017c41a00cd056828011c088fe047821c0fc071037ff02d414a07e01680975c14c099047022010e0470034001c20d70678324140060,0x16b2163415d0157915231499144313fa1389134012dd1294122111d8118f111f10e0108a1065104010040fbb0f720f1b0e910e130d950d320cc10c5e0bfa0ba40b400aea0a790a3009e70991093a08e4089b085207ee077d073406dd0687063e05da0577052004d6049a046b0408035702c0025c01eb01a2014c010300ba00570000) else (if page < 25 then (0xfd07083541920c10307e83b01820b0056829010a02ce106a82e013208500c5201aa0ad054826410a06802c01400920089702b80dc04101b80bc00fe40ea07302a414a0a2042dc01fe0f007782000e206802800c2000e106483041700b004c82481100600207f037c1b40d606702780ae04f9403f815c07e03400e0052024003c001fe0e106e035c1aa060ddc57d051016808403701a80cc04401e00e4d016803f01e00ec0700350120053fc1ae0a004f821c07ffc08403f0013b01780ad0548214059bb8afa0a2030817c09e04201d00880392e057010407603001780b404c00ee805a82c015209904280a2900ce06402a010a06802c0124051aa0c40520264118085fe076037019208503f0133f81fa0f106e032410a07e0264b40d003801a80b40520260045c01e008003881a00a004d02280c001b820b605802b815209e04c8214050018003ff83b816e0af054823805d5406a026412a08503a01700b00550225c02b41520a60440214051600aa03801a808003b81d00c205c02c015c0aa014d506482dc14009904280635c1aa0a004c825810a018d706a828013e0990428062b8158071018dc02d81600ae054828013c09904280a0030007fd06d834019e0cd0620230099fa0d505e028013a085bf05c02d814009904a022010a03700c001ee01600a905302801320960440214050018b805b02c015c0a9052022010a02f014001f5c1700a004c82501100188003fc1fa0f6077037818209c04281fa580ac036013407803501680a7f41e20d50668214099e20cd060826411c085fd078830416a0990207f83f41820b70548280081d80dc06a83341920ad0265c410804d0248090028008002eee2be82880b404202080fc0740370110073a01aa0b7054826410e02800c7e83d41d40e606a828ae00f004001c40d005002780be580ac038813407803501680a7541820b704c821c031e00a804001c40d005002680e006a02d01480235c1920a004c825010e0188003fc1820b70580264081f00d806002d01500a004c825011003800c4a410805502480d404800c0040017f419a0c105802b414802c8003fc1fa0ec06a82f014009e04c823010e07cef07602fc1780b005782b411802c94833010206c030814009a0440180038018008,0x19bc1973191018c7183c17e5178f171e1693163015bf156814db146a142113f213a9132912b8126211f111a8115210ef108b100d0f830f2d0eaf0e590db40d5e0d080cb20c830bec0b890b400ab60a2c09a2094c08ce086a082107d8078f073906e3067f05f2058f054604e2047e0435039e034802f1026701f601a0010800980000) else (0xc005b020008203b01c00dc06a02600b7402a414808802000dc050027003de01f008003c81d00be05802b814c0719e0c905782b4140088042f402dc15a0a904402140516007002000c205b02c015c0aa050d605b027812e085003eee2be82880c205f027813408403a0110036ac0d6030816c0b005702a811802dfa0f407083541920990428153a01b00d006482dc1400990428120031bb8afa0a202d010808203f01e80e806e0350116803041700b60580294132088042806000fd00d00648310110057024011c00fb00d606803381920c40440218090046bc03e010007903a016007e03801b80cfa01820a90520264110028a703380dc06102b814009e007e8068032418c088042812008b9c0ae04f023c10bfa0f106d83341920850266b03401820b805b02c014a099042806000ffe0ee06082bc11c037014809eac0d603b01840b605802b815402dac0b604f025c10a057f805402000f2068030815c07003701800a400f4d06a01d00b805802a8110029b00d406803301920c60440210091c80d406603141092e05701c409e04101b80bc04dbb8afa0db051010807402200f0072f00f803e81e40d005802080d4053d00d506803241700a004c821c090018d405a027012a08401acb015807d02680d406002d0127402c015209904b82541100870145c02c01520a604400d404a005ddc57d051017c0ba04201f80e804401cb803c0100071035814009e030016e7832416e0a904c822010fd00b705802a413208804380a2e00f004001c40d605002781340614c06601b00c205b028013c09a00ce806c0354192097043812008b7c0b0057829811c071037813f501980c805a02100dc06a033011007803801200553819c07103681a40bc05d028013c09a00ee806a833c1920880438122680fd06082f40e803801a8090029980ac00680175c1a00c9062026410e048e406601d00d806803281700aa0500268090019d00d50668324132048e806b834019209904381235010807402e01600aa04d0148090028005fd07c01f80f205802480d4031fc08d04281f8059d00e605802b81520a40440214050007a603300d805c0280134092005ddc57d051013c09a04b02100e804401e00e4001fe0fd07883ac1d0070fe070837c0fc049023801ff81820b904c81f806d2807f02a00fc06801c00dc060007,0x1a801a031993191518bf186917f817af172216b1164e15d1153714ad143d13c0134212ec1288122511e91193110910a610350fec0f550ef10e810e450de10d6e0cfd0c800c370bd30b630b000a800a0f09b9095608e50874081107ae070b0680062a05b9058a0534049d045403fe0374031102d5025801f40167011000ba00710000))))) else (if page < 30 then (if page < 28 then (if page < 27 then (0xfe06b01e40ee037b803c0100071034013405bf00a804001e40ec06802c00e006002901200237715f414405a0210104074022010ff0300102079030ff833c17c0af054821c05dec0d806b8348192096043815b541a00c906302a011007903480a6f20840268124048014006002000bb00c105b826411008700c6b832414c099047021f341920c1056828011c088e80680304152099044021c1080350140063401700b4058029c140099044021c10803500c7f02fc16c0ae04e80fbf41c20c906082a41320920300102580ac038813408203501800b404929042013409202400a002000b5406a01e40b805502200d40330007083601a00a002f815c09f4e087014809e6c09904b821c0ec03e01c00dc065dc0be05782a414c0870177702f815e0a9053023805db00d006482a414e0a004c821c090018e806302dc152099044021c051d00d505c02c01520a004c822010e02800c6a033018a0a50425f81fc08003f81b80ae04f02080df7715f414407b02d010805602200f00737715f429c0ce05101b80bc050027813408403a011007803800ed7064829812c08e044021f6017e0b805b82c01520a004c822010a02800c6b02fc16c097042815fa01a00c90630310110057023801e000e106c03401820a904c82140c0040aa83580ec05e02c015c08c016e106f83681920b004f826410a018d8068032418808802b811c00fc20df06b0324132094042815c031fc0fd07603041600a404281f8059d00c105f82dc1520990440214050018fe07c02d815008003f01e40d006102b80e0060029003ea83241700a004c82140310007f83e81dc0de05b81fa000da06082f016e0b004e026410bf00a803c81d80e806802c00e006a02d0148023f41e20e807082b40e1d00d806b8340192088034811f541920b704c8214082021a703380e406e03301900bc050027813408c0420110048014004e805c02c01520950440214051fc0fd07882f014808c03f00b2d0150074034010407003501800b40520140047883601920a904402140aa04d022d801c008003081600aa0500268082800ff06002fc1000710308104071800b404001d008203b01c00dc06a024e8070837c1ae0c904c82140900188003f41c20db06c035c1a00a0b805802a414808801b809c00f920c105c02a414808803c81c40d3fc0d506482a412808804281f8059bb0afa0a202100e804401c,0x1b181adc1a8519ee197b193f18e91886181617a5174f170616b01626158f154614d614651401139d1339130a1299124311ed1170110d108310470fd60f560e880e320d9b0d520ce20c640c000b900b2d0abd0a4d09d0091f08c908720801076a072106be0668059c053904d6043f03cf035e02ed02700200019c013900c900590000) else (0x1f80f004001f40e807103401700a0041016fe03b01800b405802b414809c046010406a02cfc06002000fa074036017008203e01e00e3fc1f60e607202ec145f80dd06002d01600ad05202300fa071036810406a02cfd06a830413a0990467403601ae0d006482c015c0a004c8214090018a804301a008c04101b80a402c00e003f802a0100071034014009e03801800bc052007d806802dc1600a004c823811008500c6ee2be82880c205d02d013408403a011007b5c16a0a9050026411008500c7e83841bc0d806b8340132060fe07802040f2041a804201a008803801a80c0052014006002000bf20e106482a41320850240062d815007603400f807003701780a402c008a703380dc05b028013c09a0460077402b41520a60520220051fc0f005401f80f2069a003000fa07902080e005a0208003f41e20cd06482a40e1e20c905a82a41320850147883601ac0ce06482a412a088043021408c028a804201a00aa04d01c00c005a02900a00175c19e0c90620264091fc0f106482d413208503f00a3f41e20b5056829011802cf106482dc1520a404c80a3f41e20e1066832410a04ca401a00b00550278134092008003f403841a00c905c026410a04800c70832417009904a0062c20a803400c00520260120023a01aa0d006482d41400990438120031ae0c905a828013208700c7f0380102079038ea83241820b504c8063601a00c905c02c015208804381e40e2069f005402000e206802780e006e02f0148022000ff06082f01700af0507883a01700a9053029010fe20d00578280118088043d581fc0d603f01d80bc058023005b6016a09904b0220082021fe06f836819c09904b821c0bdb00b5050026412c08800c7403941aa0d00648318133d00d006483181100550228017741980ac046821c019bb8afa160070028810006102c015c0a004201e80e804402000f70035010007d03c81840bc05802a8110029bb8afa0a203d816808403d01100780397807c02000f2068030815c06e029ddc57d05101ec0b4042019808803c01ce8068032418c088034815408a005d506482e016a0a004c825ae016a0a004c825811005500a8016500bc05401f00d005a01e80e807003401800a403c01c002eee2be82880c205d02a810807402200f7702f81760af056823805daa0c905a82a414009900c7e83541700b505682a4128034fe06b02d80f2077,0x1b211a971a001976192d187c1833179c171f1688160b157e151b14b8147c13e5138212f81287123111e81184112d10d710400fb60f6d0f0a0eb40e5e0e080d970d270cde0c7a0bfd0ba70b6b0b220a980a0e09b70961090b089a084407e1078b073506d2068905bb053104b1044003c0035002fa028a01cb014b00f5009f003c0000)) else (if page < 29 then (0x1c80b40560294108024e605b02a014e0860137302d815c0a7043009b1814c096047022010fac0b604f025c10c016cd0648290128085ea06d033819604af206d03581a6052f206d03501a6052f804302100f14e06701780ba050027813408c00e006f403841aa0d00648214091f80f807203701b00d506202d012807d03c81529a0a803400e00600290120023941b00d50648318152048b0038010006102f016c0a004d01046013009704380e004001900a0022000ff07e83b81cc0e406b82f810e07ef306e03601ae0d505a82500a93207902cdc01e007d03c81c40d004d0187f03f01e008103cdf01f808003e81e40b804d01a80b6900c8034014009e049022001e500fe05b02a00fc06801c00c0052007bb05a82c015e0ad05202300594c06601b00b6050026811005a00ccc064031414a0840268017841bc0d806a83341400609a02d00fa07902080d405202400a7383781b00d705382580ad7106002000fa04101f00dc06bfe0f105782a410e04101f80bbf41b60d806b835416a09402a53019805f02e014009e04d022003c0192c054829410a07102680f006002dd50520264118085022f0837c1ba0d706a032414009904382100317007802000fa07103401340536007002000fa06102f0134041bb8afa0a203e817409a04202080e8044021a0030010007d02080ec070037fe05b02b808203ffe077030016c0b0057829813c08e02080dc05de20de068033c18c0af047013a980cc03e816c0a004f0268110019920c6057825810e0278003e41c20d506803141320950307f037c0c205ff107603041720af056829011e08c03800b2a010c068027811807003701800a402c007fc05602000fa07403081340780300168093a41680ac0540294144029c405a82a413208c0440216b015007d034013408203801a80b405200c0045402180d004601c00dc06002900b003800fb00b505482801320880428063e41c20c906082c01320920300103f81780b005202300fc07d0368134059f80f004001f40e8071034015409a03c0185a02a00fa07403400e006a02d0148050011f80cc04001f40e805c0280134088035016fe03c00fa07903881a00b805001a80b6a010c06802300e0060029013005801c007,0x1965191c18d3188a184117f817bc17801744170816d9165b1605156e150a14b4144313d2135412f112cf126b122f11be115a10dc107910080fb20f5c0eeb0e950e310dce0d6b0ced0c7c0c330ba90b450ae10a5409f009b4091d08ba08490800078f076006d6064c05c2056c0516047f03f50392032202a5021b01910107008a0000) else (0xa703bc19c05e028013c08c02f9402a00e20490148098048008b803c01000710370140092029f1070835c19e0c6057813aa00e205702480e005202600b003800f50068027812407003701800a402c0078c82a00d004601c00a404c016004001fc41c20dc06c0340182060fd07d83981c80db0514bc0c2050018006401c00c002f683501980c5046eb030417e0b505802a4132088042815c050018f006001fc0e206802781040700370107f83841820be05c02c00818e0b6054029c10c026a003000fa07102080e005a0208c02600ae05501c0080032008002d602a00d806802080d405a0290060023e41b00b7050026411008700c53019807d02e014009a044016c001e20e806802b40fa06d026c001e20e806802c00fa06d026ff03dc16c07702beee2be82880c205d026810808203d01d00d404401eddc57d05101f40c205d02100e804401ee405a02b01500a5014fc83cc1b00d706a8310128054b805802a414c088016809400b6407203501980c804201d00d8066022e806c035c1a00c9051021c091fe0f105b82c015e0870177e03c41ba0d405d82b414809c04601700599c0ae04f023c10dd40ba05602ac0554a08501a8097f81ee07903bf683300da02ddd06681f40bbd20a903481230417207801cc041c2081020df810407f4e0a4033819005e02e816009e04d024811801c0088003f41e80ec05e02ac13c09c04901f3fc1fa0f107403041780af0380102ac0d603b01840ae04f024805a900c803401840aa04d0248022a80d403e81e40c20550220053fc1fa0f107703a015a07080030416a0ad0548280081f20d505c028013208500c5e02d41640a904c8214069fa0f907883b01920b00387383241700b0054821c051f20f107703841600a903851018806402a013008a004a203100c804c02401140091404a00d003801800a8013541920a404a023010be20ee0740384182070cf064829812c088043f883241520a605200a38419209904b0250031c80b40540294108024,0x16b8165415f0158c153614b9143c13be1368131f12bb127f11e8116b111510cc10680ff70f7a0f170eb30e4f0deb0daf0d080c880c3f0bdc0b790afc0a990a4309b9097d0941091208e308b408850856082707f707d5073006b2064205de057a051604c00469041303bd0367031102bb0264020d01b6016d012400db009200490000))) else (if page < 32 then (if page < 31 then (0x2900c803401840aa04d0248067c41c20c906202a41320880246c035c14009904a022006e017003f883241520a401b809c00f40060020008203b01c00c004170076833415a08003881a00a0041f805402000f206802c015406a0300148090011b80d806a831012807d03c81d7a01820b50548214051f008503c001a000d006082e016009f0460220081f20f107083781400990307e833416a0a004e8216e01600a90530220050025002f4030416e0b0054822010e028a804201a008803801a80c0052019006002000b648afa0d506482e014008500c5801c008003e81840aa0490107881e4082039e106b82e01320880438062e016e0b504e826411008700c5501a807d03c81600aa04d0220053fc1e20e1067831811c04ea403200f207102c01400920440047f02b010807e006d2019005802a813409204600478833c15e0a00460222e016c0a004f026412808804280631016a0ad04a022010bfa0bf05c02dc16a0a404b82500698a0850248117c41c20c905a82a41440990140062900c8063821c0d005802801240114006001f40c204101e00e005a02080030416a0ad04c8102c00e004001840b005502800765011805402600f2068030816006002900c802000b4904c01600a0038018008003200e0040017a018e0b805802a410e028ff078830416e0a90500102c00e003f81c40c20580278083fc1820b805802bc15a0a6052828011c0400176ee2be82880c205f02e813c09a04201d008bfc1e20c105802bc15208e04380bb601700a004c822006e017003c001820b70578264081d20b6054029c10c0268c02600f205501c0080032008002ea02600f205c02c015408803801a8080032008e806c034019208802a811400b4d0230098042016003ea032415008603a01700aa049023011007003701800a402c014007002000f0007883a019a0ad0384a015006801b80d4060029002d3410c04601b80a402c00e004001fa01880ad054826412e08804280a3f01d80c406002c015a0a404e026411008501e00b3500e806802e01600ae0550280134092014004001fe01e007d03c81c40d005702680e006a030a803401100700300148090042014002d581ac07903981600ae055023005a680b403e81e406a02d01480535010807402e01600aa04401680a4028005b803c00fa07903881a00a002d,0x1a7e1a1a19b7194718f1188d181c1785172216d916aa163915e3159a153714d4143d13d71373134412ee128b121a11c41153111710b3106a0ffa0fb10f410f120ea20e310dc00d760d120c6d0be20b8c0b360ad20a3b09ae093e08db0891084807d7074006dd069305a1055704f304820412036e02ca024001c3015200ee00640000) else (0x1b00d505b82a41440a004c824803140060010407603801b80d40600209602b00fa07101e00b4048021fe07803a01920c105b82a414009904281e408002800c7002000c205c02c015c09e026010805800f4806401840aa04d024811801149028010405a01900700300112c05a82a414a07d02680f006002d9703bc1820bf03700c005e02600746013005801c008003200f004001f0417e03f8c02600f205701c0080032008003fe83e41ec0e806c02e00f10007e83e41d00d805a82640f12806402a013006802c014009203801800a4040019004001fe41aa0b50500264110018a482000e206e03601a00a00308c02600b0035010006402c0088003fc1dc0de06b830416e07e8c02600b003701a8080032008003f802a00e206e03601a00a00300148098048008fd07c83841b00d006682800c19808403601700a004d0220090028008002ff83dc1ae0ae053821804d4c06601f40e206102681100194c07e83c41da0e106e814009a0440065c01e008003881b80a004d016d2019005802801340920460040017901680b1054829414408401a8016b010806c02200f006002d01200500100058003841b00cd05001f40ba055a703380dc06102b813c09200ea603300fa061028013408802da403200b00570278124088008f907402d415a0a904400a2900c803401840ae05002481180117007803b40fa07903881a00a0030d404201d00b805702a8110048014006002000bf20c906082641280188003f41e80f106e035c1aa0cc06402f012808403e0150089fa0f907403541820b804c81e3f41e80e106c035418809402a46013007902c01040320140044001c20d806802800fa05d026fc83c41ce0d806b83241700b705481e7f41f20f106482b40e161028013c05e02d01000300114806401a00c2057028012400f7c07e02000fa07402a813407802dbc03e00fa07903881a00b005501bd0018008003e8104076037014d501a807402e015c0aa04400a5c01e00ef04001c40d0050017c6013005801b80800320140045922be83541920c105a8063c015808003e81c40d806802800d405a0240065801c008003081700a004900cec03541700a004c8220030015a003000fa07102080f806e0358003fc1820af05482801320408003e41e20e806c03401700b705802880f00708003e41e20e806c03401700b005782880f0070fd07c83841aa0d004c8183f81820bf05d02d815c09e,0x1b751b051a941a30197f18f51891182d17bc174b16da16b8164715f1158d14ce1478141413b0134c12db124411e111571101109d101f0fbb0f4a0eda0e500dec0d880d240cc00c6a0bf90b880af10aa809e90986092308bf085b07de0795073106cd065c05eb0587052304bf045b0402036b030702a4024001dc014400ac00560000)) else (if page < 33 then (0x56801680a404a00a0035801c007f03081700b00500107c83841920c105482480c0040f1068033c18c0bf05d02d813c09c049023809c03eec06e83681600ad052027812408c0166d030417a0ad04f024bb01c20cf06682e816009c049023011004ce806b83541a00c90510248110048e806c03401920c60620288125b00bf05c02dc1600a905102801320920140063fc1fa0e106b82e815e0990490183bc17e0ad055828805bfa0da05e82b413c092ad014806401a00b0050027813409200afe05102180fc006ea067033019604f026f4035c1aa0d00678324144092042e803041600a204c824811c08cd506682d41520a2042f402e016e0b505802a414409204400a3a01700af05482881240870146702fc15c08f043003ab4032418e04f023802b7715f41b40a204f027012405a01100780380120054001fa0f407603701b40b504f02480f95a018c0b7057826411000a0036c035c1920c4056828812408d0440123a815c0ab05100ec05fd00b805802bc15a0a90510248051ae0d506482bc15a0a90510264125980bd05282340195a02500a803400e005e02d01480840155a023009802c00e006e0350188064015f20e106c03401820a905002480c0040e106f833c17409c0494001fa0e106c035c1aa0c105c02480c00408003841b00d006082e01600a004901800810006d030416e0b505802801240408003681820bc057828013809202056800500180095a009200a004d6801480280135a003200a004e702fc14e08f0437083601a00c105e82e415a09204781836819c0c105f827012408f0437e83681820bd04f024bf41c20dd05d0278125c20df06b830417a0b50496d030417e0af04e024b681820bf05b8270125920a20490226b40210014004ad0086005001abe024802400ae805c02c01520a60520288125b40c105e82d413c092a90510248113fe0da06082fc138092fb06f82fc138092ea05d02b815602aa20490218109b40ba04f02701253405a01d008203b01c00dc06a014,0x16cf1683161f15bc1518149b145213c8135812f5125e11ee11a5115c10dc10a010570fe70f840f3b0ebe0e5b0e120dc60d1f0ca10c3b0bbe0b750b050a950a5909d9095908dc08930808077d070c069b06690637060505d30597051a04b7046e042503cf0386033d030e02dc02aa0278021501cc019d0154011800dc00ad00710000) else (if page < 34 then (0xb805b82d41440a004c82200aa01800a8017e015007d03c81c40b00350148017f41f20c10568264081f20d5060826411003500a8017f41e20e806803341820708003a01c20d70648280132085030012003100070835c1920c4050026412e0880300122680b403e81d008203801a80c8029d00d6068030417e0b805802a414a0990440214050018003fa02f01700b5056826410a0348003841b80d806b834013ff80d404001f40d805c02c015408804101a8052000fc07c83041600ac04e026412a08503e810005bd80c105a82b414808c01650018008003c810406a02d01053019807102e013408802df807002a00fa07903401840b005501c00a4048008f806a01840b2019fd07c032413208703cfe83701b40c105d02781320920460216e00f003e81c40d005002080b6b404a0150071024811c08a03801800a40155a009e00f0050012b405201900580280134092046005002000d5a023009802c011c0700350100064014008e106a830416a0990440062b4046013005801c00d404e02000c80280110006082f01600a904c8102b404a015006801b80b40520190055201900a804c01a00b005002480e006002901000640100078c02600b004101a80640280088c02600aa04901b8080032008002d3819c07f038818409e0460074b817e0ae038813c06e02f003fe03b01c00d4068033418809c0460170099d00b805a82c01520a6051024810b7c07e02f410007d03a015409a02dbe03f01800b405802b414809c04602000fa07402a813407802ce806c03241880b80548288132095049021c050018aa03500fa05802a81480880149402a00d003701800b4052005f906803241880a904c8220091f00f006a02d010007d03c81c40d005702800e006002dfd07c83d41d40e60515801c007f03081600ae050020d922be83841ae0d504280dc02e007e106482dc16a0a204c82480315006802300d40520260108058010007a8034011006e0290120084028008002d401a008803701a80a40420140040016000fd07883a01a00ad0387c02a00fa07903401840b003501680a40334c07683300b8050026811005bf00c005b0104072019ff07e83b81bc0d705b82bc0fdae0c905b8298144092047021fe41b80d806b03541960c906202500f2049c005a01f40f205502201040700350180090010005d806a828013209604400d402a005a0030010004101a80b4052020f806a02000f207402f81700b005702a80e002e0149402a00d003701800a4048008b003800fa06102a8124083820bc05b82bc132040,0x1cf01c661bf61bad1b4a1af41a6919de196d18af184c17f5175e16b9166315ff15a8150414c8147f1402139e131112d2124511b8116210d5107e100b0f4c0ee80e770e130daf0d250cb50c440b780ad40a700a0c09a908f808af084b07d8077506f8067b05fe05a7051d04b90470040d03aa0320027c020c01a8010400a000490000) else (0x64c2be85202000ff07c034419c0c806082f81600ad051028013008703c01600a0049022010007403701800bc04401900a00300117807a82e410007903401600700358003841ae0d006782640c1700b405802b01520a60440210050024d0066830415a0a00470222f20a803400dc06002d01480175c15e0a604c821c08e006,0x3f3025501e4018d011000ba00560000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2183 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (8410+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 8410 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 8410 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 8410 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 8410 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 8410 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 8410 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 8410 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 8410 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 8410 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 8410 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 8410 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 8410 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 8410 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 8410 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 8410 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 8410 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 8410 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 8410 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 8410 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 8410 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 8410 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 8410 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 8410 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 8410 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 8410 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 8410 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 8410 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 8410 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 8410 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 8410 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 8410 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 8410 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 8410 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 8410 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 7, refAt (2176+i.val) < 8410 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2183) : refAt (i) < 8410 ∧ rawSeed (i) = rootMask (refAt (i)) := by
  by_cases hp0_17 : i < 1088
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
          · by_cases hp15_16 : i < 1024
            · have h := seedPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := seedPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases hp17_26 : i < 1664
    · by_cases hp17_21 : i < 1344
      · by_cases hp17_19 : i < 1216
        · by_cases hp17_18 : i < 1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases hp19_20 : i < 1280
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases hp23_24 : i < 1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases hp24_25 : i < 1600
            · have h := seedPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := seedPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases hp26_30 : i < 1920
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases hp28_29 : i < 1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := seedPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := seedPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := seedPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<8410, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2183) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8410, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2183
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x68b035581a1c102606af040381a8c102a06b3040681a7c05a2067503e381efc0f760723021881e040d72046502e48329c06c202c307e580a941246068283c0c1a2c0d5e06b30168809d4048202af01a1838c41f9606b706c181a0a0b9307c703dd81f1415d6086b05ce81604107e05c7029cc2be417b10395835781d0c0d6606630333819a40ce60697033a8249416e606bf05f08253c2056027500d48080c17420ab5035c82c1406c20b0905ce83ac4087a08ce8191c204c0d5e0743040a81acc0cc606670334819cc0d2e0675049282dcc0d7e0be104a7840ac0f82075303ab81d340eb20683033f81a1c0d2603bf04dd81a2c000600c1018f81aac04060a1a818fc1f040f760d6b072f83502032f0813035781d0c102a06b303318199c0cd20673034b819d4124a0b73035f82f84129e102b00d481f1c0f820f6d053884374040606ab00cb81d4c0eae074d03ac81a0c0cfe06870349827ec07520a170822826fc0a72068a80cbc201c0d460f6d03818204c0d5e0743040a81acc101a069f03318199c0cd20673034b819d4124a0b73035f82f84129e102b0168809d40e46098d00cb81ae4055e034300d0c2c4c033301a101614065e0f8208130357829c421ba0807035183db40e0607810341827ec0d16080d034f8198c0cce0669033981a5c0cea092505b981afc17c2094f081581c8c0e86098d037c8080c0d560481010b8084c0f1a0815035980b4404ea01af00d480ccc036a101303dd8118c0332068700cb81adc053a08530116838c414b202c301228317c056600ff019180c7c0eca0395050b84114189605398004821940d1d039583438204c0d5e0815035981f1c0f76067f006e80a4c156e08e903498119410d605c9002c816b41dc50199835181c0c0d6602d100e780ac4182e02c300cc8071c02c208e90121c3acc0526067e80cbc201c0d460f6d038181e040d0608130357829c421ba07c505b1806bc08c607c104fd81a2c101a069f03318199c0cd20673034b819d4124a0b73035f82f84129e102b039181d0c131a06f9010181aac102a06b30168809d4036a101303e381eec0d0e01970349803641a1e0f7705a78317c20c20263047780684043a02c305f480acc0e4a0d8708014065e0d0e0807035183db40e06078103418204c0d5e0a71086e81f1416c601af023181f0413f6068b040681a7c0cc606670334819cc0d2e0675049282dcc0d7e0be104a7840ac0e46074304c681be4040606ab02408085c0426078d040a81acc04ea01b5080981f1c0f76045302e88119416be0daf05a78036420c208ef00cb8098c0486023b01228317c20a209d3007b80e5404a70137008b81a3a032f046503818201c102a02d100e781f1c0f76072303e28068404a6019701618072405660ca700b081ba4136a08e9080180f4c1e460395029c82bd214e30807035183db40e060813035781d0c101a069f03318199c0cd20673034b819d4124a0b73035f82f84129e102b039182d04131a0a71054e81aaa168308070351809d4102606af040a81acc1e5e06b9040681a7c035e075303a681d640d06068703498118c08ca08a1036181ada14e308070351809d4102606af03a1820540d660f2f035c83db40e06080d034f8198c0cce0669033981a5c0cea092505b981afc17c2094f081580b44035e072304c681e040d060463012f8098403420a7105a04118e102606af040381a8c102a06b301b080d44161206b703618118c17bb0465034782efe217a068685a0c201c0d460f6d038181e040d0606630333819a40ce60697033a8249416e606bf05f08253c20560723040981abc0e86098d013a820540d660f2f035c81e34101a069f00e7806a40f82022d01138065c0d6e06a700e38072413f602b30158809140d160687084981a3c002a0fdd04ba8411400a6067e854ec1c0c04ea01cf0524c08f402be0a3987358099213370813035781d0c0cc606670334819cc0d2e0675049282dcc0d7e0be104a7840ac100e06a3040681a7c102a027500d481f1c0f82072303e28405c1cda06f704cd819fc0eae098d038481a1c147206ab010182e84156a06b9058280d8406a20b09035b83034177e09e1852481a2a13370813035781d0c100e06a3040a819d40cd207bb03e280f14212206ab010182e84156a06b9058280d8414ea0b08849dc1f1c0f8a093787f5811ba10cb001503c4c03040069033b8333819a40ce60697033a8249416e606bf05f08253c0cc610150381840ac036e100503e381f040e460053002f819fc188e03e3034180cec0d660a4d03a981e040d360b6b05cc800b4101e078784f0826320f0306630333819a40ce60697033a8249416e606bf05f08253c2056072304068204c0d3e06af037d81d0c1319033b833f806dc0cce0669033981a5c0cea092505b981afc17c2094f0331840540f82081503788219416d6069a80a0c199c0cd20673034b819d4124a0b73035f82f84129e06630359820540d36102f040881a7c036e1015040581a8c02aa06f107a681a9c0e460bad00a082dac0e060817035781adc0bbe027500fb8073c200a07c103e2819bc06e20933045b830bc0d56023d066e8007c0392089d0132807b403e6078103c3804bc0676078901b3c266c06cd09338337819d40cd210050333819cc0d2e092505b981afc17c2094f033184054087a0427033f81a3c00a60975000d80074188206aa8378c199c0cd20673034b819d4124a0b73035f82f84129e0663080a8202c0d460703040a81a6c02aa102f040b81abc200a07c103e28084c0402020b010a81b1c0cde06ab03538270c087a0c410347819fc07260f128364c199c0cd20673034b819d4124a0b73035f82f84129e0663081781f040f7e072300d6806dc030a0e37054b838e40d0506c7833781f040f8a02010105808540d5606a7046182fd41cd906c587e781a7a0d8707c703e282a720bab06c30362819a4202606c7036482d04124a0b73035f82f841282093b049b824cc17ba06cb073681b540da206d9037881f1c0e4607c50404817542219) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe6d03e08201c0d4606630333819a40ce60697033a8249416e606bf05f08253c20560723040981abc0e86080d034f8405c0dee01a9040a81acc1336068f0191826340e12068701df81eec0f8a039503558350411b6048f06b581c1c04ea01b5080980c7c0062000300008001c042610dd010b8398c0b92069301b083ddc0f030c5f073082fa20b93) (ReplayFast.packedGroup 1 0x10bc1f1c0f8207c501df8085c018e00d50066803040d260f65052780fa40d1603a70341828d41afa0a0b022882c14072b0daf035c4085e032e))))
def a0 : List (Nat × Nat) := [(160,0x29a0f8068830410c07c03c01c00b8018), (203,0x5341f00d106482140f0019), (204,0x2e00f004001c40dc05d028013406000d), (208,0x5c02c00f007002000fe07103701840a004f02680c004000d), (267,0x5c029a12c07c03c01a20c905782a410e07803881840a004d01b80c0032005), (289,0x1f00e903c01c40d2048), (297,0x5001f00b604001e008203c01d80e0060020), (399,0x4601ae0d1064829810e0380100064028008), (401,0x2300f8068832410e07801b80c4032005), (413,0xa683e01a20c105c026410c07802780dc04e019), (435,0x10004081f80f807803901c00d40660320108080022), (458,0x10007c03041780b805782800fc078), (561,0x12e07f83e01a20c905682040f0007), (668,0x3fc1d40e607203781ae0d50648318144056), (746,0xa403fc1f00e106883201820be05682600f0058024810007403701800bc04a005), (865,0x3fc1fa0d106082f815a040), (866,0x14c07c03300fa078038818408800c), (867,0x7c03441700780308164092018), (868,0xa683e01aa0d106402a413208503c01c40b004d0248118078030), (888,0xa683e01e20d106082180f0059), (960,0x37715f42c00e005102000c2050027813408403a011008003c01c), (963,0x29a0f806601e00a0030016808001c008), (964,0x11804c00dc06a02000c8058028008), (1074,0x11804c00dc06a02000c8050010007), (1177,0xa683e01aa0c105c828010c078023006001c008), (1179,0x4001820b8058028008003f), (1181,0x2000d106082e008003f), (1229,0x14d07c03441920b704201e00e2019), (1264,0x2300f805a02600f00570148080032005), (1308,0x2c014e07003380c205e02c014009e04d023008001c00d), (1316,0x2c014e07003380c205802b814009e04d010003801a007), (1358,0xa6838019c06102c015c0a004f026808001a007), (1503,0x12e07c02fc15c078038813c06e007), (1518,0x25c0ff07c030417e0b603c01c409e007)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12b035c80d0c04a2034901a081acc0d6e081704088202c20fa069f0351808c4044e10650353804e4175a0fbd081883db40d5606f700cf81a2c184a05a102278219c1f620eb1015bc001c005d019f8001800f412b1013980e7806dc02da0143086983aaa02570127002181a6c04260743010b8198c0cce0669033981a5c0cea092505b981afc17c2094f0815806dc035601a903e381c8c0f8a05d7009581acc0522034301a8805fc030206b7009c81a1c08ca0b9d054083ac40d1610d5021e8433a027301b7002181a6c0e4606630333819a40ce60697033a8249416e606bf05f08253c20560213035980a440302017f03a18085c05a201b303e381f14027206a3040281a7c1efe014303538405c20620fa1037381c0400a206ab04c6814dc0df6019f034180b1408a606c305b18271408da0feb034783ac4016a05af02c2830b2027301b700bf82dac0e1210310369826320257021702eb8049c0086069b010981d0c0cc606670334819cc0d2e0675049282dcc0d7e0be104a7840ac04ea01cf00db806b40e46081704088202c0d3e06a308328267405760125035b80d04045a02650122808f40d56012b034381c24131a06f7080b840c40f1a015505d68014412ea0195000a8071c0d1e057907ed404ae1022069f033a81f1c0f8a0b950544815dc08ca0a7f034580aa417f605cb05cb820e40b5605a905ec81564185606828092c04ac0d0e0ea7022c804920257080b0351820440d3e01af0333819a40ce60697033a8249416e606bf05f08253c0cc607230384826340dee06fb081881a0c00a20e9f036180adc1fdd0127802181a6c04260743010b8198c0cce0669033981a5c0cea092505b981afc17c2094f0815806dc035e0723009c8049c0256036101ab80d1c0d6606b7035c820441016069f035184194133a0125034381c24131a06f7037d840c40d060a4501b2c15e41d3d0217802181a6c0cc606670334819cc0d2e0675049282dcc0d7e0be104a7840ac039e01b700da8404c0e46069303a08039c042e027f035782e6406c2035701a380d940d6606b7035c820441016069f035184194133a0c87007d804d4021a0125034381c24131a06f7037d81be420620683062f805541dfe0e9e8092c1acc101606a3040881a7c035a06670334819cc0d2e0675049282dcc0d7e0be104a78198c0f8e07230482815dc0d060a53037d83adc131a00810381841fa021b0ead035981f1c0f760727008c81d8c0d0e090502bb83af4081100fb835780d840d660347035c80d9406ae06b700db8010c0d3606670334819cc0d2e0675049282dcc0d7e0be104a7820440d3e0663039182e64101606a3083282674190e074108158404c0f8e07bf00928043407fe0727007c803ec0ebe068302ae8241408ff100701f940ffe04ea01cf00db8317c04ca021d05f481c940e0e098d0755826440dee03fb8373840c2021b06b3040581a8c0f8e0723039780434131a0683038480f36120a0686813fc1a6c0cce0669033981a5c0cea092505b981afc17c2094f033181c8c0f8a080f040b820240d3e06b3035180a4406c2034501a98070603821064810bc1a4c01ce0741002181a6c05a2027500db806d40cce0669033981a5c0cea092505b981afc17c2094f033181c8c0f8a0133009883ddc032e080f040b820240d3e06b3035180a4420ca0853042a8084c03830207010681adc0d7206ab055681a9a032f092505b981afc0cc6066703348404c0cea0673034b81abc1f1e0b470066c1ccc1969004383318199c0cd20673034b819d4124a0b73035f82f84129e102b013a806a4036a1013049381c8c0f8a080d040a8201c1026069f035981a8c0d5e074300cb8405c1cda099b037b81a3c0646098d03838085c0cfe00cd047781a2c07f60693055880d840266013107bb81ae41a1e0203035583194128a092904958010c1152000103c04010e0d6607230168832b40cfe06630333819a40ce60697033a8249416e606bf05f08253c202e06f704c681c240d0e0e6d0357809d40356093d03e381efc0f760bcd053d80f34008a00390021801c40d06027f022d83934169e03f1046c8252c054a0bdb0161824c4038209350718824e415ee06b681fdc23bc0d16081503598065c1336068f010b819fc019a080703518198c0cce0669033981a5c0cea092505b981afc17c2094f081581c8c102606af03a1820340d3e1017037b806a41cda032304c681c240d0e02d1013a806b4035607c703df81724040606ab023f82f34079a0045001c81a0c08960a0101fb80a9407f603ff052c80b0c0d7201c1071881adc0ba20567072e411fe032e0e6d013a8204c100e06a30357806b4102a080d034f8198c0cce0669033981a5c0cea092505b981afc17c2094f080b81bdc035206b304cd81a3c0646102b039181d0c131a070903438085c0cfe05c9010181aac091e08ef0345803340e0e06c10168806ac0f8e07c103dd822a4000a0001000381a9c09d609c9046781ae408ca0aeb065380b0c1f96029d015281a0c0d6e0453036a813ac00ee090b084280a4c11d2047f066981604107e0bd902d48396c0b2e0af1028f8171c1d5108cf835381abc0d6602d1013a8249416e606bf03318199c0cd21013033a819cc0e4607c5012080abc16260e3107e5808c4043a06b70341824041c7a10508101c1d0c04060ab48454c0334102606af03a18198c0cce0669033981a5c0cea092505b981afc17c2094f0815822a4119d08ef840a81acc032e099b03478085c0cfe00cd040381a8c0cc606670334819cc0d2e0675049282dcc0d7e0be104a7840ac0e460813035781d0c101a069f080b81bdc03520e6d0191826340e12068700d58000c007a08a905e68233e063e06aa82e4c1acc0f8e07c5058280d0c06c20351035c81adc08ca0a7f036182a0408b2068305ff81a2a042f080703518198c0cce0669033981a5c0cea092505b981afc17c2094f081581c8c102606af03a1820340d3e0197080b81bdc03520e6d040a81acc1336068f0191826340e1206870168806b4042d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xee5015980ac40b96068702d68329c0d1e005501ea8297a025706af040b81acc0be2066903e381efc0f8a0a8104f6804ac0a2a050d05038402c0d71012b8357817c40cd20c6b047381ae42012101f019f82ff4140d0127810b8010c0d3606630333819a40ce60697033a8249416e606bf05f08253c2056027500db806a40e4607c503a18084c024e) (ReplayFast.packedGroup 0 0x2ac1ae40a560aad063581adc0a2e050d014e8402c058a))))
def a1 : List (Nat × Nat) := [(33,0x29a0f806883240f0019), (42,0x2e012808003e01e00e106b83541820b0050024811c07e03c01c40d0060028013c09a04001a80c0052008), (102,0xddc57d051017c0ba04201f80f4074022), (125,0x29a0f8070034410207802080f4060019), (134,0x3fc1fa0f807503a01a2078038010407e03b), (146,0xa684001fe0fd07c03c41d00d106081e00e004001800a4040008), (147,0x14d07c034410207803080c0052019), (149,0x3e01b00d706a83441820b504081e00c0040), (156,0xad014d06703200d205e02e816009e04d0248114014008), (203,0xb003e01c008003c014009203f01e80e8040019), (207,0x14d042011006a02900c8030010005), (224,0x5680a403e01c20c805001f80f807803401800a004f026812403200a), (257,0x5801c0080030815c09e019), (267,0xa683e01a20c003c00c0052019), (319,0x2900f8070834419008103c0104052019), (347,0x11804c02540b00380100064010005), (434,0x3fc1fa0f107402b40e006f), (486,0x1fe0fd07c03c41d00b005681e00e002e), (509,0x568023805c014004), (575,0x1d80ea05e02e81600ae056823005802a), (740,0x12c07c03c01a20c105782040f006102680c005200c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10170060801540cfe102b00db806a40f82072305d682dac1e9a0f430526804da012b0043034d805540cc606670334819cc0d2e0675049282dcc0d7e0be104a781b04202e07150060801540cfe102b00db806a40f820723010982eb416d60f43052680254101e069f037d83d340d060137835382a3419ee0a97009ac0df401b30f9503474025601820043034d806dc04260b6b013e8198c0cce0669033981a5c0cea092505b981afc17c2094f03608405c0e460bad07a181dfc0e2e07150092801540cfe02d1013a80ccc202607bf07c782d1c1e5e073100ce8317c0d72069f004a81adc1eba06a707488416c1326068b065980a7c02020997016b80c74064d0095802a819fc018201b7002181a6c16d60a4d00aa8198c0cce0669033981a5c0cea092505b981afc17c2094f03608405c0e2e070d0815806bc0f8207c5006c81a1c056201350347833dc0d06007d004a8046418460692809ac1b34002a005b04ba403660cc606670334819cc0d2e0675049282dcc0d7e0be104a781b04202e0715002a819fc205601a900da81f040f8a00d9034983dbc0ba20b9d0345829d4087a011787ec81a3a01b30717038a819fc026a0f6f0345803dc01b20137008b81a3c037b04250484404d60e2e071507bb8425401da09088092c03040086069b03318199c0cd20673034b819d4124a0b73035f82f84129e102b013a806dc0e46081704088202c0d5e0b99034f81a8c0e8600f9015e80aec1f1e0b47007d826340dee019d01184030600aa067f002181a6c0cc606670334819cc0d2e0675049282dcc0d7e0be104a7840ac04ea01b700d481c8c0d66081704088202c0d5e0b99034f81a8c0e8600f904ce80304168e08a1059b81adc0d72025100cd8263401f7070300de84342018306b300db8010c0d36081705cc803e4133a06af03a18202c0d460055033f8198c0cce0669033981a5c0cea092505b981afc17c2094f0815806d40f8e07230060804940d72021701ab803ec0d6e025104c681c0c0e1201bb080a81a1c1c7e0ec3084a804d204a306b3040881a7c0cfe06670334819cc0d2e0675049282dcc0d7e0be104a78198c0f8e07c1037b81bec202e1031034180ea4120a0e9f02ba83232024b01b7002181a6c102e0b99007c81abc0e86080b0351820440d3e06630333819a40ce60697033a8249416e606bf05f08253c2056027503918094420fa0125009c81bdc04630bad08184085e0d2601b7002181a6c102e0b99007c826740d5e0743040581a8c1022069f002a819fc0cc606670334819cc0d2e0675049282dcc0d7e0be104a7840ac0f82072303e283cc40d1e01bb04c681bdc0df61017081881a0c0f1a03a900aa8005419fa097480ddc202c0d4606670334819cc0d2e0675049282dcc0d7e0be104a78198c0f8e07bb038181c24202a0f290343403060d6601b7002181a6c102e0b99007c826740d5e0055033f806a40cce0669033981a5c0cea092505b981afc17c2094f033181f1c0f8a0717009281ae40ba6019b035b80d5c0d260f310347803040d060747034382e54152a068b0758810f4207d00c1834981c5c036e0043034d8205c173200f904ce820440d3e0055033f8198c0cce0669033981a5c0cea092505b981afc17c2094f0815806a40f8207c5074e81a2c0182103f066f80eac0752101700a18000c12b1019b835981f1c0f8a019b03a881d2c079a068280cdc199c0cd20673034b819d4124a0b73035f82f84129e0663034983cc4176e068f034580304207e043d054a82a4c0d0e012783a381a0a024b01b7002181a6c102e0b99007c826740d5e0743040581a8c1022069f002a819fc0cc606670334819cc0d2e0675049282dcc0d7e0be104a7840ac04ea01a903e381f040e4607c501a3809440682107d0349804e40d6e0bad05db840c41eda1015034583d8c0006068f07ca8256400960cde802ac010c0d36027500db81f1c0f7e07c5002a81c740eae074f03aa81d240d660683034981a1c102e080b035782e640d4600f904ce82a840d720b3701a480d040d6e055d02298043614a600dd8601811c200ab0043034d8198c0cce0669033981a5c0cea092505b981afc17c2094f081580b4404ea01b7039180154024e07430109804ac1f1e0b47006e80a4402fe018100cd803e60d3606670334819cc0d2e0675049282dcc0d7e0be104a78198c0e460811040581a7c20ca06a2806ec03740d160275002181a6c024e0743002a806dc0426012b05a381c8c1f1e021703318199c0cd20673034b819d4124a0b73035f82f84129e102b00da8404c0d660811040581a7c0d4608a101188089c045e0b3708328317c0d6e06a7035c826740bbe05a102278321c024a05c500868039c0aba0137007c81a0a01bb0275002181a6c024e0743002a806dc0426012b05a381c8c1f1e021703318199c0cd20673034b819d4124a0b73035f82f84129e102b00da8404c01ba01bb0359820441016069f035182284045e0b3708328317c0d6e06b904ce8177c190e01250086809fe01ee013680ddc037404ea0043034d8049c0e86005500db8084c02560b47039183e3c0cc606670334819cc0d2e0675049282dcc0d7e0be104a7840ac05a201ab00d480a4402fe0181086a8433c0c1a019b877d80afc0376019b035180706100a069e8095c1a6c0cce0669033981a5c0cea092505b981afc17c2094f033181c8c101e0817040481a7c0d6606a3014884192024f0055002181a6c05a201b70333819a40ce60697033a8249416e606bf05f08253c0cc6072303e281abc101e0817040481a7c0d6606a301488214c10aa01c0802ac085c0086069b03318199c0cd20673034b819d4124a0b73035f82f84129e102b0168806dc035607c703df81c8c024e06af04078205c1012027f02f881a7c0d6606a3014884194040e020d010d81aac0d4e012b03458037400aa033f05038282c118e1039028a81a0c054a045301f88171400820a1501ee8167c1d0100558357820240d46081703598203c0d3e02d100d5819a40f8e07bb039181f1400a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6630333819a40ce60697033a8249416e606bf05f08253c0d821017036681c540e1a01250060801540cfe102b0168806dc0f8e07c10391802540d5e080f034f81bec0d0603a9009b805dc03060a4d00cec33dc07ce068f002f8005412e90177838b805dc189d0137802181a6c02aa06630333819a40ce60697033a8249416e606bf05f08253c0d82) (ReplayFast.packedGroup 0 0x9bc1b04202e0055033f80ea40d9a102b03e381f0403390095802181a6c02aa))))
def a2 : List (Nat × Nat) := [(42,0x29a0f806881e0052019), (74,0x14d07c0344100078027806401a007), (96,0x29a0f806881e00e0019), (108,0x2300f805b02600f00580100064028008), (110,0x8003bc1d80c105e02c015e0ad050023008002c), (124,0xa403e01e20d106401e00d0058), (125,0x2b4052019005f02c014009e04d024803c014008), (134,0x2000f107603a01820bc05802bc15a0a004601c008002c), (139,0x4601f00b604c01e00b00350100064010007), (146,0x29a0f807883440f0019), (147,0xf805601e006202f), (149,0xa403e01c20d106401e00b0029), (154,0x8c03e01aa0b604c025410a07802c0080032008), (155,0x2b405341f00e806882b40f004600c8038014007), (205,0x8c03fc1fa0f807403441520780380160062019), (221,0x7f83e01e20d106082a40f000f), (222,0x3a01820b705782a4110028), (224,0xf8068833c0f004c), (296,0xff07e83e01d00d103c01c005000d), (319,0x140040010407c03b01c00d4060020)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5f1035b80a94141a102301f8406fe0f8e07bb015980ac4055e0687043581ae201230043034d800041732080903518203c0d3e017103318199c0cd20673034b819d4124a0b73035f82f84129e102b080a806dc0e46016b010381aac16da020d03538084c1eda1031004a8049401820055033f80b440f8e07c1015e80aec0d0e03bf05f782a3c11b6068f004883d9407d20959000181a2c074e068303a980a8c131a012380df80b120123080903518203c0d3e009500928030400aa067f03318199c0cd20673034b819d4124a0b73035f82f84129e102b0168806a40e4607c5006a800d40006068b021881a4c1dce0759035c82634155a01bf045981ada00670043034d80004173208090351805ac0cce0669033981a5c0cea092505b981afc17c2094f033184054012a00c1002a819fc205607c703e081c8c006602bb03438415c077e008f01f3400ce0086069b000082e64101206a3010681a9c040e06ab00b8805ac042606670334819cc0d2e0675049282dcc0d7e0be104a78198c202a0f6d081880254024a00c1002a819fc205602d100d781f1c0f8207c5038881d04004a069304ac83d8c05ae068f01f38268c077e0687047b80ac40d720a79055681ada000306670334819cc0d2e0675049282dcc0d7e0be104a78198c202a0f6d0060801540cfe0043034d806dc035e07c703e081c8c00020711038e81d040e86069303578203c1012069f035184194149a0f630347800cc07c6105704d181a1c11e208f70091802161dca06b88019c1a4c00aa06670334819cc0d2e0675049282dcc0d7e0be104a78198c202a067f03e081f1c018201b7002181a6c101e069f0391820240d461065052683d8c0d1e103100a183db4012a102b00d7810f4011e043101f381a2c134603bf000181a1c11e208f704ac8047c024606b90023817540d0500018333819a40ce60697033a8249416e606bf05f08253c0cc6101508188025401820055033f8010c0d36102b00db806a40f8e07c1039180004101e0809034f81a8c02860157015e8419400660a4d000181a2c010a008f021880f9c0d2603bf03ac808c40d0d0085804a8030400aa067f03318199c0cd20673034b819d4124a0b73035f82f84129e102b03e081c8c20ae087d0343830f4046100018333819a40ce60697033a8249416e606bf05f08253c0cc6101508188030400aa067f002181a6c205601b700d481c8c000200850526829941e7e00328042c00040d5e06670334819cc0d2e0675049282dcc0d7e0be104a78198c202a1031004a8049401820055033f840ac05a201ad00d481f1c0f82072303e280c7420ae03e1079981a1c05ae003303a68000c131a068b038480e9c0d460683040281a7c05460a35004282c64012206b907e580d840d260451043c40c76000206af002a819fc0cc606670334819cc0d2e0675049282dcc0d7e0be104a7840ac0352031d01dd81a2c01ca10ce818ec199c0cd20673034b819d4124a0b73035f82f84129e0663080a840c401820055033f840ac035201b503e381f0415ba03e7034780efc1f2a00d503438000c0e9a068b021880c72011f0f6d0333819a40ce60697033a8249416e606bf05f08253c0cc61031081580b5c077609590014c000c0d1500018333819a40ce60697033a8249416e606bf05f08253c0cc6101508188030400aa067f002181a6c205601b703e381f040f760723015e81a8c100a0497034f8050c02fe0a4d000080f8c0043039b073c400060cce0669033981a5c0cea092505b981afc17c2094f0331840540f8e07c1002a819fc01820043039181a6c036e102b081880af40d460805034f8050c02fe0a4d065781a3c0d5e0f6d004a809d4036601ad00da8404c0f8a09a301df81a1c0e9a098d038280cec07a202d704ac8000c000a00010003800a40042068b035382d74074e06ab034180a8c010a008f003e802d417d201eb044940cee0e9a067f03e381f0407c20cdf006a80c760d260361047640b5e075e004b034540af60cce0669033981a5c0cea092505b981afc17c2094f033184054012a00c1002a819fc0086069b081581f040f76072300a981aac170603bf034380aee0e9a0231838482632012b00c1002a819fc0086069b03318199c0cd20673034b819d4124a0b73035f82f84129e102b013a8073c036e01af00d48404c0f8207bb039181c340e2a0095081883db4202a06f7036781bcc0da6069f04028203c0d4606af05cc83ef4030a017f03558055c149a003306a682e0c0d1e09a301df81a1c11e202b1008f8048418be0be901328085e0ee201c48019c198c0cce0669033981a5c0cea092505b981afc17c2094f081581f040f76003307ca8067611b6068f00cbc0f141cf10095838a8030400aa067f002181a6c0cc606670334819cc0d2e0675049282dcc0d7e0be104a7840ac036e01a903e081c8c0d821017004a81a8c10120805035782e640d3e06fb03418065c149a017f00c083dfc1e8606e7035382a34152e037d00194065e0cc606670334819cc0d2e0675049282dcc0d7e0be104a781b04202e0055033f802540d460805034f81bec0d0603a9002181a6c10120b99035781c5c0e2a070d0060840ac04ea01a900da81f1c0f820723009b833dc07c206e703478035400620cdf062d81a4c0d16036107fe80656026601970098402560cc606670334819cc0d2e0675049282dcc0d7e0be104a781b04202e06cd038a81c3401820055033f8010c0d36102b013a806dc035207c500aa80254032a0b6b0526804dc0d0606fb034f8203c0d5e0f2f01b080d8c0d720693053a83dbc0d1e068b000a825d41fba043d019d406560086069b00aa8198c0cce0669033981a5c0cea092505b981afc17c2094f03608405c0e2a070d0060801540cfe102b00e7806dc035207c103dd81c8c041a0b9903538203c1012069f037d81a0c026e0a4d072883d0c032a0a9705468071c1406037d01bd80acc056206b9034581a1c10ca0177862581a3a026f06630333819a40ce60697033a8249416e606bf05f08253c026d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x101098081c1732021b00b5805c40d56080905b681a8c00660091038881c740e820025034982564046209a301df80f4c0d0e0c1701588024c0be2093a8118c19fc0cce0669033981a5c0cea092505b981afc17c2094f0331840c405ae071d040481a8c101e069f080a81f1c0f8207bf0391827241eca043103458011c0d0601bf0160829e4058a) (ReplayFast.packedGroup 0 0x180db806bc0e46))))
def a3 : List (Nat × Nat) := [(0,0x2e014d07c03c01a20a904382100f0071024811c050019006002000c005), (16,0x6302e414c099047022010e019), (20,0x1f00b403c006402a005), (66,0xf8070830417c0b805801f80f0040), (71,0x29a0f805c82a414a0780220064018006), (74,0x29a0f806881e003200d), (145,0x2e00f003881b00d0050027811c06000f), (155,0x29a0f8074034415a078023006401c007), (187,0xff07c03b815e0a904701e006c02e), (202,0x5802800f80700300100078028012408203a01c00c0040019), (203,0x31816e0a904b0238110087), (206,0x1f00c6054823811008703c00d8032017), (223,0x7c03441820a603c01c40de04f), (267,0x14e06701b80bc05d02d814009e00e), (349,0xa681c40a004f0178080018008), (363,0x1f00a905281e004a005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x11103318199c0cd20673034b819d4124a0b73035f82f84129e06c1080b81b340002066f00e7806bc0f8e07bb039181f140d0e003304ba81bb40d36081504038204c0d6606a3045a81abc05620245011e81aac1146068f085e831dc164a0c4d0349400ce0d0e01110366800040cde01cf039181f1401820033034d82054100e0813035981a8c116a06af0122808f40d5608a302798390c1cf500338000819bc018206db03318199c0cd20673034b819d4124a0b73035f82f84129e06c1080b806dc006606b3040b820541022080b035781a7c0d460ff5002a81a9a01830393000f81aaa00ab0001033780dc4036e07c103df81f14116e0c4101e880e840d560e37027f83ef200670687008881b340002066f00e781c8c006608070409812ac093a06a3045a81abc04820245011e81ae40d560fd10021c0e4c09cd0033836d81a1c0cc606670334819cc0d2e0675049282dcc0d7e0be104a781b04202e00010337806dc0f8207c5001981a8c10120805035781a7c0086043d036383d340d4e08b701b880e44070e0f488021c1d340db606630333819a40ce60697033a8249416e606bf05f08253c0d8210170000806dc0f820723034981d1406c2098d037d81a0c0086068f01e7833dc0d8e0a4d00c04010e0d2606630333819a40ce60697033a8249416e606bf05f08253c0d8210170000819bc036a07c103e28006c023606ab0099837a4017a068a8019c1a1c0002066f00d780ac4006603cf021e81a3c006b0c770349400ce0d0e06630333819a40ce60697033a8249416e606bf05f08253c0d8210170000819bc0f8e07c103e2800cc0d1e0c31000e82d5a006706630333819a40ce60697033a8249416e606bf05f08253c0d8210170000819bc036e101303e381f040f8a0391056980e8c116e0795035382b74041e0a4d05b540006039e01af049282dcc0d7e06630333819a420260675033981a5c0e460043034d801540cfe00c10000800cc0d4601550381800d40e3a0741039d81cd40e86069303578035402220f1b000a81a3c177603bd035c81a1c141e0a050125823c4022b076305f4404460786005d034340356006a074303578203c0d3e0741034981cd40e76071d0000800cc0d460703002181a6c02aa06630333819a40ce60697033a8249416e606bf05f08253c0d82101700928030400aa067f00e7806b4202607c703e081c8c037e01c300e381dd417d20095052680f9c026e0f6f01d981a0c0d1600fd051a4025605a201b7072880246032602c4801ac0004006606a303818010c0d36015503318199c0cd20673034b819d4124a0b73035f82f84129e06c1080b81b34012a00c1002a819fc205601b700d481f1c0f8207bf039180aec131a068703ac81d4c0d26068301d4804dc137e0a4d0347806041ca20015010683d0c12ea06a705468315c1a0e037d006a800d2006706630333819a40ce60697033a8249416e606bf05f08253c000206c1080b8025401820055033f8010c0d36102b03e381f040e460809035782e640e860033004881a3c0222098d03a681d640ea60687034981a0c075209be8088c06dc035207c703e081c8c0dc606df00c08293407c604290216800c201230033040481abc0e860805034f8010c0d360b9903318199c0cd20673034b819d4124a0b73035f82f84129e000103608405c012a00c1002a819fc205601b700d6806a40f8e07c10391800540122068303a980a8c131a06e300c08293407ce03e301d680ecc01aa068b048b800c401cb043d034940246000200150019820240d5e0743040281a7c0086069b05cc8198c0cce0669033981a5c0cea092505b981afc17c2094f03608405c01820055033f840ac036e01a903e381f040e4603a9062380f9c01aa0a4d001883dfc18f206a68019c20240d5e0743040281a7c0086069b05cc8198c0cce0669033981a5c0cea092505b981afc17c2094f000081b04202e00950060801540cfe102b00db806a40f820723001981b9c0dc6098d03a681d640ea60687034981a0c077a03a9034780394149a017f07bf802440d4d00e583e381f04208e0cdf006a800c201230f43054b8023c15190033840481abc0e860805034f8010c0d360b9903318199c0cd20673034b819d4124a0b73035f82f84129e000103608405c01820055033f840ac036e01a903e381f040f7e072300c2806041e9a0f43052681a9c00660add071b804d4159d008f81be83e5200670809035781d0c100a069f03318199c0cd20673034b819d4124a0b73035f82f84129e000103608405c012a00c1002a819fc205601ad080981f1c0e4607c501d680ea4076603d1034581a0c0ea602a3051a82634197609170088803f4022a0701037f81adc0d260be9061b811d40d0e002583948407200030043034d8198c0cce0669033981a5c0cea092505b981afc17c2094f0815806dc0e461031000080094006606a304048201417320fc9034f40096000206670334819cc0d2e0675049282dcc0d7e0be104a78198c202a10310060801540cfe0043034d840ac04ea01b700d8806a4036a07c703e081c8c004a008f00a181b640dae069f040781abc17320181052680f9c07c603bb034580394005e043d065781a4c0d1e075901b082fc40329008f80008025401820055033f8010c0d3606630333819a40ce60697033a8249416e606bf05f08253c205601b703e381f040e460183052680f9c011e03e28012c00041eda06670334819cc0d2e0675049282dcc0d7e0be104a78198c206200950060801540cfe0043034d840ac036e07c703e081c8c0e8606af040781a7c0286018500c180094149a0959016b80f9a006700010333819a40ce60697033a8249416e606bf05f08253c0cc6101507b68025401820055033f840ac039e01af080981c8c134603c501df81a3c0d0e074d015881c2405760093039d81cd40e86011f035782fa4101e080906ee81a7a000306670334819cc0d2e0675049282dcc0d7e0be104a78198c202a0f6d081880254024a00c1002a819fc0086069b081580b440001) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x135834d8204c0d5e08150359820340d3e0001033780b44036a07c703e081f141bd204f3034580354087a046501cf81e5419be0eb300928271c08de06b702eb8214a024b06b303e381c8c06c208fd0429835f4054a06b7063e81a0a01ab068f049282dcc0d7e06630333819a420260675033981a5c0d260361005e833fc00ab01310674804ca0067) (ReplayFast.packedGroup 1 0x9ac1acc0d4606af05de842fc0d7201350355808f4026e06a707af80f44144901378113807ec04c9))))
def a4 : List (Nat × Nat) := [(0,0x14d07c03440f0019), (18,0x1820bf057827012405b), (25,0x5341f00d105702a414e07802300a001c007), (26,0x12e07c030015c07803700dc05e007), (33,0x7b03781b00d706302640ac017), (42,0x37715f42800c005102000b404202080e807003701a80c0044020), (71,0x2300d504c025410a05801b8080032008), (72,0x2e00f003881b80d0050026812c08a030), (74,0x14d07803200e206e034014009e04d0258124060007), (96,0x1f009904b81e002e007), (106,0x14007c030016c07803881840b40350180098040016), (114,0x1f00b905482640f0040), (136,0x1f00a905381e004e007), (138,0xddc57d051016808403f015808803c01c), (146,0x17007c03c01a20c105202140f00680308134082030), (154,0x2c915f42c014e0a683e01e00e006883381920b605782a414e0a004c823011008503c014009a04802300c0050026010006002c00e), (155,0x16007001840bc05702a814009a020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69b0817800040cde01cf00db806d40f8e07c1039181f141fea020b034f80604100a021b014881a8c07ce03e3085f80ea4087a0447035c81a0c0d2601b103a282452046306670334819cc0d2e0675049282dcc0d7e0be104a78198c0d36102f0000819bc036e07c703e081c8c0f8a042901c780e8c0d8e079500c08086c07d5003583438199c0cd20673034b819d4124a0b73035f82f84129e0663003f81a6c205e003303608405c0d9a00010337806dc035e072303e28016c12ea00c1062081a9c1fea020b034f80604100a02910351808c405620034803fc00cc0cc606670334819cc0d2e0675049282dcc0d7e0be104a781b04202e000103378073c035e101303e381eec0e4607c5040682054100e0813045181a7c0d6606a3035781a3c00fe0687085e8016c116a02b104788091418ee011f059281a4c18be0c4d039f81be4205a02ba803fc201c0d46081503598073c102606af085f81ae40002066f001981f141146068f040681a7c09e606630333819a40ce60697033a8249416e606bf05f08253c0d82101703e0837a40d160019036680b44036a07c703dd81c8c0362007f06538070c1f96068301d480254087a0c47068383c9c205a0974804ac249416e606bf03318199c0cd21013033a819cc0d2e0693005e82c0c0e8a0ae904d88041c18bd007f823281a4c017a0d0e8019c00640cc606670334819cc0d2e0675049282dcc0d7e0be104a781b04202e01cf03dd81c8c0d560033003f82054100e0813035981a8c0d5e023d066e842fc116a02b3035c81a1c18960d3d06a8401fe0d560033000f800640cc606670334819cc0d2e0675049282dcc0d7e0be104a781b04202e06cd0000819bc039e01ad03e381f040f76072303e281a6c205e0975003f80804041201fd03578383c0d4e080f040b820240d160c7b07ff81a7c0d6606a3021e81a3c1a7a069300298016c1606068706538071c012a021b01f380a66075203b306af81a0a00ff06ab00198007c0d9a06670334819cc0d2e0675049282dcc0d7e0be104a78198c0d36102f04ba800640d8210170000819bc03ee01b703e381f040f7e07bb03918061403020f43003381dfc0f06021b070a83c4407c6068b0341810a4087a068f0667834f40d26005b03e781d44020a068706a881034107e0ebd003f80a640d4e033f036481bec0d66098d040b81d140d5d033f83318199c0cd20673034b819d4124a0b73035f82f84129e101707a181aac0d3e0e9104028203c132e06a3035780bac1d490299834d8199c0cd20673034b819d4124a0b73035f82f84129e0663081781c8c036e018500c081dfc0d5601f700e781f1c0f760f4d04d681a7c13320805040780a640d4606af065383f02006706ab000c8198c0cce0669033981a5c0cea092505b981afc17c2094f03608405c0d9a00010337809d4036e101303e381f040e4607c500198215c15a603a10347810f40f2a0371000d81a4c0d4e033f04ba80d1c0d3601fd00c08086c00a603e681a3c2054100e0813035981a8c0d5e034181b0807ec0e8a0ab4819fc1c8c0e3206ed034d82034100e0813034f81a8c0d5e024b811e804da0067001903318199c0cd20673034b819d4124a0b73035f82f84129e06c1080b800040cde07c703e081f1400660c330000819bc0cce0669033981a5c0cea092505b981afc17c2094f0331810f40d26033b034d840bc0495033b8000819bc04ea072304068205410260509027e81a7c0d6606af035380c76044e02bd81b0809460e8a025e8125c00040cde04350345810f40d26039d022381aac04ea01b700da81f040f7e0723034d80824030a0f43056782a3407b6068303a880414049604f9035781d14214e0f3d04c6824540d7206b701b080942049706ab034d808240d4e050b07a6807fe101e069e8019c1aac003206630333819a40ce60697033a8249416e606bf05f08253c0d8210170366800040cde102d0019810a40d1e001b0789400ce0002066f00db81f1c0f8207c5045b80e8c02d60795025480faa003306cd0000819bc039e01b70333819a40ce60697033a8249416e606bf05f08253c0cc6101303e081c8c0f8a0111000c840b407aa09750060822dc15a606a7001981aac003601ff034780ef40d0e01350359805ac100e08130351822d4047a06ae80b5c1a9c0d5601ff00958142a026b081705cf400ce0cce0669033981a5c0cea092505b981afc17c2094f0331840b40002066f00db81c8c09e604f5034d806041e9a0291034f820440d65001983318199c0cd20673034b819d4124a0b73035f82f84129e06c1080b81b340002066f00e7806d4202607c1039181f14006603bd01e081a3c026a06db00608006c003206ab06f4831040d1602310349805ac0d5e081304078205c101204f1034f81acc16060bd505698092c057a0be906bc81be4131902bd8357819a40e4e020701a280d4c0d72106b035b4092e0d4606ab039480634140601c9035c814d40ee60889027380906108a0e6e80b5c1d1402d50231800d81aac0db606630333819a40ce60697033a8249416e606bf05f08253c0d8210170000819bc036e07c1039181f14087a0f270617813cc09ea0795034d8060419be021b852680836133a06b280b5c00040cde07c503318199c0cd20673034b819d4124a0b73035f82f84129e06c1080b831040d4e07c106f481a2c04ea01cf00db806d4202607c70391805ac0d3e081104028203c101a06b3035181a6c217e020b035c82dac149a01b1012f83624040e0d1906174081e087a0447057481a4a0363036101b183e240d25016b80db8089c02d6019587fa81a6a02d700010337809d4036a0673034b819d4124a0b73035f82f840cc6066703348404c0f82072303e282054100e0813027981acc0d460ad3021e8111c0d26075901b0826341ffa0cf10131404d6006603bd00888198c0cce0669033981a5c0cea092505b981afc17c2094f03608405c0d9a00010337809d4039e101303e081efc0e4607c504ba83c6c0e3606ed034d82034102a08070409804d40d3d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7f034d840bc000206c1080b819bc0f8207c50019837a40d16001903668073c036a101303e381eec0e4602310347800d4048a06a701b883104185e0393021e8111c12ea0693002d81d640e8a036107fe82ac4026609b1035c8119c023a0107047d8354417d206a30159808ec038502458333819a40ce60697033a8249416e606bf05f08253c0cc6) (ReplayFast.packedGroup 1 0x48b07230029804ac05220975072884294029e06a6811dc1d64053100358333819a40ce60697033a8249416e606bf05f08253c0cc6))))
def a5 : List (Nat × Nat) := [(12,0x14d07c03441520a703c011801c007), (25,0x14d07c03581a20a903c011801c007), (26,0x29a0f806882a40f0071030811801c007), (63,0x14d07c03441920a903c011801c007), (74,0x5001f00f006002000f006102f813c06e035), (154,0x3e01e20d906b03501a2058), (181,0x14807c03641ac0d406883200f0029), (202,0x14807c03200f006102a813408c008), (216,0x1fe0f805782a414009904081e00e2061), (255,0xf807083440f004c), (259,0x2800f805c82a413208003c00ec06e035), (262,0xf807481e00e0069), (269,0xf807482a40f0069), (280,0xa683e01ae0d106402dc1520a604281e00c2046), (285,0x2580f8054829410a0780388134082035), (288,0xf706d03501a6052), (290,0x5922be85342900f8070835c1a20c804302140f0071027812408c0370148038010007), (293,0x16007001840ae055028013c09a020), (296,0xb0038010006102e01600a0041), (350,0xb003800e206102e01600a0041), (398,0x16007001c40c205802a814009a041), (413,0x5341f00d906883240f0041), (416,0xb003800e206102b815409e041), (419,0xb003e01a20c903c015c0aa041)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb73035f82f84129e0663008f840bc01fa00010337810f4003210150818806dc0f8e07c103dd81c8c170606ab00b28054c0d460805040381a7c0286016980bf804860436029101f14047e01fa00010337810f40cce0669033981a5c0cea092505b981afc17c2094f033180064202a1031013a81f1c0f82072303e281a6c101a080704098272c0d3e06a3035781aac02d2011f038c81c6c0dde01370353813f4116e039f03cf832e4037e021b00e14047e01fa069b040381a8c0f8a00010337810f40cce0669033981a5c0cea092505b981afc17c2094f033180064202a07c104e581aac02d21031040681a7c0dee081303578073c035e1013039180644078a03bf01e581a3c0d0e08f1038480ac40576011f0090807140e7e0c8880c8c064401fa069b040381a8c0f8a00010337810f40cce0669033981a5c0cea092505b981afc17c2094f033180064202a07c104e581aac02d21031040681a7c0dee081303578124c102a0f6d013a806bc035a07c700df80dec03860555045c80f8c05ae006704ac80e1c0a1204fd019d81a9c044e089d01b181724127609e481c3c20340f8207c501cf823a406f20d4881bdc199c0cd20673034b819d4124a0b73035f82f84129e0663000c840c4101a069f037b81f14202a0001033781f04139606ab040981abc1eda027503e381c8c0e3a0757009b80f8c1eca06a7025483e3412b10191807e81a6c100e06a303e2800040cde043d0333819a40ce60697033a8249416e606bf05f08253c0cc60019080a81f04139606ab00b48204c0d5e080d034f8124c1eda1031013a8073c0f8e07bb0391805340db2014903538361409fa08b7047481e7c043601bf00e181c740e26075703a681d64038a03e9088381a1c03220f2d013180d26068606b880e1c204c0d5e080d034f820540002066f016881f1c0e4602c1016280d8406c603510151843240d6e0125822981a0a01fb00010337810f40cce0669033981a5c0cea092505b981afc17c2094f033180064202a0f6d081880b4404ea01cf03e081c8c0f8a0125040682054100e081304e581a7c0d4606af035581bdc047a08b5034380efc037e01c300e581c3c0e220713009b81a9c1b0a04fd045b81a2c0f4200fd02418050c032608e9010d80b12024b00010337810f40cce0669033981a5c0cea092505b981afc17c2094f033180064202a0f6d08188404c0f8207c5034d840bc00fe06c703578203c1eb20505034f81aac15a606f700a1807f40f3e06a7007e843340d1500fd83e381f040f8a0afb065b8256200ff06670334819cc0d2e0675049282dcc0d7e0be104a78198c0d36102f000c840540002066f00db81f1c0f82072303e28061403020b6f010d80a441a9606a6800cc00040cde027500db8199c0cd20673034b819d4124a0b73035f82f84129e0663080981f040f7e072303e281b04202e007f000c81c3c0e220713038181c040dfe06a303438202c10120805040381acc0d5e069f034d83fd40d4e03710092810f4185e06c70355806140d920ba107a182a5c0d720e150341806c40d1600fd06cd40496036e007f000c81c3c0e0606a3040481abc100e069b040281a7c1fea06a7040581acc0cc606670334819cc0d2e0675049282dcc0d7e0be104a781b04202e00010337806b40f8207bf039181a4c024a018507a1838dc1c2a0231811d81a2a024b007f000c81c0c0d46080903578202c0d66069301b0806dc0e1e0807034d820140d3e0ff5035381c040d0e06e1036f81c4c0e2206630333819a40ce60697033a8249416e606bf05f08253c0d8210170000819bc036a07c103dd81f1404020215036381aac1c1e08590223830fc0d16068f006a82ac402620133048a81ca40d720109075681a0c0b0606b706c38042e16c61002803fc198c0cce0669033981a5c0cea092505b981afc17c2094f03608405c0002066f0168809d4036a07c703e081efc0e4607c5036e81b9c0dd200350359804940d46080904028201c0d5e069f034d805640d560de9003f81a2c04620429021e8111c0d1e069303ac81d1406c200d5048a826c4043a068300858042404be03f1035b805c40ada08fc8118c01fc0d3600010337806dc0f8e07c103e2830bc06e206a707518086c02c3029101f040496006a06b303318199c0cd20673034b819d4124a0b73035f82f84129e06c1080b800040cde02d101998404c0f8e07c103df81c8c0f8a015500af805840d3606ab04068204c09e608a306f481a7c0d5e068f0345801fc144a06a7011380914087a0231056980e7c070a0797047480f5c04360c4d009280d241afa0a0b00d881ae2069307c703df81f140d060a3b022981154067f06b701a880a66053a0b2e8092c1acc0eb201248122c1abc0d66027500da81a4c0e8a0361004a8098a046306630333819a40ce60697033a8249416e606bf05f08253c0d821017001a81acc02be06ab00aa81a6c101a069f003f800040cde07c103e2837a40d1608a303478204c0d5e06e9036e80b44035e01ab03e381c8c087a01bf045c80fa405260757005f82cec0582068301a18118c0d71007f8000819bc0f8207c506f481a2c035a033e801ac20541016069b0019c05540d45001983318199c0cd20673034b819d4124a0b73035f82f84129e06c1080b81b340002066f00db81f040e4607c5000c800cc00fe069b0817800d40d66081704088202c0d5e069f0351808c41fea068f035380dc409da08c307bd810f412ea0693002981d14053203a9034181bec0ea2098c801ac01fc000206630333819a40ce60697033a8249416e606bf05f08253c0d821017033781f040f8a003306f481a2c003201ad001a81abc101e080905d781a7c0d46068f012280a64067f0795011d80394185d02998333819a40ce60697033a8249416e606bf05f08253c0cc6069b081781b04202e00010337806dc0f8e07c103df81c8c07ce021b00c083944029e0e37035340916101206a30333819a40ce60697033a8249416e606bf05f08253c0cc6069b081781b04202e06cd00db809142025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x669033981a5c0cea092505b981afc17c2094f033180064202a0f6d0818800040cde01b700d78404c0f8e07c1039181f14087a011f0817803f4078a03bf01e581e7c0d1e0687045b82b4c074606a7025580514041e001100bf8086c05220cdf016b82abc12b2070d037b823dc0d3e06b90402821e4198a06a2807ec199c0cd20673034b819d4124a) (ReplayFast.packedGroup 0 0x8fc22dc0d8e0d110353403f60cce))))
def a6 : List (Nat × Nat) := [(12,0x29a0f806882a40f0007), (25,0x1f00ce03c012408e007), (26,0x1f00f106881e008e007), (63,0x29a0f806883201700a903c01c40b0046), (126,0x5341f00d106082a40f0071), (133,0xfd06d03541740ad0500278124085), (143,0x16007c03801a20b8050026412c08804001e00c20500268124040018), (144,0x1f00b805802a414c08803c01c40d2049), (146,0x1fa0f806082f40f002c), (176,0xe805c02c01520a404401c40d2049), (180,0x5201f00c805c02c01520a604401e00e20580280124088008), (280,0x2580f805a02a414a08503c01c409a041), (290,0x5341f00f007003000f005c028013c06e035), (332,0x2f80fc04001f40e206102a8134078035), (415,0x2f80fc07c01e00e206102a8134078035), (420,0x1fc0f804081e00e2061), (451,0x7403601a20c906302e014a0990420120030015)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xefd0359404860cce0669033981a5c0cea092505b981afc17c2094f033181b04202a000b033f81eec0002066f03e082e0c1aae038b0816806ac202607c5027a805c415a60da3006881a2c007a0072807dc01fc0d5606cb0333819a40ce60697033a8249416e606bf05f08253c0cc6000b033f840b4000201b70391805fc052206b3007d81a4c0237011f04ac801140235011f8333819a40ce60697033a8249416e606bf05f08253c0cc606c1080a819bc0f8207c5008f81a2c001e000d055181a9a023f07c103e28047606ee043306174046e0d26000b033f800040cde07bf001e800e40d16068308728162c1e7500fb840581a8c1022069f00db8002c0cfe012b03578199c0cd20673034b819d4124a0b73035f82f84129e06630816809d4035607bf039181d140eaa00c504c6801dc01f6003d0022800e404c2068b034180d5c020f0dc9035b401fe0cce0669033981a5c0cea092505b981afc17c2094f03318002c0cfe102d00db81c8c00fe015300b281a8c10160805035981a7c05220aee803fc199c0cd20673034b819d4124a0b73035f82f84129e06630005819fc205a01b70391800640286069f04088203c0d6606af014883ee2003306670334819cc0d2e0675049282dcc0d7e0be104a78198c0016067f0816806dc0e46018500c180804052206af040b81aca001700010337806dc0cce0669033981a5c0cea092505b981afc17c2094f033181c8c00321031080a8002c0d660817040a82044101606af034d81a7c0d46102f037b8050c00fe043d034981d1401fa068701df8041c041e06ab010080612020f06670334819cc0d2e0675049282dcc0d7e0be104a78198c0032101503918002c0d66080b0351820540d36102f0818820440d3e06f70000819bc00fe043d03498205c0d5e0745007e81a1c077e043503458050c1eda01b703e381f040f8a038b008381a9c1546000f04ac80b5c007a110101f38086c030500fd8384803f2020f000b03598205c0d5e00010337801fc087a069303a28199c0cd20673034b819d4124a0b73035f82f84129e0663000c840c41022069f037b820540d36102f040581a8c202a027500db81f040e460ff501058089c02ae026505f7803ec0d0e00fd83a58263200ff06670334819cc0d2e0675049282dcc0d7e0be104a78198c00321031000581acc102a069b040881a7c028606f708178202c0d4608170357840541eda00010337806dc0f8e07c1039181f140d8e017f07de8086c0d560bf5061781a9c00220959003580b5c07c1000b8333819a40ce60697033a8249416e606bf05f08253c0cc60019080a800040cde027500da8404c0f82072303e2803f40d260759000581a6c101a081504038204c0676069f035181abc144e074501b081a3c00fe09cb035580d1c047a06a7013183614043a022f0345802f415d20095860e804ca00ff01b5034981abc0e8a09b1049282dcc0d7e06630333819a420260675033981a5c088e0435009983ddc0d16011d076880912001700fd034981d640032000103378073c036a092505b981afc0cc6066703348404c0cea0673034b81f1c0f760723008f8002c0d3e081104028203c0d4606af010781d1406c2007f02148111c086a068f0098804cc1eee068b00838047402360ead05f480914012a0687065381dc40395007f8000819bc0032011f000581a7c100a06a301078203c0d5e080d0363801fa0017011f0333819a40ce60697033a8249416e606bf05f08253c0cc6102f000c840c40002066f00db81c8c0286016903518083c0016012100c18061c102606c70357404860f8e07c100904002e0002066f000c8047c0cce0669033981a5c0cea092505b981afc17c2094f0331840c40286016903518083c0dee102f007e81a4c202a0f6d00e7806dc036607c703e081c8c0f8a04290223810d40d1e068b00c881abc1026018500c18141404360291013e80a1407ce02d704ac8003c00160ae101d081aac03860687008d81c24056202bb045a8071c0e6e024700f18063c194a0d5480e1c00040cde06670334819cc0d2e0675049282dcc0d7e0be104a78198c0032101500c881abc205e07230409840c4028601b7008f805a40d46020f00c2814140f8a07c1021a81a2c0dee0f6d00c18086c0f8e029101f380b5c12b2000f01d080e0415c206ab000681a9c101e0e49040b810a40d1e00fd03498073c0f7603ab035b8145409b2059f05f680eec07960345075781ae411ce01c301e1814d407de08b5020540f2e0d6e06af040b81d640002066f016880cf40cd20723016180a9407860d47035c40f0e0a2a07bf03e28173c180a03c18473814a420cd03bb83e381efc0f7607c5015980ac41c520aeb02e780fbc07da0c0481d5c1d6405a201b503e381eec0e46029d01a982d34073702c301bdc3ab4194d01c383ac80b440afe02b302c08070c0d6e029d0133c0d4c0585020f8333819a40ce60697033a8249416e606bf05f08253c0cc6101503e081eec170601c580a981aaa038706f7033a80b5c1c9209590007800340d4e04f9060c83eb2032300010337810d40d16042903478111c0cce0669033981a5c0cea092505b981afc17c2094f0331800642062014300b481a8c0dee011f0817803f40d260759080a80b4404ea01cf00da8404c0f8e07bb039181d1406c2098d015d82ac41ffa0133009881c1c0d0e06b907568041c1c7e0d53065382fa418be0c7300c680874039601710133405a601fa069303ac8199c0cd20673034b819d4124a0b73035f82f84129e0663000c840540002066f00da820240d5e074501b0805a408520447034782ac4026606b9008d83ab41aea068680b4c20240d5e0807008f8199c0cd20673034b819d4124a0b73035f82f84129e0663081780004036e07c703e081c8c0d8e0168808fc03f40d2607590333819a40ce60697033a8249416e606bf05f08253c0cc60019080a800040cde027500d7806d40f82072303e280f14077e03cb03cf81a3c0d0e011b047881a8c10120805035781a7c0e8a036100998032c023d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x673034b819d4124a0b73035f82f84129e06630360840540016067f0000819bc035607c103e28050c16de069f03538204417ea0aa3035980dfc13e6090a807dc01fc0d5606670334819cc0d2e0675049282dcc0d7e0be104a78198c0d8210150005819fc205a00010337806dc035607c103dd812641706104d06ab81a3c024200fb00b681b6401f2) (ReplayFast.packedGroup 1 0x3e0cfe102d00db81f040e4607c500908061412b204f506d180e84001e068a8090c199c0cd2))))
def a7 : List (Nat × Nat) := [(5,0x14d07c0344152078), (7,0xad014d07c035c1a20c8054026412c08403c012408c02400c0030014005), (12,0x14d07c034419007802b812408c044), (63,0xa683e01a20c803c015c092005), (74,0x37715f42800c005102000b404202080e8070037018008804001c), (125,0x29a0f8068832015e078024811c018005), (126,0xa6814009e0410178080018008), (131,0xf807882d415a0a404601f00f002c), (141,0x5341f00f106b834418208403c011008002900c0030010005), (142,0x6b830416a0a004c8220030015), (143,0x7c035c1a20c103c006002a005), (226,0x1f00d603c013c092047), (263,0xf80688298132078027812408e006), (307,0x17007801f40e206e0360140082030), (445,0xb0057829811c071037813c08203f), (461,0x2e00f005802bc14c08e04001c40d8050027810407e030), (469,0x14d07803441800af05301f40e204f026810406e035), (480,0x4001fe0fd07083701b00bd0568278124060)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xda303458038410c1000f8333819a40ce60697033a8249416e606bf05f08253c0cc6000b033f840b40002066f00db806ac0f8207bb03918003c003e1031080a800640dee06d3036881aac0d3e038b040881acc05220efd05b6803461aae0e78800fc002c0cfe01b703608007c0d3e081104028203c101a06b3035181abc05220155009582daa003f06630333819a40ce60697033a8249416e606bf05f08253c0d821017000781c5c0016067f0816800040cde01b700d581f040e4607c5000f81acc0522011b035182024100e06af07d083a8c0d5606a70620813b4071e00d104614046e0016067f000f81acc052206c100db8199c0cd20673034b819d4124a0b73035f82f84129e0663039180554024206af008d8201c20ca012b810a804aa0243000b033f80a440002066f00db8199c0cd20673034b819d4124a0b73035f82f84129e066303918204c20ca050500954046e02aa000b033f8007c0d66029103318199c0cd20673034b819d4124a0b73035f82f84129e06c1080b8003c0e1a102d0000819bc039e01b703e081f14217e06b9009081a9c06e201330100813fc0d56011b01d0404ce02aa000b033f8007c0d660291000781bec0d0607150333819a40ce60697033a8249416e606bf05f08253c0cc6102d013a806dc035e072305b58061c1026046304564048604160dc2808dc1b340cce0669033981a5c0cea092505b981afc17c2094f0331840b40235001f83318199c0cd20673034b819d4124a0b73035f82f84129e06c1080b81b34001e070d0005819fc205a00010337806dc0e4607c5040b8205410160035035781a8c1fea06a7000f81aac1882011b81c980e3c027100fb802981a3a003f0715010082a72001f06670334819cc0d2e0675049282dcc0d7e0be104a78198c0016067f0816800040cde01b703e081c8c0f8a001f034381d24001e06b3040b820541022080b035781a7c0d46070904c681d140d2600fb036680144006a097507fa803040d4e0933045b403ee001e06b3040b81abc0e46000b033f8007c0d0e07490333819a40ce60697033a8249416e606bf05f08253c0cc6102d040581a8c0e12098d03a281a4c1022069f0000840c41eda001900a18046c0d55000f8005819fc003e068703a48199c0cd20673034b819d4124a0b73035f82f84129e06630816800040cde01b703e081eec0e460291007d840c4202a0019035580e2c0262012106ab82e0c030606d9000740486003206ab0005819fc052206670334819cc0d2e0675049282dcc0d7e0be104a78198c205a00010337806dc035607c1039181f141dfa0a5f036c81a2c0242017e8098c199c0cd20673034b819d4124a0b73035f82f84129e06630005819fc205a00010337806ac0f7607c506dc835ac0d16007f86ab8297a0033007f04068201c0d3e06a300a18054c003100fb8005819fc0e9206670334819cc0d2e0675049282dcc0d7e0be104a78198c205a00010337806dc035607c1039181f140d82005105e98405c14be068b01b7810ec073e0c2f0255805ac0d5604ff05314007e0cce0669033981a5c0cea092505b981afc17c2094f03318002c0cfe102d0000819bc05a201cf00d6806ac0f8207bb039181f1401f6101708188007c0d560131040682054100e0813025581a7c0d6606a3035781d5c05220155038182634217e0745035c81a4c0b9209c304eb831cc0d1e068b06698297a0263001f03558198c0cce0669033981a5c0cea092505b981afc17c2094f007d8405c0f1a10310005819fc205a00010337806dc0f82072303e2804c4026606b304088202c006a069f035180614027e0703035380dc4188204ed042d80e4c02730f130347404ce0cce0669033981a5c0cea092505b981afc17c2094f03318002c0cfe102d0000819bc036e01ab03e081c8c0f8a07570148805fc030206e90099843520263001f03558199c0cd20673034b819d4124a0b73035f82f84129e0663007d840c4202e000b033f840b40002066f00d581f040f8a04f5009881acc0eae0291009581ba400e20133852f81a2c06de043b0617404c60cc606670334819cc0d2e0675049282dcc0d7e0be104a78405c0f1a10310005819fc205a0723040b8202c0de206af035181a4c0e06074503aa82632025706670334819cc0d2e0675049282dcc0d7e0be104a78198c206210170005819fc205a00010337806dc035607c1039181f140eae029100c18053c0d4e037104618216c01a3068f006882752003f06630333819a40ce60697033a8249416e606bf05f08253c01f6101703c6840c40016067f0816800040cde07c1039181f1402b20131009580804041201fd035781a9c102e080901b881acc0d4603a1042d81d5c0e06001f03478263400a60f1a8095c0564003206670334819cc0d2e0675049282dcc0d7e0be104a78198c0016067f08168000404ea01b7039181f140302012b014881abc0d660811040581a7c0d46013f0381808f4027206a7013281d140d260141049982b14152a06b88098c199c0cd20673034b819d4124a0b73035f82f84129e06630818805640032101703c68002c0cfe102d0000806dc2026072303e282034102a08070409805e402f6069f035981a8c0d5e0dc303ab81c0c0d4e098d07af81d1412660692800cc199c0cd20673034b819d4124a0b73035f82f84129e06630005819fc205a01b7039180064102a0813035981abc05220130807dc199c0cd20673034b819d4124a0b73035f82f84129e06630005819fc205a00010337806dc035607c1039181f140d821015007d82034102a08070409812ac093a069f035981a8c0d5e104d00a181d5c0522068f078a81a2c1b460db903cf81aac041e013181008061a01f706670334819cc0d2e0675049282dcc0d7e0be104a78198c0d8210150005819fc205a00010337806dc0f82072303e2801fc0d56038b007d8003c0db2003d00c281a2c024304f506d14003e0cce0669033981a5c0cea092505b981afc17c2094f033181b04202a00010337801fc0d56038b03658002c001d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x675049282dcc0d7e0be104a78198c202a01310355808f42062080d034f840b40002066f013a806ac0f8207bb000c81424093604fd019d839e40d4e069306ab8089c139e0a5f044e81a0c0d16001f81b183cea0033000b033f8003c0d360815035981d5c0002066f00d5819cc0d2e0675049282dcc0d7e0be103318199c0cd2101303e081f1415a6) (ReplayFast.packedGroup 0 0x66102606af040381a8c0016067f040a81acc0eae06670334819cc0d2e))))
def a8 : List (Nat × Nat) := [(7,0x14d07c03440f0049), (12,0xa683e01a20c904b01e00d0006), (15,0x6082d415a09904081c40c2040), (63,0x128054029c10e06801a80c0052008), (104,0x31812c08e044021c052027), (125,0x1f00b603c00a404e007), (152,0x14d07c035c1a20c904381e00d0030)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x18b0862405c60dd600ef03ab83f8a02db0f6d03c68198c0cce0669033981a5c0cea092505b981afc17c2094f081581a8c02d702af00b4c093416790165880b8052402af004707e9404e60cc606670334819cc0d2e0675049282dcc0d7e0be104a7840ac202e03a701db819fc12be011b8073801ba020708df034d402661282102b04d3401f6202e103103c68006c02be0e1a800fc23c40e120eec800cc17bc0be20b0503574003e0d060b0f003e802640106089b00818002e16f6068a8000c199c0cd20673034b819d4124a0b73035f82f84129e0663080981f1c0e4601ad00d78073c0002066f0005819fc205a000f034d82034102a0807040981a7c0d6606a3035781d5c00320703008d80d8406860363034981ae4003e0463060681a0c0d1e06fb04c6817240e7e0739012b81a1c161e02b106a14046e0cc606670334819cc0d2e0675049282dcc0d7e0be104a7800640d82101703668002c0cfe000f034d820540d660757040981abc100e06a3040681a7c205a0001033780b440356033303e381f040f7e0723008d81a4c003e013902198110c084e068b003b82ce400820683051281a9c02a60a59016181ae4056201bf0343839f408ca06c3035b82cbc172e082104624054e0d0602a5014e831f40d6d014f825180e7415a10139808d81a4c0cc606670334819cc0d2e0675049282dcc0d7e0be104a7800640d821017000781a6c102606af040381a8c101a069f0000819bc04ea101303e283d7c0d4e0227009c8142409e6089d00a0c08f40d550139800f8198c0cce0669033981a5c0cea092505b981afc17c2094f000c81b04202e000f034d8201c0d46070303668002c0cfe0815035981d5c205a00010337806ac202607c103e28275c073e0ad3034581e5c01820a5f04ba80a4c1535011b83318199c0cd20673034b819d4124a0b73035f82f84129e001903608405c001e069b0005819fc0002066f03e081f140676011b00758035c073e036f03454046e0236000f034d820340d3e08070351800640e0607230005819fc102a06b303ab8199c0cd20673034b819d4124a0b73035f82f84129e066308168204c0d5e074504c681bec0d0606f9019d81b04202e00010337809d4036a101303e081f141eee0c5f01318089c0d4e037104fd8302a0237000f034d820340d3e08070351800640e0607230005819fc102a06b303ab8199c0cd20673034b819d4124a0b73035f82f84129e066308168204c0d5e074504c681be4067606c1080b800040cde027500d5806d4202607c103df81f1413ae068b006b8007c00ee0041051281a9c044e0347013181aac18be09bd007b8094a003f0019000781a6c102606af040381a8c102a06b30005819fc0002066f00e781f040e4600590029806fc0d1e0cdd04de81aaa0033000b033f8003c0d360815035981d5c102606af040381a8c101a069f0333819a40ce60697033a8249416e606bf05f08253c0cc6102d0000819bc04ea01ab00da8404c0f8207bb0391840c4202a06f7000f81a2c007a011b000c8142402720745006b8263400ee070706ab835ac0d56023d013180874045e0be907bb803dc1ada0252809cc00040cde000f034d8046c003205090333819a40ce60697033a8249416e606bf05f08253c0cc610310005819fc003e068b001e840541eda0815035981d5c102606af040381a8c101a069f081680b440356033d03e381f040f7e07bb039181f140d260d6d0347802fc00ee0d570027835ac037e0687035580b0c1f96023d015280a740d0606b7022982d7c07e206b9048980bb4104209f08099c3fac13dd011b8333819a40ce60697033a8249416e606bf05f08253c0cc610310005819fc003e068b001e8003c0d36080d034f81bdc102a06b303ab8204c0d5e102d0000819bc035a01ab03e380d8406860363034981ae4181a05c9034781a1c017e0b14800cc007c0d16000b033f8003c0d360815035981d5c102606af040381a8c101a069f013a806d4124a0b73035f8198c0cce06690809819d40ce606970391800640d260745006b8098404be0f770795400660cce0669033981a5c0cea092505b981afc17c2094f0331840c40016067f000f81a2c007a000f034d820540d6600190149820340d3e06f7080a83db4205a000103378046c0d56011f0247813cc12b2013180a6823a2023706670334819cc0d2e0675049282dcc0d7e0be104a78198c2062000b033f8007c0d16003d000c84054001e069b040a81acc0eae081303578201c0d46080d034f840b40002066f0168809d4039e01ab0391808f4156a089d03888089c194606a701618304c056201bf034781a1c017e0bcc800fc003c0d36080d034f8199c0cd20673034b819d4124a0b73035f82f84129e0663081881bdc202a000b033f820540d660757040981abc100e06a30000819bc04ea01ad03e381f141b7206ab011e804c4003e0683001c828d40256069306da811440d4e011b05bd404c6001e069b040981abc100e06a3011e8002c0cfe0815035981d5c101a069f0333819a40ce60697033a8249416e606bf05f08253c0cc6102d0000819bc04ea01b5080981f040e4607c50102807ec0d4e037506da80e7c0d26043b03a280d84131a026307bb81c1c0243021d06f540066001e069b040681a7c0cce0669033981a5c0cea092505b981afc17c2094f0331840c40dee10150005819fc102a06b303ab8204c0d5e08070351840b40002066f0168809d4035601b503e081c8c0f8a01310355808f400320389034783c54215e068b034180484003e01fb035380dd41b6a039f0349810ec0e8a036104c6826c404c60e3307bb81c1c08b6021d01178362a003f000f034d8204c0d5e08070351820540d6600010337809d4003e06a706da81a4c0257074501b082ad2003f000f034d8204c0d5e08070351808f4102a06b3040681a7c0002066f013a8089c068e089d000f81a4a0243000f034d8204c0d5e080d034f820540002066f013a8142409fa033b035381a4c1e76011b811382c14113900198007800640d35) (ReplayFast.packedGroup 3 0x2538779809360dc2098a8123c1b940dbe089100384091604d20fed04c7408be0cda069503f5840d40a1a085d010ec206c0a8102158289836720413010f079e4081611a20849040f839c421d6104e80f1c13bc1d8901cf872c826cc05f20adb035480b740d760c91067681a7203970e5900e3c324421b6069c80e1c29a40d3901b780018430a0367027300db838ec04c901af837d83fca035b07e303f28408420060eef0468406460d02018f83aa801c2030b069502ad815840d760dd703424060e06c205cd06938343c1eb6068e80bfc37e417ca1002809dc1fac0cfa06eb03db81c8403020b6b062c81b9c092a08f5077c83d4c0276067b048f81a0202e306eb007781d5c02e2))
def a9 : List (Nat × Nat) := [(0,0xa683e01a2078), (5,0x10007c03041780b004c81e0080034), (7,0x10007c03041600ae05602640f006c02000ec06e030017809801c00c), (12,0x10107c0304102078), (15,0x5701c40c205002780f806002f0130064018005), (62,0x15a015006802b813c07003701800a4014004), (76,0xb2457d2b4046013005802b810406e00a), (129,0x14807c03200f006802c015409a008), (141,0x12805401a00820300148090032008), (144,0xddc57d05101840ba04d02100e804401e), (149,0xb003800e206102c015c09e041), (152,0x7403601920c6026812008a005), (153,0xfe078039819c0c105802bc14c08e03f81c407e02e), (156,0xf805a82b414a08403c01a0088041018006402800c), (157,0x14807883841ae0c8054028410a08003401600a004901c00a0032007), (160,0x1f00d603c01840be04f), (167,0x3641a20c905c8290132085), (169,0x1f00c1058029010a07803881b409a02c), (171,0x6602100d805c02801340880350168050010005), (178,0x56806602100d805c02a814009a0350168050014008), (180,0x33810c07f037015c0a004f0130064010007), (181,0x33810c07f038815c0a004f0130064010007), (182,0x1f00ce04281fc0f007102b814004c019), (184,0xc805402600f207103401600a00490148080032007), (191,0x7f83ec1cc0e40510278138092), (193,0x28010007f83e81f00f1077037818007e0388184082036), (194,0x2800fe07883b419a0c003f01e4070020), (199,0x9402a00d004101c00a404c008), (200,0x12807f02a00fc06802080e004c008), (214,0x8003f41d80e607203841740b5051028412407c), (215,0xa4814009a041016806401c008), (217,0x14907003300c205c02c014009e04d022008001e00c), (219,0x8c02600b004101a8064010005), (225,0x7f03e41e20d806202200fc048), (227,0x1fc0fd07c026410e07e03c816006a018), (229,0xfe07e83e013208703f01e406a018), (231,0x2f00fe07c038413208504001f80f206802080e006a018), (241,0x7403841ae0d0064828810e048), (258,0x10007e83d01d80e106e03601a60d005a82480f8052), (260,0xa003000fa06102080e005a020), (266,0x3841ba0d5056023410e00c), (270,0x8003841b80db06c034c1a00a0), (279,0x10007f03841b00d5068031016e0b505801f80a8040), (290,0x58413005802800e006002000c8030010007), (291,0x2a00d005001c00c005202000b8030010007), (294,0x8c81400600270100030010007), (297,0x11905401a00a004601c00c005202000b0030010007)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x681014a803a40d2a032903a18187401de0281030f80c0c1f1e02690135800c40dca00728181c1a0401de061d03a180a540422076d0335819b40cee0699033c824fc16e606bf05f08253c0cca102f018140ca61282037107d940a0601d20695000481a04052a066b0336819dc0d320679049f82dcc0d7e0be104a7819940d9610310240813ec0cb6021103b6840bc0e86061d007780a041f1e030381ad80d3406be06b5035d820540a9a07ff05d98426c20de06a103428059c0e9e02c7837d8094a050306810335819b40cee0699033c824fc16e606bf05f08253c0cca06cb0818809a404d6002f001880df40dca0e8b003881e940323074f0342403a600120681014a819ac0cda0677034c819e4127e0b73035f82f84129e06650365840c40cb6021103b6840bc20320755007481d14171e02690135801bc0322061f03708263c0dfa09b9051281a34219606708004c19ac0cda0677034c819e4127e0b73035f82f84129e06650365840c40cb6021103b6840bc2032101302a9818bc0012026f034a81d14171e026901408111408560671054381a420503048101f081f0c0f7a0a2d07af82b3c04e3037d07d5409be087e0a6c8004c196c0422076d033b81a640cf2093f05b981afc17c2066d033581994202603ad01d481e540d1a06850004825041f660445074d81a541aee07210109c438c04e20b8e8004c0ea40d0a03ad034681e540c3e062f02a9819ac0cda0677034c819e4127e0b73035f82f84129e06650365840c409020655027d8196c0422076d080c81d0c001206bb02cc82d84113206a1037d8084c171e0f8f034a80d6c06be07fb021f81ad415aa086302e083a5c1066084505f54084e01c6061d0335819b40cee0699033c824fc16e606bf05f08253c0cca102f013480914150e0fdd07f481d440e8e0691030281ab40d2a06890045c169c121d000983468038c0c3a0743032d808440eda066b0336819dc0d320679049f82dcc0d7e0be104a781994205e034d033080b740226000907c780a04050e03350134809bc064a09ff0543802a40f0a063b03c5800560ed20ec68004c195409f606650335819b40cee0699033c824fc16e606bf05f08253c0d1a102b03a18084c022600e3016e81874043210170240840c40cc2008b01a681db4002a0f8f019a809a404d60e5304ff800bc21960a8707f481a840cbe029f000482cec0d2206ad040681e9c178606b5074581a0408560fa70765815340ffa0bc701d880a5e107a0bd8800ac19ac0cda0677034c819e4127e0b73035f82f84129e06650346840ac0e86021300898038c05ba061d010c840c4202e06390471808b418aa06a103d3800540d020e07000483a2c0353082b076640056045a08e3062a812040d42080d03d38130c10760655027d81874069a02dd00718084c0e86076d033c819b40aa6062f08378059c035202c7018180c04052e001504fc81ad2052f0655027d8120407620795054c8423c047f048d05ec406a6090200e30332819ac0cda0677034c819e4127e0b73035f82f84129e102b001783fa4001206ad074582a64091a0c748045c1a3405ba00e300898084c0e8606650335819b40cee0699033c824fc16e606bf05f08253c20560619032d808640352023f080b8022c0d520229045d83c7c0606017b0548408fe04260681014a842620433000300238223a0117051303258194c0c32021303a18022c076e0c5480d4c1d0c0d42022d01a680b74043202a7011f805ec121a0339018c806a413fd023f811681db41db20e05013a806a60cba08a08045c1a34073a06b901a681db405ba02190071806a406060a91017e80a2c052e017b00ba81ad4002a03a903428022c1f7e06a08045c1ae40432068d018182a44051606b5013480d340eda023f00458144c11c60f8e811fc193c1851008b834681ae4073a034d016e8086401c60303017e82a44052e0175014581ad4002a03a903428044c0762032900458248405560c54800ac1ff4102a066b0336819dc0d320679049f82dcc0d7e0be104a7819940d96103103c6840ac20320add034883604002a0f79082f825bc0e0606a48045c0ca40d1a06b9016e80d340d0a01130193827fc04520269004581204127e0b73035f819b40cd606650809819e40d32067701d981e5411820e6703b5813ac09ee0ecf0356808fc168d03b78335819b40cee0699033c824fc16e606bf05f08253c0cca06cb0818811e40d1a06b9016e8038c2056002f07f4800240d5a0e75027582d4407620a9902e18168a073b06b901a68038c042607430332819ac0cda0677034c819e4127e0b73035f82f84129e102b080c8182c052a090d018180c142196002f059d800241a0500e7835a81dbc0c42063103178154c0c46035301a380b3405aa02cb007381ac4210605f303a2808240d52108902248221c0d1900e7808780a7c0e9e06790336840640cd60677034c824fc16e606bf05f08253c0cca101302808039c0e42071503a083fec10be0941001c81a341c1e10168073c0d4c021e074f033b81a640cf2093f05b981afc17c2066d03358199420260ee104d88422401ce0691034680e4e2146094081b0c18bc1026050102a9818ac06af05e307c240d1e0d6a0291086b40d160bb20b3081a1c1ac40cda107b034a40cf620560edf019dc00c4002f0017081840c46128207e9080c812bc15a60dc10176c1e84200902c38817803b4202e103103c681e44002e015903e481c2c12dd00ed836581bd4150500058340819e40cda100d01f0819ac0cee0699049f82dcc0d7e0be104a781994205e067101d684164200a0c6307a781a4416e2000504a984302018f067903368031c01da00e7034881a040ffa100d0157c153c20b1029385b580ac41fbd028f814583cd41ea202858532809f60da60aca80c0c40ac060603110017800c403020a6501fd4098e051e028d067b81a0204c3102b0790803ce1fd210308069c19e40cda101907ad803cc01a600ef034a81a440d0207ff012bc154420b101db87908076c1425025381238094c0061) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x695017b80d6c069a035f05ba81fec087e026f035a81aec1baa0e95030f820541d2e0599084d821cc193a0adf05f5817040c7a044f05768211c000f0007020a401ce18c6065b03b6819ac0cda0677034c819e4127e0b73035f82f84129e0665081781a04052a00ef001883e3c06b6034d01af81ad40d76081502a681ffc17660e97084d81a840cbe0685064581d3c00720e648018c1a0401de0295030e81d0c18c6066d033c840140422076d0335819dc0d32093f05b981afc17c2094f0332840bc04d2026b0139800bc00620f37036b81b540c0a074900c3801cc0d12016707114002609f6065b010881db40cd6066d033b81a640cf2093f05b981afc17c2094f0332840bc202606cb0240840c40012) (ReplayFast.packedGroup 0 0x3a6205e101905c783e3c04ca))))
def a10 : List (Nat × Nat) := [(2,0xfe07402e016a0b005602600fc05502480a0048020), (3,0xf405e02e016a0b201a006402a005), (4,0x1fc0f906a832410a07e03c81840b8049), (10,0x16407b03901a80cc06402100d8066022), (11,0xad005700c805c014004), (24,0x5841fc0f906482a010807e03c8184092019), (57,0x7f03e41920c105402100fc0790308170092019), (69,0x7c835c1820b705782a412c036), (99,0x7f03e41e20b503f0104072019), (105,0x7f03c41920b503f01e4072019), (115,0x3f81f20f006482a40fc07d024810405a029), (116,0x15a02c00fe07c83a01c00d806a83241520a204c024810e08403f01e40c205c02c01400920280100064014005), (118,0x8c815409202d0120050010005), (121,0x15a023009803c815c07002000c8028010004), (192,0x2b405e419009803401600a004901c008003200a), (200,0xfe05601f8062029), (212,0x1da0b405602a014a029), (237,0xd404c01e40e805c02c015409a0380100064010005), (265,0x70030010007903081700b005002080d405a020), (268,0x5a02600e805801e00e006a02d0100064010005), (287,0x3c81d40e406b832418e0a2), (297,0x15009803401600a004601c00c005202000c8030010007), (299,0x3c41920b805b82d41600a90510248110028), (304,0xad011804c01e40ae05501c008003200a), (305,0xfe05b82b411008503f01e40e2069), (311,0x3e41d00c10548290110028), (312,0x2300d504c025410a07902c0104032008), (318,0x4c01600a004501c00c004001900a0038010005), (322,0x52019009803401600a004902280e006002000c8038010005), (327,0x19009803c81c40b005002480e006002000c8038010005), (329,0x6402000e206c03401600a004f02480c005e007), (331,0x1e40ef07303901960a2), (343,0x3e41e20b805b82d41600a90510248110028), (353,0x2b404641a00b0052828011005702a812405a026012006402800a), (355,0x2a013006802c014009a04601c00c005a0290100064010007), (374,0xc7051025c124084), (392,0x2c915f41d00e106c03401920b80510248090018), (404,0x2c915f41f20d5064830410a018), (413,0x15a023009802c015c07002000c8028010004), (414,0xad011804c01600ae05501c008003200a), (417,0x3f81f20c905481f80c0040), (418,0x7e83e41d00e106a8324170078), (419,0x2e00fe07801f80fa050024810405a029), (427,0x7c83c41d00e106c03401700b005782880f0070), (432,0x3e41e20e106482e01600af0548288092029), (457,0x5922be83841920b705a8288124018)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x523086d84014202a0e1103c980bbe1a6602eb825980a06092206ac8134c1d040d2a072103a1819b40d62050300f881ffc102605ed081b810cc0d1a0e0d035c81aa405be043d0213823941de2081900168009c0056071d038c809a40d0a003707038348c16ca06bb06c08116421b60b450884809ce204a04708134c1d040d2a074303588140c03e208e503f0819e40cda101900158009c1026072103ff817b4206e043d021981a341c1a06b9035480b7c04be0427077882064005a0023038c8409c08e20feb01348381c1a4606bb06c08436c168a11090812409a60f6a06a90350808d40d22026506b1811a40a460803048e409960f6a071d0388819e40cda10190335819dc0d32093f05b981afc17c2094f033281eac080207b30802840541c2203f7035281e6420a604b2812fc1a340d2a06b1047283bc410320721033681ffc0bda1037038c82e8c0a3606bb070381a14160207a902b08409c0fc203f30108c11c403eb08030801407c60e8606b102818204c005a00270011800ac0e6a073b034a81c7c0e2a07210335819b40cee0699033c824fc16e606bf05f08253c0cca1013035a82f8c08820e0d05398179c068607b903fb81fc414b60685034482064208201dd0046807d4059202110354809541faa051b035d80a7c14f20b35015880ad40d1a06a504fe814c40a66103b035684144201e09dd00e8811cc0b3a01f1022f83b4c1e0205bc812ac0b24035606b503a181ac41026071f038e819e40cda10190335819dc0d32093f05b981afc17c2094f033281a84054602350162826a4056202b500a5805240d4a09fd0259840c40912048b052181ab2042302c900d581ad40e8606b102818204c0e3e06790336840640cd60677034c824fc16e606bf05f08253c0cca0c7f05cd814640d7606a1076c829e4090602b1015a812cc0d4a09fd02448122c0d5a0a43080a407de0e8606b1034a831fc0d76081300168008c18c6066d033c8401409fa068103908406416ce02110350808e4192a0ca10256812bc0d4a014d03d08124c03da0dd9035c811040bce0e2101d2407b60d5a06b1040981a540e42066d03ff823940bda0e0d0127800c4206e06b900fb8109c1b0201ec811cc1ac40d2a066d014880a540d6a06b903ff8383204230b670358813f4192e0a550148807be0bda06b480bcc318c0cda06790802813f40d02071d0390840640cee0699049f82dcc0d7e0be103358199420260f9306b681a340d220f1505b3805e4101a0479064b841bc052a07a1035c8110415a501798336819e4200a0681038e81c640cd606650809819dc0d32093f05b981afc17c20f9303468406409fa0d6d0348802fc18c6003d003b8355c009e068903d5835ac0fe20f1505b3805e40d6a081500c480a540d72044100e9c17941f090189835081ab418c6066d03358199420260677034c819e4127e0b73035f82f841f26068d001e84014203204fd06b681a440e3e0719038a81c84194204ad0257832fc0d4a014d03d08124c0882108b035c8072c12b2096904b1836041cb206bb071282afc119a00ff039682fa202f306a1038e819b40cd606650809819dc0d320679049f82dcc0d7e0be107c981a340d020c6308028406409fa0d6d034883c5416ce00bf001e81c7c0e320721048580a340d720441087c82b4c197e0faf03d08204c0d7608e9035880a74045a014d07e9403860cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c20620681038e81c8420260f9307af8310c0d1a00e10727403d60d62071f038e81c8409f601ab01648002402a20a55028982d540bd200f5035a827e4057e068502b78308202a30813038f81c540e4206a1007a83ea40062088500a3c15340d6900f582f1817a401d30e33035a400c60d42071f038a81c841f520bcf00d1822140d0a02a9048181ad2001306b1040981c7c0e2a0721027d80624052206b505aa8178c0d420fa905e78068c1dae06848001c1a040cd6066d033b81a640cf2093f05b981afc17c2094f033281b342062078d038e81c8409f61019080982dc402f6015100b78050c02f200e303508000c0d620a5507238144c0bce05b303ee8136c0d2a04d9040d813740e82073d039b81ab412820edb04d283f8406da06910346841441e2a024900e9807d403e50003827d819ac0cda0677034c819e4127e0b73035f82f84129e06650366840c401c6054d035a815240a8a01430350805e4028e016f00bd81a040f36078d038e81c842032101303a181d140e7e073904a083b6c134a069507f080e040716069107d9811040d1a06ad078a80db404d601f5016482b94128606bd0496824bc17b60931049a824e4128e00030004807b41d4a0e1f011c803a40d490009838f81c74127a02f1017780bac1292094d02ca82af40b7a05eb04644000e0d5a017900b7836040006025500f64000e0d0202950336819ac0cca1013033b81a640cf2093f05b981afc17c2000304a08002418c61005027d8196c0422076d04a7840bc20320b8f034a83ecc1f260d6d022081f9c1716036d034682b4c17ea00df001e826840f42079b01c081ab41b020031038e81cfc0e720f090037805bc028601f500f781a841d4a01ed03b981a941c3e00e985638414200630b8f034a8097c0062035b03ff81ad201c7067903368406402860adf0039c20340d41003185c781a540fce044103368097c04ca035b01af808f40d6a0897044a81a94102a002f87f5841e200070009032d808440eda00030018801cc171e06948001c18740e8600090631819b40cf21005010881db40cd60677034c824fc16e606bf05f08253c0cca102f080c8154c0c5e00e901348000c1f56002f07ca81a5401ea00e3034881fec20b2068c8001c09d40aa604fb033c819b420320003036b81b3c0d1a0fbb021b81a1420ae068907d181a94100e04890837811e40d420bcf05118425c0d7606b50077c1ff41d2d00e983178154c0c3a074300048318c0cda06790802813ec0cb6021103b6819ac0cee0699049f82dcc0d7e0be104a78199401d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x427001681c740e2a0679080c8417414220c6307b08053416ee104b018280bde1b0202fa8134c1d040d2a072103a1819b40d62050300f881ffc102605ed081b810cc0d1a04270348810f41c1a06b9047283bc4103200270011800ac0e3a0711033c840640cd60677034c824fc16e606bf05f08253c0cca06a9016f8097c0d4202350134841740fae) (ReplayFast.packedGroup 1 0x181c140c03e207ff0409817b4206e043d0134831fc0d76002b038c810cc0d1a0027070681ae405ba0e07034282e6c0d42))))
def a11 : List (Nat × Nat) := [(1,0x7f03e41aa0c906302a012e08703f012408a021), (4,0x14c07f03e41aa0c903f01f40d20600248110052021), (23,0xf1068033c18c0c105f82e816c09e04e024811c04e), (24,0xa604001fc0e807083601a00cc03f01f4088021), (57,0xfe06883240fc04c), (112,0x9403f81aa0c906082a013208503f01a0042018), (113,0xfe07403601920c603f012408a005), (116,0x17007f03c010007e03e81a009a029), (119,0x3f41f20f10760324152070), (122,0x9483f81f20d506481f80fa0600248110052021), (163,0x1fc0f907483240fc070), (168,0x2e014c07f03e41c20d806603240fc07d0340110052021), (188,0x4a01fc0d5064830415009904201f8042018), (196,0x3f81d00d606a83401980c9060826410807e02400a4042018), (233,0x7c83c41d00d806803041700b005782880f0070), (246,0x1fc0f107403601ac0cc06482640fc07d030016009e0460220100042016), (247,0x2020fe07083040fc070), (248,0x3f81e00c904c81f80d004802000a4042019), (250,0x1b40bf0558278138092), (251,0x3f81aa0c9054026410807e0348100042019), (264,0x4001b40c105e02c01560a004f0270124040), (284,0xfe06482640fc0690300124080029), (298,0x12907f03c01ba0d8066032411c07e034015409002f01680a4042019), (303,0xfe07883601a00cd05a02a011007e03a01a00c004001c00a4042014), (306,0x7f03601a00c905f82f01600af05682a011e07e034012007003701600a4042016), (308,0x1fc0d406482640fc06802400a4042019), (313,0x80036819c0c105e02c014009c049023c10c040), (320,0x1fc0c906381f80ac047), (373,0x1fc0d8068032418808803f0158090047), (375,0x1fc0d8068032418808803f012008e007), (379,0x2f00fe07c035816c07903a01a00b0038), (385,0x7f03841920c1050026412408e03f01a00c004802000a4042019)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9ab00a5807b40d6a07ff0612838340b1a068d035c83f3403df01e106ad407b60d4206a905b381a54051a06b90220843ec0b6e068502cd8332c21c1002383a181ac41026002b05b3819e40cda1019028181c840e8201590257812b40d2a002d00138008c047201ef0838839a40906100500fb812240926103d03fd810f40d4a01ed035c836cc0d6901ef835082d9c0e3e07150354808cc0296037500ea807840062088500f740dd616ce03b6811cc1d0c0d620813001582d9c0cf2066d080c8140c0e42074100ac812bc095a069500168009c0e6a073b00a2821b40d52047b080281e74220a068501ba808e4076f02e3016d81a340d72043302f382eaa06eb0685063182d9c0d62071d038c81c84127e0b73035f819b40cd606650809819e40d320677011b808841f860ef105f48179c0d6a0101035c80a34053e0fc506ec8012419bd0239863181aa40e32071505c883c0c009201f1866f81a0202b306b102818204c0d2a066d011c81a04207a07fb021e81ae4206e028b00f74051602f6047d0256400ae0e8606b102818204c0e82069500168009c0046002b038f81c440e320721033c819b42032066b033b81a64127e0b73035f82f84129e066500ac81a04207a07fb021e835840d721037035d817b40be206b505f1807c406ea0617028981aa413ee02db018a80c6c03aa09f900b78051416e20685080b840c4188e060904b940dd60e820743039081ac40cda0813028181a5402b20681081e81c7c087a07fb081b817b417c601f1030a81ad40be20d61035d81ae4005a002b038e819e420320375018d827e405820fb703428315416020b87080240dd60d72090d04e880be40d1a06a90158c0dd404d3047907b8407c60e820743039081ac40cda0813028181a5402b20681081e81c7c087a07fb081b817b417c606b502f8835840d7606b900168009c0056071d038c819e42032066b033b81a64127e0b73035f82f84129e0665035080a7410a6031b04868274405f2068d03548186c1b1e037505a981a1403e20a2108028318c0f3e0ec9060f407c605a20023038f81c440e32061704ed8322c02de1017081881e34075a0987030480fa202b3074303588140c10260741034a800ac0e42066b0336819dc0d320679049f82dcc0d7e0be104a78199403e2060b013481a3408660159035d822f41746087502f083094177206a9035081fc4135606b503428292c0d1201ab0820405660e820695013481a34086601f1030581d0c0d6205030409800b4004e0023001581cd40e76071f038c81c840cd6066d033b81a640cf2093f05b981afc17c2094f0332805640ffe07f703f881ad40d0a0689014f8410403ba02c904fc83c0414f205f1035c80ac4135608a703528185c10320b81029881ab4201e047307f580edc0a36036d080d816740d220ddf0178c0bc40b7903b780d581c7c0e2a066b0336819dc0d320679049f82dcc0d7e0be104a7819940d420bcf0645805bc202e103103c68290a06db06b1049f82dcc0d7e066d03358199420260679033b829540a3606a904ee8414202b30741034a809a40d1a043303a181ac40a0608130016800ac0e3e071d0390819e40cda1019070680db4206e06b900ac817b40be206b5017c80c6c13f20853034280df6160206a08134c07c40c16074303588204c0e8206950013800ac0e32072103368184404d206bb01d28383406da015901be8381c1422068481d2c1c640e2a07ff03fb81ad40d0a039d801b80a7c02260bd08134c07c40c16074303588140c10260741034a822f41746087102f081aa40d42013f013481ffc0fee06b50342828ac071f01ab0870409a60e8606b102818204c0e8206950390819b41c1a036d081b80df4084e0269034840db60e8606b103a081a540cda0e0d035c80db405be02dd0354831fc0d75036d80f88186c0e8606b103a081a540cda0e0d035c8182c0a0608130013800ac0e3a0721033c840640d1a0433081b821d40bda05f1035d80b6c0d520d8f01ba80db420ba038f034282c0413f6044b03508318c08260143002283c22071f068d035480dd40e820695021981c841b1e06b500f88182c0e8606b10281800ac0e3e071d038c819ac0cda0677034c819e4127e0b73035f82f84129e066504fc80b2400de10c70303800e40d220413080b80e0c201e0793058f40db60d6a071f038e81c640cf2066d080c81ed40f36100504fd826e40d0a0b850475827e202b307b503a181ac40e8206950336838340d7201f103058140c1026002d001581c7c0e3a07190390805640d1a0433081b821d40bda05f1035d81ad405f20305018d801bc13f20fb70303828040d09015983a181ac40e8206950336838340d7201f103058140c102600270011800ac0e3e071d038881c640e42066b033b81a640cf2093f05b981afc17c2094f03328184406fa06cb03c6809a406da1031034881ab4084e0159081b838040bda05f102f0801440d6a06bb0344828bc1e160e07084081ebc054206a10342831540a1e107481bec07c40c2206b9030581d0c0d6205030409800b4004e002b03a081c740e320715033c819b420321005063183d8421b60143035d81a8421fa025f035a40db603e2061103a181ac40e8206950336838340d72060b02818204c005a0027001581c740e3207210335819dc0d320679049f82dcc0d7e0be104a7819940d961031013481a44084e038f081b817c4115e0059002881a2405f21081023080c2c0c26030382118183c014d02698335819b40cee0699033c824fc16e606bf05f08253c0cca06cb081881e340d7201f1030581d0c0d62081303a081a54005a0023001581c740e22071903908384400a60c850457817c4114d01f183a181ac40a06081303a081a54005a0027001581c640e4206790336807c40ffe08e502f683bc41c1a1037040c81ae4084e043d021981a440d1a0269063f8145c0d7602dd070381a14060607b503f08409c2006047108198200c0d1203f701f982cac0ab20d8104898442419b1030383a081a540e420743033680c0c0d61) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66d035c8436c192202950145840140d1a0dcb035a400ae102606790336840640cee0699049f82dcc0d7e0be1033581994202604ad0188811040d7210db08028342c004f0797069881ab20047071f038a81c840cf2066d080c81d0c0e820027001681ac40d2a08130281800ac16ce015902568008c0d7608bd06b082e8c10e205e1035481a040d42) (ReplayFast.packedGroup 1 0x1f780be805d402b206430016811041f6606490569816dc1fce05fb0271818040c8a064700ea807b61a6e06ac8016c05f40cf2))))
def a12 : List (Nat × Nat) := [(17,0x1fc0c904c81f8042019), (19,0x1fc0e106f83581920c504c82140fc018), (21,0x7f03f41d00e106f83601920c104c81f8090018), (22,0xfe07e83e019209903f01a4092018), (162,0x7403601a00cd06482200d2045), (172,0xfe064828013207e0348180092040), (246,0x15507f03580fc07602f016008c016), (247,0xa683500f205c02a811006a019), (248,0x7f03a01820a404c82200fc028), (251,0xb2457d08003f81fa0e806f83601a80c9060828013208803f01a40c005c02a8124088018), (308,0xdc06c035419a0c904a01f40f2075), (344,0x1b80d806a83341920b504c81f40f2075), (376,0x10007c83d01b00b803c01dc0ae037), (385,0x13406482f81700b705a029813209603a012407803801b00d4032014), (438,0x2a810007f03741b40d8066828013c07e03e81d00c005802b8078038014), (442,0x1fc0e106c030413207e03e81d40d2055), (446,0xfe07082c015a0a004702200fc04c), (455,0x4a419807102e013408802d), (462,0x2b015007d03881a007003501680a4018008), (466,0x3f81820b105401f80fa06801c00d4052021)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x699049f82dcc0d7e0be104a781994202a02f3035482d9c073e03a1042d80f74088a03cd073a81ae40d4202b9014a8052a00b7002b034a81d140d6208130335819b40cee0699033c824fc16e606bf05f08253c0cca10150179840140e6e073d035482d9c00460721080c8404c0d020e0f03468016c15a603a1022281e540f2e037301b481e3c0d7204ad08378396402f6002d014581aec0d6a034f03fe83a140f92083706468291c080a07af06e88164c00ba10e902b180aa40d41005d8809808dc0442053f02938414200b700230390819b40cf21005080c81a041c1e068d0335819dc0d32093f05b981afc17c2094f0332840540056069503a281ac41026073d035482d9c127a101301e680174072e0447022280e640d2206b9072c80b7c036a03bb03c18017c00b603e7034481e64076203a903c883aec095a106f034281f24005a028b014380414159a06bb035a8123409c2034f029f83434165a0d0104a3802bc1bf60bc7014d815cc129500af8059802bc05fa030b005440eee0d5200230390819b40cf21005080c81a041c1e068d002e811140d7202df072c80e5c0d2203990223819ac0cee0699049f82dcc0d7e0be104a781994202a03cd001581a540e8a06b1040980bcc16ce0711038c825ac12e6098301dd81a840572017b00a5c052c095903bb835c839640d1a0681034a82d9c0cf2066d080c811ec1cea04ad078883aec005a0685035d80414069e00a90670822fa057306910335819b40cee0699033c824fc16e606bf05f08253c0cca1015034a81aa4202602b9035040bce16ce067903368406402ea0d1f02578058c0d5902b9816f81c440e32097504b8825dc043e0d79067f8026c05e600b6810fc1c7c0e2a021f00d3807de0ef201d880dac1a440cd6066d033b81a640cf2093f05b981afc17c2094f033284054200a0695038f81c542032101303de81fd40ffa03d903f782b3c0d0a06b506f2839d40d120e2b0242804140d42005b045f80a8c19fe01b50725835e200bb066b0336819dc0d320679049f82dcc0d7e0be104a781994202a03cd0340840140056069503a281ac4102606a905b38008c0e3a0711038c8406420260dbf018881e540f2e037300bd805f402ea03e501f0829ac20de0f1103f781ad4106e0685034480a2c00ba06b904b8825fc1cf60c5d05d78107c1af206ad07f380744216206ba8015c2d9c00460721033c819b420320677034c824fc16e606bf05f0819ac0cca1013001581a0403e207fb021e80f8c15a601f701cf400ae0e420023001581ac40e8a025d035482d9c0cf2066d080c819ac0cee0699049f82dcc0d7e0be104a781994202603bb056980e7c07860815040681ad4051a06b9015c81b34071607a101c4840c40d5a08e905f380f46104608210416816ec079f0ed302d840ae60cda067905b381c84004606b103a2809740cee0699049f82dcc0d7e0be103358199420261019056980e7c07860815035a80a340d72080d03508089c100e06a503e381eec0e72073f038f81c440e32094f0802840540f2e036f01b9823a40d1a105301e680f3c1306097905de82fa4057206ad04de813940d220fe702dd802fc013606bb0173803fc014d02b9838f807ec19ba02b907fb40f3e0cd6066d033b81a640cf2093f05b981afc17c2094f03328405420320053002c801440d22068904de8118417be0831020340f360722001d034840f2e0d42071f038a8068c110a0a230152834bc0d7503c3880c812b4095e0797017640eee0e420023001581ac40e8a025d035482d9c0e3e0711038c81c540cf2066d080c819ac0cee0699049f82dcc0d7e0be104a781994084e043d02218110408660691035c81a341bb2028d040a81ffc095a04af055380eec200a101503cb812140f26047b002980e8420ba06a1000e82b34044e0d1f06f9825f41e360b3900d181a140aca0e1c81ddc1ae41cb206b10354819e40cda10190335819dc0d32093f05b981afc17c2094f033281b340f4210db05ba840c4074206bb058383c7417160d98812ec0974087a0441034080a540d71025d85b3819e40cda1019033b81a64127e0b73035f82f840cd60665080982b4c073e025d080280e24070203bb034081fec197103bb85b3819e4052a0291035c81ad4102a07ff02f283e14164e03b7844a83e0204bb0b67033c819b42032079503c7807c4052a0291035c81ad40bca07ff059382254102a025b87f581ffc0bca0f8507c3809661ed604688015c1aa416ce00230390819e40cda1019033b81a64127e0b73035f82f840cd6066508098204c0056025d012c8096c076e06b9022083ecc0bce0ad30188816dc0bfa05b90301805ec02ea065700ea8196403f20da904e581394200a0797083740ede0e42002300158096410260b67033c819b420320677034c824fc16e606bf05f0819ac0cca1013011c812b4095e03110213810f40d020dd9014680a0c051207ff02f683a240b1a0aa90418820a417b2077d01db84014198e079d025d84172076f0831034882d9c0046071f038881c640e4206790336840640cd60677034c824fc16e606bf05f08253c0cca06cb03c6811ec0f2e0793081881a84074207c9002981f6c003a04c9073b81a9416f20d1f02be825e41a35002b840982d9c0cf2066d080c819ac0cee0699049f82dcc0d7e0be104a7819942026002b035c808e4095a04af0188810f40d020dd9014681ffc11ca05ed077883a240b1a0aa904188131c09720829077582de40d4a0cc706d58414c06eb0d0b05eb408e616ce06790336840640cee0699049f82dcc0d7e0be103358199420260295014581a0419be06b5021e8246415a60dbf00fbc1e7c02b307950802400ae0d52002b035d80dd410260b67033c819b420320677034c824fc16e606bf05f0819ac0cca1013022083ecc14e605e7052d82b4c06220b2d00bd805f402ea01590321819240bf6060102dc807540c8e04e300f6400ae102606a905b3819e40cda1019033b81a64127e0b73035f82f840cd606650809821c40bc208a70015805ec03ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xae701e681f7409c202e7082881ab40492022300e880754016701f900f94017e00b6066d033c840140056069503a281ac410260b67080c8019c00be079503cb812b420de0295014881ae40d6a044502f181ff41f0a0e9301f583e1c10620e7a802fc008c0e42066d033c8401420320e0f03468016c00ce006d001581a540e8a06b10409819ac0cee) (ReplayFast.packedGroup 1 0x29710010111835e2020b0819035c81aa40cf2066d080c819dc0d32093f05b981afc17c2066b03328404c15a6))))
def a13 : List (Nat × Nat) := [(21,0xfe06c03501920c104c81f80d2021), (45,0x1fc0d806a032413208603f01a4050021), (46,0x1bb81c20d806b83401440a004f027012407d03001740aa02200f007002400a), (47,0x3f81b00d406482a413208603f01a40b0021), (87,0xf805a02000f207402c00fc07803801b80d404e024), (89,0xaa83580bc05802b814808c016), (130,0x7f03c41c20df06e83601a80c906382e014009c04c81f80f0058023011006a01e00e0060028007), (165,0x6ee2be84d01ba0b405101d00ba055021010407003701a8088042014), (172,0xa50510254124086), (218,0x3f81920c005c82d81620a904a02180fc07901c00d4042016), (251,0x15406a01d00b805b02c0154096044), (271,0x5502980d406601d00b605802a8134088021), (284,0x7f03841b00c9060828013207e03c81a4092018), (300,0x2000fe068030417e0ba05c02d81600ae046022008003e), (301,0x7f03e41e20e806c03401820bf05d02e014408c04401e00e0040), (302,0x3f81b00c9060828013207e0348124080018), (377,0x7f03601a00c903f01a408e007), (442,0xe807303841be0ce064831c132086042812008c018), (475,0x4001fc0c105f82e016c0b0057028013c040), (481,0xe806c03401920a204b8254124048), (485,0xa603f81980c1058029010a07e0388170088021), (486,0x1fc09904b81f802e007), (487,0x3f81ee0f2073035816c057), (488,0x3f81f20e807283601ac0c505c02d80f0057)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6650365840c40e420023080c80dc4074203cd035881c7c0d5a0acd0698828240a7e00f78350814641c0900db83908008c00560b67002d803240e8a00eb00ba805f40cf2066d080c824fc16e606bf03358199420260699033b8401418c601050346803dc06f2108b057d81b5410b60c0f03d080e3401b606910356841bc08f206a100a581a04088a06b90016836040d76010901a780b741a1a02fd06bc80ce4062e022506d481ddc0649014b81c081d140d620737039e82d9c0e320721049f82dcc0d7e066d03358199420260679033b80a5405220009002f81ae40d6a01ab04d58229c088a050d028b82df420a20689012481fcc16160da48082c1c8400460b6700158016c019207450358819e40cda101906d382ec41fc207a10340835c40d7100f78631819b40cf2100503908008c00560b67002d803240e8a00eb0358805f402f60719038a84064020a0681060d82ec40d2200f7005e811140d72002d035d80424069e02dd05458011c0f3e07a301df80e8420de0e2b026982d34061e02fd075c835fc05d204e88082c318c02f60719038a800f412b20008807bc318c0cda0679080281c8400460b6700158016c019207450358805ec0e320715080c819dc0d32093f05b981afc17c2066b03328404c15a60dbf03d081e7c1b42004704ac800240d020cb907e380f9201d706b105b3808e40d72044102f383ecc11fe09aa8064c09740d290009814a81ae402f606b1000483e0c0d75005b801181c7c0e220719038a81c840cf2066d080c824fc16e606bf03358199420260699033b821dc095a0c97083882f2c090606a103568401418c60dbb065f832840f4207a3024981a340d4a03a1084581354008e095b0064806240d2a0745002d81ac40a7e0d79012782d2201930c63038c81c5412c609590346819b40cf21005035081c7c127e0b73035f819ac0cca1013034c819dc0d020c1b06b381114088e0691034a81ae417e201cb06bc838940d7500478023800f40096068506ed81a0200b700230390819b40cf2101905e584014197e04ad043b81e84074204d503a281ac40a7a046b0757836ec0d1a00db06318422c09060719038a803dc00b6003d04a88258c18ce08be802dc008c0e42066d033c8406417961005065f812b410ee07a101d0813540e8a06b1029e811ac1d5e0dbb03468036c18c6108b03d18120c0e32071503408306c088a0691035c8436c15fa0ae907428012c12a1002b85b38008c0e4206790336840640cd60677034c824fc16e606bf05f08253c0cca10130354800ac0d2a074503588204c00b606cd03c6840c4020a0b8b0064812bc06220c95024480dfc0d5a06a50346832f4162207cb03e6831bc0a7d00c98335819b40cee0699033c824fc16e606bf05f08253c0cca005b0366840c4020a0b8b03548406416ce002b034a81d140d620813078e81e340046072108098052c0d020a270348801240d72028b006481ad41e8207fd0346832f416220cb903e9814f415a60a570075401260d02066b0336819dc0d320679049f82dcc0d7e0be104a7819940d9a103105c581aa42032074503588204c1e3a078d001181c640e2a072108098111415a610b3065c81e7c0fea07fd01f281a140d6a082f00248331c12c20fd5035d8043c1ff5014b80ba805f40cd6066d033b81a640cf2093f05b981afc17c2094f03328016c0d9a1031008282e2c0f1a002b034a81d140d620813039b81cf40d520b67001181c8420321013014a80a4400be06b9035a826ac114e0edb03ea820641c6a0ab3034881ab41b4e043907f282b0407020ae702dc81aec20a2059d07698092403da09dc8082c1aa40cf2066d080c82d9c0056069503a281ac41026066b033b81a64127e0b73035f82f84129e0665002d81b3420620f1d03c68008c0e32071503908404c073e03a1042d8303c0f42079f01c081a440d5a04af0065803ac135608a7040c80414052a0291035c81ad4087204450346800f4001a0c0904b182df417e2068906bc81fcc04920b0b029d4041600460719038a81a04088a0435035c800b40d1a02df014581aec001a0109054581ad400960e848075c1a540e8a06b100118017c0d020445021a800b40d1a06b9034081a540e8a06b1075781c740e3206bb02fa83a140096108c802fc0a54052206b902f181ad200b7002b034a81d140d620813035482d9c00460711038c81c840cf2066d080c819ac0cee0699049f82dcc0d7e0be104a78199420261005080a80bcc00b6005f072c805f40d7204ad025780c4419d6043903cb811ec004e0691034680e840d420eaf00fc817640bc6005301e6813840d7606b504b6814fc05c6010904ec4017e00b6002b034a81d140d6208130335819b40cee0699033c824fc16e606bf05f08253c0cca101501798401416ce0023038f81c440e3207150390840642026005f008280e7c0742085b007580f340d22005304be825d412d6014b0256812bc090a047b03508009c1d5e01f902708121c1bce06a5035d838941f360d7880fcc1a840cf2066d080c8216c0742066b033b81a64127e0b73035f82f84129e0665080a840140d620813035481ab419e60d3103e581f440a7e052505194009e0d6208130453843d4004d014b838e81c6400ee07210011819e40cda101901cf8204c16ce017b014a80a440d7206b5021c8178c0d1a0b39075d81a141cea0fa5001881aea020b005f002d800ac0d2a074503588204c0cd6066d033b81a640cf2093f05b981afc17c2094f03328405405e61005039b81cf40d520b67001181c440e320721080c81e540f2e036f01b980da40f1e04ad083781a3402f6029501488035c0d7206b507b48178c13560105021781a4400a6014b017180b9c0d7605bf06908137c0d0a06ad00f9c2ce40036097c80a5c19ac0cda0677034c819e4127e0b73035f82f84129e0665080a8014c103206b503468035c0e8a06b1039b81cf40d52071908098052c003606ad02968400c20a2022300ea807741672068507d283b0202970053006b81c740e22071904c18052c1e31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x677034c819e4127e0b73035f82f84129e0665006d81b2c206207210011840640056037101d080f3416ce005b00648404c1ebe0d1d03488032c0902106f03c681d1401d606b100bd81c7c0d020f1105d8811140d0a068d035c800b4036a06bb01a780b74020a04e1029f8391c01ed0105835d819ac0cda0677034c819e4127e0b73035f82f84129e) (ReplayFast.packedGroup 0 0x3ae0cda))))
def a14 : List (Nat × Nat) := [(4,0xa603f81aa0d006482640fc0690300124052021), (19,0x8003f81d00c9062828013208503f0180090018), (21,0x7f03601a80c904c81f80d2021), (35,0x7f03a014c08803f00d404a005), (36,0xfe07c83a01b00d4064826412a08703f0104050021), (45,0x1fc0e806c03541a00c904c81f8090021), (47,0x4041fc0e103f01a4092029), (100,0x1fc0d8064828013207e0348124080018), (109,0xfe06c034019209904201f80d2021), (117,0x1fc0d8068032413207e03480a0042012), (249,0xa8043015c08c03801b80d405a0290130038010007), (252,0x2020fe06c03581a80cc064828013209404301f80c0018)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x695021e81fec16ce072105db8177c1526086703468116400ca055f0599401960d0a071d038a8217c010203b300f8401060cd6066d033b81a640cf2093f05b981afc17c2094f0332800ac0d96103103c6800240a0606b103a281a540a0e06b9027e81aa409e606ad028482d9c0046071f038e81c440e3207150390840640d020dd9014a80a3405060289003d820540ffe01b5003280dcc00b202230020843dc0bbe018903508214400ee055f00d5825f403460163066d401060cf2066d080c81c8400460009027981ab40a0606b103a281a540cd60677034c824fc16e606bf05f08253c0cca002b0365840c400ca0373011181c7c0a1204fd03548141c0d72068106ec80a340506028900da8016403a207ff040a801ec052a078d039c81cfc16ce071d038881c64202606bb058380104172e008902588058c12f6097304bf833d405fa0be906c081d7c0eb61081011cc025c0d110089835881d140d2a0b97035c81aa40e3e071503cc812140f26047b035080224034601e10189809d403b3014b00ec408de03ce089c8044c02241c1500418004813cc0d5a050303588141c160e071f0284813f40d5206b903a2819ac0cda0677034c819e4127e0b73035f82f84129e0665001581b2c2062068106ec80a340506028900da8016420320721001181a5400ca0373011183fdc0d4a06bb00e881ffc102a007b014a81ce40e7e0b67038a8404c00820163025881e64090a0793023d841741e9606a1057f81ec40d1202a7015481a140b2603f101fa841d40457057108248330a044703cd000d8320c07450041835882c1c0d7606810335819b40cee0699033c824fc16e606bf05f08253c0cca06cb081881e340e7e06b9035481ab40e3a0711038c8406412e2097b04b68262412e6097d044e80c84064a0f07017e801dc0f0a01e704ca807641d1a0485001b80104191e0ace802cc07440d2a06ad035881a640cee06e5002981ba400b20051034881a2421020f2502308117406be0ad7035d81a94172e023d044e80cd404ee027b019080c9419ba0f0703c2815f417ed00658004813f40d520507035c8140c0d62074506ec80744005601b5034080a24050602950335819b40cee0699033c824fc16e606bf05f08253c0cca06cb081881a5409e606ad028481c7c0e22006503728014c0dd20059002881a440d12108107928118408ba035f056b81aec0d4a0b97011e83664113a0485019a809dc04f603210192807241e0e078500c9807b6132e0e8e80e8c1a5405b602df035d8072e184a068c80dac08ac04520227062981aea00cb071d038c8019400120507035c81a0400f600770055807741bb20815014a800ac0a0606b103a281a540e72073f027e81aa409e606ad028482d9c127e0b73035f819b40cd606650809819e40d32067700278075c184a01d1034680294034f0be903ae8028a00cb0009028381ae41bb208150340801ec051a029500158140c0d620745027e81aa409e606ad028482d9c00ca0189035d808a405b6004e80c4c1a54184a05df084d81a3402fb003703424013e0cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c2062078d035c81aa40d621019035d82c1c009e048502588058c02fa1087044e809e406320b3e80bec1c440e32097104bd825cc02f701d700a5c33ec1139004f875083664062a1087002780bf2020b06bb0335819b40cee0699033c824fc16e606bf05f08253c0cca06cb081881e340e72073f035681c440e3210190809812c41e8e01630342825b413120cef05e28365c1f3d004f838881c641d420d9900f5825c200570009028181ac40e8a0695028381ae409fa06a9027981ab40a120b67001181c7c0e2a0721033c819b42032100506318436c0d760b07011480b6c0056068106ec801ec102a07ff0027803ac0db2003d001c83a841b32068d034280784062a0b75011e810cc089602fd0352811d41b0207ad05b483d5c20360d69025b8069c0d41004f834081ac40e8a0695035c81ab40e3a07190390819e4001a06d50346810cc21fe0d8d0348836040f42079b058d80c1406320077044e8013c1c3e023d0344803261c4e06a48015c00240a0e06b9027e81aa40cda067908028436c0d7602db028181ac404520b07063181d140d2a0739039f813cc0d5a050905b38008c0e3a0715039084064127e0b73035f819ac0cca1013034c819dc087a002b040a8032400d600eb0006800440d1a03a3087f81e7c071a0d81045c82c6c074e0339018380c5c0d0a00f785e2833441a8a0bc08075c1ac40d5206bb01148318c0cda0679080281d140d2a0739039f81c740e320715039084064127e0b73035f819ac0cca1013034c819dc19260b9103508367c0f3a0b750882822740d0a0335013c809b417820bc504ee83512019307210011800240a0604fd028381ac40e8a002b040a81a54087a07fb035c81aa40cda067908028436c0d7602db01148318c0a120b67038c81c54203201f1079980f8c1ace0d9103cf81a340746037705c9400ae0d2a043d03fd81ac40d72066d033c8401421b60b07063182d9c203206b502fb80a341a0a046f023680f8c161a0b8b05574002616ce0023038c81c540e4206790336840640cee0699049f82dcc0d7e0be10335819942026002b000481f1c10260815040681ac40d6a06a103a281a5401920f930346803ac200a0c63007b810f415a6039f057d81e840f3e0cb904748011c051a048304ac81ae41f5e0fcf035d403de0e420023001580024102a0813035881d140d2a00eb0631819b40cf2100503358199420260677034c824fc16e606bf05f083e4c0d1a00c905b381c640e2a10190340805e41bb2003d035c8110421f20ad306548257a01d70677034c819e4127e0b73035f82f840cda066b03328404c1ebe0329021e8036e1bb206b88004c00ac16ce0023038881c640e4206790336840640cd60677034c824fc16e606bf05f08253c0cca005b00ba803240e8a00db036581e341a3a0371081881a44074203cd00758014c12ea00088075c19ac01d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x719080c812c402c6008900e882edc10ce00770346802b4036a09810033843bc03e101b58335819b40cee0699033c824fc16e606bf05f08253c0cca06cb08188406400360223034881e5406e60dc700358327a01130695021e81fec0cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c20620b67080c81ad4051a0d0507fc8335200ef) (ReplayFast.packedGroup 1 0x249834c819e4127e0b73035f82f84129e0665001581b2c2062078d035c813f40d5204f3035682d9c0e22))))
def a15 : List (Nat × Nat) := [(4,0x3f81b00c904c81f80d2021), (21,0x3f819209904201f80d2021), (32,0x3f81920a804c81f80d2021), (39,0x3f81f80f807403801a80d006482140fc07402e01600ae04801c0098042014), (44,0x1fc0f1070035813207e03c81c00cc06402e01600aa05002000a404e007), (50,0x2580fe07403041580a904c822010a07e03600f006a021), (59,0x12c07f03f41e20d0054826411008503f01a4080021), (68,0x1fc0f006b03401920a9050026410a07e03c81a4080018), (100,0xfe07883781a00c605782380fc04e), (109,0x1fc0f807802a00fc069), (117,0xfe07e03a01c00d4068032410808003f01d00b00570148090042014), (123,0x1bb8afa17c0ab04b01f80d6056028810007d03b01d00c205c02c015c0aa04201800b404802200f007002c00c), (130,0x1fc0fc07403581a00c906202d412808504001f80e806102e01600aa04d0240098042016), (165,0x1780b003e01c008003c81d00c205c02c015c0a6038), (189,0xbc05802a80f8070035010007903a01840b805802b8154070014), (190,0x1fc0ac03f00d4052025), (196,0x3f81fa0f1074034013207e0380100052025), (211,0x37715f42680b405101d00b404201c00d40660240110078038014), (218,0x4d01fc0fd07883241820bd054828013208503f01d00d205701c00d4030017), (229,0x7f03f41e20c104c81f8080034), (232,0x7f03c413207e03c81d40aa040), (236,0xbc05802a80f8070035010007903a01840b805802b8154088038), (246,0x3100e406a03301900980480228108044004), (273,0x3f81820a004c825011007e02b806002e007), (277,0xddc57d07883bc1b60cf05702ac144042017808803c01c), (283,0x16007002000ee06102e01600ae053), (284,0x12e07f02b80fc03e01800a804c00e), (292,0x7f03f41f00d906803241880c105f82e01600a9050026412407e03481200800380110084030012)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x695040681a84100e06a5040a81ad40f8e0009038f81c740e320715039081104022610fb02ed82b0c0d0a046d034680a8c006e045905e883054017e02cb034880b141e4a0a188089c204c0d620745034a811040a0e0739039f820340d4208070352820540d6a0009001181c7c0e3a07150390819e40cda1019033b81a64127e0b73035f82f840cd60665080981aec06a20853014e80cdc05a20cab05f4801b41ebe09e9035481a34020b00ff0597401b60e3e080d038a81a84102606b10116820540d6a029d01a8800240e3a085301688068c0592002b03a281a5400460c6300bc805240d51002b840981ac40e8a0695040681a84100e06a5040a81ad40f8e0009001181c740e3207150390819e40cda1019033b81a64127e0b73035f82f840cd606650809810f40056100506318272c0d5a023d00828141c0aa60fb3004482b4c19720b8b0036801340f42011300af81aec10a60967060f804c202bf043d02ed83ebc155e10c88089c19b40cf2002b08028204c0d620745034a810f40e420677034c824fc16e606bf05f0819ac0cca1013080c8008c0e3a0009040381a94139606ad011e804140a0e0ad303d083ecc0f8e0553065c80224009a006d040681a84102a06b5072c818bc016a08e9035d820bc21f60ac3073f40416101a06a1040a81ad4102606b1035c8396421b606bb0583802d6045a0ba7042940226087a050702a982b4c0f3e08b88036c318c17160695021e820540d6a0813035881f1c06b6035101b181ae40d7610c905428154c08ae0faf0440400ae102606b103a281a54087a080d0350820540d6a07c700048008c0e3a0719038a81c840cf2066d080c819ac0cee0699049f82dcc0d7e0be104a781994202606cb0818800ac06b6035101b181ae40d760897086482a140a0e055307d9843ec1fce0459034682b4c0f2a0685020e807c417fe069100298013e017e0c508015c204c0d62080d0350819b40cd606650809819dc0d320679049f82dcc0d7e0be1039081d140d2a043d001183d7c0d52022704a781b2c2062078d040381a94102a06b503e3800240e3e071d038881c642032002b0356813cc185e09bd056981e540f2e069101e68341c005a02bf00278261c1cb2020b024882b240d71002d8151800b40d09004f838f81c740e220719038a80afc05a202d504c380694008301b9044e400b6054a029d063e81aea005706b103508089c0cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c20620745034a81a940d6a071f038e81c44047a015f00fd8227404ea0277016a807241afa02bf00c981a14075203ca8004c008c0e4200090281813cc0a0e06b1035c81d140d2a002b002081fec087a002d05838013c102a05f70124811ba009f0009028381ae409fa06a9001681aec05b60503035882c1c0e8a06950020810f40ff6066b0336819dc0d320679049f82dcc0d7e0be104a781994005606cb081881ce40e7e04f303568142416ce002303908406420260089002781a441b020cd5000d807c41ef2006d058d80c34062e00b5005b8334400ef076105f44013e0e4200230004813cc0a0e06b9028181ac40e8a002b00208022409fa06a9001681aec05b60229058381a54087a07fb0335819b40cee0699033c824fc16e606bf05f08253c0cca06cb081881ab40a120b67038f81c5420320077023a82e5c00ce004f03468374c06de03ad053e80a5404460e75034281a84020a02a7024282bfa009f067903368406416ce004100048140c0d620745034a81fec087a00670390801dc08ea0507035c813f40d52002d035d80b6c160e066b033b81a64127e0b73035f82f84129e0665001581b2c206204f30356814240046011300ba801940446079501b7807c400da004e8033c019c036b03c901f1401960d7606b103a281a54172e06a90114819ac0cda0677034c819e4127e0b73035f82f84129e06650365840c40f1a0739039f81c7c0e3a0711038c8404c1302097b04b6825fc00ca0cf50192822e417d203bd03b581d940471017580ba833920227002d035d800240a0606b103a281a540082043d039081fec00ee047505cb8008c09e60507035c800ac011204fd035480b6c04520b070335819b40cee0699033c824fc16e606bf05f08253c0cca06cb081881ce40e7e06ad028482d9c0e3e0715080c8404c0f2e0799024281e4c08f609e30111824441a0a08b903508381400ce0ff701de82bfc0d0a06a5034480aa420ea0593011580fd200d7104905f44013e00120507035c813f40d52002d035d80b6c0a0606b1011482c1c0e8a06950020810f40ff6066b0336819dc0d320679049f82dcc0d7e0be104a781994005606cb081881e3409e606ad028482d9c0046071d038881c640e4210190056807c41556006b0033812c4009e016301b98088c151a0e7504c081a14197606a08056c1aec0d620745034a82e5c0d520229039c81cfc0e3e093f05b981afc0cda066b03328404c0cf20699033b80ea41d760685003280cb404da00ad05e2833d41b2600a88032c0ea40d0a0ebb03c881aec0d620745034a82e5c0d520229038e828f400ca06a10155801ee217607d9025f401de0e4200230004813cc0a0e06b9028181ac40e8a002b00208022409fa06a9001681aec05b60229058381a54087a07fb0335819b40cee0699033c824fc16e606bf05f08253c0cca06cb081881e340d5a050905b381c440e321019069680a5400da0067002780dcc044603a307fb8106c0d4a08b9085c81e64075207910346812c40d0a105d00b18044c0992098105e380192005b0009028181ac40e8a06950020810f40ff6002b028381ae409fa06a9027981ab416ce00230390819e40cda101904e380924102a01d105db8219c00ee068d0056801ec036a002d03cb81e640f2603a3045c8417408360acc803dc2d9c00f600c3069681a4204930695021e81ab416ce06790336840640d6a028d068283fe40f2a0d3d01d1400b60e420009028181ac40e8a06950020810f40ff609c700118141c005a066b0336819dc0491) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2c106bf81a240d0a0b1f0159830fc136a100280c9c20540d6a0813008981ae41b6e0e59001581a040d620745034a820340d420807035281f1c001200230390819e40cda10190113804c4063602d50465822740d1a023d05f9827a2026306b9034081ad40e3e071d038c835f4057e0685001682dfc076a0f7303464044e00560681040981ac40e8a) (ReplayFast.packedGroup 0 0x3730df500708310c0d1a0443018280b240d2209e706d8830442216))))
def a16 : List (Nat × Nat) := [(4,0x1fc0c904c81f80d2021), (21,0x3f81a20c905482640fc021), (22,0xfe06082c014808503f01c40da04d), (32,0x16007002000c205c02c013c096047), (39,0x9681a006e03501680a404c008), (50,0x3f81f80e807003501a00c405e82dc152099044021410007e03a01600ae04601a8098042016), (51,0x7402e016e0b005482200d2027), (53,0x37715f41d40ae05582880b4042017808803c01c), (54,0x7f034419209904201f80fa021), (59,0xddc57d051016808403f019808803c01c), (61,0x3f01d80e006a034019a0c405e82300b804c), (68,0x2c915f41f20c906082a41480a004c822010e018), (86,0x1fc0fc07403801a80d006202f41680a9052826411008504001f80e805802b80e006a021), (90,0x3c01c008003e81c40d006102f016009a030), (130,0x17c07e02000fa06c0308154076035), (137,0x3f81f20d106482640fc021), (152,0x5c01fc0f807803041600a804282000fc06802c015409a021), (175,0xfd07c83a01820b0054829413209504901e0080014), (186,0xe80680324188088034815c08e007), (201,0x7f034419209904281f80aa021), (218,0x7402e016e0b00548220050027), (220,0x3f81fa0f807803601aa0c906203041720b405802a014009904a024811c08c04282000fc07903881a00b0054028013c09a0300148084030008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3cd069983c3419c601b903d981a04013b10a1004dc01440d110057803681ffc1cb2002b00048008c0e3a07190390819ac0cda0677034c819e4127e0b73035f82f84129e066508098436c003a05df0802840540d520129034680b7c1922005700dc81a0401be009b03a2804bc0d6209ab0453822bc168a0511069a8014c20460d2503484026e0cda067903358199420260677034c824fc16e606bf05f081c840046002b00368396421b61005009481a341922005700dc800740d5202df04a7840540bbe0009038e81c44203200df00e48109c0d2209d500ee806ac01560305017d835fc014e03a107bd80e141c220491025981e64090a0793023d8087c0136045902298408c0d0a0d09001b81ac40152073f039c831a2013707ff0015819e40cda105d000481c740cd60677034c824fc16e606bf05f08253c0cca1015080c8008c200a012900e48109c0d2209d5005d8077400a6068d02ef81c640e42101302388345c1fd60037005c8026c013a088b039582fa40e7206b105c0829dc168a1024804ec1aa40e42093f05b981afc0cda066b03328404c0cf20699033b81cb4013a0be900ea81ce4046a09ab03584029e0012066d033c819ac0cca1013033b81a64127e0b73035f82f840e4200230015806e40e3a094f080a8275401561005009481a340e22101903c781e540f2e03730259812441c2200a580588029c014a0459001b8345a0393068d02ef81ffc0e3a07190390811b4073e0a93022c80dcc111a068480dcc4064087a05510569804c60786039e802bc00740d52006d0336819e421b61005009481a3405be066b033b81a64127e0b73035f82f84129e0665080a8177c0ffe0e59001580024004607210281813cc0d620745039f81ce4026200df0043810f4219200570549811641b6e0685046580c1c1829008783468037c1cb2071d00438109c0d220d8100c9c22ac13a9008783468037c0bbe07ff038e81c640e2a0721049f82dcc0d7e066d03358199420260679034c819dc08da0a9304e38116408ae0685001b8241c1a46008d005583604010e00a9080d806260ece0cc2802bc1ac4044e074502ef81ffc1cb2002b000481c7c0e3a0719038a81c84087a05510864837541526058d00c4811640d0a055f02ab802041932008d002b801e2026307ff033c819b420320681021e81544138e10ef0535401660d620745016f839640e3e071d038c81a041ee600df001f822bc00af0057002c404a600460721033c819b4203209e906128140c0e8a06b08036c396400120023038f81c740e4206790336840640d6a006d072b81aec21b61005000e81aa402520db700508140c19220a1c8094c1ad40e3e071d06be80afc0d0a02a503fb8114c18c201308050c0d7406b60be2800ec19ac0cda0677034c819e4127e0b73035f82f84129e0665086d84054200a0e590015800240046071d038881c8420321013027e83e4c1a52048101b88310c0d1a043d022180e840d220c9103408007405de0e10804fc34cc0501006d835a800240046071d0390819e40cda1019033b81a64127e0b73035f82f840cd606650809801b4087a009f0354813f41f260fff0694822dc0d1a0691080280e2c018610db035683c2c0d75009f8036810f40ff6031b035a8396400560009001181c840cf2066d080c819ac0cee0699049f82dcc0d7e0be104a78199403261005080a804a4013e069106738341c014206b106db81d14138e0b8d034680dbc186900a18348819ac0cda0677034c819e4127e0b73035f82f84129e0665080a840141cb2002b001181c440e320721080c8140c1b7e0ba904f483c9c0f1e079703468261c20ba0c91042582b32013f01290335819b40cee0699033c824fc16e606bf05f08253c0cca0193080a8401400da043d03fd8396400560023039084064137a06ad004f8140c21460dbf05d4817841bda068d03cb83244095a04b306998151c14de08a702a081d140a220a30804fc04a40cda067900c98401400da043d03fd80c6c0d6a0e5900048008c0e4210190358836dc0e8a09c7004f8232c0d1a036f01d683d140745009f8390801b4087a07fb009481ac40e8a09c7016a83964044e06b506db8227400460679033684064137a06ad03358199420260677034c824fc16e606bf05f08064c200a0f5f016580c6c05a60009038e83fe41dd2106d025281a3405be09e7017c8079c03ae0373004f80284151a0a350342404a60cda067900c98401400da043d03fd80c6c0d6a0e5900048008c0e3a0721080c81aec1caa02db07ce838240d22012905cb8432408ea05f702818428c1a7e084d03464064e00da043d03fd80c6c0d6a0e5900048008c0e3a0721033c819b4203210db04e581aec1caa06ad016d827d413d60e0906c0804b4172e0a2708648044e0a0605f68036c0b24063602d3035a8396400120023038e81c840cf2066d080c81a0400da10050631805e421b60b77035481aec0d1a014904fa810cc1b720f55087f8360200db0681016780b240d6a0e590015800240046071f038c81c840cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c01c210310354801b406ba035b06db817c417c608a7009f832141791006d816480024004600e10354819ac0cda0677034c819e4127e0b73035f82f84129e06650365840c40f1a0681016a80c6c066e0e59038f81c740e320721080c8404c1196068d04f4810cc06de0503027980e8c0d620f39035680f340e8a073901138365419ea089d034882fa400da044f084081a2400a209cd003a807ac077202ff0170828a200db06b1035a81aec0bee029d052082294020206848015c00240046071d040982054101a06b1035a81a840e8a069500158044c0d720db700dc81aec10a6006d01648064c01c206a880dcc20540d6a0813008981ae41b6e0e59001581a040d620745034a820340d420807035281f1c0f7e07bb00048008c0e3e071d038c81c840cee0699033c824fc16e606bf05f0819b40cd6066508098436c200a01930354813f41f260d29024080dc40371) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ad005381ac40e7e0739058380be406720309018c8227419ea023d05f48394c0d4a00ff0342833e4165e0325034480a740eca076b002c8025c0aa203a9046b4029e00460679033684064137a06ad03908310c084e066b033b81a64127e0b73035f82f84129e06650365840c40f1a07ff0015800240e3e071908098140c1b7e0ba906f681e5c06e6) (ReplayFast.packedGroup 0 0x16605ba006d03ff8396400120023038f81c740e220721080c8404c137a))))
def a17 : List (Nat × Nat) := [(14,0x1fc0fd07c03541920c104c81f80f2021), (21,0x1fc0d106482640fc021), (43,0x1fc0fd07c032418209903f01e409a021), (44,0x6ee07f03f01f00c906082dc14409904902140fc07d03c81700aa04d02100e006a0220108048014007), (54,0x1fc0f8078032418209903f01e409a021), (67,0x3f81fa0f807883581820b405402640fc07903a01a00800290108078038007), (77,0x1fc0ae03f00a404e007), (78,0x7f02b815007e034011806a0290108058010007), (79,0x1fc0d8068032418e0c404401f808e007), (80,0x1fc0f8078030410207903881a00a0048), (82,0x13407f03f41e20c105a029011807e03b81d007003701a80a402e014), (83,0x7f03c41c20c906082dc13208503f01d00b805802a813406a021), (137,0x10107f03f01f00f006c8324132080), (148,0x1fc0fd07883241820b504c82140fc021), (152,0xe806c03401920b805102801320970490220090018), (196,0xddc57d06d8288084033015808803c01c), (201,0x7c02a00f207603a01a00b003801b80c0052007), (220,0xb2457d07883601a00c906082a41440a004c8248090018), (228,0x3f81fa0f106c03041700b4054026411008503f01d00d004001c00a4042018)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66d03358199420261019028382b4c00260011035d800ac0012071f038c81c5413d2079703468037c00da001b009f81924039210fb035a81a14182209070151836dc10d2005780d5826ba003704410390819dc0d320679049f82dcc0d7e0be10336819ac0cca1013080c8008c0a0e0ad304a781b2c206203cd04f481a341f6607970009800ac0012071902598006c013e10a0800dc19ac0cda0677034c819e4127e0b73035f82f84129e06650365840c41f66079703c781e3408821013080c8141c15a6001303748014c00a206910344826f4162e0ce28009c19e40cda1019034081fec0aa60cb900ac807c2002302330006811040e420677034c819e4127e0b73035f82f840cda066b03328404c20320023028382b4c1f660e590015800240e3e071904a7800441db609bd01c884014202a06ad0194827a40f1e079701b983c341a66068d0671842b4162e009c8008c08cc0046000d07d9811040a0e0e590015800240e3a07190390819e40cda10190335819dc0d32093f05b981afc17c2094f03328404c0d2200cf000881a340026001b036581e3406520797081883c9c00a600570038801b60c5e10ac802bc1c440e32067903368406403ba097d00ea834cc027e02ea800dc1c740e320715063180524007a0de3031a8324a002306910067808cc001a04410390819dc0d320679049f82dcc0d7e0be10336819ac0cca1013080c8008c0a0e0ad307d9839640056000907c9827a406ee100506318324c1b72079b00a4800e41b0201d503428078405a603150882805440602034d0358400361cb20009001181c840cf2066d080c819dc0d32093f05b981afc17c2066b03328404c00da07ff002b81aec001a068d07c9810cc0d5202db0008827a406de0dcb0281813cc074606b1035681d14160e00b1000d801a41a7a03390049c42dc08e9001b835882c1c0e8a066b0336819dc0d320679049f82dcc0d7e0be104a7819940d96103101e681aec05b6068d072c8404c01260051000d81a2405f210810053c0ce4216d009383c680b6c04660e59005380ce401260b1a8058c1a3406de0433034280ed4089610ed056c802a6104e09de8053c1ce40e7e074501b7808cc0866071f038e81c640e4202a7085b80c8408ea0101020c82fa4082e0e99067a80ee41b790093838881c64066a096d0031c07ac1139001b83a281aec0e3a072100288018c0d1204610840829f4172e0e1903424004600ae06bb0336819ac0cca1013033b81a640cf2093f05b981afc17c20023000681a341f2606a9016d808cc0866006d072c800ac0012071d038881c84200a0c6306dc805240d5a001b0340800440daa003900ea81a1403be03150225801a4214606b103a282c1c1b320a7d084080be41c3e0b75011e83fac0d12006303528024c0f5a057b0266401a60d220d81002cc033c05f5001183408008c0e42066d033c840141b7206ad063181aa405b60e59000481c640e2a101907da8004421fe0dbf034881ac4019e10de800dc008c0e42000d0346819b40cf2100506dc81ab40cd606650809819dc0d32093f05b981afc17c20f9303548318c02920057035d80b6c046604330036839640012071d038c81c5420320551000d83ed40e560011087f836341b7e069106c0826840f3e06b1048c836b40e720b0701d3836540d0a0307018b83fc419a2004b808082fa2003705510219839640daa03af00ea829ac11720315003480f1405ed000d802b81aec00da0e59038c81c540cf2066d080c80b7400360c63002c81aa404660149000682e44007a004b0340810f414d50059800d8318c0cda067908028015c0d7602dd003681ffc1cb2002b00048008c0e3207150390840640cee0699049f82dcc0d7e0be1033581994202604fd07c98304c0d2200c3002c81ac4160e02f90182805e4087a055100dc8359415f6004706b7401660046066d033c8006c200a0c1303488030c09fa0c63002b81aec05ba006d03ff800ac0012071f0390840640cee0699049f82dcc0d7e0be1033581994202605ed07d480164060a031300bc810f40aa201b906df82ea419720ed503128322a00b304fd072c80be405f60b07075c835fc05d209ab060780e2c09a20d72800dc015c0d7602dd072c800ac00120023038e81c440e320721033c819b42032066b033b81a64127e0b73035f82f84129e0665036581e342062001b0354813f41a52048101b88310c087a044301d081a440d0200e101e68014c060a097d045780bec133e0b0706bf81ac4114e0c8508794006e00ae06bb016e801b41cb2071d01198006c014e005903588037c160e068106e380ea407660685004bc32ec065a0e52800dc19ac0cda0677034c819e4127e0b73035f82f84129e06650365840c400da07ff00158008c0e421019080981a440186001b0281817b4012e043d02a8806e419ce01f103138188c1a710097833c819b42032002303908030c0036050304f4801b40bda0057035d808cc0cd60677034c824fc16e606bf05f08253c0cca06cb081880b740ffe0e59000481c7c0e3a0719038a81a0400a609d5045780c14035600ab00c580d3c160e02fb06bf82e040d4a0dc3004b83c14054e037301d0843cc090a047b00d14025e0e420b8100158229c0a4e0023069a819b40cf21019063881a040a0609e90335819dc0d32093f05b981afc17c2094f033281b2c2062078d000481a14142207a5081383afc08e204010132828dc1ef5001b802c81a4400ae06bb0119819ac0cda0677034c819e4127e0b73035f82f84129e06650365840c405ba006d072c800240e3a06b1058380be406720315018280c3406320e530342832040d620739039f81a440cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c20620e59001181c7c0e4210190809810f407520f5f07bc8006c09e60c2f068983122003706b10348824fc16e606bf0336819ac0cca1013033c81a640cee06ad06c08006c19ea0c69005b4016600ae06bb0119819ac0cda0677034c819e4127e0b73035f82f84129e06650365801642061) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2307d9811040e420677034c819e4127e0b73035f82f840cda066b03328404c2032050705698004c00560009038e800440d76007108028318c1db6079b03d082e2c0d2200cf004e812cc168603c304128135c1b9e0cc7004fc35a40d09009d8631818bc0c920dcf087d81a1200e3000d001183ecc08820721033b81a640cf2093f05b981afc17c2) (ReplayFast.packedGroup 1 0x1c605be06bb034683e4c13d2037708028318c013a079b03d082d0c19920dcf004f40046001a))))
def a18 : List (Nat × Nat) := [(6,0xfe07c032418209903f01e409a021), (8,0x1fc0c906082640fc07903a015409a021), (9,0xfe07c832418209904b82540fc028), (13,0x1fc0f9064830415009904281f8090021), (37,0x1bb8afa0a203e816808403d016808803c01c), (43,0x12907e83841ba06c028013408800c), (44,0x17807c01e40ec074034016006e029), (49,0x16007002000ee06102e01600ae047), (52,0x5e01fc0f806b02d80fc07903a01a00b0029), (54,0xf906803241880a904c82200f2029), (56,0xb2457d07f03e41b00d006483041440a004c825c12a09204401f80f807903a81a00aa04d01c00c0052018), (73,0x2f80fc06082f81700b005002000fa07402a813408002d), (75,0x3f015808003e81e40b804d01a80c005a024), (79,0xfe06683241820a004702200fc02c), (83,0x17907e02f410007d03a015409a02d), (84,0x7e03e01ea0ed06a02f01700b505202500e8034)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66d0335819942026101900118141c15a6094f0365840c4079a09e9034683ecc06d2078f019480224008a0013000681a8400560009038c826f4070606ad06998428400a2068903f881184162e00ff03528225c0e8a06b105a58296c1ab2050f029d4050e01120045001183ecc08820721033b81a640cf2093f05b981afc17c2066d03358199420261019028382b4c0026000d0015800240e32094f083781e8402ce1005080a80ca413d2078f01b480f340d1a10a10029801440d22068904de82c5c17ae00ff079281694027f064902dc403fe0d5206a1038f81c740bb605e702f2817ac0d7606b1035a81d14045210bb015084204057e0b970061c0cdc165d008980228008c1f6604410390819dc0d320679049f82dcc0d7e0be10336819ac0cca1013080c8141c15a60013000681a840012071903cb811f4200a0c63076d81e6c1716069106b48427c009b003903424011600460fb3022081c840cee0699033c824fc16e606bf05f0819b40cd606650809840640a0e0ad30009800340d42002b000481c7c0e32071504a781fec0aa603c30317817e40c46034303138011420c6103103c68272c0f3607a1004481ab41ad2106f00718013402be02010571811e412aa096504ae81aec082206a900c3808a4216205b700f2818cc113900458336819e40a0e04410390819dc0d32093f05b981afc17c2066b03328404c20320023056983ecc0056055301e18004c0c4603430313817fc001a06a1000481c7c0e3a0711038c8253c0d8206cd080b80ca40f1e079503cb80da40d5208b908378018402ba0987002281ad400e2063302ed80afc0d7602a1005bc08a42175007183178154c0b7205b70421813940c5a0ab88022c188c0c5e055303fd811040a0e05e50315805e4164d000d8015800240046071f038881c640e4206790336840640cd60677034c824fc16e606bf05f08253c0cca1013000681ae40a0e044107d982b4c00260045036581e340652079503cb840c40d5203cd0038804fc016e05530311822e420de03430030805740416098500c3402de00e2000d035c811040e420677034c819e4127e0b73035f82f840cda066b03328404c20320023028382b4c129e00450365840c4079a09e9034683ecc0f2e078f03c68004c00560009038c802dc0a9a05e5047c816e402ba083502728428417ae0051058b81a22016f0143006181ee4001a06b90283819e40cda1019001181c84008a09e9034683ecc0f2a0441033b81a64127e0b73035f82f840cd60665080982b4c00260009035a800b4016e014d0342800dc01fd00b78004800340d72066d03358199420260677034c819e4127e0b73035f82f8400460045019481aa400e2013f005b81ad40056071f038a81d14025e06b1047e8296c05a2064100d140536018607b90011800340d720fb3002281e540d6a002d0004819b40cd606650809819dc0d320679049f82dcc0d7e0be1019481aa400e2013f00a1802dc0a0e10190390827a40d1a0441038f81c5408da10fb022a81aec046602e300a682bfa028700c303dc801c4001a06b90283819e40cda1019001181c84008a09e90346819ac0cca1013033b81a64127e0b73035f82f84065206a907d980dcc0f2a078f022082b4c0026002b000481c740c7e018b035a80554005a003700a181a120317063f02208141c0a9a05e505938193402f30895012d4055600e2063f006181ee4001a06b90283819e40cda1019001181c84008a09e90346819ac0cca1013033b81a64127e0b73035f82f84065206a907d980dcc0f2a044105698004c0012071d035a800b401fe0143887d81aec046602e300a1811b4172e0e0900a6c0d4402930c7103584050e0d6a06a9009f81c7c0e3a065102f380afc0d6202d301058075201ff0795035a800b40cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c20620369038f81c540d0a00ff035d8439c06aa0f90807fc1a140882071d038c81c540e4205db02368116417a20bff005f802340d220a5f07928026a0187066d03358199420260677034c819e4127e0b73035f82f84001a06b9001180114065206a90038804fc08820721080c8141c15a6094f0365840c4079a09e9034683ecc0f2e078f0009800ac0012071f038e81c440e320715082e81ffc0fee07f1035a81a140d12003701518014400ea10a107eb8023405920d3300b380554056a087b065d835f40d5a106f03528133c190a04e3035d817740a8a06b102de83004017304b50854401c60046000d035c83ecc008a07970015819e40cda101908568006a008b000d035c8008c1f6604410390819dc0d320679049f82dcc0d7e0be10336819ac0cca1013080c8141c15a600130015800240e321005063183b6c0f3607a105c581a44008a04b305a180f0c00e2082500a68427c0d1a003907c981a14220a0cc68022c008c001a06b907d98318c171604410390819dc0d320679049f82dcc0d7e0be10336819ac0cca1013080c8141c15a6100503cd8004c00560009038c81c54008a07fb02a9802240c4a0623082e8013420860b2302368057c183e06b50319838cc0d75004586318050c001a06b902208008c0e420679033684064200a09cb03568141c1db6069107d982e2c0cee0699049f82dcc0d7e0be103358199420260ad301c081e840f3600130015800240e32109d084f81a340072004507c980dac0d0a06a903fb8112c220a0011047c802dc1e76047703a281ac413560b4b0320820642006052304008213a016f06b5038f81c740e2a05db02f581aec01630853004ec08cc007b02d1044240046094e03d106634003600560009001181c640e4206790336840640cee0699049f82dcc0d7e0be10335819942026000d0283811041f660ad30009800440d520f93069480de40d1a10050631800f41db607a10348801c40c5e0d5d00bc401c60e3204b305a1805342139001180068008c1f6604410390819dc0d320679049f82dcc0d7e0be10336819ac0cca1013080c8141c15a600130015800240e3a0011017a80b6c00e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef7077a805cc02b6016f00ee802ec0d5a06a5058b81a241652017902ed8179c0d7606b100c3c08a4147d01798354815240a8a0721049f82dcc0d7e066d03358199420260679034c819dc029a073f039c834041b1201d5016f80b9c05b202e5057980576129a015584a48251a029b0b810358403fe08820721033b81a640cf2093f05b981afc17c2) (ReplayFast.packedGroup 0 0x5dc0ca413d2078f01b9840c40d52068d01e6803fc0d220053005f8428414be))))
def a19 : List (Nat × Nat) := [(6,0x3f81920c104c81f809a021), (8,0x1fc0f906c03581a80cc06483141700b604201e00ae049), (30,0x17106601f40e205c028013408800c), (34,0x7f03e41920c105482640fc021), (38,0x1fc0ac03f00a404a005), (56,0x8003f81f20d8064831c1700a9053825c092029), (68,0x7f03e41920c506082640fc021), (78,0x17106601f40e2055028013408800c), (88,0x78033010007d03881a00aa050026811006000c), (91,0xfc07603801a80d0066831013808c03e81840aa04c), (92,0x7e83e41ea0e606783341960a2), (93,0x5922be95a01fc0f907483601920c105c02a014009904b825411008503f01c40d004901800a40420180070028010004), (97,0x17107e02000fa06c0308154078035), (159,0x2000f907b03a01b00c906082e0092041), (161,0xfe07c83a01920c104c81f8092021), (164,0x8003f81920c105c02c013209204401f80c0040), (166,0x8003f81ae0cf06482800fc060), (170,0xe806ed07303900cc064), (174,0x3b51bb41e40e607201c80cc064), (195,0x15406a01f40c205802a811006a014)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10bb0356801a405fe0745022682e940d120051003a809ac00c6097c80a1c1aec0d020679033684064133e034b01a6839540d6207ff02818163413d20e16807fc1aec001a06a100098033c1cea0039034081e9c08f60003035c8396400560009038e81c640e42066d03fb82844076a07db03468037c05ba0a15018280b2405f20cc100758267c0696034d072a8130418aa0a61078b816440d6208a7028d841d40a8604cb041e840cc16f100cf801c81a04001a06a1000981e9c08f60003035c8396400560009038c81c840cda039901b780dc40f2a0373034681aa4019e00df016f81aec1c0e03a50342828240fb60087017c80c6c01d60c55007bc298420ed00eb838f81c740ac20fb7035a4021e0cf2066d080c80d3c133e034d00a4400e600260039035d8021c06e600ce8043c000c0d720039035d800740d5206810335819b40cee0699033c824fc16e606bf05f08253c0cca00130365840c41cb20009001181c7c0e3a0721080c80e841d0603a3027981ac408660443021381ab40e8a073f039c81a340d220ccd064880b7c010e00a08067c000c0d72001d035481a04001a06a10009811ec0f1a0e590015800240046071f038c81c840cda036f03ca80da40d1a00df064880b7c019e099f0097803ac0d0a0d230483800dc01560c9f005081ffc184e0cd704e2811c4204a0dcd06c0402860d7200a1035a403ae133e06a103d3819e40fee056902298297407f20c7d0238836dc20d20591035a4033e0d7202df03408037c0cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c2062071d038c822bc1ee60051001b81a240d0a07f102b4831f200730013006780dcc007100cf8340819ac0cda0677034c819e4127e0b73035f82f84129e0665000981b2c20620003035c800240046071d03908406407420e8301d1813cc0d620443021381ab4069a0d2a801cc1a040cd6066d033b81a640cf2093f05b981afc17c2094f03328004c0d961031000681a840f4e047b000181ae41cb2002b00048008c0e3e071d038c81c842032036f01b881e5406d2068d05338037c074a0e07050481a14007206b501a580be4115e031b002883edc0d120c5505308011611c21076801cc1a140d5206a103d3811ec0cf2066d080c82a7c0ac204c1062a80fd407e20a6104698210411ba1077028182ea420e607af0813839cc0037063708034004e000606b9072c800340d42002b00048008c0e3a0721033c819b420320677034c824fc16e606bf05f0819ac0cca101308028318c21b606bb000d81a040026004505698368c07420443034682e2c10c202dd087e80c140d6a02f9066080d3404bd0013800d819b40cf2100501c48004a0037001b000181ae40cda067908028436c0d760c63072c800340d420009001181c7c0e421019033b81a64127e0b73035f82f840cd60665080981fec087a003904e5835b415a6039f0348836040f3607a103cf82e2c1ad206850764802fc16e200e30354815441f2606b5034682d6c220d00bf835d8318c0d72071f038c81c5412ce095704798033c123206b5072a827e200370003035c819b40cf21005086d81aec18c6000d0350800ac00120023038f81c640e2a0721080c819dc0d32093f05b981afc17c2066b03328404c003607fb021e800e41a9e01b9056980e7c0d6a079b03d082e2c1ad204b30342811f41d9209670780400e60cda067908028008c0e421019021e8272c0d5a0003035c8436c0d760c63072c800ac0012071f0281813f40d6206a90583808a405b6003901d182e2c017e0eb906bf83604154a03c5065881a240d4a023d06cc822740db20279013b8075c03d208b5035a8154401d60918805fc1aa40d620c630336819e4200a06b9080c80bfc11060319018d822741c3e0b75011e827041b3e06a50344815440f5a06b5005dc3e5c09990039800181ae40cda067908028436c0d7604fd035480b6c0a0606b1011482c1c0e72073f001181c842032043d04e581ab40ff60c63072c800340d420009038e81c54127e0b73035f819ac0cca1013034c819dc1342079b03cf80e241ad20d81034280bfc1d920339018380c5c01ed001b800181ae40cda067908028436c0d760c63072c80024003605030279813f40d6206a90583808a405b6003901c48011600120003035c8396418c604f3027e819b40cf21005086d8140c0d620b07035d81aa4045202db001c8109c0d5a0681000681a840056002303908406407460b8b0022836641e06023d034281a94011307ad0882401160e320009000181ae41cb20c630336819e4200a10db035d81a040a0604f3027e81ac40d520b070011840640e420229016d800e4084e03a305c5801140e8a06ad000681a840056071d036c811f41ee600eb03468127c06d60089058d83ae401760d57003a8077404d60c44805dc39e4084207b903da8103c217609c502c4817da011306b1034081c740e320679033684064060a0319003a822741aae023d074381a92008b02db01148033c1afe10df036c8220a007306a9035681a040d72071d038c81a441b0200690067835ec062a06d5036c83e6200370681000181ae40cda067908028436c0d760c63072c800340d42002b00048008c0e3a07190390840641ada069100098368c0742068d05c5842741e2a02dd023e80c14193600688009c1a04000606b903488033c0cda067908028436c0d760c63072c800340d420009038e81c842032079b01c5835a41b0206850881823ca0007002b001181c840cf2066d080c819dc0d32093f05b981afc17c2066b03328404c0a0e04410569801140112000302598006c05d9000380228008c1f6604410390819dc0d320679049f82dcc0d7e0be10336819ac0cca1013080c8141c15a60013000681a840012071900a18128401761005063183b6c0f360b8b0348835a40d0a0039084f82dc4000606a8805dc050c0a9a06b500228008c1f6604410390819dc0d320679049f82dcc0d7e0be10336819ac0cca1013080c8141c15a60013000481c740e22071904a781b2c0175) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10850037801440d22012d006f81a240706068d080784202028707210011800ac000606b90009800340d4200cf073a803fc028606bb062a83ad40d020685001d819ac0cda0677034c819e4127e0b73035f82f84129e06650365840c4007203cd03d3811ec0f1a0e59000481c740e220719080c8404c109a068d07c9810cc0d520dbf061780b6c0d62) (ReplayFast.packedGroup 0 0x15b8354836fc185e06b1035681ce4069a0cf505f4405260d02071d038c819b400ea))))
def a20 : List (Nat × Nat) := [(1,0x3f81f20c906082640fc021), (9,0x3f81920c104c82100fc021), (13,0x7503841960ba05702ac0c204b), (28,0x7f03241820a804c82580fc021), (34,0xec06e83681a00c105802bc15a0a4049023011002c), (67,0x1fc0c906082e016009904081f80fa079), (68,0x68033c19a0c10568280110087), (80,0xfe07c03c018208103f01a00a0048), (93,0x17007803781a00cf0630238100071034014009c02f), (95,0x1fc0fc07c03241700a905302100fc07603401600880370168090042014), (103,0x7f03241820a804c82540fc021), (117,0x2e00fe076833415a07e03e81e40d0021), (123,0xec06e834019a0c405802b414809e049023009802c), (127,0xfe07e03241820ad05402640fc021), (161,0x2f00fe07e03b01920c105402640fc021), (164,0x12807f03681820a804c825c0fc0790340090042007), (173,0x1bb8afa16007f03501920b8051028013209404401f80fa07902c014008403a0110084038018)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd1d035481aec0cf2066d001181d140d6210a3034680b8c2032072102818216c06d2037303ca81ee40f4e066b033b81a64127e0b73035f82f84129e06650365840c40e6e073d0015800240e3e071d021482ebc10ae06ad01e68003401ae00130808815440aa6054b035a81ae406a6003b0517842ac1bee0afc8009c406408f60d3303c681c440e320721080980f5c00c203c701e1841bc12e201fd0537827740a7e050f0828400360cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c20621019023d800ac0006069503a281ac40a06002305d781ab41a660721042b80f3408520d1d035481aec2146068d01718216c06e6079503c681cdc0e7a0711038c829ac07c203e9035a8154c07920353035c82bf412e205f5072c8143c06d900038015800240046071f0390819e40cda10190335819dc0d32093f05b981afc17c2094f03328404c001a06a1000181ae41cb200130365811ec0f4e1031000e81fec087a0e15050483d7c0d1a06a9016f800dc0072079501d880ea419ce03a306df830bc122203cd035881ab40e8a0075001d82c1c0aa20919069680f2408ea0065003cc058c1a75007583d381e34138e0461022f83afc187210d90028c148420350039801b8004c0056000d035081c84003a07fb0504810f40cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c2062047b0011840641cea03e901b4800e400ea005104e3401d6087a07fb03d381e340fbe10290201830ec1872101a801cc004c001a06a1073a80da4003a0679033684064006e01f102a5810f40ff603e90535819ac0cca1013033b81a64127e0b73035f82f840e42002307af81aa408f607a7070a81a3400560a0904a781b2c20620003035c839640012071f035d8395400760039003a8318407ee00eb01fe80c6c0d1209b306188432408ea0113069f401d6000606b9072a81aec0d6a00370336819ac0cca1013033b81a640cf2093f05b981afc17c2072100098008c003a043d07af81aa4001a06a1023d81e9c20320e15034681fec1cb20009038f827e41c06031b011482e34136606b10348811d40a060d3e801dc1aec0d6a06a103d3811ec0d0a029f070183ad4136e0c54801cc1aec172e066d03358199420260677034c819e4127e0b73035f82f840e420013001180074087a0f5f0354800340d42047b03d3840641c2a068d000181ae400560009001c81ac4045210bb02b78030c01d50039835d82e5c0cda066b03328404c0cee0699033c824fc16e606bf05f081c8400260023000e810f41ebe06a90015800340d4207fb050481e9c08f60003035c800240a060ba903ed841d414c2050f02b7803ac09860337040e822940a7d00378336819ac0cca1013033b81a640cf2093f05b981afc17c2072100098008c003a043d07af81aa4001a06a1023d81e9c20320e150346800ac0ff60a09000181ae41cb20009001c83aec006e0e75034280da4180e06bb004382134063600eb062a8318414c21075046e81f6c17510039800681a84007606bb001c801460e8a06b1028182e8a0073003b035d8004c001a06a1001c839d406e60003035c811ec0f4e0679033684064003a0e1503468037c0cd606650809819dc0d32093f05b981afc17c207210011810f41ebe06a9016f81fec129e06cb081883964001209c7002881a241642030500558232c193e099f086440146000606b90009800340d42047b03d3819e40cda1019000e838540d1a0023072c800ec0d760c91001c839d406d200df0335819dc0d32093f05b981afc17c2094f033281b2c2062002b000481c7c0e3a07190230840740d220a61066b8014c0ad606b5005082aea00770013000681a8400720e7501b98000c0d72047b03d3819e40cda1019000e838540d1a00df03358199420260677034c824fc16e606bf05f081c840046043d07af81aa405be07fb04a781b2c20620e59000481c740e320087042680c140616007905908391401460053034482e5c21020690801cc000c0d720013000681a8408f607a7033c819b42032001d070a81a3401be066b03328404c0cee0699049f82dcc0d7e0be103908008c087a0f5f035480b7c0ff6094f0365840c41cb2002b000480f7c0f2a0ce706df830bc0d6206ad03a2800e40d760b07005682134174a03050636400e6003a043d00118004c0f2a0dbf035881d140cf2066d080c81c840746066b033b81a64127e0b73035f82f84129e06650365840c4005607fb067380e4407be0003035c800340d42047b03d3838540d1a00df050481e341cb20009038881c64138e0c910230841540962068902458014412fa0b20800ec00340d42001303d3811ec000606b9072c800ac00120023038f81c740e320721033681a04007200cf073a800ec003a06a9003a81a341d760c9107b98267c025e00a103ff8309c1b8a055b066b81f6c0d620db7026082fe42046086f02c8840cc0a8604c5041e82de200eb0003035c800ec003a06a9000681a84002600cf073a800e40d02066b0336819dc0d320679049f82dcc0d7e0be104a7819940d96103103d3811ec1cb2002b00048008c0e3e071d0390840642026043300948113c1ece03b906df830bc0d6a06b10356836dc0e8a073f039c801d4060a026b01648365419ea0b59034882fa414c203830040c1c9c20050075834081c740e320721003a8421400a2006f834882e940d11003b800681a84002600cf073a800e40d02066b0336819dc0d320679049f82dcc0d7e0be104a7819940d96103103d3811ec000606b9072c800ac00120023038e81c640e2a0721080c81aec01fe0685001d8023401c200750842801bc029206a9002881a4401e2012d006f829840d1209bd06df81a34055607f1058b842040d5a06b1004381a9408a20229011e82c740101008d8340800340d4200130067839d401fe0685001d81aec000606b9072c8008c0e3e071d038a81c840cf2066d080c819dc0d32093f05b981afc17c2066b03328404c060a026b00468050c105602ab076680204143e0f9302198040402b5) (ReplayFast.packedGroup 2 0x4e001200230390819e40cda1019068e8216c214606a903ca80dcc06d20037042b81f6c00250037835d81a540d1a0109017181c7c0e32093f05b981afc0cda066b03328404c0cf20699033b81a0401ae0e070342837f40ac2056f035a80d4c11fa02cd019b822fc06420327000ec1d9404420d788009c000c0d2a))
def a21 : List (Nat × Nat) := [(1,0x1fc0c906082640fc021), (6,0xfe07e03341920b705802a413c09904281f8050021), (9,0xfe07e03841b00cd064830016e0b004c823c11808503f0130082021), (14,0x37715f414407d03d81740aa04202080fc044021), (27,0x3f81f80cd06002d01600a8052027011807e0340154042014), (29,0x1fc0fc07803901a00c905602140fc0790340140098035), (40,0x7e83741b40cd06082fc16e092), (55,0xfe06082f01700a003f010006c02e), (58,0x7e834019a0c406082e016e0b005002781320920478214098040), (60,0x7403401920c4044015c08e007), (64,0xda04f027012403b)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x721080c8404c0d220bb5009e80c1403560b4d0716838ac1af20a47011281a94031a01a501548033c0071003f834081ee40cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c20620003034a81d140d6205030015800240046071f038e81c440e42035901a780d4c114e06b9035a81f840a9a058f026581a9419b20f8502be810bc0d220bb5003e807340d5a10f502978246a006f000d035081aec00060695000481c640e2a003703408017400c2068d006b800fc06a606b503fc8384c0d09003f801b81a0400060695003081a3401ae06bb0084800340d42005d0335819b40cee0699033c824fc16e606bf05f08253c0cca06cb081881d140d62050300048008c0e3a071903908406400e20d1d042d81aa406e602e3068a81a140ff2003e8038c1a040d2a069105da804f405920b4d071581fcc01d10061835d800340d420037002e81a040cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c20620003034a81d140d62050300048008c0e42101901b78428c073e06910065810e4176a0071035c80c1409020e5901a780be405b606a8802ec1a040cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c2062078d000181a540e8a06b10281800ac00120023038f81c740e220719038a81c8420320ded03e4828440d22079303c781a14176a00c501cf83a0c021e02a7009e80b24079a0edd06f881a341a660439035681ae40922034f0259822fc1dea0347071583be40d490037800681a840d760003034a81d140d62050300158002400460721033c819b42032093f05b981afc0cd60665080981a640cee0e0f0346800dc1bda07c9050881a440f1e0685005e80e7c088a06b901a78073c05ba030f019c8227c1c5a0e2e801bc1aec00060695001181c840e8a06b10281819e40cda1019070781a340212000d0350800240e3e071d038a81ef40fea07fd034281ad406a60a5101d9828940d520013817183822001b06bb000181a54005600090390819e40cda1019023d81e9c006e0e15034680424001a0a090030834740d5202e30041400360d760003034a811ec0f4e0679033684064006e0e150346804240026074503588140c00560009001181c740e4207b9002e802b41a3a0857035481f6c05c6000d03128014e1efa003f870481ad2006f07a7035d8000c0012003f03dc800dc0006069503a281ac40a0600230390819e40cda1019042d8014a019f054d046a402b60d62035901a780d4c135606b9035a812f40157054d02c6400fe0d020013035d8000c0d2a074503588140c00560009001181c740e320721033c819b420320061068e8216c214606a901b981a3405c60109006b8381c0d0a0b89035a80d4c1c110013823d819ac0cda0677034c819e4127e0b73035f82f84129e06650365840c40d760003034a81d140d6205030015800240046071f038e81c640e42101908098004c14120061068e8216c214606a901b981a3405c60109004181a0401ae0e07044581a14007e07ed05c481a240d6a0bd301a9804f4065601dd005580b241f2e0def045f843c4119202c107ba81a94023202ad062a827f41af2051d035682774064a0f9900fe81e2c03d90083835d81cdc0e7a071f038e81c540e42093f05b981afc0cda066b03328404c0cf20699033b821fc0ffa0685035a80d4c13f2029f06ff80cdc059603270041808841a890061801581c84141207a7023d81aec00060695000481c7c0cf2066d080c81a4400c20e15043f81ff40fde068d034281ad41c5603530051c390413f100618348800ac0e420a09023d81aec00060009033c819b42032007101b98018200e30003034a81a04018a066b0336819dc0d320679049f82dcc0d7e0be104a7819940d96103103c681d140d6205030015800240046071d038881c842032039f074180f341be20d330356812440966106f077a832140d4a09fd04538161c1d5e05b502fa401860cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c20620691034a81a04176a013d006281c740e32072101b780dc40d1a06a90171834540d0a07ed05c4838ac1f1606b48009c1e9c0d760003000481ee40026005d0029800de06de037103ca80dcc06d2003703544014e0d22066b0336819dc0d320679049f82dcc0d7e0be104a7819940d96103103408014c000606950062811ec0f1a074503588140c00560009001181c740e220719039084064073e0e8301e682b341be204910259841bc02e60c8507238229c0d520eaf02da822c40d71005d834881e9c08f6066b0336819dc0d320679049f82dcc0d7e0be104a7819940d96103103c681aec0006069503a281ac40a06002b00048008c0e2207190390840641c2a068d0084802f400ba0373073a80e7c1d0603db01d981114079a04ad083781ae402ce0e5901a78073c05ba030f04b9802bc117d005d823d81e9c0cf2066d080c838540d1a06910335819dc0d32093f05b981afc17c2094f033281b2c20620003034a81d140d62050300158002400460721002e839d4073e0e8301ed81114079a0acd08378023409c20e46802ec1a4400060695023d81e9c0cf2066d080c838540d1a00bd035d8042400c207b90335819dc0d32093f05b981afc17c2094f033281b2c2062078d03a281ac40a060737039e800ac00120023038881c640e42037103ca80da40d5202e30046811141bc2055305d48341c1e4e03e10808841bc159a016700388017412fa096d075780c841676062906fe81a12011b06bb035480b8c0d2a00bd008481d140d62093f05b981afc0cda066b03328404c0cf20699033b81ae41cb2034f00e780c3c067203150716835e4010f02210192801960ef601d68030c1a440f7207a7035d8000c0d2a074503588140c00560009001181c840cf2066d080c819dc0d32093f05b981afc17c2066b03328404c0f9607d1069a81f6c0f5e0e47045382b4c07420da7071581aa41d5e00cb03ca80dcc0d1a0b4d001b80c3c088a003980e781ae2002707b903d38000c0d2a074503588140c0025) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9001181c7c0e3a0719038a81c8420321013068e8216c214606a903ca81e5c06e60369011980b8c1a2a0685085a83c3c0662032b019780ccc055208bf05e9843c4034a068903b08291c1af2018d0352400e60d020003034a8035c0d42066b0336819dc0d320679049f82dcc0d7e0be104a7819940d96103103a281ac400560009001181c7c0e2a) (ReplayFast.packedGroup 0 0xbb103103a281ac40a06))))
def a22 : List (Nat × Nat) := [(6,0x7f03f019a0c904c82140fc021), (9,0x3f01e008003e81c40d005502680f006a030), (27,0x7f03f019209904702140fc021), (28,0x7f03c41980c905b02c0150099046021410007e03e81c006a021), (31,0x3f81920a804c823c10a08103f01f4070021), (41,0x1fc0fc07083241880a904c822010007e03e81d00d00550268120078030), (46,0xddc56807f03f01980c906002dc1600a8051026412408c04282000fc07d026810808203c01c00d40520220108048014004), (50,0x15406a01ec0e805c02d81600aa014), (67,0xbe05501f80d404001f40e805b02c0154078014), (70,0x1fc0fc07c035018009904281f80d003701a8084030014), (81,0x78030010007d03881a00a004101f00dc06a02d), (85,0x8003e41e20ec0680324160070), (103,0x7c83c41d80e10680324160070)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0xbb07b9000681a840cd6066d033b81a640cf2093f05b981afc17c2094f033281b2c00b9
def a23 : List (Nat × Nat) := [(46,0x3f81f80c906002dc150099047823010a08003f01f408203c01c00d4052021)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2183 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2183 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2183 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2183 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 59, outRef (256+i.val) < 2183 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 315) : outRef (i) < 2183 ∧ newAt (outRef (i)) = (i) := by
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
    · by_cases hp3_4 : i < 256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 315 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 315 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 315 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 315 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 315 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 315 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 315 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 315 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 315 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 315 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 315 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 315 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 315 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 315 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 315 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 315 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 315 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 315 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 315 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 315 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 315 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 315 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 315 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 315 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 315 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 315 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 315 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 315 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 315 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 315 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 315 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 315 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 315 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 315 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 7, newAt (2176+i.val) < 315 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2183) : newAt (i) < 315 → wantedMask (newAt (i)) = get4 s24 (i) := by
  by_cases hp0_17 : i < 1088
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
          · by_cases hp15_16 : i < 1024
            · have h := newPg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · have h := newPg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
  · by_cases hp17_26 : i < 1664
    · by_cases hp17_21 : i < 1344
      · by_cases hp17_19 : i < 1216
        · by_cases hp17_18 : i < 1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
        · by_cases hp19_20 : i < 1280
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
      · by_cases hp21_23 : i < 1472
        · by_cases hp21_22 : i < 1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases hp23_24 : i < 1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · by_cases hp24_25 : i < 1600
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases hp26_30 : i < 1920
      · by_cases hp26_28 : i < 1792
        · by_cases hp26_27 : i < 1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
        · by_cases hp28_29 : i < 1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
      · by_cases hp30_32 : i < 2048
        · by_cases hp30_31 : i < 1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · have h := newPg31 ⟨i-1984,by omega⟩
            rw [show 1984+(i-1984)=i by omega] at h
            exact h
        · by_cases hp32_33 : i < 2112
          · have h := newPg32 ⟨i-2048,by omega⟩
            rw [show 2048+(i-2048)=i by omega] at h
            exact h
          · by_cases hp33_34 : i < 2176
            · have h := newPg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
end C6SharedPacket
open Replay ReplayFast C6SharedPacket
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 8410
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-8410 < 315 := by omega
    have rr := routeEq (i-8410) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue) (i))
    rw [show i = 8410+(i-8410) by omega]
    change Replay.Sat f (wantedMask (i-8410))
    rw [ne]
    exact good _
