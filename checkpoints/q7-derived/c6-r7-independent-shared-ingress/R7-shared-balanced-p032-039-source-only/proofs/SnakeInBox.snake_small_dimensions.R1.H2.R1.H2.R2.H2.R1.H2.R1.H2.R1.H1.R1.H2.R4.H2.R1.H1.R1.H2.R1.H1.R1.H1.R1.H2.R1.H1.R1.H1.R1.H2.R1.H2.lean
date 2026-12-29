import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x29294b52e2d746b994b12e0d756b8b5c1ade44a4c591988aa49a24ba7149324984e092547c83e64b52d1310c2fb17e24ec60e3694b326f92b98820d1069d3769b54d984c826296b097a58825895f16d8d6ca2a19a0ce9638b1621e10e9620a380fd07e03e4a320f6 else 0xba85d20eb8cac61e2e315b89ec45340d0be85ac419f6dd547f164e9fb5d3ec9b7b11fd1966cb23f73aa1d4c7f064e32a9d3cdf36f89ef57d8deb37f2b19bd0dbbc5be22533a5672cb9658b4a5a44e81654b40d792cfb7a49dc4ef4a513ec9e24f329337d4a60974) else (if page < 3 then 0x2bb96b4b585b697d96d616c5b22d8c9a71e78ecc73636b144509281941f1084bb25e49a24cf25ec6ce2848eb09323b11dc90e47e91692961618d8205102c8371c221bc1fe2b507b8ae455b1ae3531ba41e214d073c4b87003850af857428e14217e0be85e82f0177 else 0xc6aae1981b1c760c47267dcb24583ac7a270b1b89acf256391369eae3ff1f78f5c7763a31b98cfc6362f314988f456c9211668af99ecd7a45d2fc91148826632f490f4d74ffe7f9915cbe8ff72f890fccc24492f33e19f163731c095863d31db8dbc47426caf6571)) else (if page < 6 then (if page < 5 then 0xc68e32317d8b4c536245deceec774cfee7f4ec1982bae1d77300a573b026093db75ecc0a920e4e71e3911c92e48c81e4031ed8e9c6ee34317b8b3c52e241a8ed3c69bcfaa7d74129f4d0c999ece391db33599740866ec8d99c123a66650b99bd2379194f5e46b406 else 0x3be1deecfe77f3bf5a62d2b6972dcd712b875c2b409434a8d67e24690883a3030a3dc0e276503f9dc51e7219908c82e40b1f18e0c6962ff150f489a63d49ea0f4f7a73db1ee4f697ba4d8ded4f6f9afcd0e68af12787ccd6665333c8364132038fdc7be3c31d58de) else (if page < 7 then 0x729b956f0cd6cb2931998cec73b1caf2978cbc1b21d90ac8b644b20dc7166ab60ba5dd26e915f753229954cca71535acc5660b2fb9facb165d72eb965caee2d7154d626a53c69e2ae8573ee5b5ceae6dca52a6986b8c5c5ebde6813411a14d2468b3c11e04f016ab else 0xc0f480e40b20f905469a347648afcc40620510a882c5262891478a2c50efa57d1be842febb30c1aec5f961815d7bf15f86fb5090847df5a11d7d4be9bd65eb16d2bb5db42edb7697945d71df2f0bb57dac2d68e81743ba09d0ae847643b11d8f733b9b3b25ca4e54))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xc0c5ddb03586bbb0e03683f765c07e15aec94039f25002e89742bfadd0efed6ed9d0ce826ab3539a94d466a136d9b3e04e6df6de9b4db6702d6dbc19e04b0778149a5db3301782bc154c9ed796bab5dcb7a5c92df970ca8253529895eda36d1968bb4749db04181f else 0xb89a564b07679288e45eaab55cc27e1470e5544aa15526a9b54eaa8553f09584cc37554709b50aa84541ea0d504a82defe9954cca66e0fa9494a5a5a52d6f497a3bd360db05d489bbd51b28ff482a41e186847433bb9e066ee3777c0dd0d286d772a1cdde3039774) else (if page < 11 then 0x3831be0dea6ef3769b9cdca6e43719b88dc06df36e9b6cdb26d736a9b50da46cb3641aecd746b935b9ad4d66542aacd522a1987cc3d61e70f1870c36cfa309d848c204c4f0612a692ec85f00f15488a427e0e17ca7aedea5d1f794bc2dd997b174759caa02e509ad else 0x727b91dc86e41719b8c964eb1858bac2d612b085832c09600afe578ab655a09804bfa5f0eec7753b89dc0ede76e3b61dacecc75f3af1d64eb07563aa9d50ea67523a89d40e9e74d3a59d28e927473a31d14e887433959ca8e5272738f1c70e3071638a9c44e2070f)) else (if page < 14 then (if page < 13 then 0x50727cd3db53049ba4d2748930497a4b925a92c4953a292509254922486a524d726ace249a92d6269133dfac4cc73d932498c4c526259c6a4c3c91e3ce2078c3c51e1bf5477ee7a1de0ee87723b7b1751f27773b59da45b228514089a44ca26312c895c492172f6d else 0x93e49e23e11ed8f2c7823b11918c346062fb179833c18e0bf05e82dbf0df6efb37d33e85f32f967c4b9d1cdae6c735399dccae64731398589ec4a621b101878c3a618b0bd858c235d22e79728b905c7ae2d710b845c02ddd6cca47520a8dd466a30514a899430a16) else (if page < 15 then 0x3f61facfec4932c9164266ef224001f1c98e4bf6b323ad1a236d1b090d085835924e92506b4427255926c92449010a084487a43207583a41ce3c11af0d701b80da06c081c2660ea074036452416e09103bc1bb946c9d64d325b928a23cdea6e92cb963cb16507280 else (if page < 16 then 0xaded6eec8d63db1a58cac5b62cafdd74eb8d5c5adf56f2b995c0adb49cd6a8b5b8b8d01d6b316f4eca77d3bd0bb9ecc22292940c9e745ae4db163997c9ae65d05c82cc1620aeb4e5a43c7169ad57558aabd7cebe65443269932a995eea4992408d83571aac0007b5 else 0x3aede4f051791c3a5d570cd738b9d5fbb0b9739b925f7efbb857c2ae14b00183cc016092fe97f3bf85fc6f1d741baddcf6ed173ebacdab6d4b6a9b6bda66c79611b1ad9d6ce76d5b385b16cdf674b3959bacdb5e2bbedbc2ddf64cb23d902cd5662b2d58eecc35bf))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0xa70d7b1f88ba750fa2298b2198b0f0d9988b5e0a5844252a847144630dd4e08ff34311fd41ed1b23853ad3a8862615a51e8f44e1aedb4f5d0704073b9a503a8e7653ddd1a8d760e97451b42832d89718e46bec6895339a7cd3602486ca98d066bbd5912985e88ad7 else 0x72000311a03881c3a7c9d9a7e588625daac0bf245f9a45de002a65f8c55068e9858fdc226850239f9c64913443c58e9e6c5412cc62951263eb37e7304b81d600d750f0db105e83228329594721b00eb4a12328909a6930958c84ff8793cf5e7847d62e534ebd71dc) else (if page < 20 then 0x996c85642d3ab9d6551f27f93ec9ce4d726792f45632e274471415d397995ccad1531bc8fd0330745a0dd4f8029a7ba50504a52163da4fd4eb6ee19551892204b88110b78abe54f2ad11848d699aa3000b22269a44d581dc3b0443454cfc5f2aad49bb4dc9a60d35 else 0x96cd704e34e1f5e2ab4c9d75124d8278284018a486242d20e906482a4047383971c9000804e0256b4c5301140881550a845442a91558a9c53e099049824412409004d025c12809c047827412a3a925e80e00b94769e14f21d1cc8a48e2468fd27b33d93c5de2cbd6)) else (if page < 23 then (if page < 22 then 0x4ec1b38cf55e968f32919caca361206dcb22f5511a844144b44b38ebaf1892ca1661586d76f36596192e994ac3b64f9961a5270438111e4d635ee9061c5c03a630384315caf2cbd6264b20e186de28599507809220098704082676ae3d6b6946cd339086103ae674 else 0x40ba6aa1fd4759e79fca7a4991aff114cadc89daf894390a539c5753a185c2b2115e3401a13381b0a2b7e8af104a81577652ea6e2b03b5de8c9d36671541556de0af0a9b6412313b13c6ada5d5b78fdd1d19527bcaf30765e8a10fad94b480729430d211a23ecca2) else (if page < 24 then 0x1e64df54c50c6964806a308ed17259ca1a213f8a16a135182d4128600ddf68cac6af2ac9a9cd658f735718f554052fc6142e722144f82b018760963436e2890a152d3239d2ae670a7ec2369ec055713475a5190970d6aba62781996442191126b239ae5158634818 else (if page < 25 then 0x5d0c3456b5320a24d6b28f0dd8784a51480f600ca95a4ad10997d2cb446e22dda330f69d22cc34bad1c1bc72ce6de5c2ee1b1932b5b4285c1622242b5290c68387bbce510747ea77c3fe8e1438e088cb8a6a94674632286e2223c0c8d2b562ac985d329e0179110 else 0x9833e320ab0537c4415a0dd15192dc96ae0155e84f4315962566a558ac41a430c863c330aa32eb52bb08868ccb00de3354f0c7cd16c338946829500fa86943681f6f62e1e7ba84b84a4071d63779b27bac834a6c26fa0f2833d3990474078f2387e87f8402bdb42b)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x32c99fed4640f289ae7e3694f16dd33e176c812406a301ec2e1870ca1bc1571dd6ad2db5088c9008e4b3d082b894410bcc5e22f403ed14e6b20b765f4d6c9e533618f4b2a351637969b818912c560b48af6e082b78fe4b6ca2c517a341e3eb6b440b7adc06366913 else 0x4250f8122208204051c489d01d8c41141c4a3de6fc8131738d3953d2665c94a8eb7ec4de92b5df7b193613e214c8d240a8ce502105f17481829297ba8d4852883ca6a0a5c01e7e35c18d4008e0c633c83519901461f48c9ccee2b889d2028c66164a6cb722decbd9) else (if page < 29 then 0x5b605602cc789404ad8e8e6c46664b881f342f2a9c0569a8661520ca6780e81824b982d8b909966e846746eb1f154800d16d02e49c70340b9b392414a7b8b9ea7273a81e8bb755d20e829408d4db03381f01a207e41080452723be01d80f5dc71fa025870d09004d else 0x7981e10ece1d0b5a80dbfee0103600f90f4151038385a1eae000b0a2340e414006f192093c8ca076c3d913d10f09b142822c15206202ec2922b2a2e039018aa2003c81981dc15c09e05741120c70b6177458864987c032c1e0622af5059c23e10b0bb38846dca09)) else (if page < 32 then (if page < 31 then 0x47b1f717e211a421b3e99de19b50456c10995af52a80f1a4960c877b256c105bd08a0448fea6131808354c461151d10e824721370af275950b52a3d10f6cc16171443a200b7e3802f4a82cfae5c2245170cb820872f018d81e28885f543dd9f30f486482cd1553ff else 0xa7939354a8e392f50550c681182fd5129ba64e630c8481c60de49e0b9308dc938906c5edbf4cfd3ef20d5c1f0686f7316cf4cdfc6febd7e470123312383514edfb6ff0685c188ab86943502263a147a36f911e3a63c22538fbe7cb3401e0cf2e7dd67d9f40f0edd2) else (if page < 33 then 0x2fc31568c661b2f198721bf56767e371cbeed56751853591c5f661f17d10cced244099c500c9fa2fab3f8c00dc6566177055e17f3272b569bc86d879c401be44022fea1f9a881be08c9714c0d0db42018a56eae23407aa8d55a0c96f0a8129bee517281869a913ef else (if page < 34 then 0x11a4fd4f14892427a146584d0e68e9a9d020d59686a1e50f0dcf4111a310a08a51190b7088ab7476b3d9d78884569f0ba12976ea7d91e78f484732a721dd8408246e5a081c5c3a4448490671a2d355f386d1888f3a9a335c65229045b4ebed50e24562da40c4c644 else 0xd4ee54b3f39c9ce5671f4fda43ce96a535039d1cf266b33a79d0ce7e73b329a32d22e8e735ba9ad0769eb4f3a15cb3661b4df9dbcd766c73bb9a4d1a653b537a3bd07e77f3b3a42445b3d500b07a61b3a41f40ecf731d17a17aead7563acdd26058))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0xe3cd8360fe0ac424040112da9fc8380d31e2e5170c507c2641b0580689e407b140fa0b04f08e0140c00d0384a426d0380603c3d8669e833e32c6f81515c284bd0521d43241291e18c040c40260a0374270e70f627011803 else (if page < 2 then 0x20204afb0a9512212431c517e00443a432001900f9170ed8d8bc1720902041e11c2900882982907e030fe07302e0109b65b1100e66a8412e80dc9e82f1b61b4b784f4b21bc4008a158928ae1ef3b1b0073671d225c4f96eb else 0x502420cc09d0262d42a8c111272de088b1f4065058183f06119419a8b0764c192b09225d310e016254015a602f20b8c1047d5a2e095694bf82dd3d17e302658f5842332231141ee4cc5583191f240288720b405af5002846)) else (if page < 5 then (if page < 4 then 0x244254aaa350efc234b99092c6cc799bb328415d186176c42ced00e258074c70a52260e846bae3a0588dcbeb2c8a193f19d33ca0afe8444ae3e455bc63d80f46a1e60c00249a1732627109f9541fa34426396468625f4827 else 0x2f84488184d4d291d42045d2401c0b00b004000c890a065a4cda95e10d6244789fd55474d60dc8a09bd4019b2a4566f8a7c10a9f54293306314ca115a176efcd918b23006c8747f0a22f0250ff12873cd1a5d92a30ca5870) else (if page < 6 then 0xae3546925c36871e84a4b16c718f11f92283b46b9611543a1690331304d4e90621e0902f5e2c29c0d50321f0f89a8d715f0e424c34ae1086170b39f025278cce1a71c416ca7eff1060a87d98ce59ca4a9de90286f9dd9e1 else 0xba0dc12c598960a80703382117c0ed358203e2f1cbe87e3245ec2c8660fe0a11191941a8e812304)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x318bda469c9398b4202b0b6c42bb64be2e222a279062650d28c986600201b810099b29903886dd5968708564b02fcd429435d9f8700a14bb068629a08d9c399b071025e004cced32 else 0xc3e304f5f01e773b9d7d9bf3b9d3056c7f002766ca43dcee76b39dcae233a7244da1e0cfcee773b56a7677122cbf8ed73973284216072801678c5cd4254e6b4e20270d8aba40b19d) else (if page < 3 then 0x3be4f3b0a89e70649a4b5dd7484cce75479dce84f3a4b6adbcf99dcee75d19dcea18259d9409578020f6745d6b53661fd07ad6773b9d94891ca8e5a1316e5b3acae367aa5e74d44d else 0x840f18f9da4acdad9dce86b3b9d7ae773b67cee76e59dce83f3b6e021173a85ced3f3aa40ae740d2429e773b9db8e76fcd1cedf58d9dcee74339d0b6741d9dce82c619d81675719d)) else (if page < 6 then (if page < 5 then 0x64e74ab9dcee773b9dce976d4cd8c675979dcee773aeb54266a79dcee773b9dcebff3a87440333a68cee77090f386773b7373cfb3b9dcec373b9d774c074be1ae75e59d9ee74fe73 else 0xcea531b3fc50453e6dcee773a57661b0859d28e746f9dcee773b9daae773adfceb8ae19dae4b33a49cec523d9dcea29fac8a2c7f3aa2a6d8f3b9d80e773a67cee773b9dcec573b9d) else (if page < 7 then 0xced0b3b9d7a675c39dcee765b7b7b4473b9dced773b25cee773b9da86773b9d82e773b9d0bb6db951902b11ebdcea4b3af3cee2e62f819ba73b48886758409cee773aae54a75279d else 0xcee773a61cee76e8afcee773b9dce9071f54242333ad348e773a18ceb433b9da95d6819dcee773b9dcebb55447cee773b9dceda73ae3836773b9d5b6773b9dbd5d8f0cacee773b9d))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xcee773b9dcee0b3b9dcee75f8c3cee773b9dce8c73b9dcee773a8dcee773b9dc2e773b9db06773b9dcee773b9dcee773b9dcee773b9dcee77079d58e773b9d0ed873b9dcee773b9d else 0x1b376351ccea54559dcee773b9dcee773b9d916773b9dc8d7a779dcea2f3b9dcea973aa0cee76097ccee749f9d6be773b9dce87f3b9dcee773b9dbc12b3b9d9d6773b9d3a6773b66) else (if page < 11 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee74f79dceb7a3339ceb697f21 else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee76b19dcee773b9dcee773b9dcee773b9dcedb73b9dcee773b9dcee773b9dcee773b9dcee773b9d)) else (if page < 14 then (if page < 13 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773aadcee773b9dcee773b9dcee773b9dcee773b9dcee773a28cee773b9dcee773b9dcee773b9dcee773b80cee773b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d) else (if page < 15 then 0x896773b9da0e773b9dcebbf3b9dcee773b9dceb933b9dcee773b9dcee773b9d78e773b9dcee773b9dcee773b9dceb133b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else (if page < 16 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d70675839dcee773b9dcee773b9dcee773b9dcee773b9dcee773a82cee773b9dcee773b9dcee773b9dc73533b9dcee756b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x866773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773aabcee773b9d8b6773b23cee773b9dcee773b9dcee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcebde079dcee773b9dcee773b9dcee773b9dce9e73b9dcee773b9d) else (if page < 20 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee74b39dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee764d9dcee773b9dcee773b9dcee773b9dcee773b9dcee76f39dcee773b9dcee773b9d)) else (if page < 23 then (if page < 22 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee76559dcee773b9dcee773b9d) else (if page < 24 then 0xcee75b297cee773b9dce9f73b9dcee763b9dcee773b9db2e76899dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else (if page < 25 then 0xcee773b9dcee773b9dce9bb3b9dcee773b9dcee773b64cee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b9dcee74899dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d2e6773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee75379dcec9f3b9dcee773b9dcee773b9dcee773b9dcee773b9d7ce773a98974dc879dcee773b9dcee773b9dcee773b9dcee773b9d else 0xa66773b9dcee773b9dcee773b9dcee773b9dcee773b9d206773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773a46) else (if page < 29 then 0xcee773b9dcee773b9dce8fb3b9dcee773b9dcee773b47cee768d9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773afacee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d)) else (if page < 32 then (if page < 31 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d) else (if page < 33 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else (if page < 34 then 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d else 0xcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9dcee773b9d))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0xf406a02500af501a80cc02bd406a033012da80f406a033ea03d01a80cfd01a80cc02be80d4066025b303980d40676603701a80cf980dc06a033ec06e035019cb815c03e01800bc0540260074b815c06e01f00c005e02a0134b815c06e01f00c005e02a0074b815c06e01f00c005e0260076f01f80bc01fbc05e027007ef01f80bc04fbc05e02b007fe02f015803f780bc056027bc056027007cb015803c01800b40540240064b015806c01800b40540240066d01680ac04bac07602f015ca42332803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a00700300148090011520690148026a40d2029012d481a4052027a9014809c04b2708bc9814c06601700a004e02200349814c06601b00b804e0220035380dc052027a701780a404fb80bc052027a501a809400b9406a025002d280d405a025d405a025002e501a80a404ba80a404a005d405a029012c600b0038010006402c0140044c806402e0099900c805c02b1604b00d803c01800b804800d1604b015806c01e00b804800d5c06e01f00bd701b806402f5c032017003ee01900b801eb807c0320179904a806402b2a03500a8016a80d402a005d403a015002d501a806402ba806402a005,0xe7c0e4f0e210df30dc40d960d690d3c0d0d0cde0cb00c830c1f0bbb0b570af30ac50a970a690a3b0a0e09e009b3094f08eb08bd088f0879081507b1074d06e906ba068b065c062d061705b3054f052004f104c4049504670438040b03dd03b00383031f02f002c1025d01f901cb019d016f0142011400e500b60088005b002d0000) else (0xaa04902280166812408a005aa04d024811682137a084d68212fa084b682129a08466800c0040010407c03c01c00c2800c0040010407c0380180082800c0040010407803801800827e1179f02f80fc03f01d00d805c01ebf03f80fc06ffc07e03700fff01f80dc05ff80dc05e01ffe03f01d80dff01d80dc05f7e07f02080fff810407e01fbf02080fc05ffc08203f017c101f80bc03f7e04101f80dff810407e0378203f01b807e080fc06e02f8203f01d80be080fc076037bd02080f406bf408203d01ac101e80d403b0407a035016c101e80ec06be407203500cf901c80d4053e408203901af901c80dc06b37097cdc2333605b01d807c03801b80c804d3605b01d807c03801b80c802d6e037013805fb80dc04e017b701f80dc02fdc07e03700bf701f80dc04ff80dc04e017ee037019805fb80fc06e033fc06e03300bf903a80e406b3403a00f007003501900900293405a00f007003501900900293405a01d007803801a80c80493405a01d007803801a80c80293405a01d007003501900900293405a01d007803801a8090029d406a02500ada81d407a035ea03d01a8057a80f406a025,0xd340d060cd80caa0c940c7e0c680c520c3c0c260bc20b5e0afa0ae40a800a510a2309f509c8099a096d093e091008e108b308850856082807fa07cc079e07700741071306e506b70689065b062d05ff05d105bb05a5054104dd04ae04800451042303f503c8039a036c033f031102ad024901e50181011d00b9008b005c002e0000)) else (if page < 3 then (0x5581ac07602f01600ae04600b6b815c08e017ee057023805f5c0be05700beb81dc0be057ee05f02b805fb817c0ae047ee057029805ef815c0a6017ee05f02b814eaa14faa8536aa149aa8506aa129aa03500e805c02c01540a4014aa03500e805802a8148088014aa03500e805c02c0154088014a9845ea40d203901680a8053021004aa40d203901680ac053021004b4c0b6057029f302d815c0a76c0ae055029d3c2834f094d380dc05e028013c09404600753819c06e02f014009e04a02353819c05e028013c09404600753819c06e028013c09404600753819c06e02f014009e04a00753819c06e02f014009e0460076781bc0be04fde05f027803f7817c09e047a68506980cc02e014009a04a0220032980cc036014009a04a0220032980cc03601700a004d0250033340da05d026ed02e813401bb40ba04d022ed02e8134097b409a04b022eb02d813c0976c09e04d025d242834803401600a00490230110011920690248027240d2049022e481a4092047c9024811c08b47093d1818c06602b012008e04200351818c06602b013808e04200363815c09e047ce057027811f3815c092047ae04f024811f140ca045002e2815408a005c5026811400b5409a045002e2812408a005,0xe530def0dc00d920d630d340d060cd80caa0c7c0c4e0c380c220c0c0bf60be00b7c0b180ab40a9e0a3a09d609a70979094b0935091f08bb085707f3078f072b06c70698066a063c062605c2055e04fa04cb049d046f0441041303e503b703a1033d030e02df02b00281026b020701a301740146011800ea00bb008c005d002f0000) else (0x2da13fb603b00f806d035019009802ce206d02680b7881b40ca04de206d03580b7881b40d604d8103c81c40d3d207903480a7c81a4092029f207103480a7c81c40d2049f206903280a7c81a40ca049f20710348197c81a40ce029f20690338127c81c40d2067b0855ec2155b0853ec214db08526c2141b084dec2135b084bec2129b08466c008003081780b80580280082c00e004001840bc05c02c0142c00e004001840bc0580280082c00e004001840b80580280083840c205f02ef0837c0c205fdf03f817c09fbe07f02f815f7c0be057027ff02f815c09fbe07f02f816ff817c0b6057be05b02b813f7c0fe06102fff030817c03f840be04f00fff030817c09fbe06102f815f0817c0ae01ffe06102f815f0817c0ae04ffe06102f816f0817c0b604fc205f02d815f0817409a01dc205d02a8077081740aa04dc205d02d8137081740b6055ab853eae14dab8506ae119ab03580ec05e02c015c0a4046ab03580ec05e02c015c0a4016ab03580ec05802b814808c016,0xbba0ba40b400b120ae40ab60a880a590a2a09fc09ce09a009720944091608e808ba088c08760860084a0834081e080807f207dc07c607b0079a073606d2066e060a05db05ac057d054e051f04f104c2049404660437040903db03ad037e0350032202f402c60298026a023c020e01e001b20184016e01580142012c00c800640000))) else (if page < 6 then (if page < 5 then (0xbc84def2135bc84bef212dbc84a6f2119bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b00388103c81d40d3e40ee075034fb81e40ee037f703c81dc0afe40ee05701bf903b819c06fe40ee06702bfb81fc0f2077fe07903b80dff81e40ee057fe07903b819fc81dc0e6037f2077039815ff81e40ee073f503c81d406be40ea05501af903a819406bf40f207501af903a81cc06b710b0dc42af710a7dc4293710a0dc426f71097dc425b71094dc42337007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e207103681a7c40e206f034f881c40de06de206f03681a7fc1de07f037f781bc09e02fef03f81bc05fde07f037813ff81bc09e02fde06b02780bfbc0fe06f035ff03781ac05ffc0de06b027f781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f033813ff81c40de067e206f035813ff81c40de06b,0xb540b3e0b280b120afc0ae60ad00a6c0a0809a409750947091808e908bb088d085f0830080207d407a60778074a071c06ed06bf069106630635061f060905f305dd05c705b1059b0585056f055904f50491042d03fe03cf03a003720343031402e502b60288025a022b01fd01cf01a001710143011400e600b8008a005c002e0000) else (0x2e413209500cd0826412a019b9050826412bb209904b8066e413209700cec82e4132097b9050826412fae0b704c825e6412e08700beb826412e087b704c825c10f3e09904b821ee416a09904aea02d01380950490210029aa09904a80575413a09904ae702b813c08f045021801d980ac04e023411408400663029812c08e044021c00d0207903081060208103c81c6040f2071020c081e40e20618103f81e40830207f03c8186040fe079038dfc2f37f0b8dfc2c37f0abdfc29f7f0a0dfc26f7f097dfc2537e04001fc0f4076037017807d7e07f02000fe07a03b01b80bd7e07f02000fe07a03b01b807d7e07f02000fe07a03b017807d7e07f02000fe07a037017807d7e07f02000fe076037017807dfe07f02f80fffc0fe06f01fff037817c07ffe07f03b80fffc0fe07702fff03b817c07ffc0ee06f01fff03b81bc0bffa07d0368177f40fa07b02ede81f407e03e01ec0e406a01d5e81f407c03d81c80d405a01d7d81fc0f605bfe07b035816ff81ec0e605bbc85c6f2161bc855ef2155bc853ef214dbc8526f2141,0xc560c270bf80bc90b9a0b6b0b3c0b0d0ade0aaf0a800a510a2209f3099d096e093f08e90893083d080e07de07af07800751072206f306dd06c706b1069b0685066f06590643062d05c905650501049d043903d503a603770349031a02eb02bd028f026102320203019f013b010c00de00b0009a0084006e00580042002c00160000)) else (if page < 7 then (0x5a82cc12a035b5059829406b720b705a82cfc81740b40598288124032ee05f02c015e0aa053023af81600af055029811c02eee05802bc1540a604700bbb817c0b0057829811c02eec05e02c015a0aa0520233b01780b005682a814802cec05e02c015a0aa04600b3b01780b0056829011802ced056829411b7a0ad0528237b415a0ab046de82b415608dad055829411b7a0ad0558297a81740ac055828811402aeb05682ac057d60bb05682afac15e0ad055dd82bc15a0abe805c02c01520a60520222e01600a90530290110028e805802a414c0a404400a3a01700a90530290110028e805c02c01520a604400a3a01700b00548290110028e905c82a4053d20b105480a6e41620a9014f482e41620a9e90548294053d20a905380a7a41720a9053f482c41520a7b905882a414fd20a90538296e41520a7052f302d815c0a8053828804dcc0b6057029c1440860135b829c10e027af053821c04f6e0af053821f9c1520a7043f382dc1520a7b7054829c10f5e0a9053821edc15e0a9053f202d01580a505102100495a0a905280979415a0a9052da82b41520a5d805c028013209604a0222e014009904b0250110018d8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018d905c8264033b20a104c8066e414209900cec82e4142099,0xf8f0f600f310f020eac0e560e000daa0d540cfe0ca80c520bfc0bcd0b9e0b6f0b400b110ae20a8c0a5d0a2e09ff09d0097a092408ce0878082207cc079d076e073f071006e106b206830654062505f605c70571051b04ec04bd048e045f0430040103d203a3034d031e02ef02c0026a021401be0168011200bc008d005e002f0000) else (0xdb06b83541a7bc0d0067832818c08e02777034019e0ca063023809ddc0de068033c19408e0277703781a00cf063023809dd80dc068033419408c0267603701a00cd06202300999a0cb0628237a01b00d00648318188088d8068032418c0c40440123a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048e90688324093d20c90628127a41920c7024e8832418e049c90638314093d20c90638317641920c7062e8832418e0c5c9063821c08fce0c9063821f5c1920c7023eb832418e087e706b832418f9e0c9063811f3c1920c7043f3833c1920c7d7067832418fca0d50668317941920c5022ea832418a045e506a832418b9a0c906281179419a0c9062ea83341920c5fe06002fc1740ae04f00fbf81800bf05b02b813c03eff05f82bc13ffe0bf05b82befc16e0af04fff82fc1760afbf05d82dc15f800bd05d02d015809c01e7e82f416a0adf806002e416c0b405400e2e415209901cdc82d4152099b905b82a4133720b705a8266f81700b7059029812c036f605f02e016e0b204b00dbd81700b7059029812c036f605f02e016e0a604b00dbd817c0b7059029812c036f705b829c06f6e0a704b80defc16e0a701bdf82dc1660a7f705c82dc14f7e0b905b80ded414a09501adc82d412a035,0xecc0e9d0e470df10d9b0d450cef0c990c6a0c140bbe0b680b120abc0a8d0a5e0a2f0a0009d109a209730944091508e608b708880859082a07fb07cc079d076e073f071006e106b20683065405fe05a80579054a051b04ec04bd0467043803e203b303840355032602d0027a022401ce01780149011a00eb00bc008d005e002f0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x3c41de0e7067f883bc1d60aff107783ac19f0107e83c41dbfa0ed06682b7f41da0e5066fe83c41da06dfd07883b415bfa0f10768337f41e20ed072fe83b41d60adfa07703b01d60ca05501abe01e00e90730390150068e906482a40d3e20e906482a7a41ca0c9054f883a41ca0c9e90738324153e20e90738326000e106f03701b00d00504001c20de06c03401400608003841b80d806802800c1fc0e006f83681ac0ce02f7f03801be0da06b02780bdfc0e006f836819c09e02f7f03801be0d606702780bdfc0df06d035819c09e02f7f837c1ae05fdf06b833c0bffe0df06b833ffc1c20df02fff83841be09fe106f833c0bfc20df067827ffc1c20df067f0837c1ae09fff070837c1afc20df06b833ffc1c20df06df0837c1b60cffd07083740bbfa0e106e8277f41c20dd066fe83841ba0d5fd06e836c1abf40de06e036c1a40ca02d708364192099d906a8324133b20d70648267781b00d7069031812c056f606f03601ae0d204b015bd81b00d7069031812c056f606f03601ae0c604b015bd01b80d806a8348188054f406e03601aa0d204a0153d01b80d806a8310128054d506282540abea0d50628257741aa0c504aea834c18a095dd06a834c12be60d5069814fcc1b60d5069f9835c1aa0d3,0xe820e530e240df50dc50d960d670d380d090cda0cab0c7c0c260bd00ba10b720b430b140ae50ab60a5f0a0809b1095b090508af0859080307d407a507760747071806e906ba068b065c062d05fe05cf05a005710542051304e404b5045f0430040103d2037c032602d0027a022401ce01780149011a00eb00bc008d005e002f0000) else (0x694149a501265c02d9504a6540290007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d206583290107f03e01e00e00600202020fd0788206020fd0788386020ff07e8386020ff07e83c6000ff07d03d81dc0be03f4001fe0fa077037817c07eff06f82fc0fffe0ef06f81fffc1ee0df03fff83dc1de07fff07d837c0fffe0fb077837ffc1f60f706fff83ec1ee0ef8083fc1de07f8083fc1ee0df8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e4041fa0f505efe83ec17607bfd07d83ac0f7fa0fb07981eff41f60f306dfc03dc1e40e606b02d80edfc0f807b83981ac0b603b7f83dc16e077ff07b835c0effe0f706b82dfdc1e60d705bff83dc1e60b7ff07b83cc1affa0f50798357e81ec0f407983481640728003c41dc0ec07403401610007883b01d00d005801c3c41d20b1038f883b41d2071f107783a40e30107883bc1d3fc0ef075039819c0ae03777833c15e06fff077833c15ffe0ef073833fbc1d60cf057ff83bc1d60afff07783ac19fe20ef05781bfc41de0cf037f883bc19e0afff07883bc0dffe0f107782bffc1e20ef067f883bc1ce0af,0xf670f510f3b0f250f0f0ef90d010caa0c7a0c4a0c1a0bea0b930b3c0b0d0ade0aaf0a800a510a2209f309c409940964090d08b6085f080807b2075b072b06fc06cd069e066f061905c3059405650536050704d804a9047a042403cd03760347031802e902b902630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 11 then (0x1920b504c812406a019b705a826406e03500cf082cc13206101980678415e09903080bc033920af04c812405e019e105582640c202b00cff82a413207f0148067f415209903e80a4033ee0a904c81dc052019f105482640e202900cf082a413206101480677c15209902f80a4033aa0a904c8154052019c9054826409202900ce282a41320450148066fc15209901f80a40336e0a904c80dc052019b5054826406a02900cd782a413202f0148066ac15209901580a4033c20a704c818404e019f105282640e202500cf0829413206101280677c14a09902f8094033a60a504c814c04a019c9052826409202500cdb82941320370128067c41c2095038818402b008203fe07efe81f3f60fafc83e3ee0f6fa83d3e20f0f783bbd2068f08383be0deee8373b2058eb835baa054e9814b9e04ee683339604ae481238e046e28113820c0df80fb720b8db80db6a0b4d982cb5e0aed680b3560aad580ab52028d3829b4e026,0xb150acc0a830a3a09f109a8095f091608cd0884083b07f207a90760071706ce0685063c05f305aa0561051804cf0486043d03f403ab03620319030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xff07e82d40fe07d01aff83c416a07f03880d7fc1c20b503f818406be20e105a81c40c2035ff06482d40fe04901af0832416a06102480d7fc1e20a903f81c4053e20e105481c40c2029ef07082a40de061014ff832415207f02480a7c41920a90388124053de0c905481bc092029e106482a40c2049014e7832415204f02480a72c1920a902581240539e0c5054813c08a029e105f82a40c203f014f882d415207101a80a72416a0a902480d4053fe0e105281fc0c2025f107082940e2061012f0832414a0610248097fc1e209903f81c4033fa0f104c81f40e2019ff07082640fe06100cfe838413207d0308067ec1c209903d8184033ee0e104c81dc0c2019f107082640e206100cf7838413206f0308067c41ae099038815c033c20d304c81840a6019df06982640be05300cf0833c13206102780678419a0990308134033c20cb04c8184096019ff06482640fe04900cfe832413207d0248067dc19209903b8124033e20c904c81c4092019ef06482640de04900cf0832413206102480677c19209902f8124033ae0c904c815c092019d306482640a604900ce7832413204f02480672c1920990258124033e20c704c81c408e019e106382640c204700cff831413207f0228067c418a0990388114033c20c504c818408a019fb05f82640f603f00cf082fc13206101f80672417e09902480fc033c20bd04c818407a019f105b82640e203700cf082dc13206101b80675c16e09902b80dc033a60b704c814c06e019c905b826409203700cf882d413207101a8067bc16a09903780d4033c20b504c818406a019,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 14 then (if page < 13 then (0x2d81500360145702a005c028ac05400b0051fc0a303f7f01f8047e0070011f0028c0c1c0060011eb0158047a8054011e701380479804c011e001000476c0a301b5b00d80475c02e011d600b004750028011ff024c0fdfc07e009f801c0027c0093030700180027ac09302b6b01580279c04e009e0024c08180040009db024c06d6c036009d700b80275802c009d400a002746093fe04581fbf80fc00bf0038002f80116060e0030002f580ac00bce027002f00116040c0020002ed8116036b601b002eb805c00bac016002ea005000b93045ff83f41e207f03e81c7fc1fa0e103f81f40c3fe0f107081fc0e2061fd07883840fa071030f7838419606f030812ffc1fa0c903f81f4093fe0f106481fc0e2049ff07083240fe061024f883841920710308127bc1c20c90378184093e20d706481c40ae049e106b83240c2057024f0834c1920610298127fc1c20c703f818408fe20e105f81c40c203f,0xad60aa70a780a490a270a0509e309c1099f097d095b0939091708f508d308b1088f086d084b0829080707e507c307a1077f075d073b071906f706d506b30691066f064d0638061605f405d205b0058e056c054a0528050604e404c204a0047e045c044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (0x3801a806002a6b03500ac054fe06701f809de00ce038013b8019c0600276b03380ac04ed4067015009dfc0cc03f0133c01980700267003300c004cd606601580999c0cc0270133f80fc043f0038010f800c0043d602b010f3809c043fe06001f8081e00c00380103801800600206b03000ac040d406001500819c0c002701033018004c02060010c081fc0b603f00dbc016c07001b7002d80c0036d605b015806da80b602a00db3816c04e01b6602d8098036b602180db0016c04001b7f02b80fc02ef005701c005dc00ae03000bb5815c0560176a02b80a802ece057013805d980ae02600bab808602ec0057010005d6c0ae01b00bbf815807e0167802b00e002ce00560180059ac0ac02b00b3501580540166702b009c02ccc0560130059580430166002b008002cb605600d80595c0ac01700b3f815007e0147802a00e0028e00540180051ac0a802b00a3501500540146702a009c028cc0540130051500430146002a0080028,0xb3e0b0f0ae00ab10a820a530a2409f509c6099709680939090a08e808c608a4088208600831080207d307a407750746071706f506c6069706680639060a05db05ac058a055b052c04fd04ce049f04700441041203f003c1039203630334030502d602a702780249022701f801c9019a016b013c010d00de00af00800051002f0000)) else (if page < 15 then (0x30808403f0404201fbe03f00fdf00f803ef807c02ff807c02fb605bbb01dcf807ed80773009dc02762031a1010e2021c4013080271006c200dd004e200f8401fe009f006c7803e780bc01f3c03e00fbc03e00f9e00f003de00f003c68036680b401b3401a005b401a005e803400b2c01724032009a403200992009002d2009002e4012005c802400f1404a0058a00d002ca00d002ca009002c3801e180163002cc00b6005e046efc9c63bc48611bf45e7b4c593fe07801f80e1fc0e003f0183c01c00700307f03580fc056f006b01c00adc00d6030015bf81a807e02a7803500e0054,0x71206f106d006af068e066d064d06380623060e05fa05e705d505c005ab059805850572055f054c053b05280515050404f304de04bd049c047c045b043b0426040503e403c403a5039103700350032f030f02f002d102b0028f026f024f023a02260213020101f001d801c001a8019001780149011a00eb00bc008d005e002f0000) else (if page < 16 then (0x15e08f043cf823c10f9a0ad046d6827411b9608bab045c7822e3411792099044e3829c10f8e097043d3825c10f8e08f043d3823c10f4608793043c5821fd81cc0a7ac09602bf606b015fb035812fd81bc0d7b40d602bda06b025e7023809fb819c04fbc0ce027de067023f7037819f6819408be6073eb035f28197d816c097ec0b6053b6053025fb02e816ee816c0a77c0ba05ba6043960438e0438a043f603b015f6033015fb01f80eff01d80af88104063c406202982031014f101880b6080c405b880b4053c406202f82031017e202f014e202f016e60239c04784082021c202100cc101080670808403b0404201d,0x77d075b0739071706f506e006cb06b606a1067f065d063b061905f705d505c005ab0596057505540533051204f104d004af048e046d044c042b040a03e903d403bf03aa0389036803470326030502e402d002bc02a80294027302530232021201f101d001af018e016d014d012c010b00eb00cb00b800a500840063004200210000) else (0xb0038010007903081780a0019fb07982cfec1e60d3f507982cfdc1ea0f3ef07582afec1de0ebe7063829fbc1ce0a7ef073831fdc1de0e7e9073829f9418a0a5f50728317a41ca0c5f3072f583979c1cbb60d3065fd837c1b7be0db065ef836c1a7e20d1064f08344193a20cd064e8833c1937e0bb059f882c4153e20b1056d882b4153e20b1057d882bc153620af056f082841334209d04cd0827c133be0bf04fdf827c12f3a095046ed02e813c09c049022b6c117b6093bb049dd827e7c1277609d9d049e9824ecc1272e09395049e802c014008e046022344163a20a1b1050e88236c411b4208dd1047d8823e8411f1e08dcf057823f3c11e087,0x7d8077407520730070e06ec06ca06a8068606640642062005fe05dc05ba05980583056e05590537051504f304d104af048d046b04490427040503e303c1039f037d035b0339031702f502d302b1028f02460231021c020701f201dd01c801b3019e01890174015f0116010100ec00d700c200ad00980083006e0059004400220000)))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then (0x8003f41e80ec05e02ac13c09c04902280f99a0c905802b414008e044600218108040ac0430210059d00d806803241700b0054822010e0480147c038010007f03c81a00c205802b8140070020ee05f02c015e0a604380ba580e406a03301900840360110078030017009001bec1be0bf04e02481152e07f03c41de0ae01f00bc04c009ce05701fc0e206f0176802c014008b0447f03dc1ac07903bf403541a00c90630220091fa0f107682d014a0a20420093f819c08003f81d80e205e028013c08c03e0077c038010007903b01a00c205e02c01400700208f043813805dca0c905682a414c08801445c0e406a0330190084022e1064826412c0940440062c20ce03701780a004f023003afc0fe05402000f206e030815c07c028fe07802000fe07603881b80d005e02800f8061fc0ce04001fc0ec06e02f014009e04601f003a000fd07603701aa0c505e02540f9520a704200dc04f71060020008203e01c00c0041620a902000bbb41680a5051021005a024e106e03601a00a004081e40e3700b405002701320960440210030014ff07e83ec1cc0e4043de41e008003881b80d00500187f82e016e0b2053025806de00e004081e40836c08604200db841920b804c8258110018c6058829812c088043801ad814408604200dbc41920a30147d02f81780bb05902abfc1e20ec0740340160070ff06d02fc16e09e04e0248115fe0de06c035c18c0b704c815bf41e20ee07403401600709402a00d003801a80c0052005de06c035c1aa0c6062825812a056f606f03601ae0cf06482580ad1702d00e803c01c009002bc41920b805802a4146088d805b82801320940440063c41920a90530290110028d806b82dc1520a004c80636016e0a9050026412c018e406a0330190084022009002800c004ff06c035c1aa0cf05182200e206f0368123a01700a304400a3c018007f03881b00a004101c00c005e020fd05802b41540a404600b2000f1076034016007903480a6e01600a304400a2fc0fe04001fc0f206e030815c07d7807c02000fa079034016006a029,0x1794170916b31684165515cb153414de143a13f11380133712fb12bf12691206116f10d810a910530ffc0fa60f420ec40e2d0d960d250ce90c850c560c000b9d0b200ad70a730a1d09e109b2095c090608ca089b085207fc0799073606e0067c060c05a9055204fc04a6045003fa03a40328029e026201d80182011e00e200710000) else (0x1c80e005a02b014a08403000d6d010807402200f007002400a00300125c0ae03d81ac07c02f010ff03e81ec0cc064021008803c01c009002b901a80cc06402d010807402200f007002400aed07402f81600af05682a414c08701700a2800c0040010407c03c01c7f838417c0a004f826410e01ee806c035c19e0c90440122a414a0a2043021006a025e405a02b014a0860427202d01580a5051021006a02db003fc1be0cf04001840b00500106a82e014009904b02200317807f83dc1ae08003c81a00b0038a3810804401200500180094e06701c40bc050027811805ff00a804001e40e806802c00e00600290130023c01c008003881b00c205802b813c06002f0105e01f008003c81a00c205701c00de000fd078834015a07903480a7c41920b8054828ff41ba06102edc01e00a304001b80d0050020dc028c0f2071034f603701a00c4046021810804cb001fc0f206102e01600a004f0106802c014008e0440036000fd078834016007903681a40536f8b2609e04e00780392902800c004000e00600235810c08402b57021810802ef004302100e19c086042013b8010c0840306002a414e08402000dbfc1b00d7069031812c056bc03e010007903401600ae04101bf402e009002f403541a00c905c02c01520880438120051e00c004001c40d004f02080e006e02f004f80300100071034014009e04101c00dc06002f010780300100071034014009e04101f00e006002f0107c035010007903b01d00d005c02c0154088014e706482e01600a9044021c051d20c905401e40d2028c9054029812c0880438138050006cf064829812c088043801b5010c08402a66021810804ca981c80d40660320108045fa0f807a03c01c00dc06002b41560a504001f3f81dc0df06002fc16c0b0057829811c03e01777037c1600af053027c11c02eaa035018007902e016008804001a8053a01b00d0064829c1100870245f81fc0e004001d80e206002b813c07d7e07e83c41d80e8070034016008003b01c00c005702780fa820ce03701780a004f023003bb817c0b005782a410e02efd07c03d01e00ec07003701800bc04001f34019a0ad054828011c088c9063821c0ac04e,0x18e91886180a17b3172a1694160a15b3155014fa14a4145b13f81387133112c012691205116e10d7106610020fc60f970f330ef70e940e230dda0d690d1d0cc60c970c680c390c0a0bdb0b920b3c0acb0a9f0a15098b08e7084307ac074907000690063a060b05dc058504ee045703f403760313029501d60172011c0092003c0000)) else (if page < 20 then (0x1b1c1b405ad8c69d067013b4f833809dc08dda0e00306ef0700183b583f80fda78cefa70ceb930c4b8e8c27888bf7840bd36007001fc0f206102b81400417007801fc0e2068028010405ffe0fd070836c1a00a00305581ac07602f01600ae04601b80668205002780c005e0200060023fc1ec0b805b829812c03f01b7f033810007f03b01780a004f02300f805ffc0ce04001fc0ec06e02f014009e04601f00be9e050018008001c00c0047c030010007d03c81a00b004101c00d4060019e106b82f816e0a004f823803d2805401d40d003d01c00d40600290046b82f81700b7059029806d4006002000fe04101c00bc041e20c905c02a414c0289f810804401200500180090007f83f41e80ec05d82b40f92c05601b009a04101a80c005a024a0030010004101c00d405a020a0030010007502080e006a0300100057fc1dc0b705802bc15208e0174a015007102480e0052024e805c02dc15e0a904400a2000ff07883841b80db06c0282500a803400e006a02d0148022000ff07883a01a00af0385ec0e406a0330190084022d203901a80cc06402d01500a6042011004ae00f004001c40d80680280106f205801c008003201600a0022820b603b00f8070037013005b801ac08003b01840bc05802b814008c02000b6b02d80ec05e02c015c08c03e01c00dc04c0169702b80fe07101b80bc04c00ea703bc19c05e028013c08c02f0074b815c07102780f805e0268003c41d80cf05802bc0e153021008802400a0030013a01b00c90630310091de0e606802d81600a70510280118088043009bfc1e20ef07302d814e0a2043009a880d506481900a80480228108009920c6057829812c08700353819c077037015c0a004f00b803ac00e003f81c40c205802b8140041a00c9063031011007903881a7b01b80c406002c4098040bc03e010007903401600aa035014f0025c10e07f03c81dc0c1de0e005781c40de060b803c010007103581a00a0030b803c00fe07103601a00a0030,0x16ad16881656163115ff15da15b5159d1585156d1555153d152514c1145d14071396133212cf124511ae115710c0105d0fdf0f890f250edc0e850e210db00d4c0cce0c6b0c140bbe0b5a0af60a9f0a4809be095a08f6089207fb07640700068f063805e1058a054104aa043a03c9037303020291022e01d80167011100c800640000) else (0x7b03601ae0d5063031412c09502b64831815e0a904b021ef00f804001fc0f206802c00dc0337807c02000f206802c0154082035fd07602d41600ad05482300597107c02000f206802c015406a029e006a02000e806102c01540a004d0248080029fc08604201fa9c108028013d4829c108027fd07681b6380e406a033019009c042017008803c00f005001ada07203501980c80420115740e406a0330190084022a381c80d406603201080454503901a80cc064021008a7e07203501980c804201149c0e406a0330190084022b7816807401e00e00480153f02d00e803c01c009002a4e05a01d007803801200546013008402c011007002400d005001800927021008802400a00300122e04201100480140060025e41e407a03b01d00e60520194a41b407a02f01700b60520254e02100b804401e009004001d00a0030010005840280110060024010005001c00c0040016e2050018008001c00c0044b40a0030010003801800897814006002000700300116102800c004000e0060022f2050018008001c00c0045540a003001000380180088c81400600200070030011570420110048014006002000b350420110048014006002000b2d0420110048014006002000b2f0420110048014006002000b290420110048014006002000b610420110048014006002000b4f0420110048014006002000b370420110048014006002000b790420110048014006002000b190420110048014006002000b7f0420110048014006002000b410420110048014006002000b5f012408a009002ac915a4124012b2408a04302100140060025680450210014004e860f003870307503981c806a03301938b1bb41c8064c7462505b00db0917a415c02ebd05bf051008af316f4144022b785a704f007ade164c13801cb4c57d04e007327189417403ac9862305d00eb08179c15802c,0x154714d7148e141d13ac134912d81241121211e311b4119210ee109710400fe90f920f3b0ee40e8d0e360ddf0d550cfe0ca70c430bdf0b480abe0a670a1009b90962090b08b4085d07f90795073106cd0669060505a1053d04d90475041103ad036e033c02e302a4027f022601f401c20190015e012c00fa00c80096006400320000))) else (if page < 23 then (if page < 22 then (0x28c0c90438158090047021009e500a803400d405a02900cec02dc1520a004c821c031c20d005802b413a08e0445c01e00e106b832418008003f81c40d005002000c2fc0fe04001fc0f207102f00dc05ffc0c005f82cc15c09e03f80befc0fe04001fc0ec07102f00dc05ffc0ee06002d81600af053027811c07f01b80ba9c14606b833819207f03301780ac050027812008402f00353819c06e028013c08c01f00bff030017e0b6055827807d5606b01d80bc05802b813c032007aa03500e805c02c015409a019002e482c015a0a8050023811004c01478035016809c04a82100e156078032418e08703f81e40e003700cdf81fc0f006f833815c08003f81d80e0037f007702f81600a604701c005d7e07f037c10007f03b013c06e02fa703380fe05e028013c08c02fe106f833c17409c049022bb01780b0056822c059c20df03f817f841be07f02f815aa40d506282540e405a02a014c084012bf03f81de08003f81d80bc037017ff03c01d20ce05f02c015e0a604701fc09e02ebf03f810007f03b017809e037017f803601700a004b02200e0018b803c00fe07903881a009e030aa03500f207402e015408803500cd501a807402e01600aa04401a80669c0ce03f814009e04a023003a680b403c81d00aa03c01a8090033b00b80500264126088ee070835c19e0c9047013af00f804001e40d005701b8067180cc04e024011c084022009002800c004d7064829811c08701b0062f00f803c81d80d005501a8067b817c0b705802bc11c0870175581be0d603f81d80b0057023005a9c0ce03f81b80ae050027811805ffc0f0073033817c0b0057829811c07f03880bbf81f00e606f03601ae0c605b02580ec056bc03e0100079034015406a019bc03e010007f03c81a00ae02900cd501a807402e016c0b005702a80532416e0a9050026410c08402b00629c0ce037014008c00b9402a00d003801800a40474c06602100d805c02701100480140060025181ae0c90330158090047021001a4e0b602100d80440060026b83241700a004c822010e018d706482bc152099043eb832416e0a6047022010ffc0f807b83981ac0b303b5c01e008003f81c40d0050017de01f008003f81e40d005701c0067901a80cc0640210088032012005002400dae0c6053027c1100870036c02e016e0a004c822010e018,0x1a8e1a2a19d3197d19271882181117ae173d16a615e71583152d14bc144b13db13851307127c121911a8114410ee10a51076103a0fbc0f4b0eb40e430de00d7c0d0b0c9a0c360bc50b7c0b260ac20a3809e2097e091b08aa083907a2071806b4064305d20562051804c1043703c6036f030c02c3026d021701b3014200b900630000) else (0xf807002000fe079030815c0920380148083bc17e0b6053828810c026f106c03241880a904401238183c00e1c5c1e007203801a80cd5606b01d80b0057027811806e01fe8471707981a80cd9c0ae03701780a004f02300f806002f0136602f414a08d0454b815c06b01f00c005e0260075581ac07602c015c086016b0038010006102c015c09e020e106482e013209604a0223741a80b404a8248108014a003000fe07102080e006e0300107f83c41c20d806782800c17807c01fc0f20760388160070029ff077837c1700b7053025806d1803c815c07003701000640280088003c41d60d005801e40d2029a081c409e0300178080018008f806001e40d006102b810407c037018500180079030810407c0380184001fe0e106c034017409e0490234114060ff07e83ec13c09c049022b141680a8052828806a0298003c41d60d005802bc15a070e806b83401920c40440122000fd07d03b01aa0bc03e6d03401740b0056828013c0920470228111e60dc06c035418809402a5b82d415a0a905302200513605b01fc0f204101c00dc04c016bc03e00fe07903881a00ae04901c5f81fc08003f81d80dc05b01f53821006e0278003fc1e20e806802c00de04f017eb03380ec06e02f01600ae04f023008402d7007801fc0f207102780c00537807c02000f207302c015c070035e106782c013208e0460223c41920b80548290110028ee06d834019e0c6047013a500a803400d40600290130023fc1fa0e106f83741740920457e838419a0c40568132e00f004001fc0e206c02780c3401600a7050023010fdc0de06b834019e0870274001e20ee07603a00e1f00f004001fc0f207603881a00b005001c00be8008002080f807003501800773c1920b00578280118088c906302dc15e096043801afc0fe04001fc0f406e02b80fa500a803400d406002900c80175c1920b7057822010fec0de06c035c1920b7043815ab402280140060024b015807102680f006002d0125301c80d4066032010806c028013808800d2e05701fc0dc03b01800bc05a00eee06f034019e0c9047021c09d7e07f02000fe07102f015c06e02f,0x184c17c2176c171616f116a5163415f5156b152f14cb1474141013ba136412f3129d122c11c9115810f4109010130faf0f240ece0e780e140dbe0d670cdd0c870c310bc00b4f0aeb0abc0a4b09c1095d08ec0896084007ea0786072306da0676062d05d7058d04f60492043c03e60382031e02d50272023301cf014500d400710000)) else (if page < 24 then (0x28204f02480c00400190070033f81fa0f807083781b00d00600280100060e8058028c110028e806c0324110086042015809c048de06c035c18c09603f81e40ee056f207503901a80cc04201a808802400a0030013f41b80d0066832811806d0267f03e010007f03c81d80dc06802f016007c038d404302100f207501aff038010007f03c81d80dc06102780f80336106002fc0fe0790308104070030f806c02e012408a04302100e2069d0054824811408604201fc0e206ffe06002000fe079038817809e04101c00dc060020b003fc1be0cf04302101000580280082e00ff077833c1000710340140061ba0b404a82100aa014e406a03301900840330050018009f00f006002040c2040ea05702ac14408a01d80bf3815c0ac02700c6b8158031014db02b8158036018fe83c01800a8018f803841be0d7038013bc01920c002080c7fc19e0b705802bc15208e0177f83f41ec0ee06f02f80fd6a0ad05482981320880147e83c01c20c405681c0099e00e806c0340192088038012008a0058003841bc0d806802800be057027d801e00e004001c00b00570278082f208402200f406a03301200300100058c0160070035010006402c008002ed02e8142099049022bfc1600af055029811c02ea0030010004101d80e006e035fd07883a01a00cd05802040e1800b70578290132040014708324132094044015c06e017b7857d04f02700c2021c505a02b014a0a201270835c132094044021c0310007e83d01d80dc05d81f3a01b00d006483181100458003f41e80f106e02ec15a07c9702b80e406e033019008403e01800bc05a0260110048014004bc03e01ea08003c81a00b004101ae7032418a08602a013b341920c504301529c0ce03701ac0bc04f026811a4c0a603300d805c0270035e01f008003f81e40ce05801c00a7f41e20ee06802c00f2069024fe83cc12c07c03d81c80a604b01d00d803c01800b804800de20cf05f02bc14c02ebc05802800f8070030010007f03c81a00c205802801040700300105801c008003f81dc0c205802800fc041fa0f1077034016007903480a7b81a00cf06302380fe06102ffe83c41dc0c905481c2500f107483240700300148098011f00e003f81e40e206102b80e0052020,0x198a1926189c186017f0178016ea168715f015a7151d14ac143c13cc132812aa123911f01181113810e210a61077103b0fff0fb60f7a0f170ec10e6b0e150d980d270cb60c380bc70b7e0b280ac40a610a0b09a8095c091308bd0866081007ac06e0066f062605ea0586052f04be045b039d0354027b01fd019a013700ee007d0000) else (if page < 25 then (0x2100a004401780b404802000a00380100059402a00f204902080a4048008ce03881780a004f02300c005e0200060023f81de0ea073033815c07e9402a00f206801a80c0052005fe064831c10e07e030817fb51c0ff81d00d5066826411007e0247b839c1aa0c906302581100870247e83601aa0d206202500a9e00e805c02c014c08803800a3c01520a704381c008203fad00c605b82bc13208a044002800d3605b01fc0ec03b01c00dc06a0169b02d80ec03e01d80e006e03500b78038019c08003881b80d006102f01600a004f0237b03781b00c9060026410e0560207b03781b00d7064826410e056c002481000136102c00e004001900b0050011fa0f1074038419a0b00385e41ac0cc03b01780b805b02c015c0a004d02200580197807c03c018007903401840ae04001c00de9c0ce03f81840a004f02300bf001520a502000d404bfa0f107603a01c20b00385e01f008003f81e40e605801c00d7d81bc0d706a832412c08702b50018008003e810407c03701afe83841ba0c5051ef828fb01b80d0065023010c0840267c035810007903b01780b005702a811807003500b584180079030810407c0380186b01e40ec05e02c015c08c03801b80800320140047e836817a0ad04f02481154e06701b80bc057027812401d4007883001720a90518264100030bf830010004101f00e0060020b0830010007f02080e005e020fe07802a414607f01ffe83c41c20d804e8182800c0051820007003701a80c004165414601ef806002e416c0a804c825407146040bc03e00fe079034015406a019d203901680a805302100e803c01c009002af20d403a01700b0055026806400bec0de06b835419e0c904b015bf81be0d6069833817e05e8003f41e20e806682c00e160070033810c08404001fc0c20580105801c008003f81840b004f010568051ca00d003801780a4048007e406a0330134092045021008802400a0035c028c13207f03c81def00f804001e40ec07402c00a6e00f003f81c40d806102800c005f620a904302100596e0b0051826405141042013408802400a002000bd00d70678324132048,0x182e17a4174016b6166015fc15a6158e152b14bb1465140213ac133912c8125711b3114310e010b1104d0ff70f450eba0e560e0d0db70d460ce30c7f0c430c2e0bcb0b270ac30a1f09c9096508f40890082c07e3079a0729070406a1068c0628059e052d04ca0474041d039f033b032302cc024301fa0196012500e900ad00490000) else (0x3981ac0ce0638218108057fe07c03c01600680300140090040cec64d021674325810b268300084040c9e042d4066031415a0a90528113a81b40cc0658228095e40da06b034c124052f206d03501a60920297903a81cc0e405151024811408604273035819c0c7043011ba01ac0d0051021c0ac0540270122fc0fe07883801ae08704001e80ec06001f00be6c0b605381fc0ec03801b80bc02dfc0f706b81f80f2077bc814009e02f0148080018008a401e40b005702a814009e049014802000b5a02500e0067832416e09904b021c0c00380148090011d00d606a834011008702b0138091d00e006a834019e0a204381800913603b00f8070037011805b2683580add00b805802bc1520a2049022810e028a9053821c06c02ea401e40b005002481180880290045f81fc08003f81e80d605e01f00bf5819e0a604c822010e05602400d800d7e07f02000fe07a03c81840ae02fb260ac051027005802200f0072d382a014405a01d00a004401e8c016007002000c804c0110007883a01a00b003f81bc05fdc0d706802a010e07f030817c0516102800c004000b0047903901a80d2049021008802400a0030013a015009902a0130090028e806a82a013204c02400a2800c002080f807003501680836603b01adb01fa07c03681a80c804c0165c01e008003881b80d8068a003d81800b805b829812c08003f810407003601800829c0ce03701780b6050027813408d6004001840bc05c02c01400837e07f02000fe06e02f015c0820378003fc1e20ec074033c161bc0be05b828013e0990475e01f007f03c81d00b004101bc9810806601b00a004e0220034d816c07902b80f80700370130066c014606d01e80d61810800b8b02dc13203600f006002e0068003fc1c20d706482800c1a808403a01700b0055022009002800c0040016c00e003c81840b805802801072515f41740a201d008803c01cf683f7c41b00c906302a4110048fe04c82540fc015002f8834019a0ad0500238111fc08f04381f80e206f,0x16fa16a41634160f15ea15b815a0154a150114b8146f143313f713ae133e12a6123511ec118810fd10490fd90f690f120eed0e700e340dc30d520cd50c640bfe0b980b410add0a6d0a23099a094408ee088a0867080307ac06fa0689062505b4055d050704a3043f03ce03920370030c02b5021e01ba0154013e00e8009f00490000))))) else (if page < 30 then (if page < 28 then (if page < 27 then (0x3601440a004c82281100860420063601400990498220031fa0d505e02b414009d04cd3019806102d814c0a004d02200326c0b603b01d407c03801b80d402c015d605b02b00f20770167503381980cb045013c09b0007f83f41e20ef07603901b80d505101f2f00f804001e40e605801c00dc06b0007e83e81f00ec06683000f807903401840b005002080e006a030ec05802b414808b0167e83c41da0c0043021010004d01c00d4052020c005602000d804d02080e006a02d0148082c00ff06f835c10006102c0140041fc0bf03f010407f0007e83e81f00ec06682f00f807903401840b005002080d68210007e83e81f00ec06a81f00f206803081600a004101afe83c41da0c0043820009804101c00d40414907c030010808003c81a00b004402080e006a0300100030010005ff07883bc1d00d5067032418c0a204c82581100560275702b0082031ae056010406202ca0030016c0ae056020008203801a80c0041f00c003c81a00c205702080dc06002fc005602000d804101c00d405a020002ff83781ae0c905b826410e0569484001fa0f8076037018008003e01e40d005802080e006a0300107e83c41da04c0167c038010007903401840b0057028013c0700370105241f00c005402000f206802c01040700350148080011800a804001a008203801a80b40520200045841f00c005402000f206802c01040700350148080011a808702a0013fc1fa0f207883a01a00b005101c3f81d00d50680334192099044021c0fc06102fd0410807502200d406600c0040016c20ce03701780a004f02300bff81be07e030817e680b402080ec07003701a80900295e0ad0558278138092045016ff81fa0f807883a01c00c005b02c013208704202000fc07903801840b0056026812408203801a80a0011fc0f807b83981bc0d806b831816c09603f01e40ad5a41980920267e83541780a004e8264119fe0f107783a01ae0d5064831814409904b02200adf00e004001e40d006102c01540a004d02080d69c0ce03701780b6050027813401ddc0be05802bc15208e04380bb901680ac0528288108035002e0020009e04902080e006e02f0100030011fa0f207883b41cc0a2e004001840b0057028013c06002f0100030011fe0ee06b834019e0870277f83cc1ae0d5063026412c056ce064830011008704201d80dc05e02c015c08c04001a8084030015d7060028011008702000d4030015ff07e83c41d00cf05801c37715f414405a02100e804401e00e74035c1aa0cd064828812408a043c001fa0f107603901b80d005e02c014407c0387f83dc1d40e405b828bfc1fa0fb0730390145b40ce066032c11404f026eee2c98288084022,0x1e7e1e0e1dc51d6f1cfe1c801c371be11b561ae51a0c19c3192c18a2183117f51736167715ed15141463143413f8136d12f012731210113710fb10570fa50f1b0e690e3a0dca0d330cc20c5e0c220bb10b4e0a01095d092b08d50831079a072906c6066305d9059004f904a30440036802f802a2022f01bf012700de0095003f0000) else (0xa003fc1e20c005b02b015208703c81840820350180082820fd07883a01980b004001c00c205c02c014009a0440100032c983681740a204f0270084022fe04201f8009e00840380013f41e20ee07603841600709702b808203b01800bc05a0260075801fe0fd06e032413207903081700b0050020eb033016c07903b81330015c079037018408203e01c00c005e0260075c41f00f504001e40d005802080d6980cc03601840a004d0220074019a80c003c81d4080035ce03901a80cc064027010800c004fd05e02c015a0a404601b40592907802000e206e034014006164c1500a20147802b8100071034014009e03e017809bf81a807e03c81d406b2c05601b009a03c01a80b4053fe0fd07b83c41da0d70517c03c01d20e406381a00930007e83e81f00ec07202f01680b303e01d3841920b004c822c111fe0bf043021008203f86042004f2416e0a8044021c0ac02e0147601f00e406d03501980c804c0160017b01b80d5066832411804cbc03f81f00d605b02000fc0790340160083aa0b805382801320880438062c00fd06e83540f206102c014008341042013409202400a002000bd00d505b82a413208701400628208402200d405a0140040016d815c04101f808ffc16e0a904c821c0ee03fa401a00b0050024810c0114102800c004000b0045001fe0c005b02b015208704001bc08203f01c00d4060020ff07e83e01e80f007603701800bc04001f2f20500180080016008b003800f206102c01540a004202080fc07402200e00480140060024001fe0fd07703841bc0d806802f8140099049022810e07e00f5e01f00d605b02b0100079034016008202c9403581580a803401580700350045601c80d406603200b000c004ff07c03c01c00d406002a413208804381e40c20580248100070035010002000baa0b7054828013208700c7c03c01a80c0054828011008704201e40c205802481000700350040016e00f004001c40d005002780bfe016808003c81a00b005501e00e006a029002cb015806b01e00c005a0240067802a0100071034014009a03801a80b4052008d706482801320940438063c0100071034014009e0300178080018008f005401e40d2049f806a03001580a804001e40d005802080e006a0280107c03601800b4054028013209404400e00312807f02a00fc079034010406a0058003fc1fa0f107603541a00bc05802a414009904381f3e01a80cc054021c100079034016009804101c00d7fc1fa0fb07883a41920a29602b00d604d01a80c005e02d,0x1cbc1c0a1b3e1ad81aa91a7a1a2419b3191b18d2183b17ca1759171016a0163d15d915a7152a14e1147d142713d1134612fd12b41292122f11b2115c10d1106e0ffd0f990f360ed20e960e400de90d9f0ce00c560c0c0b330a6709dc096b0908080907b306ce066a05d3056f04d8048203f803bc030b02810210015e00ba00640000)) else (if page < 29 then (0x10007f83f41e20d004302100820310164a01c00a8034018008203801a8016a80d403a01700b005502480d400bbb8afa0a2027813409604201d008803c01cff07e83a01c00c00510264108080038018009204101c00dc06a0280107f83f41e20e805b02c00e003601700b2000ff07e83c41d60e80387f033c1760ad054821c0fc06f0175e41e008003881a00a004f017de01f00f006b02d80f206802c0154082035ff06002dc1600a904701c40de04f0205c41800a804001d40d004101c00d40600290100023fc1fa0ee06b833c17c0b703f7f83f41f00f0070835015209904201f00f207003401800b00500260124070035002dc01fe0f007782000e206802800c3fc1fa0f8078038415209904201f00f2069030016009204101a8062aa0fd07083740d805002681100193605b01d807c03b01c00dc06a026c004201000097907f83c018008e04001f80e2068033014009c04101c008001800a004001a800c004001d408203e01c00d404bf008404001e40d005802a811006a029006002000bfe0fd07c03c01c00d10548264108079030016009a04901a80a0031e00ae04001c40d0050027810406e02f0134a01e00a804201c00d004101c00d7f41d80e1068022c099500840248027f81c20df06b81f809d2c05601b009a04101a80b40535c0a6033010806c02e01380880140060027882c405c02cfe07e83c41da08403f011008203500a0022000fd07083541a00990307e83c41da0e005401a00c004101c00d4052008002fe83c41aa0a803000a0031fa0f10708354132060bc830010004101c00d405a020e807202c01580a9053028811008401a80b4051e20e106482641140880430210050018f1072832418a0a90530220051720a904c8218108036cc04201300097908003f41f00e106a03401800a804c81e40d006002c01540a0049022010406a02900c6803381980b005702b01440a0045022010c084fd07883a01c20cc06483101600ac04c82281100870420180019fa0f10768380108060022010406a03000a0030010005ce05601c80cc064026812c0580060024001fe0fd07a03bc1d80e105e028013208703e540210050004d40420150009f00a804202000f206802c0154092035014802000bc00a20420180009e00c004001c40d005002681040700350168082f00ff07e83e01e00ec06e030010007c03c81c40d005802801080820350180088040012005001800944086042008ed815c04101f802f380b404e02100e803c01c0090018009ac087033015809c04700900180097807f83e01bc0d806b831812c08003c81a00be05801c7703781ae0cf064821c09d7807c035816c08003c81c80d406803301900b00410030012900d7053026411c08804381a00b0050024811000d7907f83c01800b605602a410e07903881a00c205002080d4060020d603901a80cc06402b010800c004,0x208520071f961f251e981db31d361cdf1c6f1c0b1b801b031a5e19fb18ef187e17a6173516c4169515a21531148d13b5132b12ba1271124211f91195110b10dc10520ffb0f570f010eb80e540dbd0d400cdd0c940c650b4b0ab409e9093808bb082307f407c5072106e5064e050d04de04a2042503b5030302ad01ee014900700000) else (0x5501a807403081600aa04d00a0017a019209904201500980480026a030015808404001b00a804101c00d40412806a02a01080790340150082035ff07e83c41d00cf06002c0110087024010000bf00d406602a010808003c81a00c205801c00d4051fe0fd07c03c41aa0cd060026410e08403f01f00f206803081600a004802080d7fc1fa0f807883801a80cd060026410807e03e01e40d006102c014009004101ac001fa0f807883801a80cd06002a010e08403e01e40d006102c01400820350180012b00b403a016008803c01c0030012c20c0056021810808002080e006a0208003f41f40f807883b41c00d806a83301920c0044021c0f807903401840b005702801200820350180017fc1e20ef07503a01c80e006b03381800ac054826410e08403c81b00c2058028013409004602080d4009fe0fd07d03e01e20ec06a832418007e03e01e40d006102c0140082035ff07e83ec1e20d806a83241100870247f83f41f00f107003501980c004c82100fc07c03c81a00c205802801200820358003f41f00f107003501980c0054021c0f807903401840b005002080d400b780b003fc1f00d7064826410e08003c81a00c205f02c0140070020f8070035019808403c81a00c2058028010406a004f805402000f2074034016007003501800a400b7907403801a00ce064822010e08404001e40dc06102b81540a004f024009002800e0060017fc1fa0f107603a01aa0c9058028814009904381f0090018ff07e83c41d00d006002c00e0040007e4c2be82e814409e04e0184074022010e602b001a005d706803241880990438122f20e004001840b00570278083a01aa0cd0648264091fe0fd07c03c41d00e006683241800a8051026410807c03c81b80d806603201840b0050024010406a0300140016a80d4066832418a07402c01540a4014c005602a010006c02080e006a0280100017fc1fa0f807883a01c00cd064830013208403e01e40e006102c014009004101a80c000b80080028013c08203801a80c005e02d010002000b80080028010407003501800b404000e0040017fc1fa0f107403801980c906002a013208404001c00c2058028012008203801a80a400bfe0fd07883a01c00d005802000e006102c015c0a00300160080018008ff07e83c41d00d005681c3fc1fa0f107403801800ac05402000e006102c015c08203801a80a0018005e004001840b0057028013c06002f0168080010005f106482a4148099046021c090028e807203401980c60440210090004ff07883a81d00e407003381800ae05602a413208704201e40c2058028013409004101a80a0009f00f1074038019c0cd0648300152099044021010007903b01b80c205802b814009004001c00d405000e002f0035018008003c81840bc058026810006a005ff07e83c41d00cc064830015209904201f00f206c03081600a004802000d4050005d406603000f206c03081600a004001a8017381920c0044021c10807603701780b0057028013c08c04402000d404802100c0038018008002ea0300108074030816009a04001a8090010005e807203401980c60600220090040002ff83f41e20e006a830016009904202000f206903081600a004802000a4031fe0fd07c03c41d00d4060022010808003c81c00c205802b814009004001c00d404800c0047403541a00cc06482c01580a004c821c10804800c74035c1a00c904c821c091a808403a01840b005502680d4048008002ea02100e805c02c015409a029012005000bfa0f803f01e40b004901a80633c19a0ad054828011c088fe07c02a010007e03e81e40e206802c00d400b0007f03f41a00c004001f80f206902480d4040005ff07e83e01e00e106482a410e08003e81e40e006002c011007003500c0016000f007082640e0060024811400bfa0f807803840fa07903401840b004101ad0018008002080f0070009bc84001fa0e106802a013208403a01a00c0058028012406a028,0x2cd32c622bff2b752b042a6d29c928ca27cb26be264e25d024822335225021d320d41fe11f081e641dcd1ca61be81b6b1aeb1abc1a661a0219b9185217d4174a1631158d14f613dd12f812a211b0110c109c102c0ef90d9f0d080bfc0b720a3f09a8092b08390713066f0619058f050504a2044c03b50310021e01ad012300cc0000))) else (if page < 32 then (if page < 31 then (0xb805301e00e806a8300158099043021010007203301900c205f02e814009e048021010407003501153825c0d7056029813208604201e40e407103681a40c205d02d014009e04801f00d406002f00f7202c01580a9053022010807903881a406a02dc005a02000f205502080d406002d0100016800fd07903981800b605802b81480a2046020008203801a80c0041fe0e8070035c1800b6054826410e08404001e40c205802b814009c04802080d40614007f835819e0c0054821c100079030815808203701a80c22c08402b0078030017009001ac20ff07803a01ac0c906002a413208804382000f207103301900c2056028013c08203501467832416e0a904c822010f7007f83c01c00b605802a411c08704001c40d806102c015c0a004f01f80d8060020da068033415e0ad05582a4132088043f402dc1600a904c822010e028b605701c80d4066032010808203f00900180097007802000e206b028013c09a030fd06e835415e0ad055827813809204574035419208f044021c0917007802000e206b028013406002ffd06e83541740a104c8248115700a003fc1fa0f807803a01aa0d006483001520a004c821c100071028012008203f01c00d405002000c53819c07203701980c805e028013c09a04601d007000b4e0a603801ac0ce06602000ec07203881a40cc06403081600ae050027813408c03f01d0080038005b6057010407e01fff07e83e01e00e006002a413208704201e40e006903081600a004802080d4031fe0f807803a01c00c0054826410e08403c81c00c205802b814009004101a8098048008b083fc1f00f007403801800a904c821c0f207003081600ae050024010406a008002ff83f41f00e0054026410e08403f01e40d206102c014006a018a703c01d80e006702a010007c03901c40cc06403081600ae05002600c005e02c014008000b5a029c0ce06482f816e0b0057826411008703901c40cc06402f014009e04d02100e804401c009002a9c0ce03901b80cc06402f014009e04d023010807402200e00480157c0b0057829811c071037813fe01c00d6067030015c0a803c81c40cc06403081600a004d02080d4060028002de01fe0fd07c03c01d00e006002a013208704201e40e006102c015c0a004802080d400b4e07803241620ad053025811008703801780a003f013fe83a019a0c905e02d01600ad054028011008702400d40580298003fc1fa0f6072037817c0a705101fb7715f414406102f81680ae04201d0088039bb8afa14c06602880c2053028013408804201d008803c01c0067f83f41f00f007003001520a004c82100f206803081600a004802000d40315607403581a00c9044021c0ec05e02e81600ae055024011400bfe0f807803801920c005802a413208e04402100f206803081600ae05002000e0041fe0f807803801920c004381e40d006102c015c0a004001c00dc041fe0fd07c03c01dc0e906a83301920c0054828013208804201f00f206f03681a80d006102e81600ae05002000e006a0280108063901a80cc06402d010806e035019808803c01c009002bfc1fa0f807803801a80c0054828013208403c81a40c205802b814009004001c00d4031d00c005802a4132088042010006c028b083901aa0c9063830013c09c04201c80e206d03481980c806102d015c0a80530268110080035012007bfc1fa0f807803a01c00d5064830015a0a9050026411008704001f00f2075039010006a02e01400629c0ce03881b40d205e02e814009e04d0077f83f41f00f407803a01c00d5064830015a0a9050026411008704001f00e404001a80b8050018ff07e83e01e00e006b03541800a9050026410807c03c81d40da06903081600a004802000e006a0300120063801b00ce05b028013208804202000ec07503901b80da06a03301900c205802b814009e04d02100e006e03501800bc04802200c0048014008002ff83f41f00f007003541800a9050026410807c03c81a40c2058028012008003801a80c005a018ff07403541800a004c821c0ac0480200062e20e807003601aa0ce064821c10808003c81840b0057028013c09a048012005000b780b003fc1f00ee070032418009904382000f206803081600a004001c00828812907e83d01e00c0054026410808003401900a80500240100070035016f4035c19a0c904c821c091f00f0054021010007903a01c00d005801c00d4061d00d506783241100870247b03601ae0d5068032418c09904b025410e0560245102520fd07a035419a0c904c82100c8054026012004800c0040016c00ff07703801a00cf064821c10006102c015c0a0020e906482a00f2069,0x349c335b322731903106302d2f212e622dfe2cd72c812b742af72a9429fd298c290f28b9284827e5269725e524a4246823692250214320781f511e0e1d351cd21bd31ab91a07193c18be18311763167115a5149913c112261176105d0fe00e920d520cc70b940a3a086b073806ae05a104ae03bb036502c1026b01c700ee003c0000) else (0x1fe0fd07883bc1d80e4070835414407c8003f41f40ec06e01e40ea035e805802a413209704a822010e028dc06c03541a409403c81d40a8035ff07e83e01c20c0054826410e08403c81c40d206102c014009004001c00d4031f00d406803381800b4054828012a08e044021010007903b01c40bc058028011808003801a8017c01d00d506803381800ac054828013208704202000e205e028012008c04000c6002b01500800388134070035014008000bfe0fd07c03c41d00e1060026410e08403c81c00c2058028012007003500c7e83c41d00e105802b014009504702281100840387f83f41f00f107403841920c005c82a0132095043821010007903801840b005002400e006b800b404001d008203801a80b405202000a7f83f41f00f0070830013208704201e40e006903081600a004801a8063fc1fa0f007303841b00c9062830014008704001e40ea07001a808000bfe0fd07803a01c20c005a02a013209504382100f20700308140090035bc04001fa0fa07c037017808003c81d80b003801af0303901a80cc0648003f41f40dc05e01e40ea035b805381e00ce04001c40d605e028013c06000e86042008ffc1dc0d7067832411c04eae03f41e80ec06e03601ae0c905d027810c08403e01740b40540265841fe0fd07c03c01800a904c821810808003f01e40d006102c01580a004802080d6800ff06b830013208604202000f206102f816808203501858021810806d02d010407a03500f5940a083fc1fa0f006002e01520a304c821810808003901a00cc06402e814009a04101c00d405e020a003fc1fa0f00700300152099049021810807903b81a00c205802b814008203586042010e8810c084030817c0b405702080f406bfe0ee05b82c015e0a904380baf216007f83e01ea0f207703b01c00dc06483001700b7054825810e08003e01e40e206f03681a80d006102c015c0a004101f80e806a0300160072c014007f83f41f00f0070030016c0a904c821c0f207103401840b00570280120082035b083fc1fa0f8078030015209904382000fc07903881a00c20580280120082035b703b81ac0b605802a410e07e03881bc0d406602b010407f7c0b0057829810e071037813e5006801c00c00520260120017fc1fa0f807002a013208704201f80f206102c014006a018b003fc1fa0f807803801920c005b82a013208704201e40e206803081600ac05002080d6c00ff06b832416e09904382000c205802b01400416007f83f41f00f0070030015009904382100f207103401840b00570280120082035b003fc1fa0f807803801800b6054026410e08403c81c40d006102c014009004101afc035815008003c81d00d005a02c015807403801a80c003c01c0035e02c00ff07c03c01920c005b02a013208704001e40e2068030817c0b405802b0140082035b003fc1dc0e0067832410e08003081600ae0500107c03c01b00d50678324150096044021c0d0048f807803a41b00d006483181500a704401a00914e07c03801ac0ce064830017c0b705682a013208804381e40e407103301900c205e02c014009a04101d00d406002800e0016b4053819c0c905f02dc15e0ad04c822010e07203881980c805e028013c09a04201d00880380120056ee2be84a41c00c005102000f206102c014008404101a80c0045fe0f807803801920c004c821c10807903801a00c2058028010406e035bc05801fe0f8070035c19209904382000f206803081600a00380105c01e008003901c40cc06403081740b40500268108074030017808803c0120054b82580ae056021810807203881980c805a021010407c03c018009804802200f0073141580a5051025406a024a204302100b404101e80d403d6107e83c01cc0e406002c014408b0430210100066032014008203801a80bc04001ed805c026412608800c5041fe0fd07d03e01e80f007403981c00de06e034018a0c005b028813208e044021810808003f01f00ec07203301900b4057028013809a04101f00e006a0280100078039960a204302100b403a00f0072800ff06f034018008604202000f206102d013808203701a80c003d6107f83e01d00c005b02a413208604202000f206102c014009c04802080d4061700a603c01d00c0056026410c08404001c80cc064030817c0ba050027812008404101d00e006a02200f5c029c14c07803a01aa0ce062826410c08404001c80cc064030814009e048023010807403001100780397807f83f41f00e806f03701ae0ad051026410c08404001e40b00560260120070035,0x337932fc3298322831b830b92f862e872dfd2d0b2c672b412ab729d228ed28082763272426c02628260625b024d723ca230b229b2158205820361fb91f561d861c6c1b6c1aad1a4a19e61928180e1769165c154f1477135012ab1214117d0fee0eab0ddd0cf80c1f0b1f0a1209bc0959084c080305e5058204a903a9025b010d0000)) else (if page < 33 then (0xff07e83e01e00e106002a413208403c81800b005002400e006a018ff05d82c015e0ad054823810e02eff07883a01c20af0384001fa0e10680324132087042018009003500c7f83f41f00f007082a013208404001e40c0058028012008203801a80c00310007e83841a80c904c821c10806002400d4031b00d406803301920c60440210091c80d40660314109fe0fd07c03c01c20d5054026410808003c81800b0050024010406a030ff07e83e01e20e006a030015209904202000f206002c012008203801aff83f41f00f107003541800a904c82100f206002c014009003801a8063fc1fa0f107403801a006002080c7fc1e20e0054821c0c004101f80dffc1f00e006002a413208704001e40c005802a810407003601a80c005a005f806002000f207402c015c08203c01c00dc06002fff07e83e01e00e006a03001600a904c82100f206002c014009003801a8063801920a904c821c0c00560177f83f41f00f007003541800b0054826410807903401800b005002400e006a018b883fc1f00c005b82a413208704001e40d005802080e0060020bc03fc1f00b7054826410e08003c81a00b003f01c5e41fe0f007003001600a904382000d006002801040700370107483601520a7050026411008700c7803801ac0c005a027813807903501980c806002c013c08c04101e00e006e0350120083c01da0e807003001600a9047022010808003601800a004f026810407803801b80d4051fe0fd07c03c01d80e006a83001600a9050026410807903481800b005002400e006a018e006002a414e08404001c40c004f02080f00700370187f83f41f00e0054026410807e03c81600a003801a8063fc1fa0f1070035015009904201e40d206002c014009004101c00d6f00f803e81e40d005802080d4053fe0fd07883801aa09904201e40d206002801200820350148062b00d8050027813408203501800bc05a0290100030011c80d4066031408a005e806a83401920b8050026410e04800c5e01f007d03c81c40d005801a80a6000ff07e83b01cc0e1066831417808703e7f83f41f00f007083601aa0c906002a411008704001f00f207103401600a004802080e006a020e706c03401920a9044021c091ca0d806a83401920a90440122000ff07e83981b80cd06282b410e04101e80d7c019808003881ac0a004f026811006000cff07e83e015008403f01e40c205802800e006a018ff07e83e01e00e10648300152099049022010c08404001e40d005802800d40417907f83c01de08003881a00a0030cc062830008a0400034001fa0fa07c03c41b80da06002a013c08704001f00f206802c00e006a0280100017fc1fa0f807803841b80c906002a013208703c81c40d006102c014009003801a80a0031fa0f807083741920c005a02a0132088043821007003500c4001fe0fd07d83a01b80d8068032417808804381f00910007e83e81f00f006e030010007c03c81c40d005802801040700350180083f41c20dd064826412c08804200d40310007e83e81e20d405e01f00f207501a80b2820f806a02a010808003c81a00b004101aca42000ff07e83c41b40d006002f413c087038014009e04001a80c00520208003f41f40f807883701b40c0054027810e08003c81a00b004001c00d4060029ff07e83c41a00c005401f80e004001880a7f41c20dd06002100f206102c010006a0240040017fc1fa0f807803841b00d006002a013208704201e40e00680308160070035fd07c03841ba0a804202000f206803081600700350144001fe0fd07603981b80c505e021c0f9fa0e106e82d012a08401aea02d013809504200d7fc1fa0f8070830013208604201e40d206102c014009003500c5c01fa0f007682000e206e02800c3841920b004c824811008604201e40e2069,0x2af42a1c29ac296328cb27d9274126d1269525b024cb23e62376230622142170207e201b1f1c1e501dab1cdf1c6f1b561a3d1924187317c216ea167915ae14fd14b4143713c6133b120811a5114210aa10200f7c0e7d0e0c0dc30cb60b9d0adf0a2d093a08bd083207a706b405b4052a0486039402e30265020f01c600fb008a0000) else (if page < 34 then (0x4600c205802a80e006e03500c801f601920c606201e40e2069ddc57d05101ec09604201d008803c01cb0038010007f03781840b005001f8083e018007f03c81c40d005802080e006e0300107c03000fe07903a016008203801b80c0041ec0d806b833c19209603f81840be056b083c018007f03c81dc0e206803081400820380185c01e008003f81dc0e206802800fc061f00c003f81e40e206802c01040700370180080033e00e003f81e40e206102c013c0600290107f83f41e20d00540104063fe0f807003000fe07903a01840b005002080e00616106002b815808003f81040700350105001800ae05602000fe04101c00d4041fe0fd07883a01c00d4068030016008003f81c00c205802a0104070035e006002000fe06102c013c08203801a80b4041b00d705b82a41320940440063e018007f03c81d00e205802080e006e0300105801c00ce06602000fe06102c01540a0020f806002d80fe079030816008203801b80d4060019003d540b0038010006402c0140046ee2be853819c0a203701840a004f023010807402200e003bf41e20ad052023008203d01a80b2800ff06002fc1000710308104071fe0bf02080fff41e20bc056829011802cafa12907c03c01c00c005101e40d006002c01400700350180082e00ff07e83d81e00de05f02000fc07103401400611803a816007a03801a80800320160046002d010007402080ec07003701a8092000fd070836c1b00d70680283fc1fa0d7064830013206002057d07c03c01c00c005101e40cc06403001680b0050027813408203a01c00dc06a03001000737615f414404201d00880394e0a6033819807103481780b805002781340940440075841800b604001d80ea04101c00dc06a030013008002d4006b030015808002b01040700350105c01fe0f005f02c015e0a604702000e206802800c005df00f006b03301800b604001e40e206802c014008203801a80b4041f00f0070030016c0a204902280f207003401840b00570280104070035cc06002000e205c028013408804101c00d405a020de810406b7009603c015808003901c40cc06403081740b4050026810806a03001780b404401e009002a820f8070033816c08003c81d00c205802b80e00416007002000c205b02c015c0aa050ff07e83841ae0c904c8182820f004001c40d005d02801340600200070023e01e00e006a030014409204501e40e006803081600a004101c00d40536007c03801ac0d406703300f206803081600a004101ad801c00d606a033810006102c0150041bb8afa179070030014407903081600a004202080e006a0300117f83f41ec0ee06f02dc15e07eff070035c19208e03881bc0c002ff805402000f2074034016007003501680a40114e06701b80c2057028013c00f6008003fc1fa0f106b832417c0b005102000fc07003081600a00208003fc1fa0fa07c03c41d80e106a032417c0bc05a02c00fc07c03a01c00c30007f83841b80d0064828013e099bc03e01e00d606a02d81000790340160082035bc03e01ac0d405b02000f206802c00e006a029ff06782f814009f04b7f83f41f008403f01e40b005001a8062000e106802641140860420180090018,0x244323d2237c22fc227e21e7215d20e0203b1fbd1f191e8f1e391d951d171c991bb41b1d1aba1a23199818e7188317c2175216e116b2165c158e14e9146b13ee138a132711fe11a510f310410fc30f110e390d540cb00c8d0b660ac10a5009fa0962087d07cb074d067f061c05ac051504b103d802e5027401dc014400fb007e0000) else (0xff07e83e01e00e807303801ac0d106703301920c406002e416c0b005782a414c0a5051028013208e046022010e08003c81c40d206102c014008203801b80d406002800c801ae0134078035819c0cc05a029410007203881980c806102f81740ac05002080e006e035018006400d6107f83c01d00d606703241800a904c821c10007903881980c806102b01400820350147c03c01c00d606703301800b6054828810c08403c81a40b005002080e006e03501800a0033fa0f807803801ae0c906002e41520a004c81f80f2058028010406a02800cd041fe0f8070035c19209904382000f206803081600a003801000675c1a00c9054826410e07903881a6f216007f83f41f00f0070030016c0a904c821c0f207103401840b00570280120082035b083fc1fa0f807803241800b905702a413208704001f80f207103401840b0056028010406e03500ceb832414c096047022010ffc0f0074035c1a00c904c82100fc079034ff83f41f00f007003601ae0d006483001600ae054828813209604a02280f206903081600ac05002080e006e03500cd001800a20430210100079030816808203801b80d4060020f807803801ae0ce064830016c0ae054825811c08804201e40b005702080e006e035017008002dfe0fd07c03c01c00d706883241800b905702a414009903c81a40b0056028010406e03500cff03381980c0057021010007e03881040700370180067c019c0cc06002b8108080038014008203801b80c00334107f83c01c00d806b83441920b605702a414409604402100f207203881980c806102c01580a004802080e006e03501800bc0337007802000e407103301900c205d02d014009a04201b80d4066030017808803c01200578030010007903881a00c2050027810407003701800bff41f00c904c82140f205802800d7e01e007f03c81d80e807103401600a002ff806b02000f207603a01a00bc05802b811802dfe0f207783981c80cf0517883601a00c906202200f2069014ff83f41c20d506802640c1fa0f807083781b00d00600280100060c905602a414008c044013805c02c8c01600ae05502080e006a019003fc02000f207402c015c07003701000640280088003f41e00e106802640e006002a6a02700e805c02c015409a04402080d403b4106b01d80bc05802b811802d2705f01f80ae03f01d00d805c01900bc9c17c07e01f80e806c02e00f7c02d00fe07903b01d00b004101c00d405a02400a7c03c010007f03c81c40d005802800e006e02fbc03e01ac0b604001e40d406802c015c0700350030013dc1d40e6072034c1454006002000fe04101d80e006a030ff07e83c41a00af03c81a4053fa0f107403501a00c005802000fc07002a010407003501480837715f414405f02b813c08403a01100780394007003001620a904001fc0c003801afc038010007f03c81d00c205802b8140070020f8070035819c0cc06002d80fe07903881840b0055028010407003501870035819c0cc06002b0100071030816008203801a80c005a0240105c01e008003881b80d004d0258117c41de0ce037813805df00c003f81e40e805802080f0070037fd078830013206002a0102fe0c0040010407c03c01c53819c0b605701fc0c205002300dbf41e20e807082b40e1d00d806b8340192088034811ff81de0e003f81e40c2058027810406ffc0e003f81e40dc06102c013c082037bf03f810007f03c81b80bc04101bfc03000fe07903881a00c205802080e006f4e06701fc0e406e03301900c2050027813408c0420110048014004,0x285c263224f123d722b121bf20e620761f5c1e1b1dc51d3b1bc71b0819d518af17fe174d15b1149713e6137612ec125511ff118f113910bc104c0fdb0f440ed30e490de50d670d030c5f0bc80b160acd0a5c09f9092e08a10823078c06a705cf055e05150498044203eb037a033102ce025101d4016300d90000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2236 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (6814+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 6814 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 6814 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 6814 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 6814 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 6814 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 6814 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 6814 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 6814 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 6814 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 6814 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 6814 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 6814 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 6814 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 6814 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 6814 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 6814 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 6814 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 6814 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 6814 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 6814 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 6814 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 6814 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 6814 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 6814 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 6814 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 6814 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 6814 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 6814 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 6814 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 6814 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 6814 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 6814 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 6814 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 6814 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 60, refAt (2176+i.val) < 6814 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2236) : refAt (i) < 6814 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<6814, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2236) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<6814, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2236
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91f01e480cd416420339066680c7c07d20ba503a181cdc1b820b530867803a41aa600cf0842802f40ff20945050f8286c00020d5b0090804341cb2026f01388020402e60a2f043f43706109a01d3011f834861cc60f028634c0e84117209d5039181e14073a019f05b48237c03a6028d00ea8091c1f7e025501308270c04de09af04c181cdc0216024d0535844b4024200fd06e4406960d96046500f58069418b3084d014ec0f2407d101a58365807ac03ca01df023281afc0cc60645031381b24179a08b903618067c16d201d3014680764048e0b5304e1803a4166206950060802f40172084500d280fa407aa07e707b58240c044e0f450360406960d2a0845036481b0c16d2024700ec8067c0e4606cb035f8198c0c8a0627040582044109e0f6b03608089c14d601f501b4822440662018787ab80f5405b5015588b7822e40f0a03a108a78061c02aa0673070c81c140e5e00010009826b41265015580c380554179a08b903c280bdc060e039d01d08453c0fde029d0132824cc16aa0d51046f80a04051e00cd00cc80694033e0c2b08af823740fbe07e10391842bc04620bfb048f80f24067203e902d780fda17f708dd037d81ac41cc6092b842083482053b018700aa845bc179a08b903c280bdc060e114f03f781c1c12820709039180a741002091f07b980f24067201d3011f80fa412ce0e6302d280fda053b116f03838061c179a08b903c280e840dea029d049581ad2053b116f037a8453c12820723038481c1c030e015505e6822e405ee02ff018380e7c073a03a103f78210414fa031f03ff82064053a034d023080f6c1baa0fbf06468254c0a9e0281014782f8e219e0a3b87a1808c20a9f0e6d05cf810442111029d838382f341172078505fd803dc03a6023f01408323410fe02310736809bc04e20b9f0844835bc12a607c7012681044076e117480c3c055422de0bcd045c81e14060e03a108a781fbc08ca029d031a819540ce60939070c818cc0ca606710371827dc0e0a070b039780004144202650009807ac003e03e900778061c079203d50074803ac176a017f037b802f401921122814ec119402aa116f045c81e14060e114f03f780a740e1e0a710384807ac04ca001301f480f24022206fa814ec1194179a08b903c280bdc060e039d01d08453c0fde0a3b039180a7404ca001302a78247c079208cb01f4807ac18d209ab84d5803aa0a9f029d0009828ec0e4608b903c280e84229e054f05f1837dc0df2072f000083164177d0be380098099408ca0bcd045c81e14073a03a100ef8079403d60db90646821fc16d207b300d1819ac0dbe064d031781ac4018e00eb0077803e4047e02810853802a41ade024f003e801ac2136001f07cc83b240e5e0e2c82a7c0a7400260265051d81f7c0fc6046505e6822e40f0a02f7017f80c1c073e039d01d081fbc10820a7d018f81ffc069a081901e980f54022206f900f580f9c10ce0be300c48074c214e018106468092c04a2024f04a98426c1d92041305b7810140a9e0daf0675811ac17550be385a98433c138600c701ba80d7c0d39029d851d81c8c08ca0bcd045c81e14060e039f01d08453c0fde064f033781c1c0c6206e100ef8079403d603e901f380f2407aa07e703f68240422e60c8d043f82f8c0d6a00c703a68083c01d600f500a7808fc0502006500a2808cc1ade07d3053580a7402560a670448807f41a8f072f075e42f8e0e0e01e500ef81e141082034d040c8219c17f60be303fd834961ef606a085fdc2d4c219e09c3006380dd406be06a085f1c1c1c01ee023f0140835bc22e90a3b823282f3411720785017f80c1c073a03a108a781fbc192a0dcd07e4824f4128201df00f2807ac04ca001301f480f9c0222093b07c382f8c191a087f04a981ecc03460a3b07c4824fc01f2023f01408031c1ade02730669802a4049e006b05cd83e6412350a3b849d8210411d20bfb067482084162e0803024b80fe407e2115f048d80a040326036b813983fe41239011180cf804441351015588b7822e40f0a03a108a78205c109a0155051d80dac0e0a070d082b824ca06d7084d045c81e14073a036b0262c1c240df60ecb06e240dae109e084d05e6822e40f0a03a101b58131404ca0d51046f824b6033e06b08262c453c07420785045c828ec1f3a0bcd037a81bac22ce06b506468031c0e9a092d0850803aa06d703a10427822e40f0a039d08a78213414760f9d085882f3413aa0817040880bdc05fe030703f7829f407a603df01eb83efc213a0dc101b5845a41265036b818f81f8c179a08b9037581a841a4a08db05a181044117e0ceb080f80d5408d604c501b5428ee1272094106a3824ea02ab084f04268205c22de0bcd045c81e14073a03a108a781fbc08ca0bfb08b88055422ae115900ef807941c220e19038281adc0dee06ed0397800040e7e001303a6828ec003d0e1181d0822e4179a084d04278455c0e46078501ce842f404ca001306dc8323410fe0b6903d98068c0cd606df032681ba40c5e06b100cb8031c01d600f9011f80a0401520f5d06b783ca21b730013013281e1403a601c901468077416a600e9013982dac1c2200c706dc8020c216e0643000f8232c006e072f0529442f6074208b905e682134109e115703918205c0f0a039f03f781bd422e606b50646821fc018e074d0107803ac1bda00f7011f80a0411960d6f08ba80d3202ab114f01d080e74179a116f04268213c0fde0817023282fec22e207e103ef822e40f0a02f7017f80c1c14fa03d501eb8055422ee0709063a8099418db001304d44055611720785070c818cc0ca60705038581bdc0dda072f00008288404ca001300ef80794227a001f0127803bc030e06ff007482ed403020c6d005e8055421791177817b8453c0742039d05e682134109e07ef040b8119417f61171053e80f7c1172078508bb837dc0e0e06f9039783d361e9a0b6888bbc11940fde081708a780e84073a0bcd04268213c17f61171018f80d3405ee0a7d01eb80f4c0e4608110405822e422ed) (ReplayFast.packedGroup 2 0xa710674813ac1042033504e1823e408e204a7073f8121416a600c7049f40cd609d601d3014083594191a041b04a9812d41bae027302538135c1ff9015583c280bdc060e039d01d08453c0fde08b905e6845bc02aa06650458818a40c8e06c903638189c0c8a0663035f81b340d960723067a81c5c1426071504f48283c034a0c690361821341002))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x801064181a9a18d307930063803ac029e00f704fa831cc0e320677037381bec0e9a0d1d039381cec1a6610d28509c214c0fde04eb069e8349c183204d78430841c2066b) (ReplayFast.packedGroup 0 0xc6982d78284c1bf20639032c81aec1a5e0001051081e4c018e06f10075831a41b76))))
def a0 : List (Nat × Nat) := [(136,0x70035818e08003b01840b0057028013c040016), (170,0x1fa0f807803801920c005c82a414009903f01e40b005002080d4050019), (195,0xa703381920a604b023811008703901b80cc06402f014009e04d01d007000c005), (210,0xff07e83e01e00e006c03241800b905b02a4140096044021c0f206902c015c0a004101c00d806a020), (334,0x7403601a00cf064822010e048), (410,0x3f41f00f107403801b00d706803001600a204b022810c08404001f80f206102c01580a004101c00dc06a020), (437,0x5e01f00dc06c034812808604202000f207602c0150070035), (610,0x1fc0f8070035819c0b604001f80f20680308160082020), (619,0xf306a033018a084), (679,0x5e01f00f006e03601ac0c405b02501000790340160082035), (1173,0x3b817c0af054823810e02e), (1174,0x19c0ae030817c0ae02e), (1237,0x6002d810007602080f80700370180098040016), (1289,0x7f83f41e20ef074035c1920c606282c014409904b02100e0056), (1309,0x17007802f81600af0530238100071034014009e030), (1521,0x2e014007f83c01800b0057829811c08003881a00c20500278104070030), (1533,0x2e00f006702f815208704001f80e2068028013806002e), (1580,0x3a01b00cf064822010e048), (1588,0x7e83e01e20ef07403801ae0d0064831818a0c005b02d01600ae0510280132096049022811008704202000fc07903801840b0056028012408c04402080e006e0350140080032008), (1590,0xe006b02000ec06102f01600ae05002300dc040019), (1680,0x2e016007f83c01c00d0067832410e08003881a00c205802b8140060020), (1682,0xe406b02c01580a9053022010807903881a40ac035), (1699,0x6002000a004101c00d406002d010006401c005), (1756,0x2c20f806b030016c0ae054821010007903301840b005702080e006e03501800a0032006), (1760,0xa083fc1e00e0067832410e08003881a00c205802b8140060020), (1958,0x3fc1f00f007403801800a904c821c10007903801840b0057028013c09004101a8080010005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb9d01f4816dc03d60707037c82a94064a091e85cec0bdc12020a7d018381c8c073a07ef04058213405b606f501928456c154908e980aa80b44073a03a108a781fbc127208b703c482e7417de08530424822bc11d20ce906be834a6083e042104a08247417f3024f088f42fbe1272078903f782f34149610f5021082fba173b015508a780e74116e00cb012e824e40f1202d101d081fbc060e0a4b04298212408c608af05fc82e7419e7111f04f38004c03a601d1065bc02a418d3007704b942e7605ee030701ce822dc0196025d049c81e2405a203a104a082e74170a0bed049d80f140912048b023f82a94127e044704e680b0422090bed810f82fb2173b046303c481fbc0f4210f702d88436c04560b7b04b78093c220e0b9c85fcc23a409d605d306794292e0196093903c480b44179a093d0075843dc03d601d302328279c182a0bf880aac0e740742114f03f7805540eca080704068205410760303017980c041d221083033c818ec0cb6070d04fa829c41bf206cd031c81b9c0cb20677016c831cc1442071905eb81c2404ca0c69023183ac416f60c87001680f5418ea09a900e18005403a6028d00eb80774176a027300c28093c0e060ec901df81bc40e7e0d7906868065c126200bd00028292a18d3039d036681c2404ca09f5063981c640c72065b031d819641442070d016c819dc0dce067901d081fbc179a070f084c835bc1b8a046500ef8079404e603e9012780f2407aa0c75038181bec03860ec900e98075c03b20c69037842f5e0fde0e97019c8459202ab039d01d08453c02aa0e910841819e40c76065b0386827d414e206cd031c81b9c0cb2067703c480b6418e60a21038c82f5c10a60463074b81c2404ca0cb7021081c0c049e0273014080a34176a0c8d00e184294032a0f36865bc214c14e20463074b81c24109209f5063981c640c72065b031d819641442070d03c4819dc0dce039d0366837e40cf2039f01d081fbc07d203e701ea81f9c0fda0c7503f5826a41032089700e180c3c002a074304198219c005a0d1f00eb8073c03ba0c850803834cc1906018501df81bc41af20a2f04988343217af114f00aa8420c13ea0c73038c818e40cb6063b032c828840e1a02d903c4819dc0dce039d0366837e414e20679074880e840fde0bcd0387842641ade0bd705ff80994126602730232845ac03be01e5012781c0c1d9208e5078481bc407aa0c75037d8070c03a601d700ec831a6176a00eb0074802f41ea90bff83848107c1b2603cf08b583b3405da0a79013881c0c19be0a7e85ebc453c02aa1083038680b640742039d0366819e40cee09f5063981c640dce0639032d818ec0cb20a2105e6842641ade070f027981e241bf20a71040582044102e084d042781bec0de20bd303848371404ca0b6902328077c03ca027300e98075c03b2024b01288093c13860bb50075803a40e0606a7006380334018200bd069481aec1eaa031f04ba80f5406ea0a7d0174823fa17a7084d037d8202c0e1e0bcd053881fbc151e02ed08b281aec119608b1806381946041e033583a6837b202ab039f01ce80e84229e07ef018381e1402aa085304248118c115e0651019a822c40d9206cd02758166c1a1e0eb7069e822ac1ce609b5036181a5417a6086102398357417fe06a88328c22bc08c608490429813c405b202d5060c8129412720e19038681bb408e2046d03978000420d2073f0351838941c6a05c383f682e92066b015504578118c1092085303c280c1c073e03a108a781fbc17ae05c300aa822bc0f0a030701cf80e84229e0335032880994126608df0140809d4033e09c30634837e41963072f000082d6a18d3046304248214c0b360d0f075b81a720ca30155045780cd40b8607ef04298212411d20463018380e7c0742114f032881c2409d6059b068783adc1a7a0b8504da81bd40d420861024381ad40e9a0799071a8031c11960dec8328c1f84115e046304248214c05ee030701ce80e84229e07ef01e782a3c1d2e03ef039b816c4170a0a1304fa818e40dce0659033b81aec1a5e0c73051081e4c0de20719084c8342c15460702819ac1fbc10a6084904748118c0f0a02f7018380e84229e0ce906ad80cd40ca105c380aa822bc08c60849042981e140742114f02e1813c405b201f305d9824e41c32070d08338343c1d6e09b50397841a40dee06a3076781adc13bf09df06584170e02aa08af02318212410a60785018380e7c0742114f03f78170c17af0939070c81c340e5e00010275841a40b360e77075b822ac18320b7b083683b3c077e0e2482e1c1fbc02aa08530424823a4115e046303c280c1c0742114f063480994002605c306ad81f8417ae09f506fc818e40dce0659033b831cc0e5e0001051081c6416b6113d007780724049e0bb50646821fc0e0607b300d1834ec1a1a0197037842f5e115e046304248214c0f0a030701cf80e74074204eb02cd8343c1d6e0d3d0455826d41ce607c30430811cc1aba0bd704e1835541bfd0bd78391803cc031201d305b582da417ae066b0326818bc0d62069d06c08353c196e0eac86adc453c060e05c303f78214c109208e90231829c419d204eb04158208c1ab60cf3868783adc136a0cf286adc13ac002602650231821240f0a030701cf80e740742114f03f781e840b620c8702d0804441352093b07c380664034603c706508323422be0f930238811b412a6028101d38349e1a0a0fe082e1c1fbc10a6084904748118c0b8605a905c283a5c12de0a71027583adc090a0cf3860c838a218d3015504578118c1092085303c280c1c073e03a108a7831a41282070902758166c136a0d0f075b834f411560e73035a81bd40d4208610239835740f260bff83a68270c1a9e074105ff83ab20b3704eb04578212410a607ef02e8816c416f60c8702cd81f9c0fda0819044b8155411c60bab064180d941b0e0cf28634c1fbc02aa08530424823a4115e046303c280bdc060e039f01ce80e84229e110b019a81f84079e0a8f08b583a5c07de0ba505c281cdc18d1) (ReplayFast.packedGroup 2 0x6f903798107c1b2602ed020e8102421f90b57806582f340fc602d101d08453c0fde0785087a803ac049e00ef0140829ec08ca0b9d070c81c2c0dfe072f0000807ac1d920f0905ad81bb40dee0705039f82d5c1a5f0a8f035b42e7605a20bcd006580e840f0a00eb0140829ec08ca01d3017b80c1c04ba072301ce81fbc13ce0c15043f82404035a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb53087a8074c0502024f04f383054038602710480806b408ca0b9d0426834ee1a76041f021081bf21a7707ef01f780fa403d6070703808364c05da08a085cec24040dea) (ReplayFast.packedGroup 0 0x173b025d05e680b440f12))))
def a1 : List (Nat × Nat) := [(170,0x3f41f00e006483001720a904c81f80f2058028010406a028), (410,0x6002b80f206e030813c08203e01c00c005e026), (717,0x1fe0fd07883601920b4054828013208704201c4050019), (737,0x7403601a00c9053822010e045), (808,0x6002b80f2071030813c08203e01c00c005e026), (1112,0x6002b80f2071030813c08203801b80c005e026), (1140,0x7e83e01c00c906002e41520a004c82180f2058028010406a028), (1263,0xc0028013c08203e01c00d406002f0168080018008), (1317,0xf807803801b00c906002a411008604201fc0f20580280104070037), (1451,0x3f41f00f007003241800b9054828013208703f81e40b005002080dc06a019), (1486,0x7c03c01c00c906002a414009904381fc0f206102c014008203e01c00dc06a018), (1513,0x3f81e00d706883241800a904c82100fc0790308104070037), (1515,0x1ae0d006482e415209904b023810e048), (1526,0x3f81de0e004001fc0f2076030813c07c019), (1527,0xf807803801920c0054826410c08403f81e40b005002080e006e035), (1532,0xf807002000fe07903081600ae05502800e006a020), (1535,0xbc03f81f00d006482a414009904382000fc07903881600ac04802080e006a018), (1588,0x14006002000ea04101f00e006a033), (1624,0x11803c815c07003701a8080032005), (1627,0x14009b030016c08003b01d408203e01c00dc06a016), (1657,0x3e01c00c005b02000fe07903b01840b0057028010407c03801b80d4040019), (1683,0xbc04001fe0fd07c03981c80dc05e028810007903b0160070035), (1684,0x7c03801b20c904c821810808003f81e40c205802800e006a020), (1687,0x70035c1920a904c821c0c002e), (1693,0x1e00e806f03401920c6050026410e07903481580a8018)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc19074c841b2015b072f00008004c227a0b5b0077802b4196d022988a7806ac0ca607e103ef818cc144209f70371819c40196025d042981f8c05a203a103f7834e40eb6075503c281df40f020e25072982ed412e60d0d085d802ec036209f90351839640dee080106c383a3c12660bf1037680b2c050a02290159839b60f7a07b70099439660362025d01d080824121a0bf1016180b2c03ca01df06c38312c1fbe012700a14394e04ba03a1014080b0404e2090d06c381bda0c130853030483a5a1c4b02d108a7818441bfb106b0836434e60f4200cb012e8118c05a2114f03f7843d401d610f7012780b0403d606ff078481bdc121a05d30835406ae0ca607e103ef818cc144209f70371819c40fc60e1900658097408c60849042980b44074207ef03828107c079e0a8f017683a5c07de0ba5035b81ccc0f2601ab06c98002411420b850509808841a72075b03aa81df40f020ce305da825cc1a1a0b3b01658289401020c9c8671c1adc0ca607e103ef818cc144209f70371819c40fc600f501608019419c60b3b03d4c1ea41a190d3983c981c1404ba02d104e6843d40582024f056581bfc0812041d0656c111c15b206f68450c1e4c0196025d0168807ac0c22020b087b809c40efa0781014080b2c176a0b3b0686406ae083e039d01d081e140b6e05b104e682e1405820acb02d5832b2034b0155006580974030e046304248214c11d2072303f180b44073e039d01d08453c0fde078900d2806ac13ce111f00e980b1c03a209cd05a9825cc0f420077004082e14015600a9046580bbc07e30897048f8238c1156088308848445a0357078900658097408c60849042981c8c0fc602d101ce80e84229e07ef067982e141142064f031881b840cde0dfd048081bd41002048b023f811ec1a1e0489040c812e40d6a074303c98273421ea00f900e980a040582024901288093c191a01c3013882cec056a0ce5037e806ac035a011d008f8108407fa03ef01f880ef40dd60ceb00cb812fc095202ef0632802a41a72097c8254c10840e46039d01d081fbc061e091f02048232c0952006f0055437f60f1202d1060a83894221108a181d08214c08c60cf305c281e2404ba084903f180b44073a114f03f78107c1b2603cf054780bb407de0a130884822840916047f05528111c1ab70e5300e1422860f1202d1035881e4c139a10f500e98093c038606f300d68228219e7078903f180b440f42110305b18436c03d6116b00e98093c182a0ce480d2c1e2402aa00cb012e80b44073a03a1067980bdc05fe030703c4805540196025d00c38118c10920853047481f7c05a2039d01d08453c0fde01a505c28356c100203c90245811fc08f60d0f024482064190e03ef05d282fb40e860e5900d682a9407fa06b501f88168c0f2609cd0375837f419e210f504a98064c10b60251020981bf21cb302d1043f8394e058e110486adc2e140f1200cb012e8118c10a602d101d08356c0dea0c1505f68389603a60eb7085a4356e05ee030703c48032c04ba02d101ce80e84079e0a8f074b816dc17da06b104e68074c10fe01ad0656c105c06d3086b055240696060e039f01d081fbc0b62059b08818321c0456110704804061e11d20155016880e74074207ef05e680da40d9206cb03c480694030e0b5703638279c223e08f500e98091c049e046500f58270c139a0b53036283d640d2a0ccd03548035c08420f5f078482114206e0aa680c3c0e740d920789036582f340fc207df016880e840fde080b040b82134109e0187036181fa405d202ed060a81b1c223a01d301238447c0d8a09c304e682d4c01d20b230125809440d2a06a9006b8030414d603750482835ec1ec101a581ce81b240f1206cb05e680b44074207ef018380bdc030e0b5703638279c223e08f500d28074c049e046500f58270c139a0b530362840dc0d2a0ccd03548035c1ebe0f09042282a9a16af039d036580b4407420a8f08b581aa408a309e5011f82732030f06c903c481b2c0d7e066303228189c179a072301688202c109a084f036181b04034e0209060a8074c051a01d9012382734225200e9062582b0c1ec60ccd005e8077c03ca0187044840da6179a08e9039181f840fbe07e300aa80b44074207ef012e82d5c173a06330329819c40dc609f703858288406d20dff03828356c0efa0781065682c6c126606b7014080a3c1082031f03ff844a415860231068681bdc130a077300d880f24123e03f701b880ba409ca04508656c0e8402aa08e905ab80da41ab6078103be81d54173a02d1012e837fc0e0a070b08a78361c195a06f686c3c07ac08ca025d039181f8c074207ef040080f2419aa03e9037f80bd4049e0a7d016d809cc0d6e08cb06c0c09ec13490cad80da82e740e16020900f28077c0c6607e103ef8194c144209f70371819c40196025d05e681f8c05a20b0506c082434058202c3016480b2c1bae0973062383f6c16460c4b005d8299c19590b0584fb81b8c0ce208410422844840d6e06a3007a8053c05820b0500a1843ec05710d818385807ac08ca063303f081f7c0ca60a2105e681f8c229e07ef08308361c1d920f5f06c081bb21ab70b9d0168809741bfe070503858032c179a114f03f7843d401d610f701278053c08ca01eb037f83c2411ca06f701ea808241ab60aa90708c21040d6d0dff838582a3c22d60b1b035b40da607420155047482d5c173a063303f081f7c0ca60a210385827dc0dc6067105e681f8c05a2114f03f78202c102e084d042781bdc0dda020901b481c14036a0d5b03aa81df40f020dd706518394c20c2105d0827811941b010dd7816080b0c22520d2286c3c1c2c03d6104f0830436060dee070b04fb81b8c0ce20a6b0828808cc017202430691c348c1a190d5b80da81c2c041200cb0168843d401d610f70127808fc058201eb037f82c8c19460a6b082740da6109a06f7040b820441016070b05e680e840fde0a8f0176845940d6e03310465841340e9a09a5005d80304047606a301b48355614d60b2285cec032c1739) (ReplayFast.packedGroup 3 0x1db0eb70455830640d4604730376802ec004e00ed025cc03cc138904a980c38055411d201a5011482e14229e01ab03f1838640196025d039180b44073a03a103f7802b41b0e017904e6803ac0d6e0757024480c7c091a06f700da8233c07aa010b04c980bd4190d017983f1838640196025d02318214c05a2039d01d081fbc01f2028101608327418960251012781bfc08420e59037b820040792048b023f811ec09120f0901f78328c162606b7039980edc077a06ed0675812fc02f204b9025481fa405de08970054800b400fa0dbe80bcc1fbc05da116500bc833821cb3021f0729c06d419450d8782318212410a607e3027583adc1cee))
def a2 : List (Nat × Nat) := [(86,0x7c030016c08003c81d80b005702080f807003701a8080032005), (118,0x2000ff07e83c41d00e00680300160080038018008203e01c00d4060005), (188,0xa083f81fa0f807883bc1c00c905c82a414009904382100fe07903001600ae04101b80d4050018), (195,0x7e83e01e00e006483001720a905002640f2058028010406a028), (210,0xfd07c03801920c005c82a414009903c81840b005002080dc06a028), (213,0x7e83e01e20e006483001720a9050026410e08403f81e40c005802b010406e035), (276,0x7e83e01e20e006483001720a9050026410e07f03c81c40c0058028010406e035), (436,0x7f03e01ee0ef06f03601ae0c605b02580ec056), (504,0x5f81fa0f107783a01c00d006482d01600a9053028812c088043821010007f03c81c00c205802b810407c03701700a0048006), (552,0x3c018008003f81c40d005002080e005e020), (596,0xfd07c03801920c005c82a414009903c81600a004101b80d4050020), (604,0x14105601b009a04101a80c005a024), (772,0x7883a01ae0c904c821c0e2057), (980,0xddc57d05101ec0b4042015808803c01c), (1104,0x1bb8afa0f807883241800a203f81e40e2058024810808203801b80d405e022), (1410,0xafa0e006703001620a905102000fe07603701800bc05002780f8070035018007803800e), (1451,0x3c01ae0d006483001720a904c821c0fe079028010406c020), (1486,0x3e01e00e006483001520a004c821c0fe07903081600a004101c00dc06a018), (1622,0xbf03f81c00df06b82000fe076030017c06e02f), (1649,0x14107f03c41c00d7057021c10007f03b01b80c003e018007803800e), (1657,0x3e01d00e006803241800a904c821c0fe07903881840b005602080e006e035), (1681,0x37715f429c0ce05101b80bc050027813408403a011007803800e), (1692,0xfd07c03c41c00c906002a413208703f81e40e206002c015c0a004101c00dc06a020), (1706,0x17007e83c01da08003f81c409e030), (1709,0xfe07002000fe07903701840bc058028010406e020), (1728,0xbc82b80fe07101b80bc04c00e), (1771,0xddc57d0bf83381800a204001fc0dc05e028013c09a04202080e006a030011007803800e), (1790,0x3fc1fa0f807883801800a904c821010007903001600a004802080e006a018), (1791,0xf807803801ae0d006482a413208704001fc0f207603001600a0038), (1800,0xe005882a40c002e), (1810,0x3fc1fa0f807883801920c005482640fe07903881800b005002080e006a018), (1833,0x17e07f02000fe06e02b813c082037), (1836,0x17e07f03bc10007f02b813c082037), (1846,0xa603300f606c02d814009a00c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ab04658037c00c60b710057805f419c103f1836d809740db202cf072d823ec0fde06d7020f82a3c05da06ab058d8037c0416046500f5845ac12de080b042781b4c22ca06d100d38232c1d520063078a80af4158d0297803b81b6c073a06bd017d809740db202cf08a78396c11f6064b031683094073e03a103f780c1c0dae09e700d08447c11ea02c701258092404a2024f01268119403d601df036a83c241ebe06d3010480cc4052e04f305808220c0d5608c7007180c7c06ea0aa701a68217407a60d1f053e825d406ba02e906bd823fa06630e5b023281b541d9206d1039f81b6c11f607ef078481b4c0412042101238077403b201d7036b806840e460813040a820ec107203e901f3840d407aa07ed08148061416ea014101a6835e40eae0c4f079182c8a052f114f003b80a5c1cb603a1036c80bec059e039d035e80c1c0dae08f5023281b6c03d6111f012781b541d9206d1039f823ec0fde0f090369809440492024b04f38091c06620697078e81e5418120d19039283c6a066306db00f581b640f360f168183c1b6c04ba06d90167823ec0fde041f054780bb40d560b1b0232807ac22d6096f0405803640da6116503a983054119601cd80e68269205f70077036c8453c1cb608fb061280e7c0fde06dd084180c0c060e072f000081e1c052e085304248118c09d6059b04da83b4c1d6e08ab035581a5c08da0027071a8170c18fd0297836c81e1c1cb60001039780bdc060e039d035e823ec074207ef036d82f6c052e0b5b0796844f40392046500f58093c16d202f3836a83c240da50297836c82f6c0db608fb039180e740d7a0e5b01d081fbc0dae0a8f03558036422d60179019c8247c0da60d9b00e0c0a3c048e0f9a80bcc1b6c0dae116b054781aac0f2a03cf036c82f6c184a07ef074b80fbc1b4203b7068a80ef40da2073f06c881b4c02ab0d17006ec1254229100d9836d81aac0f2a06d905ed8199c0c92062b03678396c11f6080b04268213c22ca06d303688232c041e074d039f828fc148e0a4305208018c1b220d6f00e18070401b200dd00f28077c03360f98803bc0e740742114f03f78055405a2017903b28201c102603030179801dc0cca08b70364819140e4602970231812a413ce025b00d08447c11ea01d301638076403ba024b01248093c049a09c304e681b140d2a0ccd035484594123e02db046d81b0c07a603d500888061405f60b85073a811f4091a02b706758220c02920aeb03d282e4205f706c900d08279c03ba025b00c281b0c03b201d700e981afc0cc60645031380b440f42022b00f58077c16a600e908948052415d60ec9005e81ee40d820f5504be40a5e073a007703648191c0c52114f045b805e406020839041d820541026080703b28055405a203a103f782f3416ae06cb03638279c223e08f500e98092c04a2024f0232807ac138609cd05a9803a40d8a1037034a833340d5200d7006083c2412ea037101ba82a9c09aa08fe803bc05e4060202f3040a8204c100e076500aa80b44073a03a108a781fbc019600770339824e41c320297023180bec1a720b85007680cc4139a00eb04b981adc0eba0761024481bdc036a09c48198c24e40e460673070c8032c04ba02d1007c80a0405820c9d072c8093c0dee06ff01e48247c11ca03ef046581ccc076e00ab0376801f400f60dbe8076c41a401d902fb82318194c0caa063503198288413ee06e30338819cc0196025d016880e74074207ef038280f3c151e0e9708b281adc064a079304e68228401da02c105c282b2c195a0aa4814bc01dc0dc6067108a7824e40caa063500aa8032c04ba01790180820e410760815040981d9405a2039f01d081fbc179a070b06ff843d401d610f700f58077c0e0a024b01248093c049a014f011f80b0408ca03e901f381bfc079203d503f680edc077a06f701a681bb4041201b5048683d8c0292097f018c80ae4169e09b300928414c01720296803bc05540196025d00bc80bec060202f30181820541026080d040381d9405a2039f01ce80e84229e07ef052581f8c0e460c17023180cc413ce111f00e980b1c03a209cd05a9825cc0f420077004082e14015608cb01f840cc614960c17023181c8c019602d101ce80e84229e07ef067982e14168611090480829f4174a0c87016d80cc4064a08cb03bb8270c139a097303c6c43440d25077780658097405a200f900e980a04167e00ab00e18327404e2076903bb83dc40f1a007d003d801ac035a019d008f82a940c6206e1044e829440e760a2285a1c1f8c05a20eb70242834f421ca04eb060c8343c0fc602d1060a8323421b20901037a81bcc12a60a1305a14305e0e4600cb012e80b44073a03a103f782f3416a601d301408279c182a01c3013882404035a0465016d833cc064a0707037c82a94082e04df058f4292e019602d101ce80e84229e07ef05258118c182e09e700e980b1c138609cd05a9823e4127e07a105c283adc091a0882860bc118c04ba02d104a08061c170a08e90884824ec08fe048901e282a94127e044704e680b04159508e9868783adc127610df047c4061e019602d103d08440c03d60b5304b78074c182d017980aa80b44073a03a103f7823a4030e08530424805e40d92078902548279c03a602c704e1827340d2a0ccd03548225c0ffe081901af82edc06e6037502468035c110504a981ce81b240f120853016880e840d8e041f01e782a3c05da06a904e68074c182a01c30361806b4163e0483023f806ae082e01a5812f82a9202f3018702318212410a608e9039181f840fbe07e300aa80b44073a03a108a781fbc04ba00cb00d2838640c660653033881b8c13ee0a2100d5808a4170a04a903ad81d7c0eaa076303c281df40f0200ed00bc82ed412e60d0d00d8827140dee048b024482cec0d6e02bd015f80b2c00c60c9d0465801dc123e0b138177802a2138b00bb0351811c4170a00cb012e8118c10920853016881fbc043e090b05f880b2c193a024f00408020c0dfe0a25021080474077e0b7a8076c13ac01d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf70333823ec184a039f03f781aac063e0bb701a68313c07be07eb017480bbc166a010b008783ccc133601e505d580d7406a60d7b05d6828340e2609eb05018036c18ca02bf013f80ae41896027304bc83c8207bf0421042681fbc061e0a7d000480f5407be0f1300a0808cc092b01d90516804b40389017d836981af411f607ef054780bb422ca) (ReplayFast.packedGroup 1 0xae6059e0e5b042781b441d520421040b81dfc0f06075f03ad819240c96062d0315828840d9e))))
def a3 : List (Nat × Nat) := [(59,0x1fa0f807003241800b905482640f2058028010406a028), (108,0xf807803801ae0d1064830015c0a904b022010807902c014008003801b80d4040008), (110,0x1fe0f2077839019e0a2), (118,0x7f83f41e20e807003401800b004001c00c004101f00e006a005), (170,0xff07903901ae0d0067828810e04e), (188,0x3fc1f00f007403801b00d0064830015209904b021c0f205802b014008003801a8080010005), (190,0x35c19c0c906002d815209904702100fe07603701780ae05002000e006000e), (195,0x3e01d00e006c035c1920c0044021810807f03c81c40c205802080e006e020), (210,0xfe07c03dc1cc0de06c035c18c0b604b01fc0f2056), (213,0x7f03e01cc0de06c035c18c0b604b01fc0f2056), (224,0xb883fc1f00e006b832413208704001e40d006102c0140070020), (230,0xb082b80fe07101b80bc04c00e), (331,0x3f41f00f007003241800b905482640f205802800d4050020), (348,0x3fc1fa0f807803a01c00d606883381920c005c82d81520a004c823810807f03c81d80e206e03081780b0057028013c08003801b80d406002e014008403000e), (377,0xe8064830011008702a0138090040), (381,0x1fa0f807003241800b905482640fc07902c014006a028), (387,0x1f00f0070035c1920c0054826410807f03c81600a004001c00dc06a020), (408,0x16107803581920c0054828413208404001fc0ec07203481980c806102c01500a004802000dc06a028), (495,0x7803a01c00d5068832415e0a9050026412c08704202000f207103701840bc05802b814009e04d01a80c00480180070030010005), (504,0xf807803801920c0054828013208403f81e40b0056028010007003701a80c003000e), (586,0x53c1c008404001b40c205e02c014009a02400a0030010005), (596,0x7c03c41c00c906002e415209904381fc0f205802b0140082036), (966,0x1fa0f1057029011804101e80d405c02c), (1140,0x3fc1fa0f107403801a00c0058021810808003f81c00c205802080e006a020), (1250,0xfe07e83e01e20e006482a413208403f81e40e006002f01600ae04f02080f407003701a8030010005), (1417,0x26c0b604c825c10e07601f00e006e032)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d5047283aa2057f02fb005780b0c170a007703698087c229e039f036c80e740d7a03a100be808940342025d01678199c0c92062b03678396c11f607ef035582a3c063e0897062780afc18b6010b01ae81d6c0eaa0787068980504050e0a2d008e8256206bb010b00d080974059e08df060a8447c135201e7008e80784058e01d9012480054110602b7061b8052401b6075103eb81ef4145e033f8002825da057f114f0057801dc184a07ef047d81aac063e089701cf8313c11c602c305c28120408fa07ff017d81b4c043e06d901ce81af40742017d01128068410920853012e80b3c1cb6064b031681c94182a111f01638092c04a2024f044180adc0daa00e30210840d406ea0d1f067580d7c06ba0353025f820641eb604c88112c2e140342046304248214c1cb608fb061281fbc09d60eb704558343c057e0225060c81a5c08e6046d036981aac1d4a078f071a8037c084208cb03f682dc402160c868161c0bec00ee06d901d080e74015e017d00d08118c10a606bd012e80b3c229e08fb03f780cfc0eee00df010582c0417e202c30165807ac04e6024f036a83c2411ca06d303bfc0f5418a107778424823ec0e4606bd03f781aac063e07ff044b8313c0c8e091f024481d7605d20aee8323c1b6403420463012e80b3c1cb608fb0369808240c8e07550392807ac186e028704ac41c960db2078703aa81d7c0eb606d302318214c1cb608fb03f78111c0da20ea902108239407ce03d501df83a8a0c8f06d30104818240db201a1042980974059e07ef046f83054223e01e500f58077c045a02c700eb807640492024f044181b5401b6042107648239407ce06d101ea80efc0e7e0de907aa40cfe05f60077036c80e84073a00af00be8068408c60849035e80974059e114f072d823ec184a039f03f78174c0c22061d077b81b4c041202bf035581d34067e0765022381b441d4e0ea9023983b52088f0463036c8396c0fde0eaa819fc02bc05f6061d0308801dc0db203a101ce805f403420463035e80974059e114f072d8237c223e022d012783a9c06730ec9036a40afe09d6046304248214c11f60c25018f81214112e04a706278238a02fb046304248214c0d7a025d036c80b3c229e08fb03918396c184a07ef036b8107c079e0a8f017683a5c07de0ba503558316c01be017d05c28088414260297048f811fc11960aa5022382b2c057e02c70165802ac03860273003e801ec05eb075b051240a5e059e06d300d381d3417e2011b0467405f60d7a06d7054781aac01be0463042983a5c05da03cf020f80974059e061108b58082c17e201a700d681b4c18be0369058f402be073a0077035e80bec04ba06d901678453c11f6072301d081fbc0db6029703b281d540ec6078701f8802bc02fa02f5023280ce4067e0c53058d80a3c0d560231056181ffc041a06d30314c2bbc09e702e9048f40bd60db201a103b181b6c073a06bd012e80b3c074207ef027982004079202f5058d82c040b3701eb016583c241bce0272817ac1b6c059e039d035e80e840fde06ab046380c7c14fa02e9017a82bbc07d2020d00f5822f418a504f3836c806840ec60755036d80e740d7a025d016780e840da604f3058d82c04057201eb016581b4404e60ec906f3413ce0db606d3010481d540e46039d035e81fbc0d5608c7054780c7c0ffe03df016d80bbc05ea0b35026ac042c07d103df83ff8082407a603d505538038c119d017d805780bec00ee06d908a780e84073a06bd014b81d940eaa076303c380fc4034206db012e80b3c11f6080b040b82134109e06d3036880824057206ab00be80c7c08ca0ac90071823420573020900d082c04058602c701648050c038a012b0604405f600ee06d9017d8453c0742039d035e80a5c0eca075503b181e1c07e201a101678396c109e06d107548108404ba080b042681b6c0da6020900be8205c015e075f03ad819240c96062d03158288411f607230367833dc0cce0c2501cf81fbc0d56031f01a68313c07be07eb017480bbc166a010b04cd840a41756023d006d8038c06ea035d01a9835ec1da1023d812e80b3c110602bf0165809ec144900af88a780e8400ee039d035e80bec052e076503aa81d8c0db2078701f881b6c04ba02cf047d802bc08ca0461019c80cfc18a60b1b079980a3c0d5603e506ea8398c158607ff01b881b4c03a304e501fb402be229e03a1003b80e740d7a02fb014b81d940eaa0763036c81e1c07e206db012e80b3c11f607ef00e8802bc047a0b1b00f583c241e4d023d81e482004184a039f03f781aac118e031f058b82edc14fa034d01af80bd4189e0bab01f7402be03a202fb003b81b64229e03a101ce81af4052e076503aa81d8c0f0e03f100d081d7c0eb606db012e80b3c11f607ef03698082405720b1b00f583c9c1d920f5f047280f540fd6023d0422802ba05730077036d80bec0da6020900e881b64229e03a101ce81af4052e076503aa81d8c0f0e03f100d080b3c11f60c2501cf81fbc0d5608c7018f81ffc176e034d040c8313c06be0bab011e80f54021603ea811ec1b4c0db606d9047d8318403d60ff307934074605f60077036c8453c0742039d035e80a5c0eca075503b181e1c07e201a103bf81e0c0ebe075b036d80974059e08fb03918199c0c92062b03678396c0fde080b040b82134109e06d30368808241d520421015c82c6c01be01e500ef802bc0fd207eb017780d3421fa0c4f0814840c403a201c500c8812541896027304bb83c6418ca023d011941256050e028f078f8302203a3075f03ad80a3403a20a2f013dc35dc04e500af836d81b64059e06bd012e82c6c03d600df01f8806841cb606d10754810840da60209047d81c8c0fde030f000481254119607ed018f8018c21fa027b0057840a404e600ab003d828ca092b06d900d080b3c1cb60ea9036981b6c11f6072301a680b6c189e03d5078983144092a0c08815cc453c0742039d003b80bec0d7a025d014b81d540ec60765036c81e1c07e201a10405821340db606d30104805f40571) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2c305c280894052e080101e481224091606ab006f82b2c17e202bd016280b1c059609e7013981d540ec6024f003181b5411960f09016d812060236035d817680afe05de017e814bc453c073e0077036c80e740d7a02fb005780e8402fa02c3011282e1403420463042980974059e0e5b047d81fbc0da6021f015f8037c052e074d02238233c0da2) (ReplayFast.packedGroup 1 0xaf80008000c1dfa0e1d07b18049403220ec9053082244132a0747085c401de229e07ef01d080e74073e0077047d81b640d7a0723017d80b3c04ba00af0231805f40342))))
def a4 : List (Nat × Nat) := [(59,0xfd07c03801920c005c82a413207902c014006a028), (87,0x1700a705301e00e8067032413208404001c80e206903301900c205e02d814009e04802100d406002200c805402400a), (190,0xfd07c03c41c00c906002d815209903f81e40b00560280100070035), (232,0xff077034019e0c605f82380fe04e), (274,0x7f83f41e20c906002d015209904201fc0f207003081600ae05002000dc06a028), (286,0x7f03e016c08403f81e40dc06102c015c08803e01c00dc06a02400b0030010005), (317,0x2f013607c02d810007903b016007c03801b80d402c015), (348,0xfe078038019c08003f81c40c205802b814009e04d01b80c005e00e), (351,0x2ac0d604c825c10e07602f01600ae046), (378,0xbf82100880240108050010005), (412,0x7403341920c004c8150090040), (415,0xe406a03301900b404201d00d404401e00a8048014005), (430,0x15604c825c10e07602f01600ae046), (495,0x3f81e00ce064831c1600af053021c10007f03b01c40bc05002780dc05c00e), (547,0x3e01e20e006703341920c0054826410808003c81d80dc05802b814009004001c00d405000e), (576,0x55819209904b821c0ec06902f01600ae049), (586,0x5e41e00ce03f81c40d206102f01740a004f02680c005e00e), (618,0xe806c03401920c6044015c09e047), (633,0x67832414c09f04c822010e006), (717,0x17f07c03a019e0c9060022010e08003c81d80e206902c0100070035), (788,0xfe077033c1920c005b02c015e0a604c823811008703f80dc05c006), (803,0x1fc0f8078838019c0c906002a413208403f81e40e205802b814008003801b80d4050024), (914,0x7c03c41c00ce064830015209904202000f207603701780b0057028012008003801a80a0048021), (942,0x1fc0ee06002d81600af053026412e08e04381fc06e02e), (959,0x29c0ce064831c10e07f030814009e02f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ab03bb81bd400d611510045401ae0166028d0035809c20eef114f07ce81e14179a08b900598107c079e02ed08b68382c16a6028d00638022a05fb073703f081f7c0fc6078505e6822e40166007708a781fbc08ca01eb0396837dc0e0e06f9035c8107c05da074d075e81a94108a0f67063581b2c0fca115704278240c05fa1160804bc003c229e108303c282f34117200b3003b8025c0fae0777045ec1c1c0d9602ed08b680c84096608a784ee82d4a0eef114f003b8420c0f0a000f004b81f5c179a08b9005983efc191a01c304a98223c0d8e06f503bb822861b36023f01478416416a5077783bb81ad2111f0a8f07d983b740d860e6f035441f5e0fde0465001481c1c0d960e97040b83d9a0053046503f182f34117200b303f78079403be07d30363845cc1ece03210175822ec191a08170407821140696037d04a981a84138600bb0014803cc22360bab05848231407e507d3823281fbc083e03cf0176845ac21fa0935040a8205c109e031301a3810240f1f0867083841e0e0fc607e103ef81cb4199a06a9035a80d2410120a8c804bc003c229e108305e6822e401660097038383e74151e04650393c3c3422ad009780078453c2106078505e6822e40166007701d883efc011600c705a9808fc22da0d9b037a4022e1172078500e1832340f660953005982f3413aa072303bb81ac40d6a0643033081ab40c4a01a907d9845b41dba09c305da82d4c01d20d53013a809f4051e00c1005e821140462022f04be804f414d6072f0000828fc1b5e001f03a181c9c04a20097053b8022a0eef00b3045c82f3413aa072303c2801dc0fde0a8f042080c7c0ffe064f031881b840cde06f505db80d3c0eee09c3086781a8406e2091706f58398a0eef08410059822e413aa0785011f80a040462022f073182e7c027a0a6b04df8245c1c2a0d4706d340ec60fc207df03f181e14179a08b9005981fbc08ca01e500ef80ec4191a072d03b68031c16a6028106b781ddc0dea041f0176845ac1f66115483bbc2f34016600c705a9808fc01ea07e303f081f7c0e5a072303c281fbc041e074d06f68232c00ca023301a481f4c102e0845074b81b840d420d47070041db608ca07ef035a8107c079e02ed08b58266c126a0815042780c4c0d5e040903a3c064c0d65072d84208333a076301df00f281194179a00b303f78074c22e609c305a98107c079e0a8f0176845ac018e099b0349824d4102a0817042780c4c068e0409017dc0c5c20e1000f88a78420c00ee07ef049e82504083e000f01e281114026601eb039b8169405f608a7045b40bee0586093f022280f14127a0bcd045c802cc028a00c705a9808fc05020be1070583f5c103a07f304048221419d102c384018125c1fad014583c2802cc10fe006b046f404ce229e0941022280f14083e093d084181e14179a08b9005981fbc12de046507e983234038607b307e8808fc05020be10118808bc15460e0b009f82474103a0fd7044781fcc19d1000f88a782504127a08b90059801dc1276000f045b80bc40966014500e98091c026610cf00f580e4c1b360297818e824fa028b114f04a08003c116e04b30178824ec083e093d084181e14179a08b9003b81fbc191a01c306b28254c0f660417020d83f4407a2082100a7808fc028a025786cd8398c212e093e80a2c24ec127a046505f481fdc0fe209bb049f8083c0e9a023300a2829ac02560c4104278246a0267114f04a0822dc096602f1049e8420c0f0a0bcd005981fbc03a60fd304e18433c16a6094f02328079403be08f901cb80e4c108a081f018e80c8c068e0ce9049f80c5c019e0f908007c453c12760941049e8420c0f0a0bcd045c802cc00ee07ef0007824fc018e020f03a682d4c1bda00f500a78074c047e028104658323403860d9b0119835bc0f6601a90232807ac1efa0099842280d22001f114f049d82504127a108303c282f34117200b3003b81fbc1082088507098003c03d6073702da80264015f041f08a7824f41f92108303c282f34117200b301318095c04d2006b06468070c1aca095303d983f44047e02810117808c41cc60983055182e7c04de0a6b009e82f24049a10a101d880eac14ca0fd48035c1e14016601d300e480a3416a600e90137802842189000f803b81fbc1082088508a7824ec2106078505e6822e40166006b00078119401330271046f80a040336115e8007c1fbc108208850709824ec1282093d07e483734192a0bcd045c802cc069208cb018e8003c033601a907e8803e403a6023f0140832341ade027101398079403be024f048e83b2412360f6300cb825dc01860e5c8007c384c12760941049e83f241b9a0c9503c282f34117200b3043f8237c03a6028d00eb80764048e01e500ef82ed422be0d6f013981db4049e10b7048e8003c1d92091b07b18049403220a63044882a541eae073f0113804ca00d7114f003b81fbc108208850709824ec1282041f049e83f241b9a0c95084181e14179a08b900598098c04ae026900358119413aa0fd306468070c1aca095303d983f44047e02810117808c41cc60983055182e7c04de0a6b009e82f24049a03b101d5829941faa10a1039682a1200d7025701318453c00ee07ef04428384c12760941049e83f2421060bcd045c802cc068e096d004c81124033601a907e883e4c01ee013900e9808fc05020c8d04a980a5c046201e50135802bc12360f81076483e14123a006b00018024a015f093d07b1802ba052f0281007b806a4033602570131824f41f920dcd064a82f3401660203014b8246c1d92091d01278000c154601950049807941e510297809e824f40406023f009c8095c04c60fc906e6832540f0a00af0850808bc0e5a072f00e7c07e4112100af80c982474032e01a900cd8095c04c6093d07e483734192a00b300f2809ac12ee0f7f018a8430a0133114f04b68095c04c60e13049d824f41f920dcd064a8420c0f0a0bcd045c802cc10fe01d300eb80764039e024707e98270c22be0b5300f2809ac11f20099018a802bc0115) (ReplayFast.packedGroup 3 0x9f084d039181e14179a08b900598300407d203eb04728193c0e0e0631037081b1c0cde06b5018280be40dfa01e500ef83dcc018e091f0001803d403a6023f01408232c191a096706b782684032603f703758084c1d1e03bb06f6808cc00ce06a103a881d4c009e0a2305d04022e001e114f084181e14179a08b90059801dc012e02fd0045822f4179a08b903f7824340d8e06f501758228412eb06b503c1829f408c20dd48486c1e14179a08b9054780bb422da10cf05a981f5c11fe088f00e1423fe051a024701388366c1b6e06c283ebc33340d520777825980e4a011702fd039b82f34117200b308a7805141f3a))
def a5 : List (Nat × Nat) := [(7,0x3fc1fa0f807803801920c0054826410c07e03c81840b0056028010406a028), (20,0x7f83f41e00e006703241800b8054826410e08403c81c40d206102c01580a004101b00d4050020), (39,0x3fc1f00f0074038019e0c9063030016c0ae054826411c08804382100f206903081600ac050024010406a019), (53,0x2c20f806002000f2068030816008203701a80c0032008), (69,0x3fc1fa0f8078038019c0c906002a413207e03c81840b0056028010406a028), (76,0x3a01700ad0548298110028), (87,0xff07e83e01e00e006b83241800af04c82180fc07c03c81dc0d006102c014009e04101b80d4044008), (153,0x7f83f41f00f0070033c1920c0054826410c07e03c81840b00560280120082035), (162,0x7c038018008003c81a00c205e02c014008203701a80c0032008), (231,0x3901c40da06a0330134084022009002800c004), (299,0xb803fc1fa0f6078037816e08604202000fc071034014009e030), (331,0x16e0a9053821810802e), (353,0x1fe0d7067832415e04e), (381,0x3501980c505682a414a084), (472,0xff07c03c01c00ce06483001700a904c821c10807903881a40c205802b014009004101b80d4050019), (915,0x3c01d00d706703241800ae04c821c108080038014009004101c00dc060019), (918,0xe805c02bc1520a2049022810e028), (931,0x1a80ae030817409a02e), (950,0x3fc1920b805702a413208703c81c40d206102e815809002e), (955,0x7f835c17c0b805b829812c036), (961,0x1d00c905c02a411008702b00d805c028), (967,0xd4066031414a084), (1001,0xff06b83241700a904c821c10807903881a40ac028), (1003,0x1fe0d705f02e015c0a904b021c06c02e), (1095,0x2c00ff07c03c01ae0ce06482a413208704001e40e2068030817c0b005602800e006c020), (1107,0x2800ff07b03001700b705302580f206102080e006c030), (1151,0x2c20ff07c03c019c0a904c821c10007903881a00b005001f80e006c02f), (1158,0x3fc1f00f0070035c19c0c906002e015209904381e40e206803081600ac05002080e006c019), (1210,0x3e01e00d606482e0152096044021c0d005602480d805c028)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1180078453c2106078505e6822e40166007703f7800440112008f04e1803a411f2084504428030c11be019907e34030e016608b9049e8433c116e0fcb013382074103e03968047c453c11720bcd08418003c00220089045b801dc0f0a001d049d802cc13aa093d02a2814b401e6012300e9808fc05020c8d00e18259c045e0e630598809c415460b9f01378254c0f6601a30535805dc04ce026100ba805cc02da091d0126814ac0a7a0bc9027d814740a4e042101d7824fc030200c500968023c0e6e01208047c2474084205290298822dc0a26093b0426814940016078503f78147c206a00c3004740606179a093d011f808bc14d607ef031e8304c110a0c2907e6834ac0263080f06e34030e08ba03af049f814341b9e0517048e8108412a60bcd049e808bc14d60daf0297814ec0a520e63029b8150c0a6a0fc906e6832540a8e05390855814540a0a0533028c81fbc0a7e0c890709834140a8200c500988385c1f32012b00968030c0a46050b047c814840a360a6d01c480cdc066603a502808143c09fe0d6b0288813d40a12050701ac82f62018b091d048d8371c076e07f1020a8208419d100c382818384c12a6052f029d824f4045e0543029a83f241b9a0c9502a3814e4215605150282814cc0a32053f0644804c41c2e0f990095804b40a46050b047c814840a36084505e380d3c0a22096d048b813f40a120caf027a4023e1276084d03f781084206a051f045b80ebc0a1a0dcf028b8254c179a093d0117829ac1b5e052f029d8398c0a6e05310289814940a860535000581e140a8e05390855814540a0a0533028c814fc1912088d01f480f9c1d9202f901e380efc0a46091b053680e241a0a051b070b804ac0a02050f02a08142c11f20521042280e94068e051104b68245c09fa0509027a4002e09ee000b027c402260f0a00b3013282ad411be028100cc830ac22bd001d849e822e401660b6900cf8074c051a0247046f82d4c12b20d9b07e58099c116e093f040e80c7413b9001188a7824f41f920dcd064a8003c2106078505e6822e40166007703f78253c08ca01e500ef807ac1c2605a70061822dc1376093f024b83234038607b300d183e4c01d200ef011f80a0416620011006283e6412360ec9048e8093c0006113f00ca836ac04e6072f000dc05d4003d001188a78030c116e0077045c82f342106093d04a78119403ca01df00f581fbc001e05a7024b832340f0a0b6904b38070c0f6601a3005983e4c01d200f3011f80a04166202f90191829b401ee00f50077826ec127e0e1307e483734192a001101a38211411f210a9048d83b24123a024f0139805d4011d00118059822e40f0a0bcd08a783e4c01d202810598808fc031200f7007a803cc12a6093f049e807ac08ca0c0104268384c03be01e507e483734192a07ef04b680224049602510127809ac123a04210764840d411ca03e7048d80f2c077e019707ae83e5c1232091701fc80604003a0011000d8300c112103f98682824741f920dcd00ac82084080a0ce9067581fdc091e03158235811a205f3095303f7822dc1376093f04268384c127a0fc906e6832540692034b02c482024101e084504b68207405f208f9067480f9c215207f705d580fe41882058308014023e127e0e13049e83f241b9a0c9503c2802cc0fde008901a38211411f210a9048d83b24123a0003089f80654003e07530397837cc12f9008987c98384c127a0fc90059825b40112091b076482474032a0abb018a83e5a0113093f049e83f241b9a0c9500cb83e641eba0f97018a80224011e000103d382f7400d30745003441626116e09bb049f8384c127a0fc906e6832540692034b045d8203c108a096d01be823e4175610a9046282532092f114f03f7822dc1376093f0600821341c26093d07e483734192a078505e6802cc03a6028d00eb80774138610cf05a9803a4166208f90067821141f26034901a3806640646031707c8833a4103a081f01cb8099c1a0e027303e08093c123a042107648239407ce091b01e580efc02fe01850008835e40e7e08908061c453c127a01eb023281fbc00ee0bcd08418003c129e01e500ef8169c1802084d070983f241b9a0785045c802cc04ca00130061826ec127e00c705a98062403a6023f01408323403860b31013981ecc049e091d076482394123603cb07ae806041232058900ac4030e0fde114f084181e14001e0077049e8253c08ca01eb05e68079403be05a7042683004002608bd01328384c1f920dcd064a822e401660f8706468070c12ce095303d98068c22be00f9011f80a0416620273012580944049e091d021083b24206a08e501f38246c078e019706828030c127e00c7063183e6201870803024b83e3407f200c307c5422f604ca0bcd045c802cc16d2019f00888074c03ba018304728457c02a2091c82d3c384c127a0fc906e6832540f0a08b90059824ec16d2019f00e980a3403b2024704e182d4c01d20b31047c802fc108a03490192822dc1376093f04ad8083c0e9a00cf05358424402860fdb07c9804941b9208908192c29b4051a078500598031c04ca0013049f809cc063a10b68007c453c2106078505e6822e4016600770007824e40e160705054781f4c0d6e032501188366c212a05a5840081bda064b023f0147803ac04e200c70045c36dc0d91000f88a78420c179a08b90059801dc0fde000f0045821341eda03c900278169c078605a5019281b1c083e02ed02228105c163e08a188158258a064b073701e482004109a078505e6822e4016601450035816ac05fa0325009f4169e1f3a06ca81e1c0f240fde0f6d040082134229e108303c282f34117200b307df8070c12ce02fd009f81b1c064b023f07b9404fe17c20231009f80fda05fb084d076e80a3c17c20231009f8345a009f03c90400821340fc207df03f181fbc08ca072d00278169403d60707020f80bb4088a1165058f80fbc126a041701fe80c94091e05a7042d812b40b460cf106768025e07860cea8027c1194079207ef07b682004009d) (ReplayFast.packedGroup 2 0xb6903f181f840fbe0465039682f340fde01df00f58023c06420f6d02c583d9c069606f304228152c1d92111b034e4023e04ca08b9005980a0404e6024d012781e1403a601c300d1832340f660b3105b4808fc031200f9000982f340fde0f7505b58023c1e1206b3069f805ce018e00ac8047c1ac40c5e066b032681bcc018e0ec900548454c0dd1))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf09047b8263420e203050747405de0026078505e6822e4016606b108ae836e416d1008f83c2802cc01de008f0658837da011f0265045c802cc05020273012781e1403a6) (ReplayFast.packedGroup 0 0x606109a))))
def a6 : List (Nat × Nat) := [(5,0x654132019), (7,0xff07e83e01e00e0064830015209903f01e40b0056028010406a028), (8,0x1fe0fd07c03c01c00c906002a413208603f01e40c2058028010406a028), (13,0x23007702f81600ae0380100064028008), (14,0x1fe0fd07c03c01c00c005c02a413208604201e40d006102c015c0a004f02080d4060020), (39,0x1fe0f8078038019e0c906002e015209904382100f206903081600ac05002080d4050019), (52,0x9702b807c03001780a804c007), (68,0xf8070030010c08404001e40d006102c015c0a004101b80d4060019), (69,0xff07002a413208703b818007e036), (71,0x5041fe0f807803801920c005c02a413208704201e40d206102c015c0a004101b80d4050019), (75,0x3c81d40e606a833418a0a2), (97,0x14007f83f41e00e006002e015209904302100f207703401840b0057028010406c035), (98,0x1e80ec06e03601920a204302100a804c), (152,0x3b01b80d5066832416204c), (159,0x2e00ff07803781a00cf0630238100071034017c0a0030), (185,0x7c030016c08003c81d80b005702080e006e0350178080032005), (187,0xf8078038019c0c906002d815c0a904b023811008403c81980c205802b810406e03501700a0032006), (192,0x74039019e0c906302e01600ad054826411c08804382100f20710348120050019), (382,0xb003fc1f00f006b833c19209904382000f207103401840be05802800e0060020), (394,0x7e83e81dc0eb06502b415406a), (402,0x16107c03001520a7043021010007902c015c08203f01b80d4060019), (481,0x1fe0fd07c03c01c00cf064830015209904381f80f207103401840b00560280120082035), (722,0xe0047821c0c004e), (1104,0xff07b83c01de0d704001e40e206802c0140070030)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x659033b831cc14420719084c809c414f20703021080f2c0d9a0321017583db40df60497013382da4072601d306b182d4a092f0723038480f3c19be0c490541810641a6a0475842a8113a0797027103c48256404d20709054780bb4189206bb0156c34d4018e0c3d00e140046179a08b9005981fbc08ca088d0008818d40caa093903198194c0e1a070b03968288403d606b700688082c055a076503aa81e140efa0781054881c1404b603cb036483db41ece06f700da82c120797070d049c81fbc15220705012d822340caa0635039681adc041600d10329818cc144209f70371819c4016603cb0890844a406920d0d053682cec076302bd04d240ab60e1607ef0446819540c6a0939039681adc041608b9005980ec4139a06c900a783db408d206f701e780f54155207048008c1194179a08b9005981fbc0f1202ad01d28004408ea078304e68074c182a0901023481b2c03d6048e8234c1c8c08d1048f8363830040d85047583c482f34117200b303f780974019610f505a98093c03a60c1500e182404035a0475067981c1c0e0206f9020f80bb418920e0907b680da208eb090103f78205c109a0f67049280d240de606f503f481084154902ad83c481fbc08ca088d05e6822e40166063b032d827d414e206390373819640cee0c730396828840e3206bb084c80ab403a609c305a981a9c018e084507b381b32055b0a71039181e2408ca08b903f78070c18ea02ad0366811a6064202eb045983d9a055b070f00f5829c40f120465045c802cc0fde0029038482da404ca06fb013980a9e1e120dda8014c119417a611628007c2f34117200b3003b8453c0fde000f001480a941272070b015381d940f0a0a9103828096c04e20b1b014080a3c0d6e112105618398c063e07ff037b80dc4109a03c900e840a9e11720bcd015281c2c0fde10f7036483db40dee0359011f80a3c01d602a7013840a960f12008f05a98074c050201c30152809c2011f02ad01538237a0053000f05e6822e40166007708a781fbc08ca088d001480e9412720e190047811a40d920dbd07b381bfc108a10650351411a60fde114f003b822e4179a000f0232800a4074a070b00f5824e4111a0e190047802cc0762076503aa80f2c2242106101fcc370c069103cb83f7822340caa0635049c81cb40d6e00f5014082694193a08cb012780d240dfe03c7840b840fa076307ef0446819540c6a0939039681adc01a2070b05e6822e4016609cd0445843d401ea024f037f83b241e1206ed037b807ec134206a3046580262074b088d005981e2413ce01d304e18273416a600cb01cb81f7c0fc2072d0666802640d250397849f826ec116d0029803b8453c0052093903858013e0fa607048014c1194001e08b90059801dc229e07ef03c480044009e078304e68074c182a002907b681b1c0fa606ca8014c1e24005206f88027c004401660bcd08738093c0f120465045c81fbc01960b5300e983054038601ad002782e74100e0813040a80d2419e607e9038381c040df20c49026f83f5a009f0789045c82f34016600cb05a98074c182a001102db8013c076206f88008c1e2408ca08b9005981fbc17de093d04a0822dc03d60c0104dd824ec127e0c31060a4003e179a08b90059801dc229e07ef084181e14001e00110339824e41c32072f00008023c08ca017301c4c1b241eda06f7082d80d660e160e6306cd81adc068f084107e2405ce156a027505ad4023e0e5e0673032a818d40f0a0bcd045c802cc0e5a06b7004781b2404ca01728047c1fbc1eda0f67037b821140e9a0ebd035140046001e114f084181e14179a08b90059801dc0fde001103f181f7c0fc2008f019b82de40c6e0657033a81b94215e0719051083db4213206f9013882efc1b6e0c3c819bc453c210601770059822e4179a09d5039181e14030209c305a9803a4219e00c1005e802e4068e062703228198c0d7e03370426820040792035906468070c12ce0fc103d98068c027e073704be808d4051e0001000d809c206b3114f0841802cc179a09d5039181e140392028d00ea8091c1f7e0b310138809bc045e098302d481cdc04c2024d0041829ac1c0e001f06e4805ec01fa012081a3c2f34117200b3019080bac1b6e09dd0138812bc051a028f0646808c4045e0e6304c18254c14d60fc306d740cde0d2a06c3042282da4048e08ff0118833341f7606a880c0c02cc11720bcd04ea81c8c0f0a00ef00e9808fc05020dc106468070c16d2022f0138818bc0dbe066b03268254c14d60175070a81cbc1775017783c282f34117200b307ce80994156a0b5506a88237c051a028f00668067c1cc60fa905fd4023e0022000f08a78420c0f0a08b90059801dc0fde04650047805dc13860181036581a94108a0f6680c0c02cc0f0a08b904e181f8c00ee07e103ef811940e5a072303f780604064202eb07b683d9c10120845016d81a4c0d3a03d50199c2da4033e03178107834da030301eb00ef807940f0a08b9005982f3401d200b9005e802fc16a609c303f1801dc0fc207df023281cb40e46114f03f78354c108a034901a381f940fda031700c081afc0cc60645031381aa41ea608b9005981b0c16d2019f04ad8083c0e9a028d00ec8091c14d6014307ed82cc41eca097700928372202ef114f003b8420c001e0011004781e14117207ef00e982da402ee02f9837c83db40d9501778007822e4229e108303c28074c038601a3064681ecc12a600b3014082cc416d2023f0079801dc0022008f03f181f840fbe0465039682f340fde01e500ef805dc064202eb07b683d9c069608bb0358818bc0dbe066b03268205c101e084501be81a742152096903748219c04d7047501f9405de03d608b903c28074c16d201c3064680a0402ca046505e6802cc0fde06c307ba8213407920f0904c681b14049e000300c9809cc1bde016d07624023e0fc607e103ef811940e5a072303c282f34117200b303f78023c13860b53006381ae40d2601df00f5821141ece034901a381f940fda07e9018b8060402ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x70501c980e5418920a8f006b8212c106e03b4827fc1c2c179a08b9005980974019610f7013882c6c0eca0281014781adc224209730561808c4063e07ff01a7802ec0dee098501b981a8c06be0b16827bc2f34117200b303f781e2404ce08f5027b813ec05f209cd05a98333401ae04fd017583db40726025f01388237c051e01a70154808c40df104fd836382a3c0d5102f983f78074c09ea0c15017c413ee04ba00cb0138813e605020b52827bc02cc1172078905e68099c11ea0bef049e82504116e02f1027a8273416a600e9049f8035401ae0c2f018e83e4c0726019d012f8237a09eb01d3011f80a04038604df811880a7e053e02708133c1e24016607ef033c818ec0cb609f50538818e40dce) (ReplayFast.packedGroup 0 0x501812d8097c0dfe))))
def a7 : List (Nat × Nat) := [(7,0x3fc1fa0f807803801920c005482640f2058028010406a028), (8,0xfe07c03c01c00c906002e015209904201e40d2058028010406a028), (20,0x3f81e00d7064830015209904201f80f20690308104070037), (39,0x1fe0e006482e015209904382100f207103481800ac028), (71,0xff07c038010007f03c81a00c205802800fc070020), (185,0x3e0100079034015c0700370100064028008), (187,0xff07c03c01c00c906002a413208704201f80f206803081600ae05002080dc06a019), (192,0x5041fe0fd07c03c01c00c9060021c0f207103401840b0057028010406a019), (307,0x3f81f00e006483001700a904c821010007e03c81a00c2058028010406a030), (309,0x7e83941b80d0066831011804c), (335,0x2f00f804001fc0f206f034017c0b0038), (338,0x1fe0f8070030010007f03c81a00c20580280104070030), (339,0x3f81d00cf064822010e07e03c81d4090035), (342,0x7f03801be0c004001f80f206102c014008203801b80c005e020), (380,0x5041f00f0070032415209904382000fe07903401840b005001c00d8060020), (395,0xb083380e205e028013c08c02f), (409,0x70033810007103081600ae050027811805e020), (411,0xff07e83e01e00e006483001700a904c821c0fc07903881a00c205802b8140082035), (419,0x3fc1dc0b705782a410e02e), (428,0x17007f83c01c00b7054821c100068030014009e030), (452,0xff07c03c01c00c906002a413208804382000f206803001600a004101c00d8060020), (459,0xe805c02a411008604200d805c028), (466,0xe807003001700a9044021010007f03c81840ae05002080d4060028), (472,0xbf82b80fe07101b80bc04c00e), (483,0x1d00d506482e01620a004c821c090018), (485,0x17807f03e01c00d5064830015209904382000fc07903401840b005002080e006e030), (508,0x3a01aa0b805802a4140099044021c050018), (564,0x74031816e0a904c822010e028), (570,0x3f81c00df069833813c05e), (583,0x74032416c09902b0138090036), (587,0x3f81c00d806a83381920a604b022010e07e03c81dc0c2056), (623,0x2f017007c03c010007f03c81c40d005f02c0140070030), (634,0x5041f00f007002000fe07903881a00c205802800e0060020), (635,0xfe07c03c01c00c906002e015209904201e40d006102c0140082035), (636,0xbc83000f206102080f8070030), (637,0x7c030010007f03c81a00c205802080e006e030), (638,0x6482d8152099043815806c02e), (639,0x3e01e00e006483001700a9044021c0fe07903401800b005002080dc06a028), (640,0x1fc0e006483001700b7054829813209604381fc0f20770300150082036)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1165036981a5c1d6606d68008c1b6c03d608fb06128192c0c5a072d035581e540db20bdb072d800040e5e0787005b81fbc002208170422845ac0d2e06d7039e844f41a32024f0179400460db601eb036c82f6c11f60c250325818b40e5a0e5b000081cbc0f0e00b703f780d240fd2001108b5824bc0dae06d5003ec093c22790011835581b6c0f2a06d905ed8396c0e5e0787005b82134109e00d9036981b440dae073f068c4003e00ee114f03f7802cc001e085304248118c139608af0536801f401da02d10008818d40caa0939039683d9c0fd206b703648031c04ba02710140809fc139a0973005581d940f0a0079003a80c441642083304604004601da02d10008801f4001e08af003b8272c08c60849005981fbc0f1208f500c381f7c0fc20925039683d9c0fda07e90153813ec04ba0793046f81ad4071b01ad01c740a9e0fd207ed016881e2411ea0ccd036382734083e01d301408070c04e201ad05fb4061e016600ed0168801f40f1208f500088003c08c6007708a781fbc030e094101cb822dc083e02f104e68074c05020c1500e1809c4127601ad012f8227a01db0011015381c320023000f04578118c109208530059801dc229e07ef000880b44071a0635032a824e41c32072d07b381adc0d9200c700768174c1c49038d800880b4400fa00b3015281e840a0100118007822bc00ee09cb023181fbc165a08490429802cc229e108301e280044127207ed049780fac20da0867083880b541765001188a78003c109207ef003b82cb408c608af084180f1409d609cb0429800440fda092f01f580e3410ce107102e883062078b085302bf816c40a9a08e3045540e360022007d00078118c10920853003b8453c0fde092f0191c3bc41dc10011816c8453c210607850007813ac00fa08af003b8272c08c607ef05968212410a600b304b680044079a0397045b81e4c064604a508a78420c10a607ef02d88161411c602b506828219c07d60b49028140ad6016602d908a78420c13aa04eb0772835b41dc1007d88a7801dc001e09cb0536822bc08c607ef05968212410a602b5031a8195412720e19039683d9c0fca07ed03f4800b40d6e06c9006380e340e1a007d03b281e1406220b2104b280024106603830172401f60fde093907b381b2404ba02d1006381e4c016609cd087a803e4049e00ab037f801f40842092f01f78047c1b7e03a581db81bb2071b114f070c8118c10920853005980e34210602d10712803b2071b04eb03c983864005a046304248214c01660785039780e2c079a0eb7060c81bdc0d460ecf04ef40ad600ee000f04e58118c109200b308a781fbc0f1202d9020580a9c071a092507b381fb40fd202b5066681e4c139a03a500e981b1c0386041f00d682fdc071d02b5803b8003c1396038d03f481fb40fde0849023183d9c115e07e103ef81cb4124a040b015380b640f12114f05368214c09fe0b85088480ad4074a01a104f381e4c058e06b1024584412056b1109012e80b640f1202b503c981ac40d6a048b01c7806b41ab502b588848032c04ba0723016c81e2410a600b3087a82d4c0492024f0126803d401f201d30160802ac0386007d003d806b4071e06e1067281bd40d6a011f008e8078409160ded003380ad40ea207d9051183802071f041f055240e36081602a7016c81e24001e08af003b8272c08c607ef05968212410a600b308a78061c072e08b703c982734064603a500e982504182a01c3020f80bc4127601ad04b780f141726041d01f78105c08f6086708954061e054e02d903c48453c00ee000f04e5829b4115e0463005981fbc030e0b850884821bc12760489049f80cb40f2609cd01c780e34074a01d304a08070c083e10f280c3c0b640f1200b303f781e84074a0941020f8061a054f02d903c48453c00ee000f04e5829b4115e04630424802cc0fde063b032d827d414e206390373819640cee0c73049281cb41ece07ed03f4828840e3206bb036681e4c018e109905a9803e403a601c3069a812e404ca0b69064c809cc0df60e910153412e60e12041f06968105a081702d900078118c10920853003b8453c0fde04b9020583d9c0a0207a108b5813fc074a06c68280c003c08c608af003b8102c0fc207df03968214c1d6e0d570280414160f3206928280c003c1092046306878214c1d6e0b85003b8272c081607e903f681fbc1ece08af03f081f7c0e5a02d903c4802cc229e10e701d28354c049e01d30870830541ab104ff816c802cc0fde07a101d2833ca0817000f027580b640f1208af023181fbc00ee0b2d04248214c0166114f0474825b40f4205d30308818740bfa10e701d28238c049e0941025382474083e018705a4840d41ae208b70205843720973000f027580b640f12114f003b8272c14da08af023181fbc165a08490429802cc210604ff04b680044079a0397045b824ec0f260b3704dd81d341bda10cd016f81404094b0eb702528306411f20473048d812e41385050181918212408c6096d01e6824ec09d6085302d880e2c0a02050382d08339a05bf07f3016f8209c19d1050183f78107c22160b4902598219c1e720449046a8359209ff04eb016c81e24115e09cb023181fbc165a08490429802cc0fca07ed01c583adc094a0c1902398357408da04ff083883bec07d6024f0001829ca09ff09cb03f6822bc08c607ef05968212410a60421049780fbc0afe054d05d540e2e08c6085303f7816140b62055504c68321c11ca086705d580c14064b0903083840046229e1083027580b640f12046304248214c0166096d01e6824ec0022094105b48074c064a09c3073f40c9603a602d9005980c9416a5001183c48118c10a6001101c583adc1dd503cd8275832841a1e0585047140e2e09d60a6d042480044170a108f01c582df20023041f04b6813ac14da046304248214c0fde058502d88163c11c60c87025380f34132d000f8059801dc229e07ef045c82f34001e0011027b824e40e1a070b027f81b24064202eb07b681bdc1586028f0138829e40a01) (ReplayFast.packedGroup 3 0x30f01870231811940db60bdb006c81af41eda06d301828366c0d5608c7017940c160db2024700e082da40dad02f3836c823ec0fde0a8f03ff83cbc0dad00d9836c82f6c0db608fb03f783cb40dae0a8f0176803640d56079500e08398c1b360d1703694061e229e000f072d81b7421060001039781b640f0e00b7047d8309400ee07ef00bc8214c10920b2d04e583c94189e03c503f683a5c125e08f701f581b5c0daa030505ad8041c164207430513405e611f60c250325818b40e5a06ab072d81cbc0db20787005b81fbc0db60bdb03ca803b400220f2d036b8107c05da00d900bc403b61cb6072f036c81e1c11f607ef049b81af41e4a02eb07b682024108a))
def a8 : List (Nat × Nat) := [(7,0xfd07c03801920c005482640f2058028010406a028), (8,0x3e01e00e807003241800b8054826410807903481600a004001b80d4050019), (62,0xf804001e40b005702a80e006e0350100064028008), (108,0x3fc1f00f007003241800a904c82100f206802c014008003801b80d4040008), (118,0x7403801920c0054826410808002c014008003601800bc050019), (188,0x1fe0f807803a01c00c906002e015209904201e40b005002000d4050019), (195,0x1fe0fd07c03801920c0054826411008704201f80f206102c014008003801a80a0040008), (339,0x1f00e0064830016c0a9053826410e07f03c81a00c20580280104070036), (346,0x7f83f41f40f807883b01c00c906002640fc07903401840b0050024010406a030), (367,0x33815c0a2047821810800e), (377,0x1fe0f807803801920c005802bc15209904201e40d00580280100070020), (386,0x17107f83e01c00c9060026410e08003c81a00b00500278100070020), (401,0x3fc1fa0f807883801a80c004c82100fc07c03c81a00c20580280120082035), (402,0x1c80d4068031415a0a90500238110084), (453,0x1e20c906302a414a0a204c823810807903881a406a019), (454,0x1fc0f8073035c1920c605b026412c07f03b01840be056), (455,0x7f03e01cc0de06b832418c0b604c82580ec056), (466,0x1c00d506483140c004c), (482,0xff07e83c41d00c90580294144099042012406a019), (604,0x7f03e01cc0de064831816c09904b01f80f2056), (642,0xae056010406202e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x735000881f840fbe07e3005a81fbc003a003f003b837dc0d96109f019083db41ebe06f9054683d340e0d0077845c8003c229e108302b2800441f7e0077019b80604073a0fc0803bc22e4229e108300088003c0aca0fbf043f81e140f3a00b501e18223c0d8e06f5003b8416c1b350077836380bac0642039d03ce81ad4108207ff01d7802240726056f0138400fe0fde01ed001f800f40d960f4f019080bac0e0e1165040583a5a003b08b908a78420c0f0a000f02b2800440f3a00b5000e83e7402ee03c3003b8156c005e00c705a98377422da06f4803bc22e4001e079d08a78420c0e6a0011000e8051400d60c8d03d9805dc0aca0f9d01e18157c0f0a00b5003b809c40502027501478380c1b5a0bb50075803a4219e0cbf04d78398c04620983042280324017a0bfb0103804f414b60a3f07de804bc151e0e970061c213c0d5d00778007822e40f3a073508a780074028a056902b7802bc0d6a0841003b402be083e0c5c803bc22e4001e073503ce8453c003a006b06468254c1f3a055f03c2815c40aca00b503f782a3c063e07ff05db80224210e0b9f021083b2421620d75048b80d44060602ff017b801dc14f90089814080a3c219e10b2803bc22e4016a07ef084382e7c0a9e0ec901eb842c410320d7501b180d841209001d845c815940e6a079d005a807b4007e003d07a781c1c151e0c01039340046001e079d005a8453c14e20939084181e2405b200110231807c40686093d0044822dc00ee001d01388237c0502028f00cc8068c01d20fcf04d740226229e0fd900088118c127a000f00f8829c42106057102b281cd4127202d903ce802d40112006b00a28250402660c8d049d81ecc1fa2023f01408366c04e200af049f40046229e0939016c81e2414e210830007802d4002208530424815b409d608ab060c835a41235001188a7824e405b2078905388420c001e079d005a824f403da0011045b801dc003a0271046f80a04051e019900d1803a4138609af07c98301c192d001d845b80e740f3a093903c4824f403da001d049d8061c0ae20735016c83f241b9a0c95005a8030c01de00f100e9808fc05020c8d043f826bc04de095300ba829ac003e00010043830440092078b070a4061e127e017984208025610060bca803bc003c229e093d00f6829c421060565049c80b640f12079d04a0804cc1fa604b306b2824ec10fe019b07e8808fc04ad001180078453c127a01ed05388420c0ae20565039a824e405b2078903ce802d40112006b00a28250402660c8d049d81ecc1fa2023f01408366c046209890138824fc027a091d0057842841d9206688007c453c0fde00770007823ec0db2072300c380b3c00220095005b802c4126e06bd04e580bac1eda06db03698069c0412017902328318407aa0993016d81aac100e114d054880f1e04b606d680bcc23ec0d7a02eb049b81b641cb6064b061281fbc1e4a034b0234836f410260817040782114189e06d5075482a0406220697000381b4407b20383046282d9407e5001180bc8003c0db2018701678453c11f60723003b81fbc00220463023281b6c06fa0937035e80bac1eda06d300d38082418c203d504c980b6c0d560807054482c6c048e025b043f82a440dad037d836d81b64059e072303f78097404e20b1b014781aac118e0a8f018f81ffc0dae08f503b1808c41586020d036980c6e06e2037307b68247c01c601c5841a82ba200230179000781b64030e02cf08a7823ec0c96062d0612801dc0fde072d019881aac0022084905968272c1e4a0f670627829b401be017d00d080c24170a020b00e282fc2061301a1006f80b3c04420acb015e80b1c13ce030783aa81d8c00c501c5836c806840fde08490792823ec066202cf03238166c15e90011847d830940c96062d039681aac066206d901678396c0fde06db03ca80044126e06bd0792803b4069602eb07b6811a41b7a0813040b82024062206d301ea80e0c034e0ff48008c1b6c0db202cf047d830940c96062d039681aac06620b1b00f581e54041607ef006f80044060e076503aa80fc4110602bd01658269404e608cb012780d24078e06d480bcc003c0db2018701678453c11f6007703f7805e408c60465036d80894038a00950058845340d7a06ab046380bac1eda07ff053e81b4c1cd603d500d383182044b08fb012d8097c04ba06d7049b81af405da0d4d027280e4a038b000f00bc8118c0db60461023281b64030e02cf08a78396c11f60c25003b81fbc04e20b1b014680a3c0d5608c7054780c7c0ffe034f017981b5c176e0c4f03b281d7c0ec6078700d083ccc04620ac304c08398c130601c502fb836740c2603e506ea81b4c1656031b07b483caa02f3000f036c8061c059e114f072d823ec0c96062d0612801dc0fde072d035580cc402f20853042482cb409d60f2507b38313c197a00b100be80684044a0611018483bdc0e4a08de8112c1fbc10920f2502758214c1cb602250455830640bee05ff023983a9a0613114f03f78003c02f208490792802c4030e08fb07b3805f410a60c25003b8192c0c5a072d0355813ac197a0331036c80b3c1cb60611030e808b41dee0ea7036981d34088d0179800781b64030e02cf08a78396c11f60c25003b81fbc02f203090058824dc0d7a0f2501a580bac1eda046906de8204c108a0c4f045d80c44112606d3036a81a5c06fa000901ec8069c17be08c507548262a0613000f036d8453c11f6018701988309400ee064b031681cb40d5606d9016780c241635033183f78096c04ba06d7035e80f3c08d1030980078453c11f60c25003b8192c0c5a072d035581b6c0f2a017900c381b640fde01eb019880c1c0eca075501f880c241e4d0331800781b6c03d6114f003b805e40db208fb03f781af41e4a046906de8204c079e0f27036b40c1e0db601eb00ef807940db202cf047d81fbc060e025d036b8279c223e0249012781b5406620309821082594207e0309040b83fea030f000f036c8453c1cb608fb03f781b74210600b703c381cbc030d) (ReplayFast.packedGroup 2 0xfb880d1c09bc049a023f04d7808c413060a6b009e8299c1c0e0ebd0099c428403f9012f83c281f8c001e079d005a81fbc083e03cf054780bb422da0417025684594100a0f76801fc22e40f0a07e103ef81f8c0f3a00b503f7838640c66065303858008c00020a2100f6843241f720389039a805cc005e105e800ec22e4229e108303c28003c0aca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x55b00d1c00bc1ca1009f80d4819bc0dc20631032781ecc0e46079d005a81ad40ffe00890138809bc1ade026300d182ed401d600e908678027c017a008107a1825f41bc2) (ReplayFast.packedGroup 0 0x27e00d6014507ce80f0c191a0569009781bd4013e))))
def a9 : List (Nat × Nat) := [(7,0x7e83e01c00c906002a413207902c014006a028), (8,0x1fa0f807003241800a904c82180fc07902c0140082035), (14,0xff07e83e01e00e807003241800a904c81f80f206102c0140082035), (31,0x1fe0f807803801920c0054826410e08403c81800b005002080d4052019), (59,0x3fc1fa0f807803801920c005482640fc07903881a00c2058028010406c035), (68,0x17907f83c01800b0057829811c08003881a00c205002080e006002e), (74,0x3fc19e0b705802bc15202e), (79,0x1fe0fd07c03c01cc0e0064830016c0b00548298148099043821010007e03e01e40d006102c01580a004802080dc06a0300148080032008), (87,0x3d81bc0d7064826410e056), (97,0xd106482b809802e), (153,0x2d814107803b010007c03881b40d406803201740a0030016008001c008), (188,0x1fe0cf05b82bc15202e), (195,0x3fc19e0b7054821810802e), (209,0x3c015c08003881a00a004f02080dc05e029), (226,0x3f81800bf05b02ac12e03e), (274,0x3fc1920c005c02a413208403f81e40ee040), (387,0x4b815c06e01f00bc04c021), (388,0xfe077838015c07f03c81d80c205702800dc05e026), (397,0xfe077033c1920c005802bc1520a604c823811008703f80dc05c006), (408,0x3a01920c0054826410e07f03c81dc080028), (446,0xfe07c03c01c00c906002a413208703f81e40d00580280100070037), (483,0x1ac0c003f81e40ee040)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d3087582ccc0eca078701478367c131206d48020c003c007e06db00f681b640022114f02f6815cc00ee07650799400fe0022000f005a8453c0fde079d0168803640fc607df03f0800fc05e2085304248118c00820e1903198194c0ce206e304fb81cc4144203cd011481b24073a02eb07b681bdc07b2070501eb8096c036a076503ad81e140efa078101388367c06220281014480a0c051606ff0004844a4049e0e55066d83cc4153e0d0c81ecc0c840fde041f074b82a340aca0807044a40f5e0d920321016881c1404b602710140803ac139a00d7035b80f0c11e5022988a78003c002200d9001f80bc4008203cd03ef81f840c660653051081f8c1c3207310011827dc0dc6067102318212410a602d103ce802d40fde00cb012e809c4050202cb013b844a401d60973058c801240eca077d005d829b4005e0d0d035181adc167607ff024682064170a037301af808a406a103cd83f1838640e62002302318212410a602d103ce802d40fde01ef00f6800f417120e9703828096c079a06c9019083db4078606f7006b8087c036a02af016080b2c01d6027303b281e14049e0d9f037f40f3608c60853074b81c140fc60e1903f78032c0796075b03aa80f340dee03c902448122c19aa03eb035b81bfc020e00630003828ca079b00cb0168806d41cb209c5088840f2e019602d1087a803ac049e02c1037f80a9e1cb20f09037b40106229e000f000880364007e02f102318214c05a2079d005a81fbc0f120041027d823d409520337020f80bb41d2e056501858201c15620321015340cde05a20789047a813ec0fde06c7019080bac1eda06f500d38305411be01d3012f832a20083078908a78003c002200d9001f80bc408c60849042980b440f3a00b503f7807a403c601ef002082e241d2e031b019b80f2c1eda0f09036382fe40d8903cb83c481b0c0dea032101e182fac13cd033784298118c1d2e031b03c480b44182a021f00e9832e4225209cd0075803a4199a00d7005e80f0c0d520489019b40f0e073a02eb01cc80e4c04be086b054540cde182a028d062580764034e07ef03228198c0d7e04fd088f8093c0d8a0ec9047281b0407aa0f44818dc1e240fc600cb087a8442416a6024f00e98279c19c902f1816881e74016a07ef017881c2c03da033703b281e14063606c907b68367c0dee06ff01c4c29d41665031b8385807b40e4607ef012e82c6c04e206b7014782104063e07ff0599808c40dee0985018d40cde0e1601ed03ef81f840ca60633051081f8c1c320023016881e74016a07ef0864843dc1f7206c9053680e7405d60f6d037b82ccc047e028f007582d7c01ae02f9812f80e4a05e302d103ce802d40f1201a9027d823d409ee02f901ce8273409f901a983c481c8c0fc207df03f180b440f3a00b503f7807bc03da01f105bc818dc0cae0675037281c641a020a1f00bb81b2c073a0321017583db40df20c1500e98273401d606b9006b82a3c18ce039301cc80f4c04be0a8a80bbc1e2405a200cb087a82d4c049e01d30380830541e1206f8801fc0364002202d10007802d4229e05ed02b9805dc1bfa001100078453c01b205ed00bb817cc05a2079d005a81e24054a0041001f405de0ae602d1005a805dc0e1601ed00d482104224206b7011f82a220353105d0830405de0ae602d103ce802d4054a01ed07a840366002202d1000781e74016a114f03f7824e40f1200d900bb82124035205db02b2807bc16fe04fb04a0822dc083e02f1044a84374073a0f8f0403820ec12aa0ce9080381fd4060601d301408305403860271049d806b404be0c1c8181c273401d6093f006b80c7406e901a988a78003c002200d900bb806a4170a04630429824e40f1202d103ce802d40fde0267018182504223e09e701278074c123a09cd0472824fc10da0489067f40c0e116e039d04aa8118c1092093903c48300412760c1500e98273401d600e904e1824fc01ae00c1047c80c74139e0471056980bde103e0ce88133c24e40f1200cb088482d4c127601d306008095e13ce094080d4c05dc08c60853049c81e2405a200b503f7807b40ada05dd02f582e0422060941045b8107c05e20895086e830041692039d041d820e41036093b04aa8401c034e0ce902048237c105e025f02278106a02ef0939005a82fbc127a08b700f680e7409ed00d9849c81e2405a2079d005a80a9403da01f1049e8214c109208e88008c003c229e07ef00088309411f60e5b036c81b740e62108302b281e1c00ee08530424815b408c604eb074b834f41d6e0d0f05c283b4c183209b5036b8218417aa0ecf03698121c13ae019f074f8027e07aa0140803bc396c0e6206d9047d802d40fde06db05ed807b40f3e00d9035e83db40da6030506cd8398c003b06ab046383f120023000f005a8453c0fde079d000881f8c0fbe07e1000e81c3413ea06390373819640cee0789016c831cc14420719084c801dc03de01ed00f881c3c10a60e9703848027c04e608e7013281b34073a0321017583db4072606fb06b1830f416d1009f83878214c1d2e07090424837e40e620023038680b640f12079d005a81fbc049e11250210831c41e120b7b037881bec077e073f05b4828bc03a609c0803bc1f8c016a070d033b81f7c0fc20659031c828840f3a06e704fa831cc0e321099016c8099c1312039d038180f2c0d99001d800881f8c001e079d08a78420c0e6a056503c28007410a6084902b68118c09d60eb70687822ac183209b50239800fc1c3206a3037b81bb40d6e0ecf0821400fe08c608530424822ac08e607e3069e8218409d60c1907398343c1d6e0b85074b81e74016a07ef016c835741ace06a1075c83b3c1dce03d5075740076229e108303c2800440fc207df03f18003c0f3a00b503f7822e4007e001d00f88027c00ee0b79031b8195c0cea06e5036581c6414420f6d084c81be404e20db705a98074c22da012f85df81c1a013f000f08a7800442106003f000e80d0c067a033b022e807c41172078502b8815940e6a079d02af805dc013d) (ReplayFast.packedGroup 2 0x111f04f380924049e02c700ec81b5408420ec907848239416f606d1081481b4c07aa0111039f8087c02920aeb051780adc11060b9900928001401b307a504bb401de03da01ef042481b64059e0e5b03988008c016a0573027583adc1d3a0c19076783a6a00830011001f81b64059e114f047d8003c016a07ef036d807b40f3e004101be81af41eda))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb7b081480f541d45031185168050205e302af046780b2c07aa027304728379a045306d902318214c11f60e97036b8068404b602cf03918199c0c92062b03678396c0fde) (ReplayFast.packedGroup 0 0x7cb075b02318214c11f60e97036b81c8c1cb607ef021083b2411ca))))
def a10 : List (Nat × Nat) := [(8,0x7e83e01c00c906002a413207e03c81600a0035), (14,0x7f83b81800b7054821c08002e), (31,0x7e83e01c00c906002a413207902c0140082035), (32,0x7e83e01e00e0064830015209903c81600a0035), (59,0xff07e83e01e20e807003401800a904c822010807f03c81a40b0057028010006a029), (79,0x29c0ce064831c10e06e02f014009e00e), (108,0x7b03901a80cc06402d010807e02200f007002400a), (151,0x16007803801ac080038016009e020), (187,0x3e01e00e8070032418008804381fc0f2070030816009004101c00dc06a030), (212,0xfe07c03c01c00c906002a413208703f81e40d206102c010406a029), (276,0x3f81f00f107783801920c0054826410807f03c81980c8058028012008003801a8090040008), (299,0x2c00e006b021810807f03c81840a0020), (307,0x1fc0ef07403801920c004c821810807f03c81600a004802080e006e030), (339,0xbf03f81de0e8070035419208804382000fe06002b8120082037), (376,0x7f03e01d00d0067032418008804382000fe07903b01b80bc058028013c09004001f00e006a00e), (379,0xb3051022810c084), (380,0xbe05c02dc14c09603f81e40ee036), (385,0x5001800b705802a815208e043021010007f02080e0060020), (392,0x19c08403701780a004f02301100480140070030010005), (397,0x7f03e01de0e807003581a00c004381fc0f206102c014009004101c00dc06a030), (411,0x1f00e006b03241800b8054826410e07f03c81a00c20580280104070030), (452,0xf807802000fe07903881a00b005502780d4060029), (481,0xfe07c03bc1ac0be05b82a414c09904381fc0f2036), (485,0xfe07c03bc1d00e0064830011008703f81e40c005802b812008203801b80d4060020), (486,0x3f81fa0f807883801920c0054826410e08403f81e40d206002c010406a029), (491,0x3f81f00e006b03001600a904c821c0fe07903401800b004101c00d8060020), (492,0xe806b83401920b7054826410e029), (498,0x1e20d506703241800a904c82100ec06e02f01600a004f024010006a024010806001c008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ed01cf81bec112e040b00168238c0f420c4c8280c453c109201f30211821440fde108302d681604190e0b7b081b81f9c0fda003e80f9c1fbc1ba208af027782144107a0a7107198171c221a107b060c8343c1c51001182328003c08460851041e8453c0fde0011047d8396c0dba06db02768420c03e601eb08b5802dc0e5e000101f480f9c0dae03c903f681fac07aa06d3025281af404ca0013027f838fc08ae06d50221830fa09ff078700c5c067c08b9001180078108c10a2083d08a781fbc0022018b0748807ac0236057f049e837dc0e1e04ed08518115c08aa0707022184024095206cb027bc0e7405d6031280c5c0044179a00b302328003c08460851041e8453c0fde03e901f38106c0fc607df03f081c8c1d2e03c901ea81f9c0fda07eb0223837e40c720659038781c240df60a21016a8450c036e04a50366809940952030b046b80e7c190a018b03ad81d7c0eaa077d03c0813dc10820845035d81a9c041e00c7005d80504029e0972827bc27d418e60719037d81c240cee06e706fc80d341032002d041982eac05ca08fd01df81bc4099a0a2d05da80f961cf2014680c5c1c240d9a0265016a81bec0166046501f282104108a06bb00c58354c0e9a090881f2c27d418e60719037d81c240cee06e706fc80d341032002d03a1820cc175602e501af80efc07ca04cd807b8053c03120a230699805fc030a0b7503a9824c41a1a04b383dc8051a095300b303c281cbc0002045c8252c1f8c073a0f6701a580c4c108a002d07ca4117604ca0c3a8223c1fbc001e085102118119407ce0bcd0059820f4229e04ed083f838fc08ae045503c28110c085e042b083881efc10ce03c1046d80d340696084101ce80e7c088e045d00f9837dc0d4a06cb039e8009c0335045d83c2802cc1aa600ef00a780594047e028105988121c08ba06f3012782afa090f11570365411760f0a00b300ef8062c1536023300a0805240fa2075303a681ebc197e0661034981acc1ef208908223c02cc0e0e06eb035080b542159041b821182144107a0a7102768428c1c7e0457022a825040876042b0024c33fc0083085d083840046001e001102d683a420023001103f180b640f120bcd005981194001e042304288453c0fde0e97081b80fa407ce03c903f381fb4008206fb037c81bd421060581001f82104108a06b1034e8080c017609c301a5803cc01f2039d017f81b0c175e026500638418c015200ad0127801ec16120efc8020c00440fde000f042881194084603e901ea80f241d2e0723016c81e24179a00b308a7801240e1e0709063a8102c10820845035d81a9c0316074d00204102e13ea0c73038c81f7c0fc20639032c828840fde0851021180fa418ea0e970384819dc0dce0df903f581fb40fce03d501f381f8c05b207890059820f406920f6701a682064073e06cd001681d0c04ca0bab047e80d7c0de2010500cd8235c190a022701f2c03ac1ac600c70122c0dd40d750227807b804e403120a23069982dd402fe0185049883cd20337072f000080636144e0b5a8024c00440fde000f042881194084603e903f681f9c07aa03c901f3840dc0e4607e3016c81e24179a00b308a78420c0b020049001f8203c1082084500cd8080c0696039d06a9806341bee06a507bc81c020407055305d5406360f1202d900c58067c029e023f00c680524046605bb0215816e417e5019b800781fbc10a20423023280f9c0b3205cd027680fa40fd603d501e4840dc0e4602d903c482f340166083d08a7810a41d921035045f8066c031a0df7035281cbc037f000106dd40636033e02d903c48062c0319019b80748354c0182039d0266810340625018b80ef807940166020f00c581a4c1c6e0b3080c6c053c03a6023f00a080524194a023303a6804ac0d5d018b81138083c040606250321819840d5a069306a782242007f034d001f8219c02fb0429003bc10ac20e1004983f7821440846046501f38166407d207ed03f380f5407921037074b80b640f1200b303838079403be0f6f0024806fc1be20429021581bac20e210ad046d81a820093058103c48329412a6003f0420821140d6a06a103a68083c0083014100a78270a007f05cd027681f8c107a034d040c8154c1756036701b28402a002302d903c482f340166046500078108c10a2083d08a781fbc14e2093d02768420c03ca01df00f580f9c0b320011049d810ec1802045904a0810a412a60c45048e8093c0006015d00b28076c01d600e9065281dec03320f928008c003c0fde0851021180f9c0b3203e902cf8160409da114f07ec83f2405b2078905e6802cc107a05bd0008811641886043700de8250419ce085d0438800fc073a02ff045b82ebc04ca017f00c480a2c0316018d00ee8091401d600e908af82ed416620ca50064802f4031e0f83048e400fe069603490422825aa002302d903c4802cc08520953062282474049e000300ae8059403b600eb0074832940ef6019b07c94003e229e07ef0007802d40022003f047d8396c0db20023039880b3c0082007700be8096c034208f5013881d540ec6027701438012407ca05eb05c2817a4081606d307b681224082f06bd001781aaa081705e5061b40f960022003f036c80b3c00ee000f005a805f411ea075b00208118c10a6114f072d81cc411f607ef01f281b4c07920f0901f581b54020e0e5481f2c0044007e06d90167801dc001e00b500be823d40eb601a1012d8010408c6085308a78396c0e620023047d81fbc07e603e501e483c2407d606d502f08395207e7021f0114c08241709017d80208118c10a6114f001f823ec0022000f005a81b5c07b2017c803bc010408c60849042980044007e06d901678003c229e0e5b03988008c11f600b503f7807a403c601ef001e82e241d2e06d7012d8068400ee0229020581aac07e20221035e83db407e5040b82448123407e703e5036940fc604b606d9018481aaa07cb06d903c381d540eb604630429823ec1d2e06d7072d81fbc07ca06d501278001c1dae027281f2c1d5407c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f3830d813b40bf6081901a6820cc0bb21007041882eac081a036704e34004608ca000f021182144107a114f03f78004409de084900f9838e408aa042b01e281b7414e20df9038181bc40a0601030003807ac023e0e41062640f16001e04230008813bc10a2083d00f98115408560457071c822bc1092046508a781fbc21060c910221814040a0601eb01e283134112e046d03f68141e20e203ee8281c321c16f607ed0718841c20a0300b7071c81fbc10920dd1047d833a4123a094103c28206c103a000305b380e74116e040b008f8046c08b9040b821181fbc190e041b05bd407ce0022046500078453c0a0206dd06fc81194109201f30457813bc0846085103f781e2405b20e8b0643823dc0792) (ReplayFast.packedGroup 0 0xf16047e02810887832741ffa0a6b044582c8c0d61))))
def a11 : List (Nat × Nat) := [(7,0x3f41f00e0064830015209903c81600a0035), (8,0xfd07c03241800a904c81f80f206902c014006a028), (31,0x3fc1fa0e807303841a00c505a02c01520a604c82381100870420184050019), (32,0xe706a033018a084), (36,0xd606a03381980c70628218108057), (59,0x3f41c80e106e835018a084), (190,0x1fa0e4070837418a084), (197,0xd603c81840b005702781180700370100064028008), (198,0x8403c815c08803801b809004001900a0030010005), (205,0x4201e40ae04401c00dc06a0240100064018005), (223,0xa082100880350168064010005), (249,0x3fc1fa0e807083681a00c505802a414c0a2050027812a092047022811008403f818406a028), (257,0xe106282d01580a505102640c2019), (275,0x37715f42820d606602d014408403b01840bc05802b814009e04d023011008404101c00dc06a0240110050018005), (276,0x7e83c41dc0c905481fc0de04f), (290,0x7f02f81600aa05302380fc02e), (482,0x14e0a084001fa0fa07c03c01b80ce06002d815c08003f81e40e206102c014008c04101c00d4060020), (498,0x37715f429c0ce05101780a004f026811808403a011007803800e), (504,0x7f03bc1c00c005701fc0f2057028010006e026), (505,0x3f41e20c905481fc0de04f), (517,0x3f41e20e106482a413208604201f80c0048), (523,0x1800b60570100052027), (525,0x1fa0e1064831c18a09904302100fc060), (547,0x1fe0fd07c03c01ac0ce06483001520a604c81e40d206002c014009004602080d4050006), (558,0x6b01e40bc05802b81180700370100064028008), (579,0x1e00ce066030016c0ae04202000e005002080e0060019), (594,0x1d00d806282dc1520a6050026412c08804380d4050005), (596,0x3580f205e02c015c08c04101b80d4032005), (601,0x14e06701780b6053028013c08c00e), (614,0xddc57d0a0835819c0b405102100ec05e02c015c0a004f023011008404101c00dc06a0240110050018005), (635,0x6c02dc1520a004c8250110087), (639,0x6b01e40c205802b813c08c03801b8064028008), (641,0x3c41b00d406603241520880438210090028), (643,0x1d00e406c03501a00cc0648318110084)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24b05788328c099202090106823bc06ee06b08285c0974019603d501e480b3412020acf010480d2e119e110503aa80b0416c5001380ab81fbc001e085102328108c03d603e901ea81fac0fda03c901f3820f403e6001101668450c22d6114f00098211406960e5b036b81b4c066208c7034b812940e5e0001039e8009c03720209056b81af4145a059d006f40d2e00260845042081d9c016e015703f78003c10a204650211807ac07d203d503f581fb4079203e7041e807cc002202cd08a1845ac0e4607e308a78111c0f0a02010260806e40696014f087140d2e108a0841028480e7406960313043380e0c12d2069d056b81a4a0a1306c3056b81aa2098303d501e4824040d6a0acf01eec273406cb014f056b408060f0a03d501668097416c602c100fb806e40a1501f7848082b640d690013805b8055c0fde000f042881194084601eb01f480f540792116b00088453c03ee0e5b036b81b4c06620f25039780004036a0013010482cd408b901f783f78003c10a204230232807ac07ce015701f481fb4069a0867047b80bfc073e083d03f3820641ece00b701ea80f24206e01f3000880b342286116b039181f840fc6114f05e68111c0f0a01f7047e80d9c06ca10710214808040d8e06c3012d806d407a2032d84e680cb401d503d1836180824029e02c1056b80abc065b06a9018ec035c154d020183c2802dc059a00cb012e843d416c6024b01288093c058204c902098216410f60ceb0677813040b7e02b280fbc1e14069a0867005b838d41756069506ba81a840aa2050a80abc07cc0022046500078108c10a2083d08a781fbc11f600b301688450c188601570424838e41ba2091d0719833a4049e0785040d8207416ce039d045b843d40f4207990886823e202af000f041e82144084601f300088453c11f602d108a18310c016607ef049e82f3402ae0d7d06748400410820845049f823e401a2020b005d825cc047e02330535807ec1c99015783f78003c10a2042302328453c127a01eb01f38077c03ca08fb05e6820f403e6001101688450c188600b307ec83f241b9a0785018e824fc139a088b00b280a0414d60c4b01008211411f201f700fd8246412360e4d076482e6c07760ce901278000c02be08210560809cc0f6a025b00ab40806127a08fb05e680c740fde085102328108c03d603e90800814241036081d0536821c416ce039d0196407ce0022046500078108c10a2114f03f7807cc109208af010080b3c0b5a05f503068443405e203ef01728225c0baa0baa8172c44340fde0dd1041e81f940fd202e48178c44340fde0dd1041e81f9c0fd602e587f68235a059f07e103f7821241ba208af021182144107a0c8705bd823dc0fce07ed03f580e7c103208970167844341fda0203046b40b3e09de07ef02e38185c0bae101d046b82eac11c60549041980d94119a02e48100c1fbc10920dd1045780b3c192a0fc9047d83f641c660ce9005981e240b8e081b0415820741046082d041384434189a0b6706fd823e408e6039d03cc8353c116e10d7050e407ce002202cf02328003c08460851041e8453c0fde01f301e8808040b5a01eb00f38046c03c20afb06fb81b6c0cae0675037281b2c01660bcd03c48032c04ba10f505a98092404a2024f00c48074c05820701021480bc407de03b7037781cfc07ba070700d08061411060ca50159818140f6a07d504d840f7603d606db03c4820f4084605ad057d81b2c023e0465042882a3c0c0e06b9069d83474179d02f1838080f74079203cf020a81be40e0e060500d380612040302cf02328108c10a2083d03f780fa407ce0e97081b80f240fce07ed03f580f5404020e5b036d81b5c0da60331025280684041206bd00588103c061608d701cf800241fea0ec901df83fcc0da20845039f80d34189e00df028681aaa01bf00b103698037c0e9a02f08286c0824034207ed03f380f24059e0aa701ef8038c0ea60a2504414103e0162072f0000813fa040307ef042881194084603e901ea81fac07920e9701f380b3c107a00b305e681e240a220afb01858235c073e02010420821141aa6014f01608443c081e06f9062881ae2081f00cb01e480b3c0a0201a105808089e11d608828100c2f34016603d503f681f9c07920465074b81f840fbe07e303f782064069a074304198401c1d920e9901df81024081e02e301af80c6404020df705bc818dc0cae0675037281b2c0dde0707037c81c64144200cb012e80684044e0b528100c1e24179a00b301ea81fb40fce03c901678079403be050100d0808040d8206c3028682d4c139a00d70287408060342025b03c4802cc059e0b63087a8062403a602c10124805fc030a0ca5088281da40f6207b501048080402b2066b048c414460f120bcd005981fbc10a2042301f480f540fda03c9074b80f9c0fc602cf02c08144410820845010180d2c073a0d5300a780624221e025d056f814040a2701a104f0414460fde0851021180f9c0b32058103c4802cc07d207ed03f383a5c0fc6083d07b382064069a074301018154c11fa035f0288837dc0d96019b0383414460f120bcd01ea81fb40fce03c901678140404b601a1028581b040d86050d05a9827340b2a050f81ba81aa20a1b020901678053c03a6023f00a48252c02560b228285c2d8c002611368280c1e24059e090103638069c17c903d180f980044059e046500078108c10a2114f03f7823ec127a00b305e681e2403d603e9018e824fc01a209cd01058142c058203d1044182502063b08fb00598108c0fde084108008142410360821018e814020a1708fb03c480b3c01a209cd01058053c0582088304a08300418a2093a8284c23ec01660465021181fbc20020349040d82084073a0501845b843d404a2024f048e80f160852041280f9c0044059e046500078108c10a2083d08a781fbc09da05cf0307835f407d203e70301840140fc607df07f382bec079207e703f681fac203a030b046b81164211603a1026e810cc1fee0bcd03c4807cc1082084506a98053c0789) (ReplayFast.packedGroup 3 0xa1f01b901048037c0d560aa701ef8038c07a30753051280aba06ef03d503f581fb40fce03c9016681c8c179a03770313819140cc606bf036381b0c04b601b9010480f44065a075f03aa81df4166a0141000c828b414a1050d855381aa206ef03d503f681f9c079202cd039181f840fbe07e30065809740a1601b901bb81d7c0eaa077d03c081434176a0c47026482164089608290470827ec0c5e06df03358193413e60a21067d8322c14060cf904f5827c40e2609fd0506827fc14120295050f80acc144a0a1a8286c032c01ee018901608288c1a66017f00c28328c0566076903d8808240f760e0e81bbc06e404ba02cd05b1843d40582))
def a12 : List (Nat × Nat) := [(9,0x3f41f00f0064830015209903c81c40d205802800d4050019), (111,0x1fc0f8074034019c0c9060022010e08003f81e40ec06e02f01600a004802000dc06a02f), (171,0xfd07c03241800a904c82180f206902c014006a028), (249,0xfd07c03241800a904c81e40d206102c014006a028), (251,0x17e07f037c1ac0c906382b810e08003f81d80ac037), (256,0xfe06f83581920c706002b810e07f03c81c40b004101c00dc060019), (275,0xbf03f819c0ae04001fc0f2071030815c07c02e), (359,0xfd07883a01c20c9054826410e084030812006a028), (370,0x7e83c41d00e106482c014e09904382100e0018), (376,0x7e83c41d00e1064831c16009904382100e0018), (398,0xfe078039819c0b0057829811c07f038810407e02e), (406,0x2800fe078039819c0c005b02c014c08e04001fc0e204101c00d8060020), (421,0x1fc0ce06002000fe07903b01c40dc05e028013c08c04101f00e006e030), (434,0xa083380fe05e028013c08c02f), (443,0x3f81fa0f807a03c01d80e6070837c1b80d6064831c1800bc05b02d01600aa04e021c10807f03c81c40b00500220104070035012006002800c), (482,0x7e83d01c20d806a8348128054), (488,0x1fc08404001fc0ec06e02f011007c02400a003c018005), (494,0x67030010007f02f014009e04602080e005e020), (519,0x3580f206102c015c09e04601b80d4032005), (608,0x3841be0d6064831c1800ae04382000fe0560280104070020), (640,0x3f81ac0c9063830016c08703f81e40e206102b0104070030), (644,0x14e06702d815c07f02f014008c036), (645,0x7f03841be0c9063830010e07f03c81c40ac05002080e006e030), (646,0xfe078039819c0be05b02c014c08e03f81c406c02e), (647,0x3f81f00f007403981be0d0067032418e0c0058029811c088043821010007f03c81d80e205802b814009e048022010006e0350120050018005), (648,0x7f03c01d00e1064830015209904382100fe07903081600a004802080d4050019), (649,0x2ac0d603f81d80c205802b811806e019)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46d03f783d9c09de0c1905c2844340fbe07e3021182144107a011b034a81b041c6a074100abc2c8405ca02dd02d6830b2023704e30168802cc0196025d013880a0405120973005d8046c037a060b05f84046e221a04ef060c81a6c189a046d021182144107a07ef071f811540d3e107102178093c01f603ef056080bc200c7001100078108c10a2083d08a781fbc1bee06db00598018c0e1e04ed08418046c206e0157022b8116405b2042904a9810ac0e0206ef012782b9405120aa280abc1b6c0f0a0df7000081cbc09da00b303f081f7c0fc604230428820f40fde04370219811040e0e0157036580e74064202eb045d82d9c06fe1009022a83a1405b201bb0140809c414f205c9038080e4c05c208a880ddc1b6c05b206cb05e6802cc16a600e904e182774018206a5025781364099608db00b3c11ac19d5015783c2802cc16b601730132809d405b20aaf089d4046e229e0df70397813b408460851041e816b40b6a04570648838fc08aa0e870732810ec0e0e0701021781be4049e0ae50085802b602ce01208031c1b6c179a00b300088003c08460851041e8453c0fde02d10056840dc005606cb019083db415f6006308a18173c0a22011b0140809c4150e05c9058681c1a023705cf036d81e140df202d1005982d4c138609cd02ca81a940d72084503ff82b2200c706db041e8108c0d960afb03c281fbc1eda06f9019080b44179a00b30372819d40e4601bb008481c1c151e0437054681ae40e9e00d1010e8273417e200f500a780a0404a6025900328018c0286026f03ed80934160d0109836d81e140d9602eb019080e7405a20bcd012d82a1c050200eb04e68035c0d72039901c982a3c09c20a8a8015c1b6c05a207e103ef8195c0c6e0a2105bc81c64179a00b30372819d40fc6000f021182144107a114f0065813ec04ba1143013880a040596028b05da803ac1632097303ad81d7c0eaa078503be842ec15f6107f0686806cc167602b303ea80a440f7607bd007c81184005607070547810d415b9002b814580a1c04fe0df70211821440fde011b01ea81f2407da0b77050a8042400560a290004801d4023f0baf00544046e030a04350080c2af40df100f98211821440fde03e9074b80f54030a07068056c1b6c05a20bcd005980044001e04230428820f4229e00ad0365801ee09f6007b08a1402b61bee0733036d82f340846083d03f783db415f606f903c2802b410820845035c83afc0d4900ad841e8108c15f6057f036d81e141bee0001019080e740e66065703f081f8c0cea06e505bc81c641a020a1f031b81c8c0fbe07ef07b380d3c08c203e306ea815341a3e0c67035c827341b7e0bc4803dc453c1bee0733036d80b440fc207df032b818dc14420b79038c82f34016606e5033a81f8c001e083d03f78032c04ba0271014080b2c0506028505da803ac1632097303ad81df401760d0d0352800540242007b037c8042c0e0e0a8f021b82b640d71007b80d98200408760e8f015981bbc0f6e07bd009b4005601fa010105e240046001e04230428820f4229e07ef0232807cc02ae07df0008813bc10920e39022a810ac0a0601eb08868313408da0013883880fbc1c4e07e704a44004602ae01f300088003c08460851041e8453c0fde001306fb81b6c016602d108a180d9c023e011d008d8005410820845035c81a9401a200bb04b9806241b760001000482bec11ae0d93036580bbc0e0e025d05554005606ce01e1008d8047403ce011f0007820f410a2042300f980044002606db01688450c02ae07e103ef8195c0c6e0a2105bc81c64179a00b30372819d4229e0df703f1811940fde0f6703658032c04ba00ad01bb806e4074202c5040080f24165e04350218810f407de0743020681ae406920a6d03f48269c061608d7000a80e7c001208330803820c4077a0771003d803ac16320755085d83434142a00f9010b82db4057a1104807cc097414320b7705b9809241896006d01488054c149d007b812e8032c016600f901408288c0156007b064e40d2604ba00cb0168802cc0e460349016d4103604ba00cb0168802cc0e4607ef018f8264c0693034d0177800b402fe01890145828e405d309730041c020c193902c5836d81fbc1ece06cb006581f840fbe0657031b8288416f2071905e681b940cea0df7039181be4069209db035c82a3c063e07ff04c980ba405de0aef00bf80b141cb103a1808e802cc1bee0e89073040d26019607e3021182144107a07ef01e781f9c0fda07eb040c80d24069a101d046b81d0c073e002d022a80024146e0a390266828941a6604ed00c282dd4163202b303dd8343206ef0707056782a3c086e0435035c8276c0df100ad8365809740db600cb05e680b4401660df703f081f7c0fc60785087a802b4049e0707038082a3c1a16043508ab40d9e001e083d04288108c03e60011000981b6c05a2114300ab81f840fbe0657031b828840166114f06fb81c8c0fc6046503f780fa407ce0e9705e180f240fce07ed03f580f540e0e06f902528111c04b601b903658032c0952030b046b80e7c0012036704208276c0d710367836d8032c0df2070705bc81c64179a06e5033a837dc1032034d03a18219c005a0d1f0266823f4176a00eb058c81bbc0ebe075503be828b405c70d0d006fc04941579001380ab807cc0022046500078108c10a2083d08a781fbc059a01eb08b58450c07d203c903f58004c15f6101d018581154074204ed017181d9c1082084501b381b5c0da60331046381af403720209006f40d9e07aa03c9016680d9c0d8e06c303548096c0372020900688276206cf03d501e480b340196025d0285806e4063202c106a9825cc0eaa00bb047081a7206330af104758328a05c7000f0211807cc10a2083d08a78055c0fde046500f580fa40fd60013080e8115409da030b01cf80e8411ae0afb03f681f9c0792103701f380044059a114308b581f7c1032034d03a1820cc200e0ec901df80b8c081a0e9905b780d7c06ce031901bb8396c0dae06d301988143c1e49) (ReplayFast.packedGroup 2 0x6302778212408c6110d06268306408da01bb00f08055c02360e9102d6838fc0025015782778212408c60c1900dd8313408da110d03ef81f8c08460851041e81fbc1cb6069707678055c1c6901e18626811b409de0c19021182144107a07ef022b811640b5a042901788141a0377046302778108c10a207ef0167838fc0a05011b823182124189a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2ef0261822b400de00a88031c09fc0e460a6d03f680c7c01560ba50321818940cc206af0039801b400ea01f9051482242002707df00088003c08460851041e8453c0fde) (ReplayFast.packedGroup 0 0x1be00c6034d01af80dcc0632043d048f82b540766))))
def a13 : List (Nat × Nat) := [(8,0x7e83e01920c005482640f206902c014006a028), (9,0xfd07c03241800a904c821c0f207002c014006a028), (10,0x7e83c01c20ad038012408a005), (21,0xfd07c03c01920c0054826410e07f03c81c00d0058028012006e035), (49,0x2f20e806c03401980c905b02a414e08804382100ec07103681a80cc04201f00f407003701a80b8018008), (55,0x2fc17909b03f81fa0ee07403841be0d806803301920c005e02d81600ad05482701320920470234114088043821010007f03d81d80e206d03501980bc057021010407c03d01c00dc06a02e0140030010006), (61,0xfd07c03c01c20d806803241800a9050026410e08003f81e40e006802c014009204101c00dc06a030), (65,0x2f00f803f81e40b004101e80dc06a015), (86,0xaa81a00b00500248118088008), (111,0x14e06701fc0b6050027813408c00e), (124,0x15607803a01c20c904c821c0ec07002f01600a4048), (128,0x14e07803380fe070028012808c00e), (132,0xf807803981be0c906002a413208703f81e40e006802b80e006c019), (143,0x136070832416c09904a02200ec05701f00e006e032), (179,0x3f41e40ed073039015a0a2), (221,0x7e83c41c20cc06482a4132087042012006a028), (240,0x7e83c41d00e106f032416009904382100e0049), (369,0x37715f429c0ce05101fc0a004f026811808403a011007803800e), (372,0x2f014007c030010007f03c816008203e01c00dc06a015), (396,0xbf03f819c0ae04001fc0ec07102f015c082037)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b508a182d54019a0f4305fd8126403fd03b5835d821040d9a0373037d83d0c042203a180668245206e70841021e8126403fe02c581b98033415d102ab83f081f7c1ce20ad48131c003c107a085100088004c006e011308a78420c08460afb036680a8405020091016a82f34016600c7013182d4c228502a1816a802cc12660bfe8131c031c13ea0c73038c81f840fbe0659031c828840cee06e7016a82f340166072303f18108c10a2083d03f780a040516028f05da803ac12e60b1901188366c0eb6077d005d83434190206fb035380f24086a043f048f8236c1d1e03ed038480bbc0de2107101df80994030607b5062a4044e001e0851021181fbc006e1037000980b54179a00b300088044c0f0a10ed02288333402a60255013882a1c04be04fd058680e7405d60f6d01c981bd401ae08c905614095605aa0451066682f340fde02810147803ac15860231006b82374041a01ff035483db40d6101ff842080dc202a70bcd03c2843b405aa0451066681fbc02a6027105438097c09fa039d017583db4072a0393006b81394106e084b007580ed4047e0a8f056181bd202a702d5022883334179a07ef014080a3c01d60ac301188035c055608dd015080a14073a02eb01cc82a34151603928089c003c10a2042303f7800dc206e0013016a82f3401660011041e82bec0122011300a982c6c04e20285035480a04051e1143042081ffc01120ac3011881e24065a01fd810682c0a02a7083d021182bec05aa085103f78096c04be04fd036382a24175203cf017680b141d9901138007820f410a20423001b8024415f60013016a82f340166001108a781fbc220600cb012e843dc2286107f058d809c40eb6075f014080a3c12e60ac304d7808c4130600bb046e80834040a007503498236c00d9007584208244c15dd006d846e809fc01220afb039181fbc0d5a0625034981ac41d1e03c9048f81abc07da02ef00fc841c4015203bf0039801b400ea0a2905ee402460fde10550487400de002602d5039181f840fbe07e300088003c08460851041e8453c0fde00370748816b40afe006f00488054c02260ccd00fe829e4040e039d017580c4c20120455027681aec132603e10396407f60b6a05ad039b81e1405aa0bcd005981c8c10a20281013a80a0c051e00eb04e1803a4197e001f06da826bc0462098302c981dd4017202ef053581f1c01ca00e700ff8005c02f60255009081f1403fa0a5f007d8098a02270e9100a9816cc0122000f041e82144084602d502d68450c0afe00b308a781fbc0aee0113053c8081c073a0321017580e540626039308048164c106e084b022a813b4076902078366845140d8901138428816b400de057f039b81e14179a0281013a80a3c01d6001f06cd8164c05de011280a9c0244229e000f042883a440b5a006f041e8108c05aa114302d5815fc0e6e078505e6802cc0e4602710140809d40506028b0147836b401d600e9065f8007c1b6a09af01188260c0b260775005e802e405de011301078081c01ca00e7052c8005c0b52010b00c28048402a2015303e28297c04c7066d08a2819da022704230428820f40fde009b01ce80c841eda031301c981bec201204d3022a4026e0d9a043b036140246229e000f042883a440b5a006f041e8108c05aa114302da815fc0e6e078500598161c02e603a10138809bc1ade0263012680ecc01220377054784224228a07088048c1cdc0f0a0bcd03918031c01d600ef007b8048c047e0db3065f8007c1b6a09af04c18366c01360a6b04808298c11220113009081cac01fa0091005d837220767066f021b819da0743078505e680a04051e00eb01188164c018e05af01bb80e7e1082090681bbc1aec06cf0437035a401be0002000306fc845141a7d0037800980b54179a00b300088003c08460851041e800dc2286078902d6813ec08a20afb0666813f40d520b3d042081ffc0502028f05a9808c401ae060b01b8400de002602d505e6802cc0022000f0211820f400de0afb001b81e2409f60451014280b2604b604fc8037c0b54179a072303f781e140b6e10ed02288333400de046106ea80b2404b6025f027e80e7405d6097501ca8264c07260439006b80d3e109603b48164c333405aa0bcd039181fbc04e20285014780bac1eda0ac304c981ac200df02d503c281144179a10ed03f7801bc04b604fd01ce81e0a00df02d505e681f840fbe07e303f782c6c04e20285014780e741eda0ac3039681ac2006f0013016a82f340166072300088003c08460851041e8453c0fde0afb00378118420aa03e306ea800dc0cc606bf01428096c04a602590363813f4159e0a8f0548810dc086a00d1010582a2416ae06c3011dc0b24051e023b06ee80ac404de0c9b04bd8093414b90285816a80a12006f02d5005981c8c0196025d087b82c6c04e2075b03af80a0404fe02830147825cc1b6a0ac304d7808c4130600bb046e8081405b602ef066982cfc0152003703b5801cc00da0075052e81f1403f20a2907168294c164a06228037c003c107a0423057d8004c05aa0bcd00598004400de03490142c2c6c050a0841035440d26107a0423057d80b5410a207ef012d8097c0d8e04fd05d480f3c05da0a8901f780b160832028f020480af614f206c48142c0b5416360271035483334051e07ff0561808c40d86020d021d810f4042f037301b88035c15d1006f800980b54179a00b300088003c107a114f03f78032c04ba10f7058d809c40eb6075f014080a3c12e60ac304d7808c4130600bb01068081400de01f38407821142281006f846e8032c016602d50140825cc017607e103ef8108c10a2083d03f78206400de04ed021d8110416a2069d083e81ac200df07ef0428820f411ba08190065802cc05aa028104b9802ec05060db5012e81c8c08460157047e801bc00c6050b01a682e9406be0e0500f3c0dcc0d690157846e81a740d26043d008dc0c7c15dd006f81658032c037202b303f782144107a08190140825cc0182027f039181f840fbe0423047e82be400dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x13000880b54051e09af05358098c0f0a00b305e680a0401d200c10075803340462003700898031c13aa000f04288108c0fde1037041e8453c076a04ed021b8398c1b621039021f8236c117e04e90267809a4088f0877025d410fe108a07e503f6823f4081b03e901f680f8e08c2107081dac32040d76031f01da4031e179a00b3016a827540f0a000f021182144107a07ef0063803ac047e028106cd809c41266026901f18450c015e058d0844840e40e1103e380078108c0fde03e307b681bec086e06f481f1c0b54016603e1021b840e4211103e187248371204c70113001b8004c05aa0bcd00088003c08460851041e8453c21060afb004881b340542028f01188098c190206bb0547821040e12) (ReplayFast.packedGroup 0 0x8d7072f0276837e208cb))))
def a14 : List (Nat × Nat) := [(27,0x3f41f00f0064830015209904381e40b0050024810406a028), (54,0xbc83901b00d006482b81520a004c821c10807603881b40d4066027012007c03d01c00dc06a02e0160060018008), (55,0x3f41c20d004c821c10807e03000d4032015), (58,0x7f03b81be0c005b02bc1520a604701fc06e02e), (72,0x1b00d006482a414e0a004c821c090018), (77,0x1c20df05b01f809c036), (99,0x7e83e01e00c906002a413208703f01e40e206802c014009004101b80d405e019), (137,0x3f41f00f0064830015209904381fc0f2058028010406a028), (141,0xfe077030016c0b005782a413c08e04381fc06e02e), (169,0x3e01e00e6070837c1920c0054826410e07f03c81c40d00580280104070019), (171,0x3f81dc0e106f830016c0b005602a410e07f02700dc05c02c), (243,0x7703581600aa05302380ac02e), (249,0x6482c41520a0044013805c02c), (254,0x1bc0d0067832411c08703f81c40de04e), (255,0x3b817c0af054829811c02e), (259,0xfd070834016c09903f01800a8036), (267,0x7f03b81800b605802bc14c09e04701fc08202e), (285,0xb883f81f00f0057021010007f03c81c80e206e03401980bc058028013c08403e01c00d806a02f0140088042006), (298,0xbc83c01920c0054826410e07f03c81c40d005002080e006c020), (305,0x3f41f00f0064830015209904381e40b005002080d4050018), (322,0x3e01e00e106f830016c0a904381fc0f207603881a00b005002080e006c030), (336,0x5e01fc0f806803241520a004c821c0fc07903881a00b004802080dc06a018), (341,0x3f81c20df06782b415209c04381f80de02e), (350,0x5e01f00d405b02000f206802c010406c035), (354,0xfe077030017e0b605802bc14c09e047010406e02e), (356,0x1920b6054826410e07f03c81dc06c02e), (420,0x3e01e00e8070832415209904381fc0f207703881a00b005002080d806a018), (423,0x3f81800bf05982b813c03e), (435,0x1fe0e106f82b80ac02e), (441,0x1fc0e106f833c1800b605782a414c08e037810406e02e), (443,0x1c20df05701f80ac02e), (463,0x1dc0be05782a410e02e), (464,0xfe077037c1800bf05b02c015e0a6047010406e02e), (473,0xe106f81f80ac023), (474,0x7f03841be0c005b02a410e07e03881bc08202e), (496,0x17807f03e01c20df05b02000fc079034016009c041), (497,0x3a41a80cc0648314152084), (518,0x1b00d406803301920c60548220108048), (543,0x6c03501a00c905682a414e0a0044021c108048), (547,0x3e01ee0f5073035816c076), (562,0x2f20fd07c03c01be0c906002d815209904381e40b005002080dc06a028), (565,0x4041fa0e104201f8032009)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82706fd82d9c073a08b700878450c08b204290215824741236024f05518000c04ea0289077f843fc1439010f83c2802cc192a0443021d810dc1276094104998099404ea028b0573832c41439010d88a78003c00260037047d802cc002204230428820f40fde00b1049f821041ba200db045b80e74180a0ab906744036e11f607a1016a820f4220610f708a181e1418860d7e8058c23ec05aa00b3005182c6c08a208b7012d81e14153900378428820f40fde093d02778212408c608af088682e14189a0c1906e8823e408da091b0674838d40e82081b040e8208c14da086f05b380b74073a09988009c003c08460851041e8453c0fde0013001b813bc08c600b1006d838e408aa042b080e81fa40fd60897007ec1e3c07dd00db823181834059d00b182778108c10a2083d02e3816c408aa042b00dd400de002607e103ef81f8c0022000f021182144107a114f03f7800dc1cb600b1036e8420c016e072f00008036c0d5608c7054780c7c0ffe0bb7036b82064021a00fd035e83c94073a02eb045d82ec408c20b6701bf80d7c1a3d010d83a1813b405a608c3022b810b408560b270085c0d4c05b900fd818f813b40fc207df055a805cc051e076303c38398c22860455025d80eac164d00db88a78396c0002072f005b8003c09da04230428820f40fde00db049b81af4073a02eb07b6822ec16ce06d301bf8083c0e9a100904618116408aa0d9b021b81e1c046a028f012181b5c003e00e384c8809c201b704ed08a78396c08460851041e8036c05a608c3085f838fc085e042b036b81b540da2026501278307c155d00db88a78396c0002072f005b813b408460851041e8036c2286045903c3810a4085e101100b981b540e5606d7062f8093c096a0926806dc10ec086e06d3036b8366c051e0ab48058c453c006e0e5b000981f8c0022000f021182144107a07ef01668034c0d5608c7054781ffc0dae0819012d81d0c016206bd079280e7405d60f6d057d82ec408c20313053e81b4c016e072f000080e0c189e0d1f01ea80824036a027105148240c050e028f036884464029100b1801b8453c001e001100098034c0d560a8f036b8096c0ffe02cd021182144107a00b1013880a34051e00db027680384228601b9022c806840ec6042f00e340386063e04e30272812ea01b70013016680044006e114f00078034c0d560a8f036b8096c01620271014780a340ffe031f072d8108c10a2083d03f78044c228601a100dc81d8c0f3601c7034b8236c120606d100c88064c032e06d5006d816341b3d00db835581ffc059a0a8f036b8096c016202710147806e40eae0287018f8231c0fc207df0324818ac14420667036781f8c0fde00fd081b8042c04120bf106558038401c600db00fc807d402560d0d025d80dd402960719043a8043c142d010b836a80b340dae025b0058809c40516027f03ff819240c5606cf039181f8c0fde06d301e48247c07ee049301778083419d60c6500c182fc40f86040500708308201fb02cd036b8096c016202710147806e40ec2028b0141809fc059606670324818ac0d9e072303f7803f4024203d500858043405b606d3017780fdc18ca0183010682fc4195602b70070807e403ea01fd83ee825da037302cd0561808c403fa06d28089c1aac151e06d7012d81fbc10a2083d046381ffc1032031f03f081f7c037201130104808340da60f6d003a4044e059a027101478231c0d56023105f881e6c01c6069701ba82be406be035301a682b54159206d28069c0b340846083d054480a3c01460937035e80e7405d60afb005b82c6c150e025f011281b5c18be039501c982a3c08720af28051c0b340162112e801bc004c0022000f021182144107a114f03f7802cc179a02d5001b840dc0226026303c282754014604c308a18160401a603b7013882e7c14f205c90109833340fc207df03f18108c107a07ef036681aec0e06039d017581cb414fa0429018980e54072603db0170815ec075a03a9020a820c40806037881dbc33340f0a0bcd03f780a04051e00eb04e1808c4095e059502e2813b4097604e703498236c117d00d38007820f410a20423016a8450c0b020bcd0059827540f0a114f03f78034c14f203b70109c13b420720459036284024073a02eb05b34034e179a07e103ef8108c10a2083d014080a3c01d6023106cd8034c019e0213024c8134e0fde06cd07b681bea098700a305e6802cc002602d500088098c13aa07850089800dc001e042303f78130c04e20b9f053c8133c199a04d3021b840e4211206b301ce80bac108207ff05ae826fa09a70ccd03f081f7c0fc6042303f781b340d76070301ce80bac1eda0a8f0396829f4085206fb03848239c07b601b701c98306c082904cf816a829e40166027105e6827540f0a000f02118453c0fde03b7021b810ec207210890379813361b6e092881dbc1e14179a07ef06fc81b340e06072f07b681bec0e9a0d91075e81cfc0d4e06f101db82c92098700a305e6802cc002602d500088098c13aa07850089800dc001e042308a781fbc0502028f00758270c01d209af0060829ac08ca0ccd0257813b420720e630866812ec0d520693035980e7405d6039904ee82d0411b6024f026c8374a097707ff00ff412be199a023103f781b34190206bb06b183db410820f4305fd41196135e0a6b0211820f40fde0d9b00698026c073a0321017583db40732031301c981bec06fe1009026c8033609a604ca8051c2f3401660013016a8004404c609d503c28044c006e000f021182144107a07ef00638028c228600c90138829e4126602690057811920193078503f081f7c107a02810147803ac046200cd00648171408d604998276836a208d70c81049581aea014700110009800dc02260263006382f34016602d504ea81e14001e042303f78028c14f2093301bb82a3c08cb0709081c81bf20147026303c28044c002602d505e6802cc001e04230428820f4229e07ef0140809d401d6046501ce8163405d6057d005180c4c00de1009000f811ac08a9) (ReplayFast.packedGroup 2 0x9040c81d0c14560a290511802ac18d20c0a8008c003c0846085108a781fbc00220013047d802cc006e010d0424822bc1ba20ce907198206c103a05c702d882d9c0816039d006d822da021b114f0009823ec001e0037016a802cc1fb20fc9064a8004408460851041e81fbc021a0a7102768420c0f0a102d031e8206c1056081d0411820b40c3e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9da8009c07c410a201ef074b81c1c0fde042301f480f240df201b5012d80f540fd607e706fb82f0c007a06db016881cc4004600b5041e8032c09520afb05628235c0682) (ReplayFast.packedGroup 0 0x3d840c80d440e860bab051180d7c01d600d701ba400de01a2))))
def a15 : List (Nat × Nat) := [(8,0x3f41f00c906002a413207902c014006a028), (9,0xf807803841920c0054826410e08403f81e40e006902c00dc06a029), (27,0x3f819c08003f81d80bc050027811808202f), (30,0x3a01a00c506002e01680b005782a414c0a2050023811008404001fc08804101c00c005c0240100050010005), (81,0x3e01e007f03c81c40d005802800dc06a02f), (88,0xf807803241800a9050026410c08403f81e40e206802c014006a02f), (100,0x5e41fa0f007083781b00d006002a413208704001f80e2068030814008203801b80c005c019), (102,0xff07e83e81ee0ec06f837017807c), (105,0x1f00f007083241800a904c821c10807f03c81c40d0058028010006a02f), (109,0x1fa0f807083601a00c004c822811008604201fc0f20710340160070037), (112,0x3fc1be0af054821c0fe02e), (113,0x5e029c0f806702000f206e03401600ae05002780e002e00e), (126,0x1d00d806a03401980c90630294110084), (133,0xcc05d82bc15609c046822810800c), (135,0x2c903fc1f00e106f822810c08404001e40d005802080dc06a019), (137,0xfe07c03c01c20df064830015209904381fc0f207103401600a004001c00dc05c028), (220,0x5c01e00de068032418008e04381fc0f20710340140080030), (254,0x7b03501980c805a029810807402200f007002400a), (562,0x2e00fd07803841be0c905e02a413208704202000fc07c03881a00a004101f80d806a02f), (565,0xfe07702f815208703f01c40de02e), (599,0x17007f03c01920a904c821c10007e03881a00a004101f80d806002e), (605,0x3b817c0af054829810e02e), (614,0x1fe0f006002dc15209904382000ee071034014009e04101c00c005e020), (615,0x2f00fd07c03c01be0c906002a413208703f01e40e206802c014009004101b00d405e019), (617,0x7f032415209904381f809c036)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x114f06fb81cc4004600b5036d8108c10a20bd103f780b44005e0e4f0785803c404ee014d0127809c40e02025b012f809740e0e06cb05d480f3c161e02ed005781064001206b90568810d4081209cd037c80fb40eb60ad7008c828c2005f06db01688003c0d1e114f06fb81cc4004600b50372819d40cae04230428820f417a2072303f7807a403c601ef00f880fa41d2e0bc301e481f9c0fda07eb01ea81c1c0df20ac5046b8096c036a02e7000480e8c005e0037035c8018c01b60819041f81a940176073d0898800ac14720a3501248035402fe0d9704784036e1bee0009037c81a3c0e620023005a81b940cea07430419828b414620a2905708011c18960ec9001a81bbc14ba00d3810a82e6200c706db06fb8032c070a002b000881a92005f068f005a81b6c17a20fe3083b400460df201b5001b81ae4107e00108015c02ec1b7609728008c37dc10320adb03a1828941cb1000f88a781fbc001e08510008800ac005e04ef04248374400c605f102b6817ac2101006383f7821241ba204630277823ec0f3a04230428820f4221a0c4d060c823e408e6091b03a08391c01e6006306748208c1afa02dd039a81e14016308190036c1d3c1489006384248108c10a2083d03f78310c11360457016c830d2005f114f001583f6411f60fc900088003c08460851041e81fbc127a01ed016a8018c0ad6078508a18310c005e0a7104f1840b40882081b0415820741046061f06fd82d9c021e0e2e8017c453c005608fb003181e140022093d00f681e74016a000f03f7800bc21ee081b040e822dc073a0b668031c00ac001e0423041e8453c0fde0d7d00178420c14e1002f88a7800ac11f6093d016a8004403da00b500078108c10a2083d03f7802c4127e084106e8833a401b60be7033282544073a028f060682d7a00570011000782144229e002b0017813bc0be2056d02f5841e2005f001100078108c10a2083d08a7800bc0ad600630037801b41cb606dd0011813b408aa0e3f0217810ac0daa00a9801e81b4200db114f000782144005e001102b58018c00de055d02b881594005601ed005a8108c107a07ef03c280b5400da00a90276840e41922045508048034c021604f708434042e199a0785039a81e7c0fde0281013a80a3c01d6001f07318158405de04bb05b380e740d5100d380368003c107a0851021180044005e056b001580b54228607850031815c40aca079f00f6802d4229e04cf014080a3c01d600e90060811920153006d001780044001e083d04288108c0ad6002b016a8450c0ad2078508a78018c00de055d039a81e7c03da00b503f7837e40d9a04d3001180e74064202eb07b682d9c201200a9035d82a3c108207ff040c81d0c1066100702b38031c173e027102b780e4c0ac2083700758112c1446085502b181052018f02810147812bc01d500a980368003c107a0851021180044005e056b001580b542286006302b2807b41b36028f0267401b6001e083d04288108c0022002f02b5800ac05aa114303c28453c00c6006f02b281cd403da07e103ef802d40fde00c700b980ddc151e0841018f81ffc0e120819027681104176e0743022a82d44085a042b00854018e001e0851021181fbc0022002f02b2840dc0ad6002b00f6802d4107a114f0166815cc228601530069800ee118e0cfc8017c00440056079f00f6802d4001e04230428820f4229e0afb001d8420c1d2206dd06fc81b3405aa02a10011809dc051e0fb90118800bc0d7603b505478450c0e120b5502f78177c08d5003b8007820f408460afb0008800ac0f3e01ed005a82144229e02cd001d81af401a6025d03558231c16be031f03ff80a3c1666023100dc81b4c041a00e1021e82bba0077002b01668003c107a0423057d800440f3e01ed005a821440076006305af80a1404aa078908a14018e107a0423057d807b40fde025b01a481b1c068a0a90801dc00ac059a001100f6802d4001e04230428820f4229e1103012e8450c16be028f04d7829ac007605ed083f400ee0fde083d00f68028c0f3e00b5012e82d7c051e0b33006580b3405020973005d807cc04620205010682374130609af087b81d7c0eb60423057d8214400760091003a81ac400da03c9023080fa20077079f00f6802d421ee075f012e82d7c05060db5016680a3c0462020501068028c166608dd006580a0412e600bb04c1826bc0f02077d03ad820f408460afb042881fbc02ae0903001d8142c00c6033b01a2801d4152206b48031c0a0c1b6a072303f78018c174a0075070281ad20077083d03f781e7c051e0b33046e82144019600b5016680a0412e600bb00ab8240c15f200c1016582b4404ba01ed03f081f7c00760461019d80cf41baa007501b680c6408620ad501fd80d5c0bc60cf0801dc33d40e2e09ed0065802d4059a028104b9809fc05960ad1012e81c8c0fc207df03f18108c10a207ef0031801d40c86062503308284406320a0f01e4810f4123e094505d280bbc143e0b3f00548286c00760bbc8015c1f7c0022000f021182144107a114f03f7800ac09de0849023184434189a0c190236804340fce02f1040c815ac0e860c2d016e4043608c60423042881fbc190e03ef02f3838e420e1007b823182124189a046d0277830640846085103f7807bc228e0c87083880bc40ad60e388015c0044001e04230428820f4229e0df70011800ac0e1e04ed0841815ac00de0065822a838fc085e042b038081bbc007b024f0749400ae0022114f06fb81cc40db60bcd005a8003c08460851041e81fbc05a2003d001581b2c06420f6d057d81be40ad6056503c28450c206e0109038382a3c1d2e0a8d035c80cf40686074f040280344139a021d075e803d40d4a006502ac822220057114f000780044007a06db016882f34016a04230428820f400f6002a801ec1b6c05a20df703988008c179a07e3005a8108c10a2083d03f7807bc03e203e901f383a5c178603c903f381fb407aa0707037c8096c036a0013036580e7415f6055d02b981e1400020037035c821040079) (ReplayFast.packedGroup 2 0x8d7012d806d405ce000900868060c09da10770845811640c360433026e830e41fba04cb0139829ac051e0b2280c1c1a1c006e010b033e8052e01ae012b841f82a9a021b00b30166819ec0176002708988093c196a01fb0584808e41645010b81048238401b702af03aa830ca00c700cb010480b340695002f88a7800bc2106070e8017c003c0d1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xab0185801e40745010d80078453c1c3e00b3001780b3408460851041e82f440fc207df03f783c041b1e03e9074b80f2407a607e703f681fac07aa068b034380c2c203a) (ReplayFast.packedGroup 0 0x798106802ec0d0e067b01e4810f4107e0c670577829bc0fd2))))
def a16 : List (Nat × Nat) := [(7,0x1fa0f8064830015209903c81600a0035), (8,0x7f03c01a00ce05f02b414c0a0047022010808003f81d80e0057028011808804101b8090028008), (21,0x60021010004402080f80700350168050010005), (23,0x1fa0f807803841920c004c821c0f207002c014006a018), (29,0x1fc0f807802a40d0060028012008002e), (30,0x6a02100f205c02c015409a0350148090028005), (49,0x3f819c0c003f81e40ec07102f014009e04602080e006e030), (50,0x2000fd07803841b00d0050026410807903801800b00350148090028005), (54,0x4b411e0500180080018008), (60,0xad013607f03e01c20df06c03241800af054028013208e045022010e08403f81d80e206f027010407c03d01c00dc06a02e0140060014006), (61,0x7e83c41c20c9054826410e08403c81c00d2029), (84,0x1a80cc06002100f205c02c01540800350148090028005), (88,0x4b41a00b005002301100500180080018008), (99,0x5e41fc0f0064830015209904382000fc071034014008203801b00c005c020), (105,0xa703380fe06b02f013c09a046), (109,0x7f030010007f03b01b80bc04101f00e006000f), (133,0x3f819c0c004001fc0ec07102f014009e04602080f8070030), (134,0xfd07c03c01c20c9060026410e07f03c81a40b005002080d4050018), (149,0x7f03c01cc0ce05f02bc15a0a604701fc0e202e), (165,0xfe078039819c0af056829811c07f038810407e02e), (193,0x7f03c01cc0ce06002b41500a604702000fe07603881780a004602080e0060028)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x67b006a802f40cfa07b9041f8330415f20a06810ac00bc016e000f05e881c8c0fc207df03f18453c0fde068f06fb81b6c16f20637032b819d40dca0735001180b440f0a0719051083404143e031300f48078c03de01f1018581c2c1f3e109900bb8011c189606cb019580bac123e06f9060a8069c03a601d90894803ac01d209cd006a802f40d72003506868319c14ba012701ea8085402910313836d81e1405a2068f005b8393c01e2027704e682a8414f606b9038382c3c0d95030b821182144107a002f036d81e1405a2114f06fb80004001e068f001181cd40dca0675005b82f440e4607ef00f48078c03de01f105e180fa41d2e03e701e480f4c0fce07ed01ea81c1c0df2025b00da8117405b60c4b06058093c1fca0701001b83b240dde073f0516828c4144600470894803a4006a00bd052e808541ead02db836d837dc05020a2904e1827340e8606a5035c800e6107e08188017c003c17a207e103ef81f8c229e002f001c8420c0dba06910386827d41bf206390373819640cee070f045c807b418e60a2106c4808160e320f9e801cc00e4059a0205072d81a0400460731005a807b400860277011b809c416660a89012d809740da606ab011c80c9c0d790205801c81f8c0166025900f6809a405b602050159838640dee0e7d0173c08dc166502db83f1800e404b2027f0134807b40166084d01e4808e4055202b3070c81b241cfa0327011b80b3e13ca06b68159c0b340f1204f505a9843c4171502a98400807b4059a07e305af82c6c04ee028f00fa8228c04620b29070c808340ebe02a185c38237a04ff01ed005980b3404b60b5f013b8228c1c320789047a409a603da00b30881809741c320b5f013b839f204b300b3016681fbc1c3e068d03c48096421ee0451047a8372c0cfd0259834681e24016602cd03f783c041b1e01e500ef808ec0cfe0241034383054034e01d301468076422520b5304e68270c01d20c4b006b819f40cf600bd058781a2c1f46111f0127832d20483068d03f783c241802023f834482fe40d15023b834681e24016602cd05b18436c03a6024f060a808460d120f090343400e60e4607e103ef81f8c0fde070b0347837dc0db60b79031b8195c0cea06e503c480b64016a0023039881c6414420f9f084c8340411460c7d002382e54143e01f100bb81b2c05d6032b048f81be4182a01a700e982d4c139a00d5035c800d4161e0c67001c81c1c07aa0c930039c096c1351002f800782f440e4607e103ef81f8c229e07ef041e821440846002f00398420c1d2206dd0348827d41bf206390373819640cee00b3016a807b418e600230398836241db20e8d038c809dc046e024901288093c049a0d010138808c4045e098303818287c0f8e0c810530801e40d9a02eb044c83e9c001206fb06cd808440d76032705878319c0e1203d500a1c050c1ac60371041f8065e0d4e0d95039e83c140de1014385358053401e200b305a9803ac12e6114303ad81d54017601b7051883724022b012900a3401e60846085103f78099404d2070905d480f3c05da0f068039c00bc001e0bd108a780b3400e60e5b03408008c0e6200b500f68010c04ee0237013882bdc078d007380178003c17a2114f0059801e403da011508818065c00e5011580f6802cc059a04230428820f40e4607ef011d8081404b6025f012c809fc052202eb044c8050c04820b330104808fc051e0243011b809bc153202a1008a81d4c0ebe0e830075802040546004500a0800d4022f07ad008b82bfa022b0237054c8090c047e072305948010c1cd20035004081d54022e09730151805040f5a03d5008a40a8601a2045104b981d7c13a102418175807b4059a07ef037a82404161e041907668098c0812028f011b826241df10143812c8096c03da00b3016681c8c1c9602a1059980824047e028f0121808dc0482026f045182a64165209bd06da839a40102075504b9803440546014100a180f540e720993072240a8603da00b3016681bd4161e02630358808fc051e02370068809bc1cae09bc8148c20f40fde06c705d48309c1521027f80f6802cc059a0423041e81fbc0fd2030b046b80b9c0746032b01938098c047e028f011b809bc16520045004083a0a04c701ed05998094e13ca06b08102c07b4016602cd039181fbc16be0b1b0140809dc051e08a3054c808c416660205036181ac40dbe062f032680bac064e0b0f052882a5c132606f505948011407aa075f0741803ac010200d501548324c2295023b80f6802cc0846085103f780f2403f6025b011c8084c1c960fa501f4408e61002072303f78247c15620225817581b1a0427080100f6802cc059a0423041e81fbc0fd2030b046b80b9c0746032b019382ca4046e0231059982794041a020b855b81ad203f703c90400807b4059a0423042881c8c0fde0b5f058d809dc0506028b01478228c15320231059980834040a0ab701fb82b4403f203e901f68218c08ce0869048f8331c05d602ef05b58189c0c8a0ab300bf407e60e4607ef0725836d4165201f5048f800d405d60a9280fac0ca4065606a88039c07b4016602cd021182144107a000f05e881c8c229e07ef08818032c04ba10f708a182d7c0ebe077d03c082b44050202cb013b809fc051e08d10894825cc056608a305948010c1532098305998081416720025003980434123e01bb836f819340c5e0de50148825f2021b02eb0589401e60166002f01668003c229e010d003c8065c0c1e100d08124065e09da00b3001780b3408460851041e8003c17a2114f03f7841dc08aa05f70811401e6021a000f0341819740166002f016682f440e46114f03f7801e40cfe02eb00558096c04be0253012c81a2c161e00af021a819f415a20687010582a2401a2023b0228402ae059a0723058d809c40cfa028f019382b0c1241007980868003c0c7e07e103f18377c143e06210059800bc059a04230428820f417a2072303ef8453c0fde1103006580974014611430138819f415a20281013f80a3c0ffe08d104b982b0c00f1) (ReplayFast.packedGroup 3 0xcf60d8e06b5017582c52067702810147843bc01d5032983f782d7c03f6028f059980c8604c606c3058781bd2063f073500f680b34016e0723012d82a8403f60275013b80a3c1b5a0cbf045182a6416520231059981f2c03ea06df054b40966005e0785010a80b34016e000f05e881fbc04b210f70228819fc0cfa02eb005582c3c0627025b034540966229e000f05e88085404b20423042881f840fbe0621031f828841c3e002f03c280b34016e07e303f783c041b1e0e9701f481a2c079203d303f381fb407aa025b034380824036a030b01398093c0d120cb507f88060c0b9e106e8185c1a2c0d0e01b5032e80a04050e028b08948270c01d600e904e680524030a))
def a17 : List (Nat × Nat) := [(23,0x7e83e01e00c9060026410e07902c014006a018), (28,0x34015e0ad0500238118088), (57,0xe006b02000fe07903081780b00570280118040016), (60,0x7f03841aa0c904c821c0fc07903b812006e018), (85,0x1f00f006482dc150096044021c0fe07903b01c40d005802800e0060028), (134,0x13604c825c10e07601f00e006e032), (138,0x29c0ce03681780a004f026811808a00e), (139,0x49c19208702b012008e027), (161,0x14409483f81fa0f807a03c01dc0e106c03541a00ce064830015e0a8053028013208e04202000fc07c03c81c80e206d03501a00cc06402b81500a004f024011808203801a80c005c0290120050010005), (203,0x28812907f03f41e80f006a83241580a804c821010007e03881a00c805402801200700350148090010005), (221,0xce03f81ec0d4066032013807402200f007000c004), (250,0xa704380d805c027), (252,0xa404a019e0c9054026410e08403401980b005002480d806a03001700a4044004), (253,0x7c03c01c20cf06482a013208704201fc0f207603881600a003801b00d4060029), (258,0x38115f42520e0060028810007903081600a004202080d4060022), (261,0xee070833c1920ae047015809c02e), (264,0xe806482a011008702a0138090028), (265,0xf8078038419e0c906002a014e09904381fc0f207102b014008203501800a4030008), (266,0xfd07c03c01920c004c821c0fe07903801600a0035), (274,0x1ac09904b821c0ac036), (284,0x67832414c099043815806c018), (285,0x1f00e807003241800a8044021c0fe079038816009004101b80d4060028), (287,0x3e01c00d606a02a010007f03c81840b005001c00d4050020), (288,0x1f00e8070033c1920a804c821c10007f03c81600a004801c00d4050020), (297,0x2e00f006702b80fe071034014009c041), (300,0x1fa0f8078032418009904381fc0f2058028010406a028), (305,0x5c01e00ce05701fc0f20710280104060029), (308,0x1f00e006002a014408403f81e40e205802080dc06a029), (319,0x3e01c00a805102100fe07903881600ae05002080d4060029), (328,0x7c03841920c005b02a013208702b00e006c018), (336,0xf807703801a00cf063023810007f03c81d80d006102c0140070020), (340,0xf807803801a00cf06302a014e08704201fc0f207603881600a003801b00d4060029), (345,0x3e01e00e006001fc0f207703881a00c20580280104070030), (359,0x2e00f007002b80fe07103401800a0041), (365,0x2f20f0068030014008e044021010007f03801100700350120080028008), (371,0x9483c00fe079038813c060029), (389,0x2be85e41c20d606803381800a8051023811008003f81d80dc058028011808203801a80c0050020), (393,0x1ac0a803f81e40ee028), (399,0xf807803841920a804c821c10807f03c81c40b005702800d806a03001700a4040019), (400,0xb803c019c0c9044021c0fe07903881580a004e02080d8060029), (404,0xf807803841920a804c821c10807f03c81d80e205802b014008203801b00d4060029), (413,0x179078030010007f03b81c40d005002080e0060020), (414,0xd6064831813208702b00d805c006)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72100118000416220ed900b9803c400960277011b80924049a00eb00748007c04e2023104d78260c017a00b900068098402ea01710535825dc14be09b306e481dcc0e7e0a3104a1804a4025a00610526803940b2e02988046c108c10a2083d03f7813b408760457022c816b400d704290215841ca005b002f03c28019405aa020d005b8003c17a2114f03f78387c0d22072f004681a3402da068b020f80f3c05da002d08b680704219e0231008281a1c1b36067d0587819fc028a006b02248382c027a013b07d78075605060a3f00c9c1ca40241010585e880b540d220e6301e781a34109a080102228399c027e0145033f400b6001e016d03458107c05da03cf010681a44126a008d0346800bc229e0e1f000081cbc0f0a0065016a802dc17a207df03f181fbc1e020d8f087e830041d2e0687040582044102e084f08b281a1414de073f07f8804142062002d00ea832341f660d6500c9802bc0d120c6f025680ffc077a032f06758340c117e04910119c0d54062901d5870f800040e5e0785005b8074c03920a410517803ac01d2001f03a6802040cfa02730193802840cfd002d814080a34051e0a3f05148270c01d201c3009e800b401820de30119405b6001e008d0346800bc229e0e1f000081cbc041a069103c28019405aa00b705e8805b413aa018100b98270c219e067f033d807540d0e0b6900cf8083c048e067d011881ffc064e01db841f83d0a03ab00b7016a81e14229e0e1f000081cbc02e6067f017581a340c420683032e818fc0e4607ef0426820040792016f0138829e404de0b31013081a24049a042107d3807540386096700ba804fc046a001e80eac1cbc0f0a01c900ea8091c003e09af04c1805ec14d60dc906078048202df084d014680a3c1a41016d8007802340d1a002f08a78387c0002072f010681a440f0a0065016a802dc17a207ef07808363c03ca01df00af81a1c16d2019f00e980724051a01d904e1803ac01d210cf000f82d6c1662067b005f802f40172000d033f805b40e7e0fa3068c82c3c0cf9016d833d81a340d0e0b69014682cc403b201db0310818fc0d0a0cb3065a811dc049e0f4901398039402e20a5900c78058202bf0f010346800040e5e0785016a802dc109a03c90784826340d12024f0083805bc04e6024300e1805b402ea10d500af4090e039201db000f806de02e2015e80b7c09d40512028d000f8057c02de01c28046c003c041a0691003280b54005e00b708a7820f410a2042302768023402d6043703458003c041a069108a7800bc016e0065016a820f410a2042302768023402d6043b03438110c0c7e07e103f18377c143e0e1f000081cbc0c42078505e881c8c0fbe07ef00b9819fc05d6020f033e81ffc064e0c6701d780f54036e0b9f0138829e404de04b7034480e4c08520e3f017f816b4082203db01664083e0f0a02d506cd81d34041e023501478090c0282031f800f809b602f6027080b5c115c201a04588046c003c041a069102768108c10a2083d031f81f840fc60ddf050f800bc229e0e1f000081cbc0c420683032e81e1400ca02d5005b82f440fde0f0106c78079403be0e9701f480f9c0d1603c901e981f9c0fda07eb01ea81a1c035e01b7022e82cc40cfe026d033e80ebc02d6058102e681664059a0273025b80e440af6031f007b8053c1b76008d033d802f40172083f07a382b8a063f067d0276820f40fc207e304e1803a40cf600c1041f8206406e2037501b18388406a6087901bc40b360fde0423042880fa407a603e70276820f40fc207df012781a24196a042901de83fc421160459045f810cc18720fdc80b5c0ebc0d0e04ed021182144107a063f03f081f8c1bbe0a1f031081a0c0cba0785016a802dc0fbe07ef071f8115408ae06890217810b408560b2701278041c0d0a0771056083fc42272016b07d0409b60d0e04ed03a6831ec12be0ebd039f8053c0cf606850074810ac2065021580608402a036f0687041e81a440c42063f03c280b54016e07e103ef80a0404ea028704e1803ac01d2001f05ad819ec219a0775005e802e412e2095f033e80394107e0a59057c834c406e901af80db82f0200cb020d0017802dc001e0bd103f081f7c0fc6114f06fb81b6c16f20637032b819d40dca070f000081c64144201af0727801940e1608b907cf401960d1e0df70011820f410a2042302768403c00c901af83f081f7c0c6e0657051082de40e32000f03478453c1bee0023001781cd4041a070f0372819d40db600b705e881f8c0fde01ef00f8806bc0e1608b907cf84264008e0f3f038380bb41d2e080b08b2800ce006600318018807d2035f000f0347807c403de01e300178453c1bee00010011808340e1e06db03f7820f410a20423027683a5c07d20bc301f381c1c079203d303f381fb40fd606f900d780b6404da0e3f022a81c04085e042b074981bba035f114f000782f44005e020d038781a3c0e6a0df70011800040db60785010a81ae408460851041e819d4016e072303f783f94227a06cb00d78302c096e03af01c980e6c1fd206a5041f820640e860a31051182924008e00eb007481d2c006a00b908994085609da04230428820f41bee07e103ef81d3418fe0a49035281d0c0e7e06ef0215811dc07ea045508458116410ae05cd061c8402a035f07e103ef818dc0cae0a2105bc81c640db6078506fb800040d1e0023039a81b940cea07e30140809d404ee028705148270c01d600e9000f8011c0e86073b0352802e4001a08190686806bc1e79020d8017802dc001e0bd108a781fbc042a02cd01068396c0d0200230398807b400860277011b82a8414f60a89036b81af404b30b0f035540836042a02cd0017802dc001e0bd103f18453c0fde0785012c807b40e6a10f706a081144041a027f018f809c40566033b836480ca60e0a0321858781ada063f0281013b80a3c01d608a30118843e41c31020d83c2802dc059a01ed0228843dc0e6a07ef018f80ca40676026f0734808c41666020d019080cf60e46080101e482adc0679) (ReplayFast.packedGroup 2 0x7df08a7800341bf204ed003082e7c04e20989013782cc404c20d3f0126839a4085209af04c18422c08b20a6b06d1810cc18720dae8030c1cd403da0785016a802dc0e460281013a809dc051e00eb00748010c165202310866802e40102007f03e580174227a001f00fa844d4172d000d816a802dc0e6a078500f68350c17a209d5038d81c740e3e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2490126803ac003e027101188260c05de0775005081f1c11b200168082c108c10a2083d003280b54005e00b70007800b40e6a078500f68350c17a209d5010681c8c0fc2) (ReplayFast.packedGroup 0 0x143))))
def a18 : List (Nat × Nat) := [(6,0x1fa0f8078030015009904201f80f207102c015c0a004101a80a4032005), (22,0xfd07c03c01920c004c821c0f2058028010406a028), (24,0xa704380d8052027), (25,0x53821c052027), (48,0x2f20ff07c03c01800a804381f80f207102c015c0a004101a80c0052019), (50,0x7e83e01e00c9060026410e07903801600a0035), (53,0x1fa0e106e83601a00c90630220108048), (70,0xff07e838419e0c90630264108019), (80,0x1780b805002300f8078030013208704001e40ea07103401600ac0500210104070035018008804001900a0048010006), (130,0x1fa0f807803841920c004c821c0f205802b8140082035), (175,0x3e01c00cf06482a011008703c81c40d205802b814009004101a80a0032005), (181,0x10007e83e01c20de06c03401500a004202000f206802c00e006a028), (183,0xbc83fc1e00e0067832410e08003881a00c205802b8140060020), (201,0x14803401600a00490230034010005), (215,0x8003841b00d0050017c0ae04f), (219,0x2a80d403b81d00b005702a811002e014), (234,0x5e40d0058028012408c0300100038010005), (237,0x5f02bc15a0a604701c40de04f), (262,0x7e83e01e00c9060026410e07f03c81600a0035), (263,0xf807803380f207103401780b0057028013c0820380178064028008), (266,0x8003fc1fa0ec073037018a08703e010407a035), (281,0x7e83e81dc0eb06502bc15a06a), (300,0x6b83241800b7044021c08002e), (310,0x2f00f804001e40d005802b811c070017), (399,0x2f011807c02000f206802c015c08e0380100064028008), (400,0x70035c1920b7044021c0c002e), (404,0x70032416e08804381800ac02e), (413,0x700324110087030015806c02e), (414,0x1dc0e1067832413208702b013806c02e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb304e1803a40cf600c1023882d1c1ac20ede80e4c1a340fde08f503458058c0289012980078009c0d1a0681001781e140c7e07e103f18377c143e062100168214c0e4607df03f7807240ece075703c9843a4114a067d009481a4203930027000781a04005e078508a78387c0002072f0059800b410a607ef00e481a2c083e03cf074b80fbc174a022f034883adc0cf60dbb04e1408be0d1602ed01e78107c0d1a068103c28214c0e4607df03f181fbc028a01d3060a8070c0d0e0cbb00d68200408f6047f048f81224015e03fd020e829bc065e04b102d18216c19d603b9067840726001e0027034681a040166114f070f800b410a601c9034883adc1d6a01ed839e819ea0393000f001381a340d02002f03c28453c1c3e00010397802cc0c7e07e103f18377c143e07df0310828840cba002d042981c8c0fde111f04f38096c0342024f00e98072403b201dd03448270c139a01450074803ac22520b5b033d819f41c8600c1005e803540cfe08a5063381234091203d5034380614029207b906608281c025b083b06bd4009e001e0681001781e14229e0e1f000081cbc0166002d042981f840fbe07e303f7820f4084604ef0013805ac041a100d00de807b40b9a076703ab81e4c0f3210e9033e819ec0d2207ff05a5811c4221a0c8306fa8267c08b6045f077a812341a120ceb0255804b409a2025b042c81a2c08720c3880f6c453c001e06810059820f4005a08530211813bc0fde0e1f001781cbc000207850013805ac041a01bd0806816b413aa022f0348813ec03da067f034584304086a043900a282c3c0d0e10270160819f40b960231806880876043a02b08117c13bc0d0200b303f1810cc0882102706c183b8c221a0d8c8106c13bc107a0e39022a81a24085e042b012782a8c183e068480f6c003c0d0200b303f78453c005a0e1f001781cbc0002078502118009c02e6067f0277818fc0fc207e306ef8287c0fbe062105108214c0e460a87012d80a04138609cd00a2819ec0cfa0e43023881ffc18ce099f06fa80f54091a030a8013c1a0401660e1f042983c04221a067b039e8009c13860a23008ec047407ce013d81df80f04077610408017c003c0d02114f007380b44229e000f007381a040166002d042981fbc005e068d03c4804f41246045b047a81a2c083e03cf01768058c139a0145033e843a403030b0f033f805c604ba08df00b6c06b415490163847a8074c050201c30138806b404be00ae809ec003c0d02002f034681e24229e00e7031f81f840fc60ddf050f81884005a0853039181f7c0fde013d03b381d5c0f2610e90452819f40253048d024481a1c182a110900d3807640251013d800781a04005e068d03c48453c01ce00b300168214c0e4607e303f7804f40d16041f01e780bb407de014500e980a04182a01c30343832ec035a047b023f8247c091200af053780cbc04be04b10139833ac049e03bd0344405160d0200eb04e68032c0276067c809ec1a040d1a07890059818fc0fc207e306ef8287c0c420853039181f7c0fde025b04f38068403a602c700ec8270c01d200eb0894827340cf600bd0065803540cfa0e43075b819fc114a02eb05878319c091a048901ea80adc0d0e014904d481ef400b3089d000c400be229e000f007381a040166002d042981fbc107a04230277801641246045b022f805ac00b60ad1001781d9c0eae079303cc843a40cfa067b0238837d4133e048d00968096c04ba068b009dc2c3c0cfd012d8343818fc0fc207e306ef8287c0c42072303ef81fbc04e20bf101438032c02530141033f80f5418cd002f8340802cc201a0789041e8214c084604ef00b581f840fbe07e303f7800bc09f60b9f0138829e404de067f012d8097c0d12024b0175822640d1602e101e78430408720105820c820c4080200ff868d82e9a01cf10830348400be09de068100598214c0fc602810017803a40cf60065805f8030408e2084706844016e09de085308a7838ec0d121075012783a0414f100598016813bc0846083d000781a040166114f070f8214c0fde110d033d81e640176073d00138019401d20ec30079811cc00a60c4d058e8210c0cfa0059034580f3c17520e9705d2800241c960dba802cc1a04017600b303cc803a40582014f02778387c10a60059075e8392c07d203c901ea81a1c035e09a2802cc016400b6074d03438120c0d2208d305fe8096c016f0ad10157401961c3e0027039e813bc0846083d042981d7c0f120e3b022a81a2420ea042f01278012e000e00ff0647400be09de0423041e81a0401660e1f042980a04051209c303c4838ec08aa0689083a810bc049e0e7a8016c003c229e0bd10017802dc00ca002d072d81a04004607310000807b400860163002580b5c05a606d9041e82144084608c3071f810bc085606d5048880186020606d08025c003c005a06810032807b417a2002f005b8453c1cb6073100118010c04ee103d011b8072c041a06dd033381b3c1db2027104c4808c4045e098307318092404a2024d03e3829ac14c2004b036c81e1c1e21005d876e81b5a009706d5021082f440d020e5b03988008c008607e103ef820f410a204ed0214811641c7e108b06d7810cc0b5a0c39078781a5a005b00650106800bc016e000f05e881f8c229e02d503c2800b403da073506a08039c00c2004b06fc838641f6a005d00e1832340f660faa8030c039c005e00b703c2800b40e6a0065016a8003c03da0d41010682f440fc6114f0006837e41c32006107d88070c030202710137816ac0b6610cf07348431a01cf002f001681cd400ca01ed03c280b54041a00b7000782f440e46114f041e82144084601050025837e409da005d01388262404de0d3f0124809341cd2042901188260c08b207c7021b802860dc20e00802ec1cd40f0a07230140809d404ee028f0075803a4197e00430594808c4219a00b9003f80174003e02ef03ba8027401ca00e7000b4012e0e6a01ed03c280b54016e0723038e81c7c0e420001058883b6401e2004b013b808dc0141) (ReplayFast.packedGroup 2 0x113900b4828f4026e0a0703a58049419810027800781a04005e07850059800b410a607ef001381a3402520923022d805d40f2610e9033e81a4411ea068b020f80f3c05da018080bac003c1246068d034081e14229e0e1f000081cbc0166002d03f1827540392069102758360c046a00ef00e980a0422da001f00e1809c402ea068a811ac1a340d02))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe1f00168214c0fc6002f039781e14004e04f1016c80b440d1a0e390348820f408460689087482d8408ae0c2d022a8093c0d0e042f021582c9c0d0a0771039f82b940206) (ReplayFast.packedGroup 0 0x278007818840c7e0a21034081974229e))))
def a19 : List (Nat × Nat) := [(19,0x1fa0f80648300132092045021c0f207002c014006a028), (22,0x3f41f00f0064830013208703c81600a0035), (37,0x6a02100e805c02c01540920350120030010005), (44,0x2580b403a01b007803801800b8048014006), (45,0x1fa0f807883841920a804c821c10007903401800b005002080d4050018), (46,0x5e02c00ff07c032418009904382000f2068030817c0b00560280100070020), (48,0x1980c002a8114080005), (50,0x8003f41e20e406e034015a0a2038010407a035), (80,0x6b01c80d4066032015800c004), (91,0x17e07f03841be08003f81d80dc03e), (115,0x3f41f00a804201f80f205802800d4050018), (127,0x2000fd07a03c81e20e606e02ec14407c), (130,0x8003f41ec0f407883981b80da06c035c1aa0c6051027813809604902280f8056), (142,0x7403601a00c904401a408a005), (150,0x1fa0d505e02b413a099), (157,0x6b832415e0a8044021c06c028), (158,0x64831408a005), (162,0x14006b83241800a8044021c10007f01c00c0050020), (177,0xa083e01c00d7064826410e08003f81e40d006102c0140070020), (182,0xfe07c03981b00d706302d812c07f03b01840be056), (184,0x7f03e01cc0e006c035c18c0b604b02000fe07903401840b005602800e006e020), (186,0x7e83e01d20e0064830013208704001e40b005001a80c0050019), (228,0xf807003241800a804c821c10007f03c81a00b005001c00c0050020), (246,0xac05400a001a005), (262,0xfd07c03c41c20d806802a013208003c81a00c005801a80a0032005), (270,0x17e07f02000fe07a02f013c07c02f), (279,0x3c41c00c90628300150099043821010007f02c01580a004901c00c0050019), (280,0x17e07f02000fe07a02f013c08202f)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x114f03f7807a403c601ef00f88451c12ae0e9701f480f2407a603d500ef816040b9a0599002d804e401de00f3007b8053c02ca028106d9832fc028e0df908938017c0f0a04ef005a81c8c08b201bd00c080084017601890239837641ab90189827781f8c163a04db07fe813441576086507ff834fa0303065f035081a640d3a0693059881d3411220159810d80502028f014f039a813bc0046000106dd8288c02ba06a1034e81d0c0ea2073f0237810ac033e014700a082c740c2a03f4809cc16640b9a04ef04ab81e140f3a083d005a81c8c0fc207df03f182d4c138600e902ca81a9c0cbe06990311819040d3a00c1005e802e4224e0cf5034981d34019e0971009a82c2c143e071106618282c104a0a0d050281c5414010135839a81e140f3a04ef0011800041492073f0767835742075005b801781fbc005a085302118009c228e114f00ef8166403e201ef01f480f540fda07e701e483a5c09de095700f1807a40e6a078503ce820f4016a07df03f18079401de00f3009c8053c02ca018900e980a0405820db3065f8312c03d6013504218016c08b2005f8214810bc0301005b86258173c07aa03c903c281c8c037a01c702608096c030a027303d8817040f6a024f002d8017c02b1013582778255c03e201e300f4802d40e460887062b8206408e60d5d03a18391c1c46013480f5c053c0e6a000106dd805740d3a0c1906288390a03cb04ef04ab807c40f0a079d041e802d416a609c304e68438c01ae0e4301ba82d6418ae081902ba81d0c06b60825016e4077e0fde01f104298108c03de03e901e980f2409de095708a381cd40f0a079d041e802d41c721143022a810bc08561071042f811b410ca03c1044382c74108600b30037831e4020a00e900b28057403030d3f00bfc093c1581015d801183b3c14450105841e802fc01820e208059c138c0936021f011081ac2005f002703ce800b409de00b5042981f8c001e114f00178029c0f1200b3022f80414205e0df90398831dc1db20d4300788093c0d4e00e90381810a400c901058016802cc08be045b00178029c0f12002703ce813bc0846083d005a8214c0e4607e103ef81f8c001e114f03f7813ec024a0291017582264203a045900ae80f3c161e10c1021c8057c21c60281080c8411c173e027101708097c0209017582008346a02bf079d005a811c4108e0065061c803a41a1202810440405760fc607230277804940f12079d005a8193c0c62066f0370805740d420021005d8350c138607590398803cc05020d97013782e5418960bf480aec1f8c0e4604ef009281b840cde0631032780bac016a079d027d81e240fc207df02388211c1bea04e3009b82c2c143e0d01038c8019401d20281080c8411c04de0b95062582e7c04e202e106af809341fbe0ba3012f823bc10e60219056a833ac0936087d019380e42026f079d005a831dc1db2024b06a5404960f12079d005a8068404b602710140809dc051a0b5308948270c139a00e9045182a64038e00d50721802fc018200bd04a98342408e20d4900c883bb20167002f005381e24004e00b500168003c229e110d0059840bc1bf206a703988350a0167110d03c481e740846083d005a8214c0e4607ef027d802cc01e200f301408406404de0b950625809c4049a025b012f80a4405d60899007d80f3c14fe03ee807dc1e74153208a30350836940c9e06310370800840176075906cb822420167110d041e81f7c138609cd087181a541c8607ff07f682262014f002d02778108c107a0027005a8214c001e114f03f7838e408aa10750215840741b0a02eb01768421c04ee0ef9007d838aa005f002703ce800b409de0423041e802d410a6000f08a781fbc03d201e300f7807c4228e0957074b80fa4079207eb0178822d4203a08d7042180e0407460455022c81e241fde002f06fc81a9c0df606bb039883afa005f01bd03c48210c07aa07ed01e4802d40e4604c1012d8438c029e018900e980a040582017f00c28071c1896027303da8093c005e076903d8834fc08120159002d8189400bf066104ce4016e01a20ad706628220c0faa0de48017c02d410860789087180b04029e00f3007881e740e3e0721001181cc4008e00a700178390c172e00bb039e8365c14b9002f83c48034415ae0883034e8017c1d79002780168214c001e114f03f78387c0d02002703d080b54005e068d002d81a4401ce04eb02e8816c402ea0e970345802cc06460421077183bcc1dd20ee48059c003c005a085300138453c1c3e002f002d8039c0b620681016a81e8402ea0e970345817440d2204eb034681e24016607e303f7808b4045601e500ef8057c1d860ec702388211c0d0a04a7024283d0200b70681034681e2405aa07a10059818fc0fc207e306ef8287c0c420683032e8214c0fde01c90780808b403ca01df00f583a5c1d86023b012081a2c108e067f034380684131e111f00e9807640492024f04e6803a401d61129065a819f4017a00d707a3400be001e0681001380b54229e0e1f00168214c0fde083d0211813bc005e05c702d880004041a0e39022a83c04045a06890217810ac07ce024f008381a1402ba073f072f400be005a04ef0211820f4001e0681001380b540166085303f081f7c229e07ef0073800bc00b611030806805ac0f12060d02fc8185c0cfe0d8b00928128c093e04a1009b80a0420320b9f01388357c05c204c705d38096c10b208ef006080e9c1872068b03b7805a60ffa09d2809bc1a040f1207a104e6803ac0cfa06010094c1ffc15590125821181a0405aa07a1005981f840fbe0621031f828840fc607ef074b80fa40d1603c903f380f5404b606870138808240615002f88a78003c01ce002d02778108c107a0681001380b540f4200b303f081f7c0c42063f05108387c10a607e303f783c04045a022b00f583a5c07d2068b01e481f9c0fda07eb01ea8096c0d0e101d00d7811540f120617030c83b0c0616010b001b811c4108e02730300819f41032025101ba80d84098d002783f081f7c004d) (ReplayFast.packedGroup 2 0xbd007581cd40e4607ef04e68032c01aa005f069f8093c1846000304ae809d405120dad000f81e2c197e0ac100b080bbc027307ab0528825f401ef0151000b4017e016a0c77076c809dc049e0aa1035981b14161e06fc802dc02d40cbe0623032081a7c1986024f050f83b64143500218013800bc0e6a078503ce800b409de0423041e802d410a6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xdad009cc32fc003e0ac100b080bbc0eea009d009c403de14a200f68082c0944049e010503814017e0e6a00b5034f8016c1312077504d64000e0f0a00b503ce803a40172) (ReplayFast.packedGroup 0 0x14782388211c1bea0105076c8257404de0d3f03c5809d40512))))
def a20 : List (Nat × Nat) := [(1,0x5001f00d4064830015009904382000fe07903401700b005002080d4052019), (16,0x3f41f00e1064830013208704001e40e006902c0140082035), (19,0x3f41f00c9060026410e07902c014006a028), (23,0x3f41f00e1064830013208704001e40e0058028010406a018), (45,0x3e01a80ac05402881380920450210100079034016006a03001600a403c01c), (47,0x1f00d405602a014409c049022810808003c81a00b003f01a80c00580290100070032014), (83,0x7e83e01c20c9060026410e08003c81a00c0058028010406a018), (89,0x3bc1d40e606f833815c07f), (123,0x9602d81540a604201b008803c017009002800c004), (125,0x4b02500d605602a00e406803301900ac04101c00d4052006), (130,0x2000fd07783b01c20d404c821c0fc07903a810407a035), (146,0x2000fd07c03c41c80d006002a014408003f81e40e006803081600ae05002080d4052006), (148,0x3b817c0b705802bc10e02e), (154,0x1fe0fd07883981c20c506002f015808704202000f80500220104070035014806401c005), (155,0x8003f41f00ec06e030015008003c81a00b004101a80a4040005), (156,0xaa04601a809904381e40e805c02c015407e03a01c00d404e0220100070032014005002000c004), (163,0x8003f41f00f1070835015a0a804c821c10007e03c81c00d005c02c014008203f01e80e807003501800a404001c00c8050010006), (172,0x14e06701ac0bc050027811805e00e), (174,0x2820cc05602100880350148050010005), (175,0x4001fa0f807883901b80da068030015a0a204f024811408003c81c00d005802080d4052020), (180,0x70835c17c0b7050027c10e01e), (186,0x7e83c41da0e606b83541a60a2), (191,0xaa03500f205c02a811006a019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10308a381bdc07aa06ed03b28204c077e01b504e182e2401e6014f014080b041446021f002982cc41216000503d183d5a000f06a3039e802ec0e6200230371819c403c601e903ce802d40e46024f0003809cc226211150140809dc04f2027d0364825cc008e0d97004980bac073600d1006b807d4006a0a5d003880e6202070853074b81c140fc607ef066a823941d9206f701ea83a64036a00370077c210c0d6d009d8016813ac10a6002700f7807c41d2e0705012d8194c0fc207e30371819c413ee0d01050f8453c1c320731001181f7c0c660a2103ce802d40e46000f03f78211c1712009d01e581b2405d60009037f8093c04e60281013b80a2c225209cd0074803ac19b206b7005e803540dee0c670686806d407aa00e580a880612001302eb04298211c171204790275807bc03e20e9703828096c0fc60e1903988008c03c601e903ce802d40fbe07ef02108335411ca0ec908a381bdc07a603d5037680efc077a01b5010f800dc0d6e047d0675835cc0f8600a5000482264061a080d041d820e40736044d05a68033c0ee604270201812f4084900cf83f081f7c187208310054c0d4c06dd00a5839f8288c145a11290074802f41ead009d8429807bc03e20e9703828096c0fc60e1903988008c016a07ef03b281d6c005e06ff01278001c04e60a2900838040c07d606ed0021c1f9c1905002f83aa81d6c0eca07e3070c81cc40046085300f7807c41d2e070503f78108419aa08e508a381bdc0fd603d501df806d4043e030f0010c050400120a2c800bc009c016a002d042981f8c001e114f03f7820f4084604ef000b8396c004607310010800bc0002005f02d681e1c202205cd022c8010c0dba043b021981104202606d3080a831dc1b06101708104010e005e114f00168214c004e0423000b8396c0002005f02d6800840e62002300078010c0d2e0afd039e809dc14620aa102cc83b340dad004380178453c005a085300138108c002e0e5b00008017c0b9e04ef041e81cc400461011022c806f40b9a058103c380084016a07e103ef81f8c001e07ef02388211c221a0df5022d8117c0b8a0043068481e440b2206ab06cc82d2c0daa0ceb02558015c04b6025d036b82c3c0d79005f872d8008c09de083d071c811542226042f0215802a2005f0021000b8009c016a002d00078453c005e005f003fc40bc0db9005f88a78003c005a0027000b80084005e042302778214c107a0e5b03988008c2022045900de802d40fde007f034b826dc0e7a1093013b80534049e0271036a8096c04be005f036b81aac079e02ed068882ea4086a0419051881b4c08120ad70043c046407d9007f88a78003c005a0027000b80084005e042302778214c107a0e5b03988008c2022045900de802d40fc207df03f181fbc08e208470886837d408b6045f02718010c0ec60791035581ffc1696048d0641833ac0da2005f002b8094409560ea0802fc1fbc04b6025d036b82c3c05210057813880b2c051a02b700e380a6c00a304bf02684010e108e04710277802d418ee0ed9013b8092c1ffa027106848216404b60c39021c81b5a005f0e5b0398813bc1c721113070d841d20043002708a78005c1cb607310011800b409de0423041e802d410a6072303ef8003c0fde01ef00f88451c12ae0e9701f481a5c0dae03c903f380f540f2e073d0369806bc003e00210000828a4146a0a310516828e4008e002f036e8449c0d56074d00a08088c00ae0b1d023980142005f06d3036b820f404b60ad70605806140d56025101278210c0daa111307f6810a4004b05c10209400860e46001703f7800b410a6042300138451c003e083d0277807bc03e20e97036b80fa4079206d300d78453c1cb60957034b81cf407aa07eb03988008c016a000f0178822d4203a08d704218115400120feb0355828b415ae06dc800fc0eec205100178016813bc0846083d0013802d410a6072303f081f7c001e114f03f781e74005e0785039a8008413aa0d43002f816b4024a00170077803c4029e0281080c836cc197e08a3054c8010c1652026f0138810a41bf2002500438155c049207cd022c826e421160ee307798007c037a0437021d804d41c5a00a5061c81a641b4606a1034e82a5c0436017b05cc4005e024a002f002f81604004e00b5039a81e14001e002106a08350c0f3a09d5001681c8c0fc6114f03f782d4c01d205950060802f401720105032f81a640c46064103538033c1b060135076c8257404de0a5104e48155c04ea02770021801fc003e02ef004e81dd4002e091f0776803940d3a0199066e8071c0e860191052a404d609de0fdd02148406a019f065f02d681e1409de0423042981c8c0fde0e9701f480f9c20f606a101e480f4c0b320693034e8033c033e074d00e3804d412a60eed0805806441ab90105806081e7409de00b503f1811c4108e110d0032837d408520105076c837e41b06108c8092c00bc00be05ad0013802d4001e0785039a800841a86079d0016813bc0846083d042981c8c229e07ef027d8049401de00f100798053c0502101906d9832fc11460a99002182ca41542026f05ca8312c0852002500438155c08b2001f00de80bbc123e0147034c803ec0d3a0961057682a5a028f072300178017c004e000f001081e740e6a0125007882ca40aae07ef005a803bc0f0a028101378010c010e001f01778247c0846002d02778214c107a114f080c810a408b20b95055082a6411460cbf06d9813ec0b9e09d503f081f7c0fc604710423844341bea0d5f022d8117c0b8a085904398057c0936043902bc81b84152d01258013802d400be079d0010813ec001e002f03c281cd41a86002d02778214c0e4607e303f7803a4139a0e4300018019421c60695058781a84024a046d022f8313200cb04ef04298443408be00648001c009c001e042902178000a00bf0027005a8003c005e0785039a800841a86079d0016813bc0846083d042981c8c0fc207df03f18453c1c720c2d022a84064085e00e90075802f40172000300378051c00bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x71882581c32000f001700168214c004e01ef00f883a5c0e0a114f03f183864016a000f012d801c412ae06a3000381bfc208a0ec9008181bb40eca081304a38359a00e3001700168214c004e01ef00f883a5c0e0a025b08a781f8c1c32073100118078c03d2079d005a8003c0fde04eb023c802740d4600bb039e8001c0dfe0421066a823941d92) (ReplayFast.packedGroup 1 0x9d805e800d414ae0a5d00ce80864052602b7012d81bd41eae06ea8049c279c182a06f48003c005c004e00b500078453c000e))))
def a21 : List (Nat × Nat) := [(1,0x2800fd07c03841ba0c9060026410e08003f81e40d0058028010406a019), (3,0x7e83e01920c004c821c10007903801a40c0058028010406a018), (4,0x8083f41e20e006a83241800b705682a013208704202000fe07903481800a004101a80a4040018), (11,0xfd07c03841920c004c821c10007903801600a0035), (15,0x1920c50600114080006), (16,0x33812a08403701780a004f023011006a0240070030010005), (18,0x3d01c20dc06c035413209403081500a6019), (23,0xf107783801aa0c904c821c10807f03c81a40c005001a80a4042018), (33,0x78834019a0c70568280110087), (40,0x8003f41e80f307603700f807b), (43,0x8003f81fa0f807a03cc1d80dc04001fc0f207603701a00c205e02c0140070020), (47,0x3f41e20e106c034018009904201e40c005802000d4052014), (50,0x3f41e20e106e032415a0a2038010407a035), (56,0x1fa0f807002a013208403f01e40c005802800e006a018), (63,0x1fa0f806002a010807e03c81840b005002000e006a018), (67,0x6c03401920c6062022008e045), (73,0x5801c00d606702000fe07903081600a0020), (78,0x5f829c0fe077835819c0cc05302000fe07903901980c8061028011808404101e80e806c035017009c04401e009002800c005), (82,0x67030010808003f81c80dc06603201780a004f026811808804101c00d40600240100050010005), (84,0x7602f01760b005782b414808c), (103,0x3f41d80da05802bc15a0a404f0270118087), (114,0x15606b01d80bc05b02c015c0aa046), (119,0xf107002c40c002e), (129,0x3f81e20e807003541920ac050026410e08404001fc0ec0600280120082018)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c301df836ea004707e3070c8008c10a601ef00f883a5c0e0a079d005a81fbc04b6008501408302c049e06ff021083b24228e06ed01df8300a010b07e103ef818cc0ca60a210382827dc0dc6067103f18270c01d200eb0894827340d4600bd006b8035401960e43035b83adc1a1a06c903ff80c9c171e037501a981dcc03620bb902298327c16890007801381e74002e07e103ef81f8c001e114f00038014c010a0fb704fa837e40c7206e7032c819dc18e60c77010282882010b001700038014c0f12002703ce802d4005a0853000780a9409f608f500428011401e200f500e980a0402c601c3060a8024c04e20107036382404047202a305c380cac064e0b29047681ad2008b002d022d8003c004e0053003881e24016a08f503ce813ec054a085308a781fbc16a600e904e6802fc017600c101e780bb41d9a0045020f83b6c1a7e0eef04c481274051a01c3060a806b4054608dd055280fdc161e06b08022c0bb4079e00b5047a81c8c0fde0421006880a340396026f01388020404be02a3002283124083201f501ff808e41506044e8068c108405da03cf03f78070c182a01ad015182374015e041d055282ac4070e0409018640306016a078904e1827341c86079d0074802f416a600d5006b844a400e208f5027d81c8c0c9e06e10318819bc020e06c7035a825f405d6032705c78067413260371004981bd407aa048d00ec835040ea60140805dc1e24016a079d0074802f416a600d504e6844a400e208f5027d81c8c1c960d4506a0836d4191a01c3060a81ecc05460271013b836b415320b8304be807d40472064c8042c003c004e001700038014c00e20789005a823d4005a085303918453c0fde008500918074c0502101900b183054172a042103278335c12020ba50706802e61c9601208042c003c004e001700038014c00e20789005a823d40f3a002d042981c8c229e0b5304e1803a4225209cd006a802f41c8608a5005c834fc049e0989014683234031e0fad020f802141d2d00b983c4802d40f3a00e9005e82d4c01aa11290038823d40e4607ef0210802141d2e03e9066b83c241d92064f0370818c40cde03d5060a8069c043e0e2d04be80764194d008583c4802d40f3a00e9005e82d4c01aa09cd0894801c411ea04fb039181fbc1c960d4506a0836d4191a01c3060a81ecc05460901013882e9404ee0dad066582a64165207cf04be807e40c99007183c481e74016a0731063b8350401e2027705c640156054602708029c009c0f3a00b5001681f8c001e114f070c839f40e620e3d076c803c40576027701258092404a2024f0126809c40dfe0071000cc10840fc207df03198194c144209f70371819c40f3a00b503f181fbc22520b9504c38096c04be025d0382831240d9203cf0587810640d6e09cd006881d940efa078104b980c3c1a1a10bb00608101c036609f90263813241fbe04eb014a83322000f002703ce8005c016a002d042981c8c0fc207df03f18003c229e01e900f1807bc03e20e97000381e2400320f4b04fa837e40c7206e7032c819dc0e120c73001181cc414420719084c83e7c16620047000281a9c0176073d04e183af401e601d303a78365c00a60b6900e1801540ef20a688002c009c229e0df9001181cc4001e00b503ce819dc0dce07e303f081f7c0c7206590510827d418e6071907cf8011c005a085300f7807c41d2e0709084c82cc40f12072303f78211c1712000503818093c1d2a027303788239c04ca07fb036680bac0656091f037d82da403a60b5304e1803a41ac600c101c880e4c2196037b079d82d34060211468002c37e40e6200230429807bc03e20e97038481e2403c601e903ce802d40fde04210638823941e121147037880f5418ea06fb01df81cfc03860d1905178074c03b206bb0002803a4091a00b907ab40066000e078900168214c004e01ef00f883a5c03c601e903ce8005c016a114f03f780064010a00350092834fc049e111f03508270c03a60093087a81b1c05d6004c8092c1e2410a60e9703f7823941e120ec901ea8024c1c5a01d3014680764138610e3062581a740cbe0699031181904091a1100801ac009c0f3a0017005a800b4001e114f001a8439c1d76024b0760402160f1200b5042982e241012084308718074c13ce0c1500e18024c00cf090105c340066000e078900168214c004e01ef00f883a5c03c601e903ce8005c016a0723000781fbc108e0eb705c480c6c006a0019069f8093c223e064f037081b1c0c62066f017580134012606f500e980a3403b201a7010f82d4c225209cd00748312c01aa06b5005e83804064e0993009a825f2009b078901278447c0cde063103708193c0e46091f02448122c065606b504e68034401ea01d301408019c1bda0c8d062581d24031e019507008013412f900198013800b410a6084705c481e2403de01f1074b8078c03d2079d005a81c8c0fc6000f08a781fbc084208e5078483b24228e07eb01ea8024c1c5a03bf00e980a3403ae01d900ee82d4c138600e906258035401820125088f8068404b6024f0042826a4030a0b4d03b4800640f6210cb00ad820340e86030f06bc82b32024b072303708380419ae021900d382e62020b00b5088f8068404b6008104d480614008e076903d8802760f160a96801ac214c1d2e079d005a80c6c0f12072303f781c6c0e3a071f03908008c0e62009d008281b1c05d60125004981bd403a6028d00ec8072c034e021f05a9844a4139a00e906258011c01aa06b5005e807d4006a0993052b82974026b03d50093c049c0291012583ce81c8c123e0489019581ad4008e0119807882732020f078903ff820040d6a0c310049404160f12079d005a81c8c223e01a1012d8279c0492024f00e980b1c03960b5308948273401d20047006a81acc017a01f5001a8123414ae0a5d014980ada013b0731001181c840e3e071d038d83a5c0f3a00b5018d81e240e4607ef047283c241d9207ed01ea8024c03a602c701468076403960b5308948273401d20c4b0023803540139) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x107036381a840d6a097d04f782c2c1d6e032705c780dd406a6077300ce81c54143e0bb90229827a4193e0819050781fe412890047805a81c8c223e09e7012780204039601dd065c834fc008e08e500fa80f54020900018013807c403de0007039a81e14002e00b500168214c0fc6000f08a781fbc1c320001001181c3420920eb7021081a8c228e) (ReplayFast.packedGroup 0 0x23c273401ae00d50065802f41c860b89001a8011c0c9e06e10668818c40cde))))
def a22 : List (Nat × Nat) := [(0,0x3f41f00c9060026410e08003c81c00d206002c0140082035), (2,0x1fc0fd07c03801920c0056826410e08003f01e40d206102c0140082035), (3,0x1fa0f8064830013208704001e40e0058028010406a018), (12,0x5f82f014007e83e01e80f107603801aa0c9060026410e08003f81f00f207703901900c005802080d4052018), (17,0x1fa0f807883801920c004c821c10808003f81e40e006903001600820350148080028008), (26,0xfd07c03bc1d00c9060026410e08003f81e40e006603201840b0050024010406a005), (34,0x2800fd07c03a41c00c9060026410e08003f81e40d0058028010406a018), (35,0xa003f41f00f107403801ac0d006483001500a204c824811408804382000fe07903801a40cc06403081600a004802080fc07a03a01c00d406002c0148080010006), (38,0x1f00f107783801ac0cf064830016e096044021c10007f03c81980c806102c01540a004101c00d4060004), (41,0x7e83e01c00c9060026410e08003c81a00c0058028010406a018), (42,0x2f00f804001fc0f206802f816007e038), (51,0x3b81a00cf064823810e07f030817c0ac04e), (56,0x3e01c00c005402000fe07903401840b005002080d4052005), (66,0xa003f41e20e807003581a00c004c822010e08003f81c00c004101c00d4060020), (78,0x14c06602100d805c027009002800c004), (92,0x14805402100d0058028012408c044), (96,0xa003e01e20e006b03241800a804c821c10007f03c81a00c2058028010406a029), (131,0x1c00d6060023c10e08003f81e40c205802b0140082038), (140,0x94830010007f02080e005e020), (147,0x14e06701b80d605e02d814009e046)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x8f073503c281e74002e00b5039181f840fbe07e3000781fbc16a609c30074844a4008d
def a23 : List (Nat × Nat) := [(35,0x2800fd07c03c41d00d6068032418009904382000fe07903801a40cc06403081600a004802080d4052019)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2236 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2236 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2236 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2236 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2236 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2236 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 29, outRef (384+i.val) < 2236 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 413) : outRef (i) < 2236 ∧ newAt (outRef (i)) = (i) := by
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
  · by_cases hp3_5 : i < 320
    · by_cases hp3_4 : i < 256
      · have h := routePg3 ⟨i-192,by omega⟩
        rw [show 192+(i-192)=i by omega] at h
        exact h
      · have h := routePg4 ⟨i-256,by omega⟩
        rw [show 256+(i-256)=i by omega] at h
        exact h
    · by_cases hp5_6 : i < 384
      · have h := routePg5 ⟨i-320,by omega⟩
        rw [show 320+(i-320)=i by omega] at h
        exact h
      · have h := routePg6 ⟨i-384,by omega⟩
        rw [show 384+(i-384)=i by omega] at h
        exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 413 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 413 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 413 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 413 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 413 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 413 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 413 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 413 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 413 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 413 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 413 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 413 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 413 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 413 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 413 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 413 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 413 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 413 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 413 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 413 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 413 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 413 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 413 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 413 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 413 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 413 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 413 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 413 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 413 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 413 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 413 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 413 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 413 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 413 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 60, newAt (2176+i.val) < 413 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2236) : newAt (i) < 413 → wantedMask (newAt (i)) = get4 s24 (i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi
  by_cases he : i < 6814
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-6814 < 413 := by omega
    have rr := routeEq (i-6814) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 6814+(i-6814) by omega]
    change Replay.Sat f (wantedMask (i-6814))
    rw [ne]
    exact good _
