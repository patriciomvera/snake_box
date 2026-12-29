import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x2ca967c96b8aac4d912931644b233115492cb4624c62687c83e61fe8fa886296d4b610c168296a1d52d1d684b4059e2ced6758865760bf12762fe18b8c1c6d29664df256c34c1a74dda6e136a9b34b4019025c12d4b004ac5b65150ce162ca380ff07d03dca300f5 else 0xe042ba1470a10be85e82f01750ba41d71958b8c56e27b114858681a1a50be85a46a234b1a78963ed9fbd93cc9d655bd88fe8cb36591fb9d50ea63f83271e36caa74f1e9d7f0bf73ddafd15da6d677f9c895d6ae174de274aaa99d2b3955cabc5967549694b489d0) else (if page < 3 then 0xc58e28e13657b2bbcbee1678dac5141b4a04509281941e10d26529e420a4c526893249864c125f92f63af1cb8d984991d890e47e252c2c61604a38af927e1598e4c6c628311640a205906c82507b8b145722af156c6be27c6a6374890c1e06e50a6839e25e15a1bf else 0xc4c2e5570cc0e605b0358331cb60b471e7f2b079fb2c7a270b1b9e4ac727ab8ffc7de3d71dd8e8c6e633f1798b2c52623d15b24845722cd15f22e97e4888ff122090f4d764587f9915cbe8ff72f890fc8925e67c63e1c704f8b2b38dcc7025618fac7a63b71b78bb)) else (if page < 6 then (if page < 5 then 0x774bc19e153fb783bc267f549b7343b0660aeb875dcc0295cec09824f6dd7b302a486359b2d2bc95c52765772b9c81e4031ed8efc74e37717b8b3c52e241a64d496a3b4f24a72559f5cfa5866c35667c8ed99acca66dc8cd996cdd91b48e999942e66f48de465235 else 0xb4b59f0b735c4ae1d70ad0250d2a2da0acfd67d211074608303081c4eca07b3b781fcee3219908c82e40b1c18d2c5fe2a2698f507a7bd39ee4f747b53cb9e61343798cd1283149f9933c3e817332c8364132038fdc7be3c31d58dec68e2fb14d8919883bd9dc8eec) else (if page < 7 then 0xb9035b5b1378a6c3de22f0ec66633b1f18e6c69676dcc2e5ebca5e32f06c8b641ba558a566ab365b0dd36e96b5eba4dd22beea64532a9994e2b2c4f2278eba49e2ae8d7413c35ceae6a5452a6988b8f261ee34986b8b9f9ebde6813411a14d2468bb559df6d01698 else (if page < 8 then 0xbf1df4afa30bfaecd762baf7d68475f52fa76e77fabfc5eb2f7ab695b51ef776bb685db6f3f7697c25b45f017a0b69ddb2f3cf3579cdb12eb96c6baf5e5de75796bd63be6d636afb5adac2d6f6b4740ba1dd04e857423b1ee6f7336d836adb4f688b43da2ad0d689 else 0x9b3db63027815c1960466df6de9b4db6702d6dbc19e04b077814c18ccea6938089a5db3301782bc0560e6d796bab5dcb7a61730a94d4a62d1b2beb45c9df043820c0f594e4072059054902fff1a08d3468ec917d88bc45d2ffb5f9880c40a2151058a55f5efcd7e4)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xc1b5282943798bcce0b694579ac175226ef546fa3651fe90577ea43d20eeff861c2fd0d6eeb777a1a50daee5439bbc6072ee9818c2ddddb035865c35dd86ec580da0fdd9701f856bb2603b0c73e4a005d12e857f5ba1dfda78d6ed9d0ce8277b3539a84daadb56dc else 0x646dd617b174759cdcf2e509adb899a8ad24583288e43f227918aaadf3309f851c395f02a8d544aa15526a9b54eaa86126f8984aaa961baaa786fbdb542aa11507a835412a0b50fbdee1b29954cbbd85ecaf6983fc3461de94f4a4a5a52d6f494b6c1ade8e96f7a6) else (if page < 12 then 0x3979cb8e5471f38e1bdcdd66e73721b88dc06db36b9b54da46c535d1508a7452baace1fea9150cc3e61ea953878c3851df0db428c2f613a6af84099e4c4f061829c0ee04242f8078d8dfee2a911484fdf3e0e17cabe0bd76f6ef2abd4bbeef38e8f6db5e15add766 else 0x9da4ece47b23c917c88e2db14089fc4d226713289844a224b12488e446e22b03b81b40ce05d02b80c405e02d00e805c02600eeba7503365988c085ae2d616a6b165882c2d614b0958325fd2fc97a3b89dc0ed87693b29d88ebe7553aa1d48ea074b39d9ce0e64731)) else (if page < 15 then (if page < 14 then 0x627b129886c4061e30e9862c2f616308d842ba45cf2e51720b8b5c42e016eeb6e5b3291d482a37519a8c1452a2650c285941c9f94f9a7b526e93449824bd25a92a494249d24a92126b93549a84d226793309924c826313107923c71e30f147863bf1de0eec7743b7 else 0x7403981b20d614905b82440ef06ee51b26992dc94511e6f5374965cb1e58b28394049f24f11f08f6c7963c11d88c8c61a30317d8be45e60cf06382fc17a0b6fc37d9be99f42f967c4b9d1cdae6c735399dccae647313985b3cd9b6cd3665b2ed956ca3649b22d8f) else (if page < 16 then 0x78e3c69696d7a78c355d562aaf5f32a21932a99491a360d560003da9facfec5903e010a4a4051e99bbc890007c7268495dacc8eb6b023751a23781b090e885835925412506b4427255926c92449021e90c81d60e90738f047703671af0d701b80da06c04cc1f60ea else (if page < 17 then 0xb26591ec8166ab31596ac775bfaded6eec8d63eb1ed7eeba75c6ae2d6fab795baae65702b6d5696c249c691f48e5aa2d6e80f16fa02a77e1790bb9eca7767a8982844cf2e795494a064f7279d16b8b1c5a24d732e928c48a2411b78db445a43721988cc6ca0b1057 else 0xa369a254ce69b0122245644f443aede42f27792c13e1daea7806b9ce1670b1724befdf7afbb867c2ee15f0ab852c0060070717f4bf9dfc2fe378fba7dd42f1b77cba0dd6ee7b768b9f5d66d5b6acb52daa6daf63fb4258f2c237afb6edb56d976c5af15df6de16ef))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0x50f538105ebd0283295aa121d6430b175e7af3ca69d7ac9d31dc1f4111e9c35ec259a40d43e88a7b2d8754e761e48747886cc1d362c52c08ae3d4884a551118c3773e174cd20a7047f9a19a364701b7a18928e7b852dd76cd26e838203638d28f924d71a60d1b46b else 0x8d74088af454f94e95d9dd499a47abb9d0594608898cb2c2ef4b76c0762bd0f1584e41c91533f127553f1a60d350060e1dd9a7e545fd951de0cbf4668c5862a99241a58909c738a74c3bb5b4d34234f226513530d3cd8a82c354f527429da5c0508a7a5d5dd600d7) else (if page < 21 then 0x9e43971d1cc8b64532314faa7e3ea24712349193ce1fa4f64f1778b36d5b68bd7960ccb265b21590b4eae759547ca46513285941c9fe4fb273938c99e4cb25f92cc93a2b27456e438a0a95cbca5ca34b2b906f4f853e2ee69ee83966b36a98f693f53aa6ca8c4910 else 0x7f94874ce89657f68620d355c18841a6404685520c2f15db8e881c2d88e57432d4d82780b7149ea01508031490f486a43120e905482240920239d1cd8e5c72c0010138099342b320440aa05442a91558a9c53e092048026812e09d04a8ea497a05ca464f0a7a33d3)) else (if page < 24 then (if page < 23 then 0x654cea9b260aaad958665a403301cbfa43480ce68919eabbcda86523091b6241c6023d5937271d867328598561b9b2b295876c9f9f32a61a5244c6089c827bf20794f32f58989647710640dbd2a9491004c268676ae3d6b617d201737528ce421d73cd47fed7c565 else 0x40c205cd2adafa3a8b2e40c7f24c8c82c0084532b72276be250e353143c8482e1af80af1a00d091d7d851626e79337871589145775abf968b4a6e8d8226ca9a6c04dbbfb2f049d36899179dbf5e19e2a9b522f1af904d89da5cc541ab9af4630356a3a317e8e5561) else (if page < 25 then 0x14c2174e6b41b9ca2f2c66c0c215cd80853b467450d40065c381197ac5592e01200e4df485c0b9768aba1a1e50c226a7a11fad646af3975ab954052fb11ea6e1733f24e1913ebcf44e58258d0c6b6aa169a3f07cf33842342e1097574c4f10cec88591cd728ac31a else (if page < 26 then 0x80e0485d637796d74ab031d64f9c98af91e057da641a80a956e3416a28cef06c20cf0f3603c2bb1c51e74f23929c39e1fa1fe100af68ace85739805d0c128b62b562710ee6b4bceca3acdedcd0da7b00656132d40a735198094cc3a380631900836683b24da15622 else 0x6484b3d104b0f45901f68a752cb744d6e53678b43058dc57a4868a0dc1056f1fc96dd0aa8d078fb7a44383012aab7abc39227055829d89ac171518a9496e4b5700a5583485842ccb938c165d75b161157cc68d5fc3e69f622b610e90728694b4c71b7291a874a38d)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0xa44101009a91604102028e244e80ed4bd17844f2282911446f94b0c469c098b9c67fa9ea9c4036b7ebf71ebc14c81511a6de2f751a9535001ea17023dbdd99105447799dc57113a319b1f69ad6f6b51a3b881eb9f15646d2acb5faa9f2302354f618103afa978d5a else 0x692008822812553f84547412394e64094a0a1717d3a2a81e607f03c05ad11a9bd076c3d96523f27e2c43d05d45c51d01e42e530c0b619261f00f08d2d1cea70d437d50609d563755b451760ed38e9c954940f465ca6d819e9c607e92e0ffa95ef78adc80eddc604b) else (if page < 30 then 0xb75323cf4901b9c6d4d28888b6a27daa26073ba2bf3fd25eeb5da31c37eaced56757ba8ec0e865338b3f929264a57143ce200402315d6e21170dba6f813d4b24e0660022e8953ed9e0cefc8dd20d1de932c2468a7455a13906085b447223dd24bdc5f2576ab60a55 else 0xdafed4f6c5bb0dc16d0b7cbc1ed95ef8b693b4ae0beddf777af9d3f679b529a81ce7e53f465950d136a3341d94cd14e9e7469a86d4b69d192288ba2840d609afa0a2f3ab5d58eb39faa20d09e85184d1a9e8a48106acb43514aba3609be5ddacf675e25146d668a4)) else (if page < 33 then (if page < 32 then 0xdde6d0360bbdcda8ef27773bb5d93edc3759b29dd16dd7621b9adffee2f66fba6d8d6e137b5b92d8c6ff77afb11d856c2f77fb5dd6a6b3f625c2ed8eec3f825b71d97eefb7bdb64dc770776edb4ce0c706b6f7b61dec6ef76bdbc3d686cb775dad2d8beeab6fdbb4 else 0xedb7b0fe21ecdf617c4bd7ded5f4a75bfae1d71eb9f1ebabbd61eadf4b7a93d17ea5f37faafd5ce6f75978edc63e46f59f8afcaae66f19b8abd59e8f73efa19cf6e59f523ad3c7be92f30f961d26e8a73bf9cdc42e2672cb93dbf4da2efe758fb23da0ec935a7c0f) else (if page < 34 then 0xed9fbd7bafdd6f51767fcf3d9af2b77cfca7edaf4f79b7c53e27f15776bcf7ef3f687ae7e07e55f4efa5fdfbf00f50792fc8fe45edf7913e23e43ed0f7ffde9e33f1a77dbc41ddbf47f87fdd3d81f01780fc43eccf657b27dd5ebff77f843d83e2ff73f6d3e39ec0 else (if page < 35 then 0xf6a75ffc11f13f037b8fb53dd0f057a1baf7d8ff8bfb4bb19d7aebcf613cc5d7eec4765bc95f0cf5c7a63c4dd97f26f7f3c31e1dec2fa73bd1da8efcf7ebdfdeffedef63bcbfd86f3ff763d5be4ff2e7b47e31e7af1cf9b3d49df8f23764fbd9daff51f6bbbc3dcd else 0x3e3bd7cf5379a7c3ddf5ec977abd37dfef7dfad7cefe4ef32f9bbb95eb4ec87ba3b4fe88f04f82fc35e80f0cfb77d6fdf4f777b97d43e99f07784bbb3db7f0b79bfdbde31f1178b7d07f07f877ac3bd7e7e))))))
  (v >>> (13*(i%64))) &&& 8191
def outRef (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 3 then (if page < 1 then 0x1a47483b07a3509b51730006a7a50a88925e27ced0143ca7d01e08234423464a1247c5404b0782102547ca940382d0c0864a3029d0189d5a25a8662ea604b38df838004179600880f8018308da3d00cccd80d4183f06183b else (if page < 2 then 0x570180378ad4d8b4c891251968787d1f14847e49481f1da75c7282125c3907788c22822cdb81d1b2310910251ee42c421c43548685a8c50f21341b16105e610a58a44ec8880a987338a3c1209023257d0a0130081a84a2fe else 0x34a14c0f02d0140c0218410d8064428873e6380228a30e226c850cd30679c600b85c22b16105f40e1203804a1ea2c4f2047124280ada0d14a8dc2b921208130399ff2561703f9031b605ceca88512328278aa330ac43103d)) else (if page < 5 then (if page < 4 then 0x404994d2034460150b70a91300c4901cd15c7c8271ac088298c91182702a1410a22d07d4e9a60174910ea8915f49f56e2bc1c46c43f0fe0549c8e380e46a78c0b037304b54289db1a6218450c81661680807b2a44e90d866 else 0x47e148139e0142ab8bc98c520825499f60465d51b0490060050c8462d89d06111f1027002c0d13da3d927a2121c6b4370f84dca44672c838a0e43ba5d052268f30630747383280b0240c80c01b0340200600f2344c4e41cb) else (if page < 6 then 0x5948811e1514e28f4aea665024f4dc82e0d0340f823a138a481f0500aa6f42122f0444a0088e6056a02b28072e21a4bf8af3d631c3e85d588b1d2c0d74142ad3508f012200f08263c4409310830b22d8000281d06650b2ff else 0x2dd4723204037c9526f0ac59d05b0305824d711ca2b88a84f00539261508963)))
  (v >>> (11*(i%64))) &&& 2047
def newAt (i : Nat) : Nat := let page := i/64
  let v : Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xcbdb5002d0043e2c10681546efc03429ecba29dd1798bb1b5e27449ed30c04999d9cd993382f4c81f8441d6d09453449a302242ecac5823500905862ee9f06b002b08439783e5d45 else 0x46b66b20b620f0ae248a8f72f9748e5d5ea13ec772eb7cb90abd73cbb021a1c88204127e5203ab08ecbb1a8f254ae3ed6fa5f4f99b6c42bc4ac92cba8260a24e4b162ef5cda57197) else (if page < 3 then 0xcbe5f2f97cbb8f2ea8cb518b21e63e5d3d97ae3ccf8a6a9211f0ea0d3b92e50583a2769a19614316f5744b2ef7cb8944441c526dc048a865c546833324680c5a3296a5da40b24f4e else 0xcbb632e02cb9d4431c2fc893f97cbe5f2f9734e5cdf97cbe5f2f43cbd90da6acbb6f2eb2c965f2f9745820c797aa65f2f97658fe4972cbc6558153ba1852c8ad65cb06200ca72ea9)) else (if page < 6 then (if page < 5 then 0xcbe5eed97cbb0b2eebcbe5f2f97cbe5e0597199af2f9747e44e366cbe5cf197cb98528f59465f2f97cbc0c8eeccbe5f2e67cb9e72f97cbc7f2f972f2b72e23cbe5f2e934652b2f97 else 0xaee5f2f97cbe5e7397cbe5e6597cbe5ebf97cbbe72f2bcb85b2ee7c765f2f97c065ca9972365ef3874ce5f2f97cbe5f2f97cbb0ef826cbe5f2f9728e5f2f97cbe5f2f97cbe5f2f97) else (if page < 7 then 0x8e5ed597cbe5eeb9732e5f2f97cbe5db597cbe5e3cf0cb96f2e3bcbe5d7efdcb8af2f97cbe5f2e4b02e5e8483cbe5f2f97cbbb72f97cbe5f2f38cbe5f2f972665f045255b3c3b97 else (if page < 8 then 0x4865f2f97cbe5ce597cbcd1cc2e59bc8e971cbe5e4797ade5c6c07554445e9d6952e9b3ccbe5f2f97660c513973765dc397728fb2f97cbc39e9978062307016ae5e2e5ccbe5f2f26 else 0x9f89ef57dcbdc32f974b4c5a797cbe532efbb40e72f97cbe1b2f97cbe5f2f97cb93a417ecb9db2f976096a5b97cbd046a45cb8a30397cbe5d3003c6d4e6d9751e5f2f970cbff2f97)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0xcbe5dbd97cbe5f2f97cb93f2f2acbb5af797c846c747bcbd472f97cbde1fd97cbd272ee4cbe5e2997cbe5f2f55cbe5f2f97cbe5f2f9790e5f2f97cbe5f2f97cbe5f2ee2cb9cf2f97 else 0xcbe5f2edccbe5f2e7fcbe5f2f97cbe5d0597cbceb2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2e209adba3537256572f97cbe5d0e88cbe5f2f97cbba6ef62) else (if page < 12 then 0xa01032f97cbb7f2f97cbe5f2f97cbe5f2f97cbe5f2f97cb8532f97cbe5f2f97cbe254f97cbe5f2eddcbe5f2f97cbe5d9d973d65c2f97cb84b2f97cbdff2f18ab65f2f57cba972e0d else 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97c604f2e38)) else (if page < 15 then (if page < 14 then 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97 else 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97) else (if page < 16 then 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97 else (if page < 17 then 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97 else 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97 else 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97) else (if page < 21 then 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2e1bcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97 else 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5ec397cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97)) else (if page < 24 then (if page < 23 then 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97 else 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97) else (if page < 25 then 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97 else (if page < 26 then 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97 else 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97)))) else (if page < 31 then (if page < 29 then (if page < 28 then 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97 else 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97) else (if page < 30 then 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97 else 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97)) else (if page < 33 then (if page < 32 then 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97 else 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97) else (if page < 34 then 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97 else (if page < 35 then 0xcbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97 else 0x32f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97cbe5f2f97))))))
  (v >>> (9*(i%64))) &&& 511
def seedCode (i : Nat) : Nat := let page := i/64
  let pair : Nat × Nat := (if page < 18 then (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xfc06e02700bfe037019805e640b203900e8068033011004a5e12d9784a65c0ae01f00c005e02a013003a5c0ae03700f806002f015009a5c0ae03700c005e02a013003a5c0ae03700f806002f015003a5c0ae03700f806002f013003bf017809c01fbc07e02f015fe02f015803e5a1299602b007803001680a804800c9602b00d803001680a804800c9602b00d803c01800b405400c9602b00d803c01800b404800cda03d0168036b407a02d012ed01e80b404bb405a02b006ed01e80b4057b405a02b012ca80d403a01700b00560220055581ac05e02bab03580b40575603b01680aeac05e02d015eb01780b4057d80bc05a02b948467c81a40720299402a007003001480980480089402a00d003801800a404c0249402a00d003001480980480089402a00d003801800a404c0089402a00d003801800a4048008a903480a4013520690148096a40d2029013e9014809c04b26053019806c028013808800d26053019806c02e013808800d4e037014809f380dc052027a701780a404fb80bc052027a905280a404b24052019006802c01280880094a0290128017280a404a005ca02d0148096d014809400b1802c00e004001900b00500113201900b80562c09602b00d8030017009001ab80dc0320179904a806402b2a05500a8016a807402a005aa01900a8016a8074032015e806402a005,0xf940f670f3a0ed60ec00eaa0e460de20d7e0d1a0cb60c890c5b0c2e0c180bb40b500aec0a880a5a0a2b09fd09cf09a10973090f08e008b108820853082507f807e207b4075006ec0688062405c0059105620533050504a1043d040e03e003b10384035502f102c202940266023901d501a60142011400e500b60088005a002c0000) else (0x28c0c60330158090047021001b3815c09e047ce057024811eb813c092047c502a811400b8a04d0228016a813408a005aa04902280166812408a005aa04d024811682137a084be8212da084a682119a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101f00e0060020a0030010004101e00e00600208102080f40430407e039010cfc27b3f093cf817c07e01f80e806c02e00f7f01f80bc03f7e03f01b80bff80fc06e02ffe03f01d80befc0fe04101fff02080fc03f7e04101f80bff810407e02f8203f017807efc08203f01bff02080fc06f0407e03700fc101f80dc05ffc08203f01dc101f80ec05f0407e03b01bcf017807c01e80e806802c00e5e810407a02dfa04101e80b6080f405a01d8203d01d80b6e40f2039014f901c80a40337207902080e7c8104072019f204101c80a7c80e406e029f204101c80de6e1299b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016ee037013805edc0ee03f01bdb80fc06e017ee03f01b805fb80fc06e027,0xd8a0d260cf80cca0c9c0c6d0c3e0c100be20bb40b860b700b5a0b440b2e0b180ab40a5009ec0988092408f508c708b1089b0837080907da07ac077e074f072106f206c4069606670639060b05dd05af0581055304ef04c0049204640436040703d903aa037c034e032002f202dc0278021401b0014c00e800ba008b005c002e0000)) else (if page < 3 then (0x55c25b57094d581ac07602f01600ae0520235581ac07602f01600ae05200b5581ac07602f01600ae04600b6b81dc0be057ee057029811eaa141aa84a6a80d403a01700b00550290112a80d402e01600aa0520220052a80d403a01700b00550290052a80d403a01600aa0520220052a80d403a01700b00550220053a81740aa045d503a81540a7d40aa05300af502a814c08bd40ba055029e9816c0ae053d303981540a7a605b02a814f4c0ae055029f302b81540a76c0ae055029d3c29b4f0a4d3c2834e06701b80bc050027812808d4e06701780a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801dbc0be04f007e781bc09e047de05f027811f7813c09600fcf02f813c0973c096047007ef028813c08f4d0a4d342834d094d342334c06601700a004d02501100194c06601b00a004d02501100194c06601b00b805002681280194c06601b00b80500268110019b409a04b022e7832c09e04bd605b027812f5813c09a04bb604f026812e92141a484a69006802c01400920460220023240d2049004e481a40a2049c9034812408b920490238027240d2049023e4812408e045a3849ef815c09e047a303180cc04e024011c084006,0xe0b0df50ddf0d7b0d170cb30c840c560c400c2a0bc60b620afe0a9a0a360a0809d909ab097d094f092008f108c20893086508370821080b07f50791072d06c906650637060805da05ac057d054f0521050b04f504df04c904650401039d0339030b02dc02ae02800252023c022601c2019301640135010600d700a8009200640000) else (0x5b424f6c07601f00e006d03501900596c07601f00da06a0320130059f40da04d016ed032813405bc40da04d016fd03881b405bf40e206d026f1036819405bc40da065026f883a40e2069f206902480a7a40f2071034f903881a4053e40e2069024f90348194053e40e2069032f9034819c053e40e2069033d842af610aad8429f610a6d84293610a0d8426f61097d8425b61094d842336004001840bc05c02c01400416007002000c205e02e01600a16007001840bc05c02c01400416007002000c205e02c01400416007002000c205c02c0140041be07f02f813f7c0fe05f02bef817c0ae04fbe057027807ff817c0ae04fbe05b02b813f7c0fe06102fef81840be04fc205f027807ff81840be04fdf030817c0af840be05700fff030817c0af840be057027e102f816c09f840be05b02bee81740aa01dc205d0268077e81840ba04dc205d02a8077e81840ba055c205d02a8137081740b604dc205d02d8156ae155ab853eae14dab8506ae12f,0xb6b0b550af10a8d0a5f0a310a0309d509a70979094b091c08ee08bf089108630835080707d907ab0795077f07690753073d0727071106fb06e506cf06b9065505f1058d052904c5049604670438040a03dc03ae037f0350032202f402c502970269023b020d01df01b001820154012600f800ca009c006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0x17807c02000f20740340160071e40ea06901cc081e40ea0398103c81d40d3e40ee06901cf903b81d4073e40ee075034c081e40ee075bb03d80fc07703901980ac036f703c81dc06fee07903b815fc81dc0ae037f207703380dfc81dc0ce057f703f81e40effc0f207701bff03c81dc0affc0f2077033f903b81cc06fe40ee07302bff03c81dc0e77509fdd01e807c03a81c80c805401a7a81e40ea055f20750328157d40fa07903afd03c81d40abe40ea07302adc42c3710abdc429f710a6dc4293710a0dc425f71096dc42537108cdc010007103701b00d00500185c01e008003881b80d80680185c01e008003881b80d80500185c01e008003881b80d00500187881c40d2051f103881bc0a3e207103781a7881bc0da069b703b80e006f035019809c02eb703b80fc06f035019809c02eef037813c05fde07f037813ff81bc09e02fde06702780bff81bc0ce02ffe06f033813f781ac09e02ffe06f03580bff81bc0d604fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f033813f881bc0d604f,0xc6d0c090bdb0bac0b7d0b4f0b210af30ac40a600a310a0209d409a609780949091b08ed08bf089108630835081f07bb078c075e072f070106d306bd06a70691067b0665064f06390623060d05f70593052f04cb04670438040903da03ac034802e402b502860258022a01fc01ce01a001720144011500e700b8008a005c002e0000) else (0x36414209904bec826412e0959904b821c02fae09904b821edc132097043cf826412e087b905a826412ba80b404e025412408400a5a826412a015d505a826412baa09d04c8256d413a09904ae602b013808d04502100198c0a604b0238110087003404102079020c081e40c20418103c81c4083020790388186040fa079020c081f40f20618103f81e40830207f03c8186fe179bf85c6fe161bf855efe141bf84defe12fbf84a6fc0fe04001fc0f4076037017afc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbfc0fe06f01fff81fc0ee03ffe07702f80fff40fa05d01efe81f40da03dfd03e81b40bbfa07d03a80f7f40fa07502efe81f40ea06dfd03e81ec0eb7a07d01f80f807b03901a80b57a07d01f00f60720350168075f607f03d81aff81ec0d605bbc85c6f2161bc855ef2155bc853ef214dbc8526f2141bc84def212fbc84a6f2119bc03e010007903b01d00d0058bc03e010007903b01d00b0038bc03e00f207603a01a00b0038bc03e010007903b01a00b0038,0xc520c230bf40bc50b960b670b380b090ab30a840a550a2609f709a1094b091b08ec08bd088e085f0830080107d207bc07a60790077a0764074e0738072206be065a05f6059205630534050604d704a80479044a041b03ec03bd035902f502c602980282026c02560240022a021401fe01e801d201bc01a60190012c00c800640000)) else (if page < 7 then (0x2f416a0b3052f902e816c0b30510248065e60b505980cfcc1760b5059db82d4166033f305b82d4167760b705a82cef81600af055029811c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbb817c0af055029811c02eef057829c05fde0af055829efc15e0ab053f602f01600ad0550290059d80bc05802b415408c0167602f01600ad0520230059da0ad0558236b41560a5046f682c415a0abea05d02b81580ab051022ba81740ac055828811402aea05d02b81560a204500aaec15e0ab015f582ec15e0abeb05d82b41575e0ad05580afac15e0ad055dd82bc15a0abe805c02c01520a60520222e01600a90530290110028e805802a414c0a404400a3a01700a90530290110028e805c02c01520a604400a3a41520a5014f3829c10e027b7053821c04fce0b7053821ebc14e087013f382bc14e087b7057829c10f520a7043809edc1520a7043d782a414e087e405602a014a0a20420093901680ac0528288108024b5056829404bca0b50568296d41520a5012f282d41520a5ad054829404b6a0ad05482977817c0a004f825811c01ed805c028013209604a0222e014009904b0250110018d8050026412c09404400636017009904b0250110018d805c02801320960440063601700a004c8250110018d905c8284133b209904a80676414209904aec82e4132097,0xfb60f870f310f020ed30ea40e750e460df00d9a0d440cee0c980c690c3a0c0b0bb50b5f0b090ada0aab0a7c0a2609d0097a094b091c08ed08be088f0860080a07b4075e070806b206830654062505f605c705980569053a050b04dc04860430040103d203a303740345031602c0026a021401be0168011200bc008d005e002f0000) else (if page < 8 then (0x3641a20c9063f4832418e0c5d9064831c18b920c7043811f9c1920c7043eb832418e087cf064831c10fca0d50648317341920c5022f283341920c5d5066832418b0006082f81780b80580282000c105f02f01600a00204001820bc05c02c0140040fe06002fc1740ae04f00fbfc17e09f01fff82fc15e09fff05f82dc13f7e0b705780fffc17e0b7057df82dc15e09fff05f82ec15ffe0bf05d82defc1760b7057ff830417e03fc105f82bc13f820bf05b80fffc1820bf05be082fc16e09fc105f82ec15f820bf05d82dff417a09d01efe82f416a03dfd05e82d413bfa0bd05a82b7f41820bd04efe830417a0adfd06082f416bfa0bd05d80f7f417a0bb05afe830417a0bbf806002e416c0b405400e3041720a904cdc82d4152099c105c82d4133720b70548267041720b704cdc82dc16a099be05c02dc1640a604b00dbd817c0b805b82c812c036f605c02dc1640a604b00dbd817c0b805b829812c036f605f02dc1640a604b00dafc16e0a701bfb82fc16e0a7bf05b82cc14fe80bc05c02d41640a401a7a02f01700b50590250069e80bc05a82c814809401a7a82d414a095bd05a829412bea0b50598256d41660a504ade82d4166095,0xdbe0d8f0d600d310d020cd30ca40c750c460c170be80bb90b620b0b0ab40a5e0a2f0a0009d109a209730944091508e608b708880859082a07fb07cc079d076e073f071006e106b206830654062505f605c705980542051304e404b504860457042803d2037c032602d0027a024b021c01ed0197014100eb00bc008d005e002f0000) else (0xdf06b833c0bfbe0d7067827ffc1be0d7067ff837c1b60cfff06f836c1afbe0db06b833ffc1c20df02fff83841be09fe106f833c0bfc20df067827ffc1c20df067f0837c1ae09fff070837c1afc20df06b833ffc1c20df06df0837c1b60cfe106f836c1afc00dd06d035019809c02e7e837419a05dfd06e835419bfa0e106e8177f41c20dd04efe83841ba0cdfd07083741abfa0dd06d8337f41c20dd06df08364192099d906a8324133b20d70648267781b00d7069031812c056f706f835c0afbe0d7069815fd01b80d806a8348128054f406e03601aa0c404a0153d41aa0c504aea834c18a055d5069831412be60d7069814fcc1b60d7069f9836c1aa0d3db06b83541a7dc0de068033c1940c60476f034019e0ca063023809ddc0d0067832818c08e0277703781a00cf063023809dde0df067813fbc1be0cf065f6034019a0ca0620230099d80dc068033419408c0267603701a00cd06202300999a0cb06282377419a0cb062f5833c19604bcf066832c097d60cf066832fa01b00d00648318188088d8068032418c0c40440123a01a00c90630310110048e806c03401920c60440123a01b00d00648310110048e906c8324093d20d90648317a41b20c9063f483441920c7,0xe300e010dd20da30d740d450d160ce70cb80c890c5a0c2b0bfc0bcd0b9e0b6f0b400b110abb0a8c0a5d0a2e09ff09d009a109720943091408e508b608600831080207ac0756072706f806c9069a066b063c060d05b70561050b04b504860457040103ab0355032602f702c80299026a021401be0168011200bc008d005e002f0000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0x3fc1ee0f306bfe83d416a075fd07a83540ebfa0f506a82d7f41ea0e505afe83d41ca0d5fd07a83cc0ebfa0f507982d7f41ea0f306afd03d81e80f306902c80e50007883b81d80e806802c2000f107703b01a00b00384001e20ec0740340160070f107482c40e3e20ed07481c7c41da0e9058c041e20ef038f883bc1d2071f107783a41630107883bc1d3e20ef07683a7fc1de0af037ff83bc1ce0afff07783ac15fe20ef05781bfc41de0cf037f883bc19e0afff07883bc0dffe0f107782bffc1e20ef067f883bc1ce0aff1077839c19ffe0f1077839fc41de0eb057f883bc1d60cfff07883bc1d70107e83c41dbfa0ed06682b7f41da0e5056fe83b41ca0cdfd07883b40dbfa0f107682b7f41e20ed066fe83c41da0e5fd07683ac15bfa0ed0758337f41e20ed075fc03c01d20e607202a00d1d20c905481a7c41d20c9054f483941920a9f10748394193d20e706482a7c41d20e7064fa03b01d00e506202900c90007083781b80d80680282000e106f03601a00a00304001c20dc06c0340140060e106f83740c3fc0e006f83681ac09e02f7f037c1b40d606702780bdfe0df067817ffc1be0cf04fff837c1ae09f,0xd760d470d180ce90cba0c8b0c5c0c2d0bfe0bcf0b790b220acb0a740a450a1609e709b709880959092908fa08cb089c086d083e080f07e007b107820753072406f506c6069706680639060905da05ab057c054d051e04ef04c004910462043303dd03ae037f0350032102f202c3026d021601bf0168013900e3008d005e002f0000) else (0x35e02ed682b35a02cd582ab5602ad482a34e0a6d3809b4a0a4cc80632e096cb805b2a0148003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03541a80d306903301948083f81f00f007003001010107e83c41830107e83c41c30107f83f41c30107f83f41e30007f83e81ec0ee06f02fa000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40ee06f02f80fdfe0df05f81fffc1de0df03fff83dc1be07fff07b83bc0fffe0f7077837ffc1f60df05fff83ec1de0dfff07d83dc0fffe0fb07b83be020ff07b81fe020ff07b83be000fd07d03d01d80dc05e4001fa0fa07a03b01b807c8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f2020fd05e81f7f41f60ed05efe83ec1ea0edfd07d82ec0f7fa0fb06d81eff41f60eb05dfe83ec1e60bbff07e83ec177fe0fd07d836ffc1fa0fb075ff83f41f60f3fe07c03dc1e40e606b01dbe01ee0f2073035816c076ff07b82dc0effe0f706b81dffc1ee0d705bff83dc1ce077ff07b839c1afee0f306b82dffc1ee0f303bff83dc1e60b7,0x120a11f411de11c811b2119c11861170115a1144112e1118110210ec0ef40cfc0b040aad0a7d0a4d0a1d09ed0996093f08e8089108620833080407d507a607770748071906ea06ba068a063305dc0585052e04d70481042a03fa03cb039c036d033e030f02e002b102820253022401ce01780149011a00eb00bc008d005e002f0000)) else (if page < 12 then (0x1960c104c812c082019c9060826409204100cf082fc13206101f8067f416e09903e80dc033c20b704c818406e019f105982640e203300cf082b413206101680678415609903080ac033fa0a904c81f4052019f105482640e202900cf082a413206101480672415209902480a40337e0a904c80fc052019b7054826406e02900cd782a413202f01480672414e099024809c033c20a504c818404a019f107082540e206100af8832412a0710248057c415209503880a402b008203fe0feff81fbfa07cfd83ebf20f8fb81dbea0f4f883c3e2070f783bbde06ef483a3c20e0ef817bba0dcee8173b2058eb835baa0d4e9834b9e0cee7813b9a0cce68133960cae5812b92048e3811b8a0c4e28113820c0df82fb7e03ede82f37a03cdc82e372038db82db6e036da80d3660b2d980cb5e0ae,0x97d093408eb08a20859081007c7077e073506ec06a3065a061105c8057f053604ed04a4045b041203c903b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xfd07883840fa071030fd83c41c207b0388187fc1e20cf03f81c409ffa0f106781f40e204ff1070833c0e2061027f0835c19e06102b813fc41c20cb0388184097fe0f106481fc0e2049fd07883240fa071024ff838419207f0308127f41c20c903e8184093e20e106481c40c2049f106f83240e205f024f0835419206102a8127c41a60c9038814c093c20d306481840a6049f106783240e204f024f0833c1920610278127c41960c9038812c093fa0f106081f40e2041f507883040ea071020fe838418207d0308107c41c20c10388184083e20df06081c40be041f106783040e204f020f0833c18206102781075c19e0c102b813c083e20cb06081c4096041fd06483040fa049020f883241820710248107841920c10308124083fa0e105b81f40c2037e105e82dc0c203d01bfe838415e07d03080bfc41920af038812405fe20c905681c409202dfb07882ac0f6071015fe838415607d03080af841960ab030812c057e20df05481c40be029f106782a40e204f014ff832415207f02480a7f41920a903e8124053e20c905481c4092029e106482a40c2049014f8838414a0710308097ec19e0a503d813c04bfa0c105281f4082025ff07082640fe06100cfe838413207d0308067c41c20990388184033e20df04c81c40be019e106b82640c205700cf0835413206102a8067841a6099030814c033fe0c904c81fc092019fd06482640fa04900cf883241320710248067841920990308124033a60c904c814c092019f106082640e204100cf0830413206102080674c18209902981040339e0c104c813c082019,0x124011f711ae1165111c10d3108a10410ff80faf0f660f1d0ed40e8b0e420df90db00d670d1e0cd50c8c0c430bfa0bb10b680b1f0ad60a8d0a4409fb09b20969092008d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 15 then (if page < 14 then (0xfe05701f805de00ae03800bb8015c0600176b02b80ac02ed4057015005d9c0ae02700bb3015c04c01757010c05d800ae02000bad815c0360175a02b806802efe05601f8059e00ac03800b3801580600166b02b00ac02cce0560138059980ac02600b3001580400165b02b006c02cb405600d00595c0ac01700b3f815007e0147802a00e0028e00540180051ac0a802b00a3501500540146702a009c028cc0540130051500430146002a0080028b605400d8051680a801a00a2b815002e0145602a0058028fe03f008fc00e0023e0030008f580ac023ce027008f00080023b601b008ed0068023ae017008ea0050023fe03f004fc00e0013e0030004f580ac013ce027004f00080013b601b004ed0068013ae017004ea0050013fe03f002fc00e000be0030002f580ac00bce027002f0008000bb601b002ed006800bae017002ea005000b,0xa2009f109c2099309640935090608d708b508860857082807f907ca079b076c073d070e06df06b006810652062305f405c5059605670538050904e704b80489045a042b03fc03da03b80396037403520330030e02ec02ca02a8028602640242022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x250068016a00d002ca009002d401200587003c3002c600598016c00bc08ddf890c237e8bcf698b27fc0f003f01c3f81c007e0307803800e0060fe06b01f80ade00d6038015b801ac06002b7f03500fc054f006a01c00a9c00d40300153581a805602a7f03380fc04ef006701c009dc00ce030013b5819c0560276a03380a804efe06601f8099e00cc0380133801980600266b03300ac04cd406601500999c0cc0270133f80fc043f0038010f800c0043d602b010f3809c043fe06001f8081c00c00300103581800560206a03000a8040cc0600130081800430207f02d80fc036f005b01c006dc00b603000db5816c05601b6a02d80a8036ce05b013806d980b602600dad8086036c005b010006dfc0b403f00d3c016807001a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034b402180d30016804001a5b02d006c034,0xa320a1209f309d309b4099f098b097809660955093d0925090d08f508c6089708680839080a07db07ac077d074e071f06f006c1069206630634060505d605a705780549051a04f804d604b4049204700441041203e303b4038503630334030502d602a702780249021a01f801c9019a016b013c010d00de00af0080005e002f0000)) else (if page < 16 then (0x7b01f80efd80f4077e80ec057e80ec067f80f4077c4082031e2031014c101880a6080c405b880b40530406202fc405e029ac047840820218202100ce101080760808403b0404201fbe03f00ffe01f00bdd01e8077d00e8036e807402be807402bb605bbb01dcf807ed80769804f440a362031a1010d1018d1010e2021a2009840134401b0803740134401f0803fc013e00d8f007cf017803e7807c01f7807c01f1a00d9a02d006cd0068016d0068017a00d002cb005d600b92029004c900c8026900c80264802400b4802400b900480162809400b2805400b1401a005,0x6e306c206a1068106610641062005ff05de05bd059d057c055c05490528050704e604c504a40483046304420422040103e103cc03b703a2038e037a03650350033b03270313030002ec02d902c502b202a1028d027a0269025802430222020101e101cc01ab018a016a014b01370124010300e200c200a100810062004100210000) else (if page < 17 then (0x688236c411b4208dd1047d8823e8411f1e08dcf047821ebc11e0879f047821f3415a08dcd04e8236b413a08dc904c82271c14e087c704b821e9c12e087c7047821e9c11e08797047821e8c10f260878b043c38217a81cc067d40e6053f6075039f703a81cf5812c057ec0d602bf606f035ed035812fd81b40d7dc0ce027ee067023ef033811fb81bc0cfa40ce027de069033f50328097a819408bd40da065ea069032f981cfac0d7ce067e5032fb02d812ed814c097740b604bba05b029df02e816f881840a3c40a2049c2051024f102881370814409b4409a049e2051027e1028813e8813c0934409e04d8e0438a043,0x77f076a07550740072b0716070106ec06ca06a8068606640642062005fe05dc05ba0598057605540532051d050804f304de04bd049c047b045a0439041803f703d603b50394037303520331031002ef02ce02ad028c026b02560241022c021701f601d501b40193017201510130010f00ee00cd00ac008b006a0049002800140000) else (0x7e83c41dc0e806802c00e1b00b7050026412808800c7883241520a60520220051b00b7054828013209600c7203501980c804201100480140060027f038010007f03b01b80c205e02e016007c0208003c41d80d005801e40d2029bf03f810007f03c81b80c205701f5801c008003c81840bc05000cf9834c167f60f3059fb83cc167ee0f3069fd83dc1e7d60cb055fd83ac197d20e7053fb83a41cfde0e9073f2831414bea0e5062f6839418bd20e5062f983afcc1cfe60e5eb072f383976c1a60cbdd06d832f7c1ba0dbf10688327841a20c9d106683274419e0c9fb05d82ceec1660abbd05d82aef41760b3f106082c7c41620a9f105882b6c415a0a9f105882bec415e0a9b105782b784142099c105082668413a099a104f82677c17e09fdd04e8236f413a0959d04a82376817409e04e0248115b60bbdb04fdd827f6c13b7609dd0058028011c08c0446882c744143620a1,0xa970a4109eb0995093f08c3082c07c8075706f306d106af068d066b06490627060505e305c1059f057d055b05390517050204ed04d804c304ae048c046a04480426040403e203c0039e037c035a0338031602f402d202b0028e026c024a0228020601e401c201a0017e015c013a00f100dc00c700b2009d0088003f002a00150000)))))) else (if page < 27 then (if page < 22 then (if page < 20 then (if page < 19 then (0x1d00d506803241700b0054822010e0480144001fe0fd07a03981c80dc05e021c0f9e00c004001c40d0050027810407003701800bc041fa0cd05e02c015a0a40167c035010007903b01d00d005c02c0154088014e706482e01600a9044021c0510007e83e81e80f106a83340f99e0c9053025811008700358418008002080f80700300107f83c417c0b005782a410e02ebf03f81c008003b01c40c005702780fafc0fd07883b01d00e006802c010007603801800ae04f01f7e83e01e80f007603801b80c005e02000f9a00cd05682a414008e04470035010007403081700b00550280110040014c9063821c0ac04eb604b01d80ac03e01c00c804c01e00c005a02400670033810006e03081780b0050027811804000e8003f41e80ec05e02ac13c09c04902280f99a0c905802b414008e0445901c80d4066032010807403401980880253303901a80cc064021008ba01b00d006482e01600a9044021c090028f807002000fe07903401840b005702800e00410007e83041700b5058028008203fff06d030417e09c049022ba01700b505682a4110028fb06f82fc1380920455d40e406a0330190084022fe07703801ac0d0067831817e08e02f013a5c0fe07883bc15c03e0178098013d20d9064829812c08e044021c00dfe0ee05b82bc1520a604380bbf81ee0d603c81de820ae03700f806002f013003a8209c02e00f004001d00a0033a01aa0d00648318110048fd07883b41680a50510210049f00e004001e40ec06803081780b005001c00823c10e04e0175f02e016e0b5053029412c09501b5c02d41660b0054829814009904b0220050018b805a82cc14a0a004c8258110018e506482b41520a604400a22e07203501980c804201170832413209604a0220031fc0f004001fc0ec07103701a00bc05001f00c3f819c08003f81d80dc05e028013c08c03e0077c038010007903b01a00c205c02c00e001371060020008203e01c00c0041da0b4052828810802d0126c832415009902e80a003bd00b8054829811e0880147f83f41f60e6072021f541920b805a826412c08800c7f82e016e0b2053025806de00e004081e4083720a904c80d8069c20c905c026412c08800c7603701a00c40600230098040a704200d8050027d806a830416a0a004c8220031b00d705b82d41320940440063fc1e20ec0740340160070,0x1abd1a3319b5191118bb182417c1175d170716a3164015c2150314791423138c135012ab12141189113310a910520fc80f310ec00e6a0e140dcb0d740cea0c790c090ba60b6a0b060aa20a4c09e90952092308b3081c07ac075606ff06a90612057b04f1048d043703e1038b034202df0289024d021101bb0158011c00b900560000) else (0x1d80dc066832818804cb803c010007103601a00a0041ab03580ec06102c015c09e04900b70035810007603081780b00570280118040016f406c03541a40c405a82640a94906b01d80bc05802b811802d7807c01f40f207603401600712e05701c409e03e017809bd00f807503901a80cc06402a0108068022a083e010007903a01a00b0038a0030010007d02080e005a0208003c41d80cf05802bc0e1d00d806483181880489402a00d003801b80bc052008da06082fc15e09c049022a820fe04001fc0ec06e02f00faf00f804001fc0f206802b8124071920c6057829812c0870036783341600a004e8238111928c420ba01d5581ac07f03981780b005702a811aac0d603b01d40bc05802b815408c045b003800fe07103081600ae05001068032418c0c404401e40e2069e006a01f40f206102c01540a00440100052000fd07d03b01b80b503e5c01e008003881ac0d00500185c01e007f03881b00d00500185a02100e804401e00e00480140060027203501980c805a02100e804401e00e004801540060020008203e01e00e3fc1c20be050027c13208700f5801fe0df06782000c20580280083b81bc0db068033c19a0c60475e01fe0f706b82000f206802c00e29c0ce03881780a004f02300be5c0ae03700f806002f0130087e015008003c81d80d005801c00c00520260047c02a010007903a01a00b003801800a404c008f005702000e206c028013c07c030017809bc01c008003881b00c205802b813c06002f0107e83681820bd04f02481151803081600ae03701480640290007083781a00c905002640c17807c02000f2068030815c070037bc03f41ea0b504001e40d005801c7e82e016a0b20520250069fa0dd03081775c1920b70548280132018b0038010007d030816009a020b001fc0f206102e01600a004f0105801c008003081780b8058b7c59304f027003c01c9481400600200070030011b40c105f82dc1380920454001fa0fa07a03c01d40e405e02b00f9c00d404001840b605802b81540a00440100053c41ca0b805a82a4110028ff06c035c1a40c604b015aa80d403e81e40c205802a81100290007e83e81e80f007503901b60bc05601f3c01da0ea07203301597807c02000f206802c015c082037e805c012005,0x19cd1984192018af181817b5175116ed1696160c15a8154414ed14a4144013ea1386131512bf1269123711c6114810d710740fea0f930f2f0ecb0e4f0db90d620cff0c8e0c2b0bba0b560af20a5b09c4093a08a3084d07e90785071406a3064d061e05c8056404f3049c045003f903a30325028e023801e2017100e6009d002c0000)) else (if page < 21 then (0x1c58dda0e403264e31182e816c03a01b63a31282d806d888bf20ae0176122f482b805d840bf60ae0175f82e782a0051798ba20a80145d02d2828813c02200f5e82df8288045798b7a0a20115d02d38288045700b2a09e04e00780396f0b4e09e00f5a62be8270039938c4a0ba01d64c31182e80758e8c220b401a6242fd82d0069848bd20ac0166c506d03580b4056ddc6c506d016b6383680b5b18d3a0ce02769f067013b811bb41c0060dde0e003076b07f01fbb51d0f771b1f631a7f621a774f19df4e19d726189725188f1117ef1017e70817a6fc1746d215f6c00e003f81e40c20570280083fc1fa0e106d8340140060ff07883041780b80578282ac0d603b01780b005702300dc0334102800c004000e0060023fc1ec0b805b829812c03f01b5c02d41660b0054829812a0880144001fe0f1076033c160070fe06702000fe07602f014009e04601f00be800c004001fc0820380178083fc1fa0f407882ec15a07cf106482e01520a60147602f015a0a405082300590007f83f41e80ec05d82b40f94006002000fe04101e00bc0417e07f02000fe07a03b017805ffa0f405c02d415a0a904a00d3fc1dc0b705802bc15208e0174a015007102480e0052024e805c02dc15e0a904400a3b817c0b0057823806e02e014809e000ff07883a01a00af0385ec0e406a0330190084022,0xf790f470efb0ec90e970e650e330e010dcf0d830d510d1f0ced0ca10c6f0c3d0c0b0bd90ba70b750b430b040ad20aad0a7b0a560a2409ff09da09c209aa0992097a0962094a0932091a090208ea08d208ba08a2083e07e80792072106ca066705f705a0051604b2045c041303bd035902f50291022e01cb0174011e00ae00570000) else (0x7e830417c0b80580280081fc0f607003601ae0ce063027812c07f02b013f601700b7050026411008700c7002d414a0600148096000c105e02dc1600a002052019009a04201a0094044012006802800db00d706082dc13208800c64831815e0a904b021f601aa0cd0648318110048d7064830416e0990440063c81dc0e406a032015c084022009002800c004a0030010004101e00dc060020a603f41c20dd036014009a0440067e83b016a0b005682a411802cbc02000f207303401600ae05501c7f83d81760b805b82d412c036e406a03301900ae055029810807402200f007002400afd070837417409e049022a000fd07d037017807c03c81d40ab2805401a008203701780a40114e084014009ea414e084013cc825c108017f505a81e40ebe20e9034fe83b40db1c07203501980c804e02100b804401e007802800d7703901a80cc064021008ade07203501980c80420115b40e406a0330190084022a381c80d406603201080453f03901a80cc064021008a7a07203501980c80420114ac0e406a03301900840229381c80d406603201080457b02d00e803c01c009002ada05a01d00780380120054fc0b403a00f007002400a9e816807401e00e00480151004802100a0044018009002801200600249c084022009002800c00492810804401200500180096107301d80dc068033811804d4105d01e807c03c01d80c80550805002200c004802000a0038018008002d5c0a0030010003801800897814006002000700300116102800c004000e0060022f2050018008001c00c0045540a003001000380180088c814006002000700300112f0420110048014006002000b290420110048014006002000b610420110048014006002000b4f0420110048014006002000b7f0420110048014006002000b410420110048014006002000b5f012408a009002ac915a4124012ad008a0420028009da8e820f203970307503981c806a0330193a11c5c1d40e6035019ba01c5c1cc066,0x169f164915b2154f150614af142513cf1386133012da124411e0116f110c109b10380f880f320ec10e5d0e2e0dff0dd00da10d7f0d5d0cb90c620c0b0bb40b5d0b060aaf0a580a0109aa095308fc08a5081b07c4076d070906a5061b05c4056d051604bf0468041103ad034902e50281021d01b9017a0148010900d7007e00320000))) else (if page < 24 then (if page < 23 then (0x7c03c010007f03c81d80e206802c014007002fe0469d0700183501980c505a011406929042015408802400c8030010005d706482dc15e088043ef835c19e0c105f82dc1380920457b03781b00d706482dc10e056b240920450048014006002568045002800c0048003041700b705782800814c07203501980c804201b00a004e0220034a015006801c00c005a0290040017e01e008003c81d00e206c034015c0a00380186c02dc1520a004c821c031c20da06802e81600ad04f024811c08a0447a02f016e0b505202500697e07f02000fe079038817806e02ffe077030016c0b0057829813c08e03f80dc05dfa0f405d82e016e0b505200d2980cc03a81b00aa05302801340194c06601c40b8050026811005bfc0c005f82dc16a0b3057027807dfc0ae03f00dc052027ab03c01920c704381fc0f207001b8066000fd07d03e01e00d806803241880bc05402200f80680245f81fc0df04001fc0ec04f01b80be9c0ce03f81780a004f02300bf841be0cf05d027012408ae106f81fc0bf7e07f03bc10007f03b017806e02ffe07803a419c0be05802bc14c08e03f813c05d7e07f02000fe07602f013c06e02ff807b83c01d20e405401a3901580a8052821c05a029b803c00fe07903881a009e0309702b80fe03001780a804c00eb803c010007d03881a00a002dbc03e00fa07903881a00aa03800cfc03c01d20e4064831815e09604381a3b81c20d7068033c18c08e0277a03841b00d506202d413a054a703380fe06e02b814009e046017ff03c01cc0ce05f02c015e0a604701fc0e202eb605a829406c029012de01f008003c81d00d005701c72035019808402d0148094044012005001af00f804001fc0f206802b80a40337807c02000fe07903a01a00ae0559402a00d003801800a40474c06602100d805c02701100480140060024a015006801800b4052026002eb83241700a004c822010e018d706482bc152099043eb832416e0a6047022010f920af054825810e047ee075834019e0c6055823809dfc0f807b83981ac0be05c02dc14c09603b00dbf81f00f70730358166076bc03e010007f03c81a00ae03800ceb831814c09f044021c00d6f0afa09e04e0078039dc0d0067831817409e04e024811c08a0275bc2c982781393605b01fc0ec03801b80bc052016,0x1a2b19941962191918a8185f17ef178c173316f4169d161315a2150b14b5142b13d5136412cd126a11f91195112510dc105e0f9f0f2e0eca0e740e450dd40d3d0ccc0c760c200bbc0b580af40a830a0609a3094008cf083807ef078b07020691062005c9053f04db0478042f03d90390032d0296024001cf0179012d00a300710000) else (0x7c03800fe07903881840ae0380148083e01c008003f81e40c205702480e0052020b2457d06c02e01400960440063f41e80bb05b82d41520a401a70307801c2c205002680b40520200070023781b60cf066831811c04eab03580ec05802b813c08c03700fe702b80dc05e028013c08c03e01800bc04dfe0f106d833c18c08e0274b815c072033019008403e01800bc04c02200900380140060024b815c06b01f00c005e0260075581ac07602c015c086016b0038010006102c015c09e020e106482e013209604a0223741a80b404a8248108014a003000fa04101b80c005e02000cea02f414a09504900533017a0ac046822810800c8c01e40ae03801b80800320140046c030417009904b025011141038813c06002f0100030011f00c003c81a00c205702080f806e030a003000f206102080f8070030ad0128054029411406801c00dc0600290057f83f41f609e04e02481157807c02000fe07d03c81600ae055014fb03041700b7057825810e036d706a8280132094044021c031920af053025810e0470034001e20ee05802bc15a0a604681c005d0007883ac1a00b005782b40e1fc0c005f82d815e0ad0558278082037fd07883041700ad0500103f41e20e807082c015a070b705a82b41520a604400a2c983300996007002000fe06102c014009e020b082780bc04f01f008003e016d605b01d80bc05802b811807c03801b8098033dc0cc05f02c011c04c01b80a404f0007f83041780af0500103e81ec0f407983481654e08401b809fe01e008003c81d80e206e03401600a00380184b81e20ef06782b807c030017809801d7807c02000f207403981600ae038e106782c013208e0460223f41e80e8072831015a0a40327883241700a90520220051938b2a0ba0510278138022fd07603ac1b60d00668310099dc0db068033c18c08e0277f83f41c20df06e82e812408ab803c010007f03881b009e030ee06802f81600af050023010e02ead008a0148028013c00a804001e40d006102f014007003001480980336105401a007003001480980115a01140190050026000f107703b01d0070ff077034416e0af04380bbfc1e20e806783040e1a00cc05802b014009c0470228110084,0x192b18ae182417be175b173616d2167c160b1581152b145f13fb13a4134012ea1294122311da1184111310bd10590fdc0f780eeb0e950e170db40d510cfb0c7d0c190b9c0b460af00a9a0a750a0409a009090899084207f907ca073306b5064405ee058b053504dc0479042303c0035c02ec02ad020901a50166011c00c6007d0000)) else (if page < 25 then (0x2d80ec05001f00e006e030013008002c00e0060023f818008003f81d80dc05e02080f80700300105e01f008003c81d80d00580208066000fd07a037017807c036fe83c41c20d804e8183b01780ad05502900592805401dc0d003f01c00dc0600290044a015003801800a404c01500400165205002780c005e0200060023681740b504f026412a0920456601b00b8050026811006002000700300110007e83c41d00cd05801c2c00e004001fc0c20580278082000fd07a03b01c20cd05e01f3e015007d03c81d80d005801b80bc052008e406a033019009e04d025810807402200f007002400a9402a00f206801b80bc052008bc03e010007903b01d00b0029b801fc0e206c03401840a0030017f203501a40cc042012808802400a0030013c81dc0d406402100dc0440120050018009fc0fd07c03841bc0d806803001400800304a015006f01c00bc05a02b0148036500a803400e0060029006802000bfc0f804001fc0f207603701a00bc05801f00e2f00f804001e40ec06102480e00534006002fc0fe0790308104070030dd05a025410805500a4b815c03b01b80c005e02d013003ba01700b0054828811003401700b00519407b03901980c804e02581080455c0ac05400c73815c0ac02700c7d81700b7057829812c03f01b780324180041018ff83f41ec0ee06f02f80fd6a0ad05482981320880147803b817c0b0054821c0e002e8003fc1f40f606f02bc0fde00e806c0340192088038012008a005ff07082bc14009f04c821c03d0007f83f41c20df06c03401740a004902280c160078038010007002c015c09e020fd06682d41600ad05200b2c00e006f82000c2058028013c041b40ba050826412408aff05802bc1540a604700bbfc1760b005782b414c08e0176002dc14e08702000c78419209904a02200ae03700bed835c19e0cd047021c09d930afa0db051010407a02d011007b841ae09904a022010e018e806c03401920c60440117a01a00c9063022009a04802280169c0ce03701ac0bc04f026811af00f804001fc0f206702c00e0053fa0f107703401600790348126800c005f82000fe04101c00c0041e20cf05f02bc14c02efd07883b81a00b003c81a4053dc0d0067831811c07f030817ff41e20ee06482a40e12807883a419203801800a404c008,0x1a2a198618ef187e182717de1795171716a6164215df155514fe149a143613ac12fc1298123411c3113a10b110270fb60f450eae0e3d0dcc0d830d120c950c250bf60bba0b570b1b0ac50a6f0a0c09b5093808d5083d07cc0776070506bc0666060305ba05570501048e043803e20372030e029d023a01c90180011d00ba00710000) else (if page < 26 then (0x16004001840bc05c02c01400832703901a80cc0420148094044005bf03f810007f03701780ae04101bc001fe0f107603a019e0b0fd07a02e016a0a404e82640697807c02000fe07903981a00b0055b404201d00b40520250110078038012005001b7817c0b7050027c13208eff07883841ae09903050419805c028013c09a04702200c004000c0047601f00e407003681a80cc06402100b00455606b01d80bc05b02c015c0aa0168003f41e80ec05d82d40f807be106a82d415209900c58413c05e01f00bc04001f00b4001820bc05c02dc15e0a0f004001c40d006102f01600aa05002680b4041f007f03e81e40d006102c015c0aa0500107883a01a00c9063031013208803880666c0b603c815c07c03801b80980331605b826406c01e00c005c00d4c06601700a004f026811c08800f0065801c007903081700b0050020d840a004f01800bc04000c0046ee2be836814409e04e024811405a01100780380120055bc2be836c03c01cc9457d05d028807402200f0072e71697d20f1f683f7c41b00c906302a4110048fe04c82540fc015002f8834019a0ad0500238111a00b005702781240880300178080018008fe047821c0fc071037c001c20d7067832414006084028011005e02d012008002800e0040016500a802080dc05e0290120023c41dc0e806682b40e19c07102f014009e04601800bc04000c0047f03b81600aa05302380fc02efe06782c014008804201f801bfc0c9063821c0fc06102ff883ac1780b005782b414802ced4703ef05d02b81560a204500abfc1fa0c105e02e016e0b00507803a01b00c606201c0091e00a9053821c0e004101fd6806302dc15e0990450220014006f0070033810007103701a00c205e02c014009e046b803f41da0cd04001c40d00500184001fa0f407603701b40b504f024811407cfd07883a01c20cd05801c30008000600253819c07f030814009e046017fe83c41d80e807082c00e16a0ad032010806802c012808802a012005001bfc1d60be05802bc15a08e0177f030010007f03b01b80bc04101c00bc0417f06002000a204101f00e0061fc0f004001fc0ec07103401780a004101800bec20c003c818408203e01c00c3f41b40bd056827812408a,0x195d18f91888181717c0175d16ec1656160015b7151f1495142413c01377131312bc1225119b111e10ad10490fcb0f670f030e4f0e100daa0d920d7c0d660d100cc70c710be80b9f0b480abe0a5a0a110987092408c1086b080807f0079a073706e1068b0618057405030478042203f3038f033902a2023f01b5015100ba00560000) else (0xf806001e40d006102b810406e030017ff83781ae0c905b826410e056f807002000f206803081600ae05002780e006e020ff07883b81d40d0067833018c0a904702280e204e014ca41c008003081780b00500106a021c0a8004ff07e83c81e20e806802c01440708003fc1f40ee07503901bc0b705101fa000fd07083781b00d00668283f81be07e030817ff41e60dc06c035c1aa09402a6ee2be82880c205d026810807402200f0072920c0040010407c0380180083f41aa0bc050027413208cc0040013c09204101c00dc05e0200060022f20ce03701780ae04f024803bc41d40da066032c19208a0388127f41e40f10768398145c008003081600ae05002780c005e0200060023fc1dc0d7068033c10e04eff079835c1aa0c604c82580ad0007f83c41d80e803801bffc1fa0f1074033c160070ddc57d051016808403a0110078039fa0f5075039816a0a2e806c035c1aa0c9051028412408a0247203501980c502a8017681ac0d406982480ae055ff07b83a81c80b70516ee311816808403addc59305101080459d8c9a042ce864b0217402e01600a905302901440920457e83ec1cc0e4065828813c09c049022ba81b40cc0658228095d40da067032c11404af206d03581a60920297903681a80d3049014bc81d40e6072028bf81ee0d703f01e40ef4803c81600ae055028013c0920290040016b015006c03400f007002d0148090018008bc814009a02d014808001c008f607703a01ce0c60534a015e0a704380e006e03001480900119341ac056d706a83041700b504c822010f520a704380d805dae0c906082e016e09904a02229007902c014009204602200a4011a00c10580288132092047023011569c1500a202d00e805002200f64c2d382a014403a014007b6c1ae0d0067831811c04e025d501a80a803a01700b004d014006400bdc0d7068033c19408e0277402a01320540260120051d00b805b82d41600a905102481140880147f83b81760b0057829811c02eff07e830416e0b505802825c0ae054829c10806e01f00c005e00ee406a03301900ae055029810808203d01d00b404401e009002af00f805a02000f407403400f007002400a,0x18cc184f17ec17481697163316041594151614b2147614131386132212cc124211de116e1125108e10380fd50f7e0f280eb50e6c0def0da60d500d070cc80c890c640c3f0bcf0b520b090ac00a770a2e09f209a9091e0894083007e70769074406e106a5064205d1056104fb04a2043f03c1036b0315028b022801d20154008a0000))))) else (if page < 31 then (if page < 29 then (if page < 28 then (0x3e81ec0f407503981c80d205902880e5700a6033010007103581a00a004d02200c0019ac07203501980c80560210018009930b260ba0510278138022fe04201f8009e00840380013f41e20ee07603841600709702b808203b01800bc05a0260075801fe0fd06e032413207903081700b0050020ff83f41f40f107703b41ae0cf05101fac010007f83e81ec0ee06782000fc06102c0140041800ae03c81b80c204101c00dc06002f013003b0015c079037018408203e01c00c005e0260076b02d815007903b80a2000fd07883b81a00b005401c0098028fd076036c19e0c00460130081fe0da05f82e816e09c049022bf41d80db067833411804cce03901a80cc064027010800c004fd05e02c015a0a404601b40590007f83e81f00de06782f810007e03c81c40d005802800e006e030b260a805100a2000ff07e83b01aa0bc04f027012408a03e7903b81c80d406402100dc06600a0030013fc1fa0f707883b41ae0a2fd078830416a0990207f833018c0b0054826410e071037813008203fec03e01c80da06a033019009802c002de01fc0f806b02d810007e03c81a00b00419702b80da06b01f00c005e00ef207303901960ab0517f82dc15209904381dc07f4803401600a00490218023fc1fa0f807a03c01d80dc06002f010007cb003800f206102c01540a004202080fc07402200e00480140060025e01f00d605b02a01000790340160082028ac03901a80cc0640160018009e40e6072033c19a0cb0515c01e008003881a00a004f017ec4325810bb00f807203681a80cc0640260108058022d706482801320940438063c0100071034014009e0300178080018008f005401e40d2049f806c03001680a8050026412808801c0063fc1e20be05802bc15408e0174001fe0fd07603541780a004f026411808703e7f83f41f60f10748324145fa0d505e02b414009d04cf601f00e407003681980c804b02100b00454c06601840b6053028013408800cd605b02b00f20770164a419808103601840a004d02200c001c00c0047503381980cb045013c09b980bd0560234114084e807283601aa0d006483181110007f83e81dc0d705f01fac00ff06f835c10006102c0140041fa0ec068033418809d0267f02fc0fc04101fd801fa0dd06681e40c20580280106000ff07d03b817c07e03c81dc06ff00f707903981ac0b603cd702b0082031,0x1afe1a8119e91979192018f118c2186c17fb176316e6164115aa151314ca144c13e91386133012c0125d1184115210c7103e0fe80f9f0f080e8b0e000d9c0d530cfd0ca60c1c0b430ab80a5509ff099b097608ec0896080c07d0074606e3064b05f5059f051504a4045b03c3036d032402c1026a01f901a3016700f60085002f0000) else (0x2e00f004001c40d60500278134061c80e206f033019009e042011004801400600253819c07203701980c805e028013c09a04601d007000b2c05600f007603001780b4048005c445d105400a29c0f0076038019c0a804001f00e407103301900c205802b814009803001780b0050020002d3819c07203701980c805e028013c09a04602100e804401c009002af81600af05302380e206f027ff83d81700b704b021c07e036013dc01fa0f007682000e20680280106a80d403b81d00be05802b8154088014ab03a01ac0d0064822010e07602f01740b005702a812008a005ee064830010e06102f815c0816007f83b81c00d0067832410e08003081600ae0500105501a807403081600aa04d00a0017c015008403c81a4009d00c904c82100a804c0240013fc1fa0f1074033c1800b0044021c090040002de02c00ff07c035c19209904382000f2068030817c0b005001c00835816c0ae02b00a404f980ac00680175c1a00c9062026410e048e605b02b81500a70510210053c80cc03a01b00d006502e01540a004d0120032000ff06803301820b005782b013208a0438210081d00d50668324132048b003801ac0ae04001840b004f0170083fc1fa0f1074034015a070f105b82a413208804381a4051d00e4068033018c0880420120009d00d00648318110055024011400b5507002000c205e02e0163a01c80d00660318180088024010000bd00d506803301920b005602801320870420120031d00d706803241320870246a02100e805c02c015409a029012005000bfa0ec06a833419208c0264001fe0fd07883ac1d0070ff07e83b81ae0cf05f02dc0fd7007f83c01de08003881a00a00308003841920c105c02c013209204401800817907f83c018008e04001f80e2068033014009c04101c008001800a004001bc01c00c6054825811c08804202000d0060028013c082037a80420124013e20b101700b3fc1fa0f1077034015a070d606a03300ac049022c001fa0e106a8340132060fd07883841aa0990307f83f41f60f6077037816e09c04902280fd9808402600134017e0b8058029c14009d04c822010e08400c4001fe0fd07a03bc1d80e105e028013208703e5402100500048003fc1fa0ec06e02f013c09c04902280f9c00a20420180009fe0fd07d83581a60920295301fa0f107681840aa05002200b0019fe0f807b83981ac0b603c81dffc1ae0a004f821c07ffe0fb077828013e099047021f380b404e02100e803c01c00900180097807f83e01bc0d806b831812c08003c81a00be05801c5e01f00d605b02000f207203501a00cc06402c010400c004,0x1dba1d491cb31c011b901b5e1a37195e18fb188b181a179c16d0166d15bb154a1501149e1407132e12e512b6126011fd116610c110780ffa0fa40f410ed10e610e0a0d8d0ce90c930c090bb30b5c0af90a8809fd090a084c081d07ee0798074f06f806af062505f6055f04c70498040d03d1037b02fd029a025101ee017100bf0000)) else (if page < 30 then (0x10007e83841b60d806b83401414006001e40c204101c00dc06002fdd857d051010807402200e5801c00ce06602000f206102c015c0aa050020ff83f41c20d706482640c1fe0fd07b03b81bc0b705781fa000ff07e83c41dc0c905f02dc1600a203f01c2c010007f83f41e20d706482f81600a204001f80e006102c0140041fe0fd07d83c41920b005101c2000ff07083701a00c9050027c1330007f83e81dc0be03f01e40ee0578003f41f40ec070837c17807c030d581ac076030816c0b005702a805bfc1fa0c105d82c01400408003fc1f40ee05f01f80c205f02bed02bc15609e04e024811402bff07883a01c20af0386c03501a00cc06483181100840247203501980c50427f83f41e20e807003400c0041018d041f008003c81a00b005702080dffc1e20e0054821c0c004101f80df6815e0ad05582841320920455e02800ff07c030016e0a904c821c10007903401600820380180083a41b00a905382801320880438063801800a90538210100071030013c08203c01c00dc0612c07002b00e206002680f0060024f107083241700b0054826412408a04201200312e08003fc1e20ec0700340160070030010406e029e706c03401920a9044021c091ca0d806a83401920a90440123c019808003881ac0a004f026811006000cd806002e0140099044021c08003600c6d02f415609e046821fc01980c504201c008b0007f83f41f60e806e03601a00c905e022010e07c0244001fe0fd07603981b80c505e021c0f9ac0b605701e40ee07203881bc0cc06402b80180090007e83e81e80e806e03681a00ad054829814009e04902381140880147f83f41e20ec07403241680b0051028013809904a824810e08403e0120030014bc83380e205e028013c08c02f84028013c0880300178090040014006002000bfa0f107403841600ac050025411c08a04402100e1e00e906481e40e0069e0607203501980c9c0c1c807203501980c9700a703c019c08003881ac0bc05002780c001dfe0ee06b833c19208e0276482d8152099043815808203f005e482d8152099043815808203f009ca00d003801800a404c024002d801fe0d706482dc13208704001840b00560280082c00ff077038019e0c904382000c205802b8140041fe0f807803801920c0054826410e08003c81c00d006102c014008203801b80c0041fe0f8070035c1920c004c821c10007903401840b005002080e006e0300178083fc1f00e006b832418009904382000f206803081600a004101f00e0060020a083fc1f00e006b832413208704001e40d006102c0140070020bc05801fe0f8070035c19209904382000f206803081600a00380104a41fe0f8078038019209904381e40e006803081600a004101c00dee00f004001c40d605001800bc05b7007802000e206b028013c06002de3833c10f9e0c905b82a4132088043f402dc1600a904c822010e028,0x20d1206d1ffc1fa31f0b1eb51e521dba1ce11c7e1c0d1b9c1b2b1aba1a6419f31990194718d7189b182b17ba174a16e7160e159e14ed147c13e5134012dd127a11f01173112a10e1102f0fb10f0d0e270d280cc40c2d0b890b400b010ab50a1d09c7095708e7088307de0739062d052e043c0370029701be014d00dc00b900630000) else (0xff06b83241700a904c821c10807903881a40ac028e806482e0152088043815806c02e0147402e015e0a9051024811408701453819c0c9063821c0fe061028013c05ffc0ee06002d81600af053026412e08e04381fc06e02eb883fc1f00e006b832413208704001e40d006102c0140070020bf03f81de08003f815c09e04101bf883a01ae0c904c821c0e2057f006002000fe07103401400820380178083f81e00d706883241800a904c82100fc0790308104070037c005701e40e2061027810407003701800bc04d800ae03c81b80c204f02080f8070030017809bfc1fa0f107783a01ae0c906303141600a204c825810807002b5c01e00ce05f02a410e08003f01c40d005002700c005d700a003fc1e00c005802bc14c08e04001c40d0061028013c08203801870035818e08003b01840b0057028013c040016d7068032415209904381e40e2069f0070035c1a00c906002b8152096044021010007e03401800a004101c00dc041ae0c9053025811c088043ff03c01d00d7068032413208403f01e40d3e00ce066030015c08404001c00a004101c00dc060019a081c409e030017808003200c002f8030010007903881a00c2050027810407003701800be3007903b81a80cc06402c010807e03801b808804001900a0048014006f006602000e206802e014009a044016c001fe0fa072037819e0be05b82880fde20d8068032418808803c81a40536f81b40d605102781380920450158084022009002800c004bf65be2c983681760ae04e010805dfa0f807083781b00d00600280100060f807802000fe07903881a00b005001c00dc05f0007f83c41d80d005781c3fc1ee0f107503a41920b70514001fe0fa07c03b81cc0de06b034c0fc07902bd841fe0f806002e016e0a604b01e40e807103081600ae04101c00c005ff00e004001fc0f207403081600ae05001c0082000fd07903c41cc0e4068033c1600a20387503841b40cc0658304114061020e252df164c1b40bb04e010bf41e20c004c81800a8040fd07883a01c20ad0387f03bc1c007f03c81840b004f02080dff81c007f03c81b80c2058027810406f7e07f02000fe0790370178082037d8064831818807903881a7e01c008003f81e40d006102c014009e03801b8083e018007f03c81c40d005802080e006e0300107c03000fe07903a016008203801b80c00414e078033815c07f03801780a004f0237c03000fe07903881a00b004101c00dc06002000cc001fe0fd07903c41cc0e406802c0144070f007001fc0f2071030816009e0300148083fc1fa0f106802a0082031ff07c038018007f03c81d00c20580280104070030b0038019c0cc04001fc0c205802a8140041fc0fd07882f014808c03f00b38183e81dc0ec07303901c00da067033015408a03681a80cc060016fe83c41da0c00260102800ff06002fc1000710308104071fe0bf02080fff41e20bc056829011802cff07e83dc1e20e406b83401600a20387f83f41820b70568266c010007e83e81e80ec07002000f206102c01540a0020,0x228421e0216320f320751fc41ef81e871e241d9a1cdc1c451bae1ae31a31194b18b41844174516ef166515b41543149213ac132f12b112411180110d10900ff90fa20f3f0ea70dc10d2a0c9f0c2f0bd60b800b370aba0a3d09cc097608d2083b07b10733068f0604057a0524048003f5039202b7026e01fd01ce017800fb00b20000))) else (if page < 33 then (if page < 32 then (0x3e01e00e006001fc0f207703881a00c20580280104070030f807703801a00cf063023810007f03c81d80d006102c0140070020f807083241800b6054026410e05601c00d8031ac09904b821c0ac036a704380d805c0279b026412e08703b00f80700370197f033818008003f81d80e205e028013c08c04101f00e0061fc0ce06001fc0f207603881780a004f02301040700370185e41fc0f0064830015209904382000fc071034014008203801b00c005c020fd07883841920a904c821c10807903801a4053fc0ce04001fc0ec05e028013c08c041017ff83c01800b7054826410e08003b81c40d005002781040700300178083b817c0af054829810e02eb803f81e00c9054826410e08003f01c40d005002080fc06c0300175e41fa0f007083781b00d006002a413208704001f80e2068030814008203801b80c005c019fe07702f815208703f01c40de02ed806a03401980c906302a41100840247f03841be0c005b02a410e07e03881bc08202ebc83c01920c0054826410e07f03c81c40d005002080e006c020ee05f02bc1520a604700bbe01e00e6070837c1920c0054826410e07f03c81c40d00580280104070019fe077037c1800b605782a414c08e03f80dc05dc20df05b01f809c036e106f82b80fc0560177c03c01cc0df064830015209904381fc0f2070034015c07003600cd581e00e8070832413208703b01c00bc05802901229c0ce05b02b80fe05e028011806dfc0df06b032418e0c0057021c0fe079038816008203801b80c0033fa0f107403841920b0053826410e0840380063f41e20e8070832418e0b004c821c10807000c7f03581920c706002d810e07f03c81c40c205602080e0061e20d806a03301920a9044021c1080480146b01e40c205802b813c08c03801b8064028008d603c81780b005702300e006e02000c8050011e00ce066030016c0ae04202000e005002080e0060019e706a033018a084e106282d01580a505102640c2019ff07e83a01cc0e106803141680b0054829813208e044021c1080610140067f41e20c905481fc0de04fe806b83401920b7054826410e029fe07c03801ac0c005802a413208703f81e40d006002c01040700360180083e01c00d606483001700a904c821c0fe07903401840b005002080e0061fc0f8077835817c0b7054829813208703f81e406de00ae04001c40d0050027810406e02f014e8832415c04c0177b03781ae0c904c821c0ad7907f83c01800b0057829811c08003881a00c205002080e006002efe077838015c07f03c81d80c205702800dc05e026fe07c03981bc0d7064831816c09904b01d80adfc0f807303781920c605b026412c07e03c815b2416c0a904c821c0ac03601774031816e0a904c822010e028e806482d8132056027012006dfe0f8070030010007f03c81a00c20580280104070030ff07003241700a904c821c10807903881a40c00560145c01fe0f007002dc15208704001a00c005002780c3e0100079034015c0700370100064028008e006702000e206102c015c0a004f02300bc0416106701c40bc050027811805f1803b817c0b005701c00800320140047f83e01e00e006b83381920c005c02a413208703c81c40d006102c01580a004101c00d80336107f83e01e00ce054826410e08003c81c40d005802800fc070036017ff835c17c0b805702a412c08701b00ba800ff07b03001700b705302580f206102080e006c030,0x26de2620254824b12468242c23bb22fd223f214c20b5202b1f461ef01e171cf01c801c031b6c1aa01a4a195818c11878182f175716b21641156914d2143b137d12f3125c11c5111410d810680f760f200eb00dbe0cd90c350bab0b6f0b190a40099c0905086e080b07a80745069405e3053e04b4041d03b9033b0215012f00b20000) else (0x3f41e20e1068032415209904381c00c000cff07e83841a00c904c818009c04cff06782f814009f04c821ffc1fa0f00708324132070028ea83341920c604c8123341920af056828011c088f807803601a00c906302dc1500a7044021c0d0048f006482dc15e08804381c00adf00c003f81e40d00580288104070037b8384f1de4fddc013ff07e83c41ce0c905802880e1fa0fa07883541820ad03e7883bc0fe06ffd07883841ba0d806a03401920c60440210091fc0f807303781ae0c905b026410e07f03c815b0417e0b603f80ffd81b00d7069032412c08702b6a83401920c605402200f2069014fe83a81c20da067032c11407d030c001fa0f107603841b80c905e02c014407c0384001fa0f106c03501980c9058022010807903480a7f41e20ed06a033018a0848003f41e80f306e03601aa0cc056025011a08a04201f00a800ccf06482dc132088043809c00db00c105b826411008700c6b832414c099047021f801a808003a01840bc05802a814009a014002ff83e01e00e006482a010e08003c81d80d006102c015c0a003801800a00419c0a8030817c0ae028e004001c40c205802b814009e02f01000300115406a033015007403081600aa02800a00175c1a00c9054026410e07903881a7f41c20df067830415e0a004e021c081fc0ce04001fc0ec05e028013c08c037017ff03800fe07903881840b004f02080dff81e00c906382f81600af04381fc0e202efe07c03c01c00ce05702000f207103401840b005702800e0041fc0f807303781b00d706482d813208703f81e40adfa0fb0798278138087b083c0198084038011004801900a5801c00d606a033819808003c81840b00570280107f81c00d606702d815c08003f81e40e206102b8140082026f807803801ac0ce04001fc0f207103401840b005001c00c0041fc0f8070035819c0b604001f80f20680308160083fc0bf05b02b813a03eee06702f81600a6043813805dfa0f106682f015a0a40166d02ec15809e04e021c05800494821009a04901200500100059483e01c00c9060026410e08003f81e40d00580280100070020bc05001f00e0064830016e08804382000fe079034018008203800cd2015008403401600a00490230112c00e006b033810007f03c81840b00500105581ac07602f016c0b005702a811b2418a0c0022810000df00e0064830015009904382000fe07903401600a003801800a00414107c03801ae0c904c821c10007f03c81a00c205802800e00414006b83241800a8044021c10007f01c00c0050020f807803380f207103401780b0057028013c08203801780640280088003841b00d0050017c0ae04f,0x1e261d9c1d2c1cd61c731c2a1bd41b301acd1a501a451a3a1a2f1a241a0c19a919531924188d17f617ba175716e7167715df153a14e4141813b5135f1316127f118d114410ad10220fb20f350eab0e2e0da40cd90c350bec0b7b0ad60a18094d08a9086007fd07a7074406e00614053b04ca043f03ce038502ad01e1013c00640000)) else (if page < 34 then (0x14c08003f41f40e106e82f016a07c03c81d40a004d0220032000fd07d03d017807c036f0832416a09904b0063601720b5050026412c08800c7c03c01c00c906002a013208704001fc0f207103401840b004101c7002a010006803081780b005001c00c00520260100023601500a004c822010e07902080e406c034cf06482dc15e099044021c00dfc0ee06002d815e0ad053027811c07f01b80bbe01e00c906002d815209904382000fe07903881a00b005001c00d8041fc0df06002d815e0a905302380fe07103780dc05dec0e106b833c192099043815bfc1c00cf064826410e07903b818006ffe0f8070037c19e0c9054026410e08003c81a00c005802080dc0612807f036019e0c905a82a014009904381f80d003801b00c00532807083241700a8053826410e06801c00d806002e014ca01b00cf06482dc16a0a8050026410e06801c00c00532805b82a014e08703400e006002900cdf81fc0d605a02b810007102f00dc069b00d0064831815208803c81c40d35606b026412e08703b01780b00570295501a80b504c82540b805802a8148089fa0fa07603a81cc0dc05e02d414407cfe077030016c0af054829813c08e03f80dc05dbc0d7064826410e07903b815806fdc0e0054821c0c004101f80dff818008103c81c7f81ac0b603c81dff81ac07903b80dee00f004001c40d004d016fc03c01c80e006002b81520a704382000f207603881980c806002c015409e03701800b66e0f006002b8100071027810407c03801800bc05b700a004b81e00c005702000e206e028010407c03801800bc05a00ef806002000fa07902c015c0aa04101b80c005e02dff06f833c17409c043dfc1e00c005702000fe07102080e006e03001780b7e015008003c81d80d005801c00c00520240046ee2be85e41ac0c0051026412e08704001fc0ec05802b815408404101f00e80700300117803601a00c906302a0110079034ec03401920c605482200f2069014f403601a00c906302200f2069014eee2be82880b404202080e8044021e806c03501a00cc06483181700a9053022010805502680a3e01b00d6068032418c0c0054822010007903b01780b005702080f806e03000cfe83e019209904381e40b0035fd07883401920a804c81800980288003f41c20d00668324132060d404201d00b805802a814408802400a001708164c1b40ce05d828813c09c02701080456f8b7a59306d03381760a204e01380840228003f419c0c905402640c00510144001fa0f1067032415209904381c00a39c0cc03081478019c0cc0300147fc1e20e106783241320608003f41e20e8068033c1920b0044021c0e0048fe06002040f2061c005701fc0f206e0308144082038017809ba01c80d406803301920c604402100910007e83c41a00cc06483181600a804402100f206902400a6000fd07883601a80cc064830415009904381e40e00690307f03f41e20e807303841be0d806a034019c0cc064828013808e044021c0e00480067f03bc1d40e606f833815de20d806a03401980c90630220108048,0x22b921fa21a3215a20f7201f1f6e1ee41e811dea1d051c611bfe1b811aa919dd192b187917fb177d170d168f1611159414fd148d142a13ee13b21376131f1206116110880fe40f9b0ef60e5f0d430cd30c630bf30b800ac209c3096008f0088c0802077506e8067705f905ca058e053804a0046403da035d029e01df00d3007d0000) else (if page < 35 then (0x1a00c9054026410e07903881a40ad2907c038010808003c81d80d006102f01600aa029012003000bf00e005402000fe07903401840b005702800e00600290136c02e016a0a004e826412c088fe07002b815007f03c81c40c205802b80f805e0280137f03801ac0d0067831817e08e03f81c40de05ef805402000f2068030815c06e02f0148022f015607c035810007f03c81d80d005e02e81600ae05500b7f02b810007f03b017809e03e01b80c005e026fd07283141780b805a8250069f00e0054021010007903b01840bc05802a811007003001680a404c008002f403401920c604401a40aa045002ea83241700b5050026412d0007e83e819a0bc05a81e40ea055f007003581a80c605c02d413208804381e40ec07103301900c205b02c015c0aa04802200c005e02d002ca410807502e815404800c0040016520b805a828013209604402100aa0440120030010005b805a8280132096044015402a005fe07802000fe07903881a00bc057028010406002f9483e01c008404001e40ec06102f01600aa0440148090018005ec03e01c80e006d03501980c80420148094044005b083c015008003901c40d0066028010807003001680a404c022009002800de00e003c81c40d006102c015409a041016fe83a41c20dd06a0314109fe0fd068033c19a0c606082e016a0b004c821c083fe0cf064830013208703c81dc0ac04001bca016c0a804381c80d4068033019007003601800b805326043819806c02e013808800d9e0c905a026410e03601a00bae00ff07803301780b604001f80f807203881a80d006603200fc07a03601a00b80458c0a804c822010e03601700a2f00ff07e83e01d40df06783341920a804c821c10007903681a00b00360144a01780a803e01a00b403d01d00e00680300148078038005ff06b833c19209904381e40ee05601beee2be82880c205d02a810807402200f6002a00f2068030810406e03001780a401169c1500a202d010407e02f014008ad385001800a805102000f206102d010406e030014008bfc1f40f407983a81c80d205b82d4144072fa07b03d01e60d205b82d40e5800ae03c81b80c204101b80c005e0290075841e80f007202f01700b505602a01320870380110068005ee05f02ec15e0ad04700ba800f0063030013208804382000f20700308168082038018007000be00b405401e40d2034d506482d41520a004c8063f419a0c906002d41320540207f83b81760b6054821c06c02eff07702ec15e0a9053021c05d7807c02000f207303401600ae055fd06682d413a099b803f41e00c905b02d415209904001c40d005401b00d3f419a0b605a82a406c02ca003fc19e0c005b02d015208703c81c40c204101a00c2820ff06f035c19209904382000f206802c01580715f41fe0df067830014409c0308168080021f807003581a80c005b02b813208704001e40d406903301900c205c02c014008804101c00d806002db0835016c0ae05601d00d406603201680b005702a814008804202080fc07203001780b404402000e00480140069703c01c00ae04001c40c205802b813c07c03d01800bc05a020bc05001f00c005b02b810007903501980c806102d01600ae055021010407003001780880380120055e01f008003c81d80e605802a80e2e012e07802b810007203881980c806102f816809e04201f00c005e02d011007002400addc57d0a0030014408003c81840b404202080dc06002d0110072ac0d603b01d40ba05802b815408c016,0x27a12731266525a72544249323fc237222b3221c21b920c7205720011f901e431dd21d201cb01c0c1b401a9c19a9191f18c91825179b16e916851622151514b213bf1300128312031179110610520fc80f650edb0e1c0dc60ced0ca40c4e0beb0b880b250ab40a7809c6097008be0819078c064c04e4041802d70266014c007e0000) else (0xc2416107f03f41e80f107703a01c00d6068033c18c0bc054027012c08704001fc0f807603901c00cc06403081600aa04101f80f407002e014809a500a801c00c005a029013002000b88c1fc0fd07a03c41c00df06b02f00fe07c03d81c80cc06402f0108075fc0fd07c03a019e0c9060026410e07f03c81c00b0041017ff03f41f00e8067832418009904381fc0f207002c0104051fc0e004001fc0ec06e03081780b005001f0082c20f806b030016e09903f81e40ec06a03401980c205802b815408404101f00d806002d0110078030012005001bf81c00ae04001fc0f207603701840ae03e01800bc04c020fe07e83e01d00cf064830013208703f81e40e005802080dfb80f607203801bc0cc064027010805c022fd07883a01a00cf05781c3f81fa0f8070833c1920c004c821c0fe0790380160083580a802080c6b813209704380d805dfc0f8078838419e0c906002a013208703f81e40c205802080d005ff00c003f81e40d006102c010406e030d606001e40ec06102f01600ae04602080f807003000b7f03f41f00cf064830013208703f81e40e006002c0107f81f00ee06783241800b605802bc150099047022010e08003f81e40ec06802c00e006e03001700a4010006fd07883b81c20cf06482c01320870380183e015008003f81e40d005801c00dc06002f0148023d01b20bc05c02d41640a104c80d26c0e6067832416c0ae054026410e07f03c810406e02901350025c0c005702000fe06e02080f8070030017809bf41e80bb05c02a014803601a00a3f81ac0b904c81fc0f207701a5c82a013203601a00a3f81fa0f8067832415209904381e40b1fa0f106783241820b8054826410e071020ff038010007f03c81b80c205702800f8041e20e807083401920c604c81c40c3fa0f8070833c1920c004c82000c005ffe07e83e01c20d006483181800a904c81fc0f207103701800b005701f00e3f81f00e806002e016a0ae05482200fe07903701840b005702080dff81800ae04001fc0ec06e02f010407c038017809bf41800bd05c02d816a0a5050026412c08804001e40ae04101f00dc04d4105b01e40ae03e01c00dc04c019dd06602b011a08a0420033c41920b8054821c0d2027fe06001fc0f206e030815c08203e01c00c3f41f00f0067832413208703c8163fc1bc0d706482d815c0a804c823810e056014ff833c1920b605702a013208702b00a2f00f804001e40d006102b80dc053fa0d406282f01700b504e82641080348003fc1f40f6077033c17409c04381fbfc1dc0db068033c19a0c605d027011c087ff07e83b81bc0d0067833418c0c1058027013208e0438103f81f00cf06482a013208704001f80f206803081600ac05001c00c004c020fe07c038419e0c905b02d013208703f81e40ac034,0x1fa01dce1d5d1c751bb71af91a6218fa183c177e16f4169e15ed15be1575149d1420136f12be116410da10360fc60f070e620df20d8f0d460cc90c3f0bb50b450ac809d608fe085a0775070406ae065805ce055e04c7044a03d9035c02de0254019600a40000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  let w := (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
  w
def rawSeed (i : Nat) : Nat := mkLits 128 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2290 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i)
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (7966+i)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val) < 7966 ∧ rawSeed (0+i.val) = rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val) < 7966 ∧ rawSeed (64+i.val) = rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val) < 7966 ∧ rawSeed (128+i.val) = rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val) < 7966 ∧ rawSeed (192+i.val) = rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val) < 7966 ∧ rawSeed (256+i.val) = rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val) < 7966 ∧ rawSeed (320+i.val) = rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val) < 7966 ∧ rawSeed (384+i.val) = rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val) < 7966 ∧ rawSeed (448+i.val) = rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val) < 7966 ∧ rawSeed (512+i.val) = rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val) < 7966 ∧ rawSeed (576+i.val) = rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val) < 7966 ∧ rawSeed (640+i.val) = rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val) < 7966 ∧ rawSeed (704+i.val) = rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val) < 7966 ∧ rawSeed (768+i.val) = rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val) < 7966 ∧ rawSeed (832+i.val) = rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val) < 7966 ∧ rawSeed (896+i.val) = rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val) < 7966 ∧ rawSeed (960+i.val) = rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val) < 7966 ∧ rawSeed (1024+i.val) = rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val) < 7966 ∧ rawSeed (1088+i.val) = rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val) < 7966 ∧ rawSeed (1152+i.val) = rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val) < 7966 ∧ rawSeed (1216+i.val) = rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val) < 7966 ∧ rawSeed (1280+i.val) = rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val) < 7966 ∧ rawSeed (1344+i.val) = rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val) < 7966 ∧ rawSeed (1408+i.val) = rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val) < 7966 ∧ rawSeed (1472+i.val) = rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val) < 7966 ∧ rawSeed (1536+i.val) = rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val) < 7966 ∧ rawSeed (1600+i.val) = rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val) < 7966 ∧ rawSeed (1664+i.val) = rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val) < 7966 ∧ rawSeed (1728+i.val) = rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val) < 7966 ∧ rawSeed (1792+i.val) = rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val) < 7966 ∧ rawSeed (1856+i.val) = rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val) < 7966 ∧ rawSeed (1920+i.val) = rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val) < 7966 ∧ rawSeed (1984+i.val) = rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val) < 7966 ∧ rawSeed (2048+i.val) = rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val) < 7966 ∧ rawSeed (2112+i.val) = rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val) < 7966 ∧ rawSeed (2176+i.val) = rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 50, refAt (2240+i.val) < 7966 ∧ rawSeed (2240+i.val) = rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i < 2290) : refAt (i) < 7966 ∧ rawSeed (i) = rootMask (refAt (i)) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<7966, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2290) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7966, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2290
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)




set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x735034680bdc12e2032d019a81be4017e0a1b0072803a405220c01001d809fc0f560789041882faa060b07f108e28026c0fca02d7043880fcc11760777043280a0405220bd1050d80314060a07b904da83fdc12e20c0908e440c1612a20933037c8132c1809000f88c98013c159e0499024a84734238207e5016b846b410e208bb08538214410aa0853042b821941c2a06c101828027c013a0097036180bdc122606cd0007809d404be0263036783e94088e0b190481811fc08ea047d082b821ec113e0c25017780ec406e6039d04a4808440832080904078204c0d920e550255810d4080e0d0f026c812260976044186a7814ca086b0191072082622083306cd00de8410c03ae06c902558258c02ce09a1021a810561b6a041e8108c03dc01e20e548007c46b4238211cd08c98013c092a0499056780c14013e10a7036082194013a0097036180bdc122606cd01f98450c017e07e5016b8171410e208bb042a8214c001e080904078204c0b4e06c902d0812ac22360211022382c6412060e55060d821ec113a0c25017780fbc0762035502038343c0856041f02668268408fe08f48203c215410a608570209810641a7610d281aac092c032209768108c464c095605ab02e5821440eee086508d68125409320acf01828025c0d8602f704b882b5c0ae2009f085381b04013a09130366816c410a60695042a8215c1baa0a8b01f981a04193a058102b58450c017e059503f5816240ada058f036381aa40b7a07e5016b8175c0b32057502ea8331c10e20e85045d8161c198a05cd02da816cc0d9e01a108ea816ec099a0211010b8170c128a0429021382e5c082a04130244835240b460d4f0698822340f96089d02d78172406ea030b0188832fc0b0a039d020280bbc0afa06bd01aa823940b3a056708eb815e40b9e099904d0806440b72052d02e88158c070e056e8007c46b4238211cd08c98013c092a0499056780c14013e10a7036082194013a0097036180bdc122606cd042881ddc12e20ad7042981a5410aa085706ea82a2c07e60681064e8450c0fd600bf03f280b5c10e208bb02038111c16320903044082274113e02ef02208003c035a0c0505b98110e09b20505079b4003e0fd600bf042a81a0410a60695054681b1c0d5207e5016b821c40eee085700de84764039e02cf014e8133404220217010d80374141e0287067a810a4055e07fd012783a9c1a760927050081db4001e02a505228338c0f920a430531828fc1a820d148220c227c113a06cd03f5802fc0d8e0851070a81aa40fca02d704388215410a6085700d084754145a0cdd026680844042e021b00e780b3c053a0429021382e5c01ba0a0f0143844741a7604410221830940ffa0ad1012780dcc140204ed0152834c4131e04130294c03cc0d910407836181b1c0d520acf045d821940d9e01a108ea828b4099a0211010b8086c053a042705cb80a1c223a0489012781f2c113a0927056180c2c19ae04070080827e2060b07e5016b8464c10e203f3045d82194060a06bf08a18132c04c2106f07fe40c160d2a0855042b83754151610a7036081a040fca02d708c9821c407e608bb042881ddc10a6086503f58286c238a100900e780a440d86080904078204c050209a5013f80bdc193a06c9012f8098c12e204ab083b8446c0d9e0fa5056b81b341836047f023e8423404960999044981334134203b1021480a8e1a76052c8027c4734238207e5016b846b4232608bb042881ddc10ca11cf08e98476c0fe2009b08ee81bb405ee097107fb8013c04be0263037c83e941c76047f07148204c03d210f48027c477423a607770432822ec232611cf037680bdc12e20ff708ed8026c0fe202d708d682144009e0e3b0714807a41369004f88ee8474c0eee0865045d8464c239e06ed017b825c41fee11db004d81fc4239a11c103f280b5c235a06f90027826d40f7209508027c47741176119308e78219407e602d708ed8026c238207e508e681be417fa0937037b81034081605a100d08172c23a60777037680bdc12e20ff702b880ccc214e06eb01d081a0c0d2e06f10355816340fe205d702cc846b410ae05cd02da8077403c2004f03da81ee41012080f02d381bcc095603ed01f78166c054600c500598030c060a04bb02668353c1a62082901ba80e7411ca042304cc8073c059e029d00e38036405860bcb001e80efc0542038f005380c840dad0423834181a5c0de206ab03f881f941342018b00c9806440a5a0ab704e380efc077600d9036b8039c002a095e8182c165c095605ab08e781bdc0b6205bb037c816cc0dda02f7037580e840b12058102de817140aea05d50663821c41d0a0587042a8214c10ae0cc502e1823fc0852042705cb832cc170e0e27020c810540826048906a4815f4167a05b902d18353c1a62088d02d7815bc0b92037501aa81614073a038f04d1815e411ca052901df80c1405de05cf02e8816440ada056702b040a8e034202d705e884654052202cb026680a140582024908e84013e23b601e100ee847741176119308e78219407e602d7004d847040fca11cd037c82ff4126e06f702068102c034211d3037681ddc05ee0971019983fdc214e06eb01d081a0c0d2e06f1035581fc4235a087104288214c10ae0f39051682b440496024900e780b3c03a601c705e880364016600c301df8462c23c604bb026680b0c084602a103e48064c0faa00a7036b812b40546004f04228148c11b20edb0698832fc06ea11b88291c2d6c14f1004f836b81a0c0d2e06f1035581ddc10a60857047b82af414020789002780a94007a06230291829e6194a0c748151c10ac14f202a3029681064159708c5022e429e6159608f703c482a8205430425015082acc138e00ad0518c1e2423c10425847b82afc0f1200ad0592800f2084706f900d0821540d060853034b82a34145e06f10355821c407e608bb04288215c10ca11df02128108c14f20c430518829a414de07670531822741516019303ea8029c151206d708b4832fc025206f288f1c41ac23c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d0545828cc009600a7002c829b406a604d984448265a0887086508c9846b4238211cd00278003c060a02f9043883d6c088e0acf03f88471401360499024a81f9405ae03f3045d8215c05020291050d83fdc136a07b904a8824cc035a0c05081682dcc09b604428182c026c0fe20acf03f280b5c0eee086501828097c04ae025d086481ad40d42) (ReplayFast.packedGroup 0 0x1d842b81a6c0e2e0687053d81bb41652114b055682e3c0ed604cb045480db4104e))))
def a0 : List (Nat × Nat) := [(7,0x1fc0fd07c033c1920c004c821c0fe0790380160082028), (14,0x18e82500f106782f816c0b5054027812408e045021c0e4068033019008203d01c00d806803001700a404a02200f002400c004), (39,0x1fc0fd07c03a019e0c9060026410e07f03c81c00b0041), (264,0x6b8340192099043815408a005), (336,0x4a01780a803f81f00f6072033019008403d01d00e0068030014809804401e00e0048014006), (337,0x1fa0f407603981c80dc06582f014409e04e024811407c), (386,0x1fc0f807883a41c00d606783241800a804c821c0fe0790308160082029), (426,0x7c035010007d03c81d80d006102c0154088014), (515,0x1fa0ec073039019e0cd06583141780b504f027010e07c), (522,0x3c81d80e607203701a00cf066828811804c), (524,0x7e83c41cc0e4070035c1a80d3068033c1500a204602000e806102f01600a00440140080028005), (529,0x1fa0fa07a03b01800b505702000e006403081740aa04c02080e807002e0148078018006), (530,0x12805e02a00f807203501980c804201e80e807003401800a404c02200e0048014006), (538,0x3801a808003e81e40c205e02c0154088014), (544,0x2000fd07d03b01d40e605e02d414407c), (545,0x1fc0fd07c033c1920c004c821c0fe07903b01c00b0041), (580,0x8003f41f40f107783b01cc0cf05e02d414407c), (620,0xb7c59305d827803c01c), (657,0x7e83d01de0ec05e02e016e0b505702b41480a204500d005802a), (660,0x1980a802a8114050005), (1304,0x9402a007003001680a404c005), (1381,0x3801ba0d4066032c13805c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65f087d810a405ee065b06dc80a54025102e388d681b3c04be10a703608464c0ab6044b01f9822ec10a208650205810440c1a01e3033783b6c21f604a9046b80bdc19ce06c306dc802e4009f02d301604003e235a119301f9822ec214e0851042a8214c10ae0865000781c4c1bee06d503c481fc40136004f024a81264159e039d017080b8c05b60763070f8112c11460c77065c826a421460759076d812340ebe0b4903a3803cc081e03b103cd8147402e60c01001a8437c0b220015000d81c940dfe06e9071383c44004e0271826582f0a02e7080d022b805bc022a051f068d809c402db017300b6416460daa07f10428837dc0f120ad908714147e0516012d087f80a0a0a3b051f0232c14741a61039d88c98013c159e0499024a8003c0d4e0855042b81cec0d760a49065381db41a860a8b08d681b54013607f10428837dc0f120693085381c4c10e203f3045d81ddc10a6086502c881f9408ca039d037f8132c193a072502ce809a404da10c707d280be41eb6047d01988300413661183007282024101e08130574810a40e8e0e5501df80abc0956111b0203416760dfe06d5004d81fc4050209b501488009c17a20d89060440e760fca0acf024c812540daa009b03f8821540d260853035382a3410a20df703c4821c407e608bb03bb8215c10ca1139039280bdc074209710011826d4180200e500e382f4401b200c10058802f40b3a0d2f01ce80dd41a6204bb02d182024101e0429020981d1a0b470a49065381db410aa0693042981a9c151a073b035d8215c0ae2118282cec1c9414920ca703b681cec0d76075f049e815c417ca039d040780dd40b1e07468232c16442326004f056781264235a000f036a8026c0fe2085106fb81e24214e07130438822ec10a6086502258228c0ab6059d0392844e40dfe08a904f482e84195a04ab025681ba405ce0015044c842dc092204650863416760ab608a3022581f940daa009b03f8821441bee03f3045d8219405ee03a1086f843ec22ce00e501458182c0c3a0759006c82694081e0d4b01df8165609560c6482c8c464c009e0acf08538003c0e2611ad045d8215410a6076302258228c0ab60c77065c83d1416920175037f813b6099608a908de405d60ebe08a3022581b54013607f100b8809a404d610c9017b80e8406e610df087d80e7401ca07e300608036a02e308a3022581b5410a20df703c480a04136a028b00108438a009f11ad000781b54013607f10428837dc0f1210a703898464c07e608bb042a8214c10ca004f017080b8c05b60763070f8112c11460c7704d48428c1e5e040b02088305416920e57076d81ba403d203b102548235c11b200150299800d4152e08b9017780e2a009f000f045d8464c239e06ff08d681b54013607f10428837dc0f1210a70389821c407e60865002781f9409da0171017c83d6c1c7600230409807a4230609b5001b805d41aed017188d68003c214e0713045d8464c239e06ff042880fcc0daa07f1004d8013c09da07e505248329c0eda085503498214c0d4e0a8d06fb81e240e7606bb043881ddc10ae086503af805c422720725017b80e8412e203330011826d4006e026b00728071c17a200d905f280304016200bd01ce80dd40ae2080f040981d1c081a03ed02c7c34c4097605898209810a20ae301bd00dd8066c0ac707d706a8405c6001e075f08d68429c0e2608bb08c98473c0dfe085101f981b540fe2009b0027813b414920ca703b6821540d260853035382a341bee0789039d81aec0eee08570432807a403ba01e1082a810340eb2116902b1809a404d602590864809cc05ee03a104b880ccc00460171040781d1c07da0589040781d1c0eb207e505248329c0eda009b03f8821540d260853035382a340e76085106fb81aec10ae0bd1006c803040162058501df80e740afa0375085082a1c000e0a81053f83bea02e307e5004d81fc40f12057102c282f4401ca017100e7800f4037a0783073541616016200bd089d415c60fca009b03f881e2419a6096300e3831c20ac70865045d80fcc10a2000f06fb846b40daa105503ac845a403d2040d085381c4c232611cf037f81fc40136004f0276821540d260853035382a340f120777042b8158c05ee03a104b88008c0ae207b5040781d1c0b0a05898072800f4002a057d01dd81ba20b0b07e505248329c0eda06d5004d81fc410aa0693042981a9c151a085106fb81e240e7606bb042b82f4401b200b1005e80efc0afa003d08ac82a5c033605818003835420afb0015000d8406c0dd1057183f281b54013607f103c481c4c0ae200e500e7800f403760015000d8063c0dd2074702bcc22b41851057183f281bfc14920ca703b681b54013607f103c481cec0d76071305e880364016200bd01df844ec19a6029d00e98071c050a003d056881dfc002a001b055081ba41c1a006704568148c11fd0563837f81b54013607f10428837dc0f120777042b821940e4a0021005a82f4401ca00eb065a8022c002a001b056981ba412e208ad01dd825e41f720e528276c1b540fe2085106fb81e2407e608bb04328112c0816060b00f4843ec22720443817b81c92009f06d506fb81e241176086503b18387c089608a302ad832e421460f2f03ac8102c182a0e570374807a4002a0035054b842dc05de0005047e84322001f11ad08c9821c407e608bb08538215410a60865016b847040fca11cd00278125409320acf000781fc4013611c5018280be41eb60443012f8098c04ae025d07d2811fc08ea047d000e81ee41012080f04098395409b6114707fb83004136600e505e880364018a03bf0157813b407420b7701ce81bcc06e60561888d8224a09db0871037681c64099604ab088d8101c085104db83f88286c004600e506004007610ca02f9043883d6c088e0acf03f884714013607e5016b8215410a601bd080380a74038e0bd1050d8036404fe00c500618451c1fee0c01001d820c4003a03a1086f80e7400b3037306124007620d2078903f882c7c10e20777042a8214c0039) (ReplayFast.packedGroup 2 0xd4f04d280d2c05160c7502d5c0c84141105a784328102c0822066f076d812a411ae08d901ce80ec40a660591845c80e2e071602f301c740e760c1a086503858369c0bb60c488171c464c0ab608bb04518112c091a04570851832e41c3e11ad043880fcc214e0851043283854214a06c10366820440f3600f301718126409ba01eb076d8103c0c1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x865070f8112c1146055b063b83d14234a10a302468118408da0b49017180794013605a7027281254093204e305d083b6c0a3a079f01738103c19020639033780e740a66) (ReplayFast.packedGroup 0 0x34b842a8214c10ae))))
def a1 : List (Nat × Nat) := [(7,0x7f03f41f00cf064830013208703c81c00b0041), (14,0xf807b03c41d20e006d035c19e0c906002a013c09904381fc0f207203301840bc0580280104068029), (39,0xbc83f810007f03d01d80bc03e), (44,0x6d02dc16a0b3050826412408a), (182,0x2a80d403b81d00b805802b815408e044), (184,0x1fc0f8070833c1920b5054026410e08003f01e40ec06802c00e006002f), (185,0x9484001fa0fa07c03841ba0d405e02d410207c03c81a00b005702a813409204401c00a4018008), (186,0x3f81f00e106b033c1920c005d82d415009904382000fc079034016008202f), (312,0x2000f106782c015e0ad05302340e002e), (369,0x1fc0fd07c038419e0c905d826410e08003f81e40e206002f0160082028), (421,0x3f81fa0f807883841a00cf06483181800a804c823810e08404001fc0f20710300160082034), (453,0x3d01780b50590290132034), (462,0x7c03c41ba0d806a03241800b405402801320840388124070034), (545,0x1fc09904b821c0fc036), (562,0x3f41f60ea07303901760a2), (621,0xf107483241800a704001fc08203801780a4040008), (630,0x1fa0f1070833c1920af04c821c0e0060), (654,0x1fa0fb07303901760a2), (655,0x4a42000fd07d03e01c20dd05e02d40f807903b01a00b0050026811007000c), (688,0xfd06d03341740b504f026412408a), (689,0xddc57d05101740b404201e80e804401e), (696,0x37715f42c00e005102000c205802b814008403d01d008804001e), (700,0x3f41e20cd05a82b414802c), (702,0xfe07e83c419a0bc03f00a404a005), (704,0x1bb8afa0a202d015408403a011007802a005), (706,0x1bb8afa0a203081740aa04202080fc05e022), (708,0x7703ac1a00cf066831811c04e), (711,0x3c81e20e6072034019e0cd063028811c04e), (712,0x7d83d01780bb05a8290132034), (714,0x8003f41e80f1070833417807c), (718,0xfe07c03c419e0c005402000fc07903b01a00c205802080dc05c008), (721,0x5801fc0f8070033c1920a804c821c10007e03c81a00c205802800f4074038018009804001e), (723,0x10007e83e01e20e806e83601a80d0066032418c0c005d82a014009904201c4070034), (725,0x12805a82b41500a50388124070029)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x689039381a740d6208bb021a803240dba04ad045680eec197e0887039481e7c101e018f0821826640492024f01678074c152a0a0f0091804a400360821041f831d403fa0ac5018182b44071e02170555803f411fe03750214812641b85030381678283c077604ad025d813341a9e02bd03ff803340a460067055b81f84154100c983cc8005422b20b1a8026c00fc04ea01eb0847846b4001e06c503bb8324c0f12073108c982194004606ef0265822a4009a10f1038a4013610e20777043280984136a002704b880bdc1eed0023836281ddc19260789085381c0c11760851042a8214c10ca11bb038a80bdc074209710011826d4006e09b3012f8098c038e0ad1039683e9408fe0475023e82664009a07c106128405416b607b504078006c0e521161089140136088e01c7038180e8405ee0777064981e2410a2085504298219422ce0b19018981cac11de000b0174808440f6a0a9704498006c16b5003f813a807ac211e11ad000781b140e6210a7038181ddc19261193043880fcc1176085104298215c10ca0acf00f2800fc03d201dd00f084154003a11cf071d810340e5606ef03968402c0fd201a1012f803240e2a02f701d0825c400460333020381b74115a03bb0603812ec1a9e004d018180e3422da04df81ba834c2009b0703036e80eec115a04ad01d081bbc0e5607270358832fc110e072906a581e7c101e018f046c845b413320c75029180bbc03a6004d021a8410c024601fd012482b1201930731012f806840d8a01e505678473c0dde07e9001f8423c004200c9020381b74115a0c07026683e840f7a11d48203c1e2422d5027580f58423c235a000f036281ddc1926078903988429c0e061193043880fcc1176086502258228c003a0305020381fcc0c3611a7013a843ec09ca04dd038a8217c05ea11bb0244c2d740ddd040788c98156c0d8a048903e181fa40fda040703774122610ca06c502258228c060a08bb01f98464c003a055b03bb8324c0f1210a70381809d40e2a026108dd842dc0dde001504548101e13d204ad036e409d610ca06c502258228c060a02f7086f843ec0516028105858098c21d2072c80f5c46b4001e06c503988429c0e06077706498464c07e608bb042a8214c10ca0f3103978387c089608a302ad831dc197209a90851812341692072d05a3811b40e52045701d88097c01e6001d0182807ac219607f3013a407ae10ca08bb01f98464c0d8a072f0225800741e62077706498156c21460729007981e6c214e070304298228c13520855063b82d240762048d022b811b419720e1f00f5812240e2a0407027681bba09130865036281cbc089608a30182822ec07e6001d079881ddc1926055b085181ca401e6079b0429826a410aa0c7705a480ec4091a045702368387c0f120851017b80e8421be10fb0189805bc0016041980b882a5a080f086503628112c1146030503968156c0eee0c9303c48429c0e060851062f805bc0516017d00b880a0c152e015f01778307402f10305804c8028c01420ebe813ac1b140eee0c9303c480a04216e029900b8407ae0e5e07c303f4846f402eb04cb0377405c60eee0c93042a8214c002a001b03c181b7402ca04ad05688092c12b60c74800ec2b3c215d000f88d68464c10e203f30853821440eee085504298215c10ca000f086581fd402ea081703f2800740e260a49035d837dc0d4e073b034981b54194e078900f28026c0eda0d430545805c403d606ff064e81c940b3a026908638460c05f2033107ad407ae0daa009b0428837dc0f1207e503bb8219422720725017b825c40046003700728071c17a200d903fb802f40b450171836a8026c03ca085106fb81e240fea10cb030d843ec05f202f7086481c9402e2059c800ec05d40fca000f040b81fd4219611ad08c9821c407e608bb0853807ac04ea01e5004d82544080e0419026e80c14180a093301318095c04ba0fa5023a811f40039041983f28026c12a211c5045d821440eee0865020c80bdc12e20335019681be4200e0e3b05e8838a4136a0037015bc0adc1aed0419843880fcc11760851043281c7c0dda02f907ad838ec09960ff707148301421e9040783f28026c12a211c5043880fcc117607770432802fc143600e500748073c200e01bd038f8301405ee04cb04b88008c12860036813ac07ac02ea07e500078205c0fea10cb08d68464c10e203f3045d8429c10a20777042b821941c2a06c101a58106c238a100908a1846bc0d86009d010380bdc23520971048981b3c066606cd022382c6412060211043d80bbc139e0407024c81374180a11d9013a8098c083210568203c227c113a08bb0428838540d9a0211022381b0c0eee0865017b825c4066606c1040b821c407e6085504298215c08220e3b032f8169c095603ed060d830940762051d02038343c09be048882d3c1b34235e0e15076d81b2411ae08d903cd8063c23660cd306128074c1a260128820dc205c044e11a908bf40d2e017e00b908a1407ae02ea000f03fa846b42326087101f9822ec214e08530432819dc0cd2044b02ad819fc234e11c702078139409ba04e300f582e84084e0b9702148471409160673020d8451c139a08e1069c405d6001e07f50865846b42326087101f9822ec214e085103bb8215410a60857043280d2c0e260a49035d837dc0d4e073b034981b540ec60ca700f28026c1c3e044b04518156c18ee0cb907a28428c0eda048d05a481d1c1a8603b102d3805d40f360a8b02728126409c606ff05d083b6c193a02e7020781c941b8e063901a280a2c179e0c7481a5c003c0fea10cb08d68464c10e203f3042881ddc10aa0853042b82194069606b7070881a8c1496068f039b81b440f120d4300f28026c151605b1037d8132c11520c9d039080984237d05b183518215410ae0737035b8292c1a860a8b03688026c03ca0851070881e240d1e07f501f981ddc10a608650103802fc23760721017b8327412e20023001b8039400ee11b481a5c003c219611ad08c9821c407e608bb0853821440695) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6dd01dd8085c0f82087b07838006c007201c708be81ed4145902178428846b40eee000f064981b1403d6108f013a800fc009a0099038a8219405ee0971019a80284214e070300518244c0e56073100d080c0c065a033308c9821c407e60853042b80c4405de02168181c1e240f02078508be800e2042f073100d081bbc0e56108f036281e240e06) (ReplayFast.packedGroup 1 0x85e001e11ad036280134014210a703818219401460099038a80bdc1226072b03bb825c4066a003f013a807ac211e0c9303c481cc42326085100d080c0c0192))))
def a2 : List (Nat × Nat) := [(7,0x3f81fa0f8067832418009904381e40b0041), (14,0xf106c03401920c604401e40d2029), (17,0x3f41f00e006783241800a804c821c10007f03c81a00c205802000e006002f), (31,0x3f81fa0f8067832418009904381e40d2058), (38,0x7f03f41f00cf064830013208703c8160070030), (100,0x1f00e0054021010007903b01a00c205e02c015408803001680a404c005), (184,0x5502000fd07883501800bc05a827813808703c81700b00550220100052025), (186,0x1e20ef067830008002e), (245,0x3f81fa0f8067832418009904381e40c0058), (267,0x1fc0fd07c033c1920c004c821c0f207603801600ae030), (314,0x3f81fa0f8070833c1920c004c821c0f2058), (347,0x2520e004001fc0ee06102c014007e020), (385,0xf807002a010808003c81d80d006102f01600aa04501800a404c005), (386,0x1b00c0050026411008703c8100072029), (421,0xc6054026411008703f810407e028), (515,0x1f00e0054021010007903b01840bc05802a811007003001680a404c005), (524,0xaa04a42000fd07883501800bc05a827813808704201e40b805802a811008002900a0030010005), (525,0x7f03c41c00d006482a013208704001fc0f2071034818407c020), (580,0x7f03b81800b6058029813c08e03f810006e02e), (623,0x3a81cc0e405b82d41660a2), (728,0x7c038019e0c906002a013208704001fc0f2071030016008202f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e901a8812ac095a0601070c80b9a079b03a3017b8214410aa086503868111c15e60d1d082b817f4112a000b072a810dc05e103c58450821c410a2085504298215c10ca10c903808111c05f20f5b07d28415c074e03b508b382f5c06160475030180fa405d20d3304f18233c1ca502e380f58013405c207e504328464c001e003f00638026c0fe211ad043880fcc11760777014080a3405c602f704b880cd4065a09b503d581ee40f1a0951049982bb40df20c05005f82e9205c7004d0170807ac0fca003f004d821942326000f006380a04053a0c670147846b410e203f3045d80b8c102e064505ff824cc180a04dd0265813041c7603c507cb40b8e009a02e100f581f94007e009b04328464c001e00c7014080a7418ce028f016981574116208a108d6821c410a20857017180e9c076a094f01f480d44099604cd02608394c11e21045038f80f161cb211b681a8c1574116208a1043880fcc1176085304328301409d20b97021482514095604a3069c817fc163102e3801f8026c009a02e104328464c001e00c7014080a3c03d607e508d6821c407e608bb085381c0404e204cb026081bac004211b68138c157411620c050274824cc0956080f0383407ae009a02e104328464c001e003f00638026c0aba08b108d6821c407e608bb0853821440eee0853042b8112c0ca60605032a8190c208e1091024a812641e6e08d100f58132c09ae0e5304b88411405f610c9014080a3c045202170389408a60896055d04588228410a20857043280ed4120a105d08284085e0e020b010375407ae0c9a06530458837cc172e0429025583cd2009b1193000781574116208a108538215410a60865002681c3c0ec603a701da80fa4042e0261012f8098c0e4201eb03ad4085e001e08a108c981574214e004d038780ed4116203a701f481d8c05ae003f04288215c1c22078904328031c013607f1042a822ec10a60871068c846b40eee021704da841240e4100c780f28031a042f02d704288215c1c220789004d81fc410e203f3045d8215410a6021700f28193c216e11bb000a81bec0dca04cb01e680f1410ce0b04810bc214410ae0e1103c481574116200c704da842dc23760027000a81bec04e206e48063c1574116208bb0567807a42121004d842a8464c001e08b1045d8214c10e20857068c81e7c0aba08a101f98429c10a20865070f8112c18ee0cb904d48428c08c2046d05a480b9c135a04ad0840819140bfa064708de83cbc208e04bb0260812642192004d028e811040e25004d801f8026c05ae0865045d80fcc2326044b000e80a0405a60853063b82154001e08b104388215c1a32079f042881574214602e70256822841352046f08de827a4099a0f290627802fc0dd9003f88c98003c0aba08b10450846b407e610a7042881ddc10ae0865070a81b040daa034b01d380ed407d2003f00268085c05ee0ce104b881afc15ae0229012f845dc0fd600c68114c1ddc10ca02f704b880e4c074e0855042981b3c03d70d1d07d280ba416e900c788d681b54007e000f04508464c0aba10a7036080e9c116203b501f48085c0eee0865017b825c4072602a506708215c07e60851070a80134018e07e5016b80d2c1176022900f5831ea054b01ad00d0809d61f4a06ce8114c21440eee0865017b825c415ae06bf036a822c41142087101f9822ec10aa0853058c838640d9e099308ea8133404360b9680f5c0b4c053a01ea810bc464c235a000f085381b04074e003f042b80fcc10a20e1500268031c0fca06d5016b821940696055d0458822ec0d860261004b80a0405a6029d010b80af4037a022900f54085e0daa087101f9822ec035a01a1060281b3c0982105a80f5c1b54057a01bd02668203c1bc500cd825581b22018f07e5036a80b5c10ca03f301a581574116208a1045d82b3c083608ff084881334102605fd08d482c640d9d004d81da81574116208a1045d82194089606530302819540c86090502058103c0d9a0495024c83cdc1a9604f102ca400fe001e08a108c981574214e11ad036080e9c116203b501f481b5405ae086501f980d2c10aa08bb0429821c410ae0d1903cf821440da20e1f0225831dc197209a9085182d2405ce06cf05a380f0c05c604ad012f81b0c09d21087004b81334189d000f88d68464c10e203f3045d8003c0e6206c500f58423c04ea003f002681eec0f7e07e903778132c180a01bd014e8019c0e2a00a38130802640501006783bb8219405ee0c1f04b840136007e027500f58423c235a000f036281cc4214e070303bb8324c23260851043280134013200a3005081c5405ee0971048980cd40e56047d010b8019c0f82087b006380c0c0b3900c7817b821c407e608bb042a82194035a01a106028069c0856072d026e8111c1f4a040b022281414118e066306994019e001e073108d681b14009a0099038a81ddc10ca02f704b880cb40dde1193085381c0c03d6108f013a800fc014600a1023e8085c040e0817048981cac066a0c9303c481a240d3a087101f9822ec10a20853042b82c640622072d017780684060600c9021a81b74095a08ad01dd832fc110e072903cf8063c20860999056880924059e01d300e58091c152a0a0f015e837f40252001b04108031c019a0c7505ad80a941ab60aa100338148c162203508152c1eb40fc20b39055c818dc0549047d843280bdc1226072b03bb825c4066a06c5064981e2411760851042a8214c04be0263039683e94088e0903058c8084408fe0475023e80bbc05d207c1043d8224c076205a3001c8071c09da0a9682d1c005400360f07036e4085e001e11ad036280134014210a703818219401460099038a80bdc1226072b03bb825c4066a0333001f809d403d6108f03988324c2326087101f9822ec10a2085504298215c042e072d02238240c16320211017481f0410f6089d02ce806b4180a01a705b9810ac088a04bb02828231c1a9e0d3104498126416b608d90208416760d8a0789006481b7407760f07000d800e4038e117d0276c1ed40379) (ReplayFast.packedGroup 2 0x3b501f480e44078e03c308b38253c066a033305e4807ac009a00c703cf812ec099a0d4f01c780e3405d209930215811d41f49042b81708026c0fe20851042a8214c10ae0d23035081a340d6a06f903a9837e415160a8905c78006c006e09b300e3801dc22c2006d03d78334a06a308550458822ec10a60871042b834640f3e055d04508214410ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc0501a88193c0c0e0aed04a240f0e0eee08650853846b4001e1193045881574007e02e301308097c04c603c5017b825c4114203a3045d8215410a60871042b83464079a) (ReplayFast.packedGroup 0 0x1a8c0fa40786))))
def a3 : List (Nat × Nat) := [(7,0x1fc0fd07c033c1920c004c821c0f2058), (31,0x3f81fa0f8067832413208703c8160082028), (38,0x3f81fa0f8067832413208703c81800b0041), (51,0x6783241800b704c821c080031), (81,0x17807c02000fe079034016006e029), (99,0x1fa0f1067832418208804381e40d2029), (102,0x1fa0f107682a0098028), (245,0x3f81fa0f8070833c19209904381e40b0041), (267,0x26c0b605a02b80fe07601c00d0052016), (276,0x3f41e20ec07083401920c606082d413208703e01c0090018), (312,0x1fa0f807883b81c00d006783181820b404702000fe07903b01c00d006102c00e0068020), (314,0x7b03781920a804c821c0ac028), (338,0xf606482a013208703f81840be028), (369,0x7f03f41f00cf064826410e07f03c81d80b0041), (424,0x2000fe07e83e01e20e0068033c1920c606082f01700b7058029c140099047022010e07f03c81840b0041), (482,0x4001fc0fd07b033c1920c105b02c015009904381e40ee05602080d8068029), (486,0x7b03401920c105b82d013208d0438158082034), (574,0x1fa0f1070033c1920c005c02dc16a0a804c821c10007f03c81dc0d006102c0100060018), (630,0xb0038010006102f016004000d), (718,0x3f41f00f1070030016a0a8046021010007903b01a00c205e02c01540880400180098040005), (721,0xfd078830017808c02000a404a005)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x913044f8117208670817017081f94012e04330136811be0aa6055104df811b6039e0f0a8219c025c102e07f5017081f94050209330148812141e160dd681bdc219421b209d1022483b6a061f081703fa80b840fca03f3045d844540e0201cf01488025c137e0e6500de81c34088e0f5f017c8380a011f085101f9821c42326000f001f81314117610a703bb8214c10ae0865038781c841c220097087380dec1e2e06d103c48004405be01e5087280a04136a10b70213810b40522028b014780084004e0af9000a819e4023e06fb04b8830240dca0e27017d83c240776097906548023c01b600df069c81f740fbe07f903e7844fa0023085101f9821c42326000f001f8215c1c2206d103c4822ec1e2e07210219821540d1e0853035182a3421ce0097039b81adc214e070f02628155c0eee0865071280f2c0dca02db03cc8005408c20881045481bec004200b5065a80a2c012a006500488022c15a609710729820941192049505c3812bc09560061002e81fec008a00a7077d8293408d60283042783a9c049e082f03aa82a5c089202ed000880c3a08d701e9082a8422a08c304c5045d838940aae0871042b8219420c60d53050f83bbc180e0d5d024c812bc095604f1059e834ac077e053102228221c113e038b01bc823a42311044584288214c2331037b88c98003c098a0557043880fcc1176085304578127418060cf902558128c06f604378317835e206f7085101f9821c42326000f001f812740aae08af067c812b40dca08570708812ac1cae07430254812bc098a0c03016f822ec1db210a7038780ea40e420ed502198439c012e0737035181adc10aa0853043282e74142e097507bd80c7415aa0d5d048a81bec10520ded03ad810dc0f8200db0073803ac05220ecb003080244130600a5002280dec03be01db04ab410de10a203f304388464c001e003f02628215c093a05570457833e40e420433025482194214e070f01d4825d4122a0ded03ad8214c10aa0f7b037d8128c1a9e0a17056a8217c173a04ad03728384409560e57060180b7c11760ed9076a8221c22ce119d017381d54113210bd0298410ce10a203f304388464c001e003f08738025c10ae0e110262822ec10ca02d7016383c5c0da203cb033d80794085710e5021340f2e0da2078902ab838940dca0015085b80f1e159e01e9082a80f16170e03c3820680e4e0956104c8163c13140aae08bb04578127418060cf90338809c6095604a9020680136126e0eda801fc13140aae08bb04328112c11461093023581244084e04510229819742101000f88c9821c4117610a7042881ddc10aa0853042b82194235a000f0450822c40aba0d1903cf800fc1b9a0713002680bdc07460af704b882ef415fe0b6d01dc80ccc066a039305ed80f2c0dd60c4104c98031c027a02710103808540e1a0447023a82dca04e304ab037581c4c117608570634813a4093204cd079b808540e1a044702198415a042b02d5012f823c423aa01eb8163826da027b08a1045d8112c03d500c78432838bc0e1d004d84328464c001e10a708d6800fc1b9a06c1006381c4c10e203f3045d821440e020261004c8013405aa0281014e804f4042a07f3040b809c405f20f5b05d4826d40f6e079100de838ec09ba0c048138c205c0d8207f30380802640e260261016a80a0405a6070d00d0845ec16be10db00138302420b21175047840856027a11930007800fc1b9a10a7038080134235a06c1004c81c4c04c20865006382154116208bb0429821c410ae0d19045080fcc10a20777010a80be41eb60ba901388132c071f04c10729409c605aa02810145822c411760271047f81edc06a307bb0600408560d820701004c81c4c04c202d5014080b4c0f3e055d0458822ec0e1a01a1010a80f9c076e0bdb0255827a409d20b450375408560e26070d00d081b040e020099013080b54050202d3038281ab40d32068502ae822c411761059047880b04099a08430138823fc09d2094503db81eec092a04ad06ae80854216e06d9041482c92027b10a708d68464c001e003f06e681b040e02009903898098410ca00c7002680b540502029b014780b4c10aa08b1045d8214c10e20857068c81574114203f3022584604034201eb01f38416411e202c1026680b8c027a0677033f8469c0cfa0427027183ba205c706750598407ae0f3e0851042a8214c076e03af01dc82f6c16920d6e809ec068405aa0099013082154116208bb0429821c410ae0d1903cf80fcc10a20865082c823c4099a0df30255812b4094602e704448222c112a101f060e82c04011601770013804f406de042901a9818cc1a71004d8853846b42326000f001f837340d82009903898098410ca00c7042a822c41176085304388215c1a32079f02ae8228407e6085103878387c08960c7704d48428c0e160b49081b80b9c210203af0375812b41c5203e7062f8318c1292028b0299809440505003f842a8464c001e08b1045d8214c10e20857068c81e7c0aba08a108d680fcc214e085103bb82194007e07f1004d8031c009a02e100f580b8c0e260df701d380ed40f1203e901a881c9405ee097108b380cd407220759001b826cc038e0ad101c780e3400360cc1017482a5c22c209930079808441332074703af835b4033e0bf281a8c003c1142119302ae8429c05c6071301d3822c4076a03e9001f821441bee0789002680b8410ca00c7004d81fc4235a087101f9822ec10aa085301a8809a404da10c7022380be41eb60fa5069082c6417ae0ba903ac817f405d209b308408252422c90351801f8214405c60df703c48003c214e071301da807ac009a02e103f282194232600c7004d81fc410aa08b1045d8214c10e20857068c81574235a03f30140826d4216e029d00108009c002a057d037f841140dd20747026581d7c101e0bc305f2824cc0ca204268171c07ac009a003f042a8464c001e08b1045d8214c10e20857068c81574114211ad01f98429c0eee086501718098404be026301e280bdc0746097101e680ed406a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4a3021b82144117603f308c98003c098a0c0304578155c093a04eb0255812a406f610a70438800fc011e030f01d48128c095a04af040b81fd410ca02c7017081f9410ae0b9d050b825d4063a085f048a8353c1bda0433068f81c7c0e3206db074b81e74039e01c901238017400c2023301df802a400d2020b02988036c17da09a1022280274110e) (ReplayFast.packedGroup 1 0xc3e159e04ab08e281b241bda080f0367836e40393029d074b401a62326000f02628155c10e203f3045d8214c115e049d0601813ac0956))))
def a4 : List (Nat × Nat) := [(7,0xfe07e83e019e0c904c821c0f2058), (8,0xfd07c033c1920b6054026410e07903801800b0041), (31,0x1fe0fd078838419e0c9063026411c084), (38,0x1d00e406803301920c60628220108048), (52,0x7e83e019e0c906002d815209904381e40b0041), (71,0x7e83e019e0c906002d813208703c81800b0041), (99,0x4001920c105c02d01600990490180080034), (158,0x2000fd070833c1920c105e826411a087), (228,0x17907f83b81c00cf064821c10006102c015c0a0020), (245,0xbf82b80dc03e01800bc04c021), (266,0x7f038015c07f03c81b80c205701f00c005e026), (312,0x1fa0f107683a01a00c90630220108048), (355,0x1fe0fd078833c1920c6054822010807f), (369,0xee070835c1a00cf06302380c2057), (391,0xff07e83e81f00f107703b41d20e006783241800b6054028810e08003c81840b004101b80c0050020), (424,0x12807883a41920380148098042008), (445,0x3901a00cc064831815209904201e40e2069), (455,0x1e20ef06782d815c0a80538288108029), (457,0x1fa0f1076835018a084), (481,0x3f41e20ed07403501a00c90630220108048), (482,0x10007e83c41dc0e806a03401920c604402100e0048), (483,0x2000fd07883b81a00c906302a011008403c81c00d2029), (485,0xff07e83e01e20ee07003401920c6054022010808003c81d80e006002c00e0060005), (533,0xff07c03b81c00d0067832418c0a804c823810e08003c81a00c0058027010406e030), (537,0x8003fc1f40f8077038019e0c003f01e40e20680308160082037), (546,0x1ba0cc056023410e00c), (560,0xff07e83c419e0c905a82c015009904381f80f807903800e006802d0148090018008), (565,0x7403901a00cc064831815008804201e40d2029), (566,0x16107f830017e0800388184082038), (567,0x8003fc1f40f6077033c18008003f01c40c20580280104070020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9b0199811d410aa085301e5826cc134a10e7028782b840baa042d088d842ec137a0ddf02aa4175610ae04af02548357400ba0b3d01ba802ac0715042d842880fcc10e2003f03a1804b4098a08bb071281b9410ae0e1103cc800540f12070f01d080bdc10ca0e8302ab8287c170e0881024c8459c167a0755067b8458401e610bb0187c04a4084e011f808f810b203f3006903bb8219405ee09710196822ec2326000f074183c5c10a203f30438800fc098a055708538215410a60857070a81b040da206bf01d081f9405c2030f019b807e41012080f05f6810a4084e06c902098120c0956111b044982e1c1e7e0ae080fcc003c232604c50034821941d0608bb078b81ddc05ee0971042880fcc10e2003f036880cb40d7e0e15085381b04074207e5017080c3c066e0e25035e8215c0666047502ab812ec013a09130366807e40956111b050f82e1c11020499058c81b3c1d2e01cf014e811740a1205278143814960a1e0ae108c44142610aa0853042b82b4404961165029a80ec4089e10bb044980f741e99045d850882c840156116480fcc1b34098a0e25035e81e640da205570364803cc031e01bb00e98048c159a01f9050f827341102031101748117408f208c50216412ee10ca0e83036880b840fca100901ca411d60aae0da1028a80f861aba0b8681cac0b840996050f025d40cde072a0d7f08e2838cc0d9d030f8262822ec1c4a06bd03cc81b440aae086505678354c170e08810257812ac22ce06c903668203c22d2023380c78048c011f01d300dd401a610a203f304388464c001e003f02628155c117610a703bb8215410a6085704328023c05c20069078b80c3c102e0475004d807940c0a0607028c8146c184a02330255833e411520509038081bb422360bcd085d80bd420f603e10213825c41e16020b03d28394c066e093a8284c464c001e0857042880fcc10e2003f0047822ec00d20f1701878205c08ea009b00f2818140aae02330255833e4115204c503038146c214e05090134817fc03ca0871038681be422361139085d81eac084e020b089741426013602e103f2821c411760281049980a44053a048505e88399423220433805a81be20467000f08c98155c098a085101f9821c4007e008f045d801a41e2e030f040b811d4013601e503038146410aa0853028d830940a2e0515042b8181405c20f9508538219408660701038c817540c4604eb0443812b4095205250293835740f3e06db059e814241a4e02e701c580cbc112a037d02fa81bb41b5a0233038f4188e0e3208710454822b40dda06db0119817fc0e3d023380fa80794102e02e103f28131407e608bb042881ddc10ca0259074b83dc404ca02470301808cc0f1205fd041183ad20c0f02e107ca812ec0996050d0281c140c0a120d828302c0b841f2a04c502ab812541b4204bb0265813360a1a0e0a8219c003c011e08bb08c9801a41e2e0475004d8214407e60871001f80c3c102e02e100f283e54098a055704298215c08660da1028a8145c0baa026901368096c04ce04cd0454813ac1aba05c581978349a099b087101f9822ec10ca05ff004d80b840fca085103bb81be41cb200b5089c8036c0f56078902fe803a40522082305f48380208eb008f01878205c117611930007801a41e2e02e103f28214407e60871001f813140aae10a7042a8214c0d8206c3004b811d41e460433028c8146c0a2e0c25026680a040baa0291088d83c2c20f60bcc8266c1b0c04d2113d06f2411d6012e0817045d83c5c05c207e5042880fcc10e2003f02628155c10ca0acf04e8845fc03c60e97049b8073c17a200b5035f822a408470393027540c3e117611930007801a41e2e008f042880fcc10e2003f02628155c214e0777042b821941c4a030f023a821f4115203c70266812ac170e0495024c836840b8a0e5303da81ee41012080f0822810a4084e0e370209812141a620423038081b6c22360d4f059e842ec0762037901c54108e1152009b0170844e40dd606f9071381bdc1a9e026908c682f4c216e029d0057802dc002e042304cc4133610ca0851045d80fcc2326000f02ab8131400d2030f01e3821c4007e008f023a822a41c4a0f17017081f94099a0719036d81bb4101e05c505c3812a40bfa06030732826fc2322071e8301c203c013607e500e78071c17ea060185e8801ae00d6003682e2c003c011e08bb08c9801a41e2e030f004d8214407e60871001f821940aae04c501e380b841f2a047504548215c092a0da10729812ec0996104507054133610ca0851045d80fcc2326000f02ab8131400d2030f01e3821c4007e008f023a822a41e2e04cd05c3812a40b8a05fd089c81be40bff047b08c8417f60f12079107224132e0fca04ca82eac0b840fca04bb049981464090a04270216804dc1a7105c5817081f9411760d7f08c681bcc053a080f07324170e20ce0b9a82dcc41ac14b105a788368299a0abb106705304148e20d20a5c8282c41ac14ed04e98834829ea09bb1067053e41336117611930007801a41e2e008f04328214407e60557026280c3c078e11c50438800fc08ea08a9004d80b840fca0857024a836841ca61045026681d040df2080f005a812ec01b6026d00e7837aa099b11c50134835fc097604c1840781bca08eb009b045d83c5c05c207e502628155c10ae1063050f83bbc180e0d5d0255811d40e32080f07ca812ec1bda0503038f8154409820e96823ac12ac098a08bb06038026c1e2e02e103f28155c10ae11c506f6811d40e82080f025d809b40997055302a8826fc09830f0904b7412ee05c207e50140824cc0522048505e8811fe1e12054e823ac026c05c207e50438822ec231a0bd3014580a741e120e6503dc8203c175e003680e4c1c1c0e1a080f00e484632061f08bb08c98003c00d20f17004780b840fca085101f9821c4007e04c502ab81b0c012e030f045481afc231e00b506bf8036c159e01cf05c38399409560437840781b22061f06c3045d83c5c05c207e502628155c10ae0d53050f83bbc061d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x475071280cb4066a0f170438800fc214e070f070881bec0dca0789000a81e64163600e50145801940bea03cb04d2810b40a1e05d503de82e1c09b600db02ffc3c240aa105f5843282144117603f308c98003c0aae04c5074180f1c10e2003f042b838441e2e0777017b825c4066a0e25037282c6c05160799000a81e24214e070f01d08026c06660475042a80b5c05b604610440821f422ce075508ae82a5c01e202110079803dc0eb607430206812ac2236049906ee810840a120d4902aac104c05060d4f06988351c04b211308216c219410a208bb01f98464c001e0557026283a0c078e0871001f8215c1c220f1703bb80bdc12e20335071281b9416360065014581e64002a0789085381c3c0742) (ReplayFast.packedGroup 0 0x3cb817b825c40666))))
def a5 : List (Nat × Nat) := [(52,0x3f41f00cf064830016c09904381e40b0041), (53,0x2500a803400fc07003001780a401e008), (71,0xa6838010006102e01600a0020), (143,0x7703781a00cf063023809e04b), (228,0x3fc1f00ee070035819e0cc06482d010e08003c81a00c205801b80d0052020), (252,0x7e83e019e0c9060026410e0790380160082028), (281,0x70033010006c03081600aa050026811004000c), (391,0x14c07703781a00cf066031811c05c028013408800c), (411,0x1fe0fd07c03b819e0c005b82a014e07903401840b004101b80c005e028), (458,0x2000ff07d03e01dc0e0067830016e07e03c81a00c20580280104070030), (485,0x4001fe0fd07c03c41dc0d0067832418c0c005b82a0144099044021c10807903801a00c005802080e0052006), (496,0x10007e83c81e20ee0740398144070), (529,0x2000fd07883b81d00d40680314160084), (537,0x1ac0ae02b010407e037), (539,0xcc05401840a2028), (558,0x5e028010007e83e81f00cd06002d410007f03c81a00ae05502080bc05a020), (570,0xff07e83ec1e20ee0730324144070), (575,0x8003fc1f40ee06f01f808203f), (605,0x8003fc1f40f8077038019e0c906002dc13208703c81a00b005002080e0060028), (608,0xcc05701840a202e), (613,0x4001fe0fa07b03b819e0c004001f80c20580280104070030), (614,0x3fc1f00f707302d80f2077), (622,0x62305d02d8074036), (628,0x189416c036), (641,0x3fc1f00f706b02d80f2077), (642,0x17a415c02e), (644,0x8003fc1fa0fa076039019e0cd05b82d413808703f01e40ea055), (657,0x1844168034), (658,0x2000ff07d03b819e0b805b82d413809604381f80ee036), (659,0xbc04001fe0fa07c03b819e0b805b82d413809604382000fc07903a01a00b0036), (682,0xbc03fc1fa0fa07c03981c80d206783341960b705a82880f207403401600ae038), (686,0x189417403a), (723,0x59504f027003c01c), (732,0x17a415802c), (737,0xb2a0ba0510278138022), (738,0x3d81dc0e8073831815e087), (766,0xe807203401980c60440210052009), (767,0x8003fc1f40f607701f808203f), (768,0x28012806002a00f2068030810407003001780a401e008), (769,0x16106002a00f2068030813408203001780b4052008)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa1048981cac03f2049900e3804b402de08570199811d410aa0689042981a74151a0871001f81cbc06c604ab088d8287c139a0881043e82684060a0b1908ae810140e5a0e3900b4810841cce014f0209806fc22220d7081b1c1cac0aae072900c7803cc1cc6012308ae82b3411020a1e80e0c214407e6087108c98003c007e00690397803bc05b202d50432822ec0aae04c5006583a0c0d8a03c703bb8324c00ce02f704b880cd41c4a06dd058d80a2c002a0799042b80ccc08ea0789085381c0c0742085502308220410fa11670395807e422ba0499027082a5c20160211007981cb40e520de106a48446c0842050902aa403be10ca0851045d80fcc2326000f02ab8131401960e83003481b14078e077706498019c05ee0971019a838940dba0b1b0145800540f3208570199811d40f1210a7038180e8410e2003f03978215401de00a1048981cac03f2049900e082024101e0bed06ac810a40e52072d020983524223a0d3106a7844ca0383085101f981ddc192607890262822ec1c4a06dd03cc8005410ca00a1048981cac03f201c70438800fc0e5e0557019b81ca409560a1f0440821f4060a0b19020281cb412120e6704d080702066f01c700c7803cc03760a9703e08457203f308bb04328354c01e2088108af403be001e0069042880fcc10e21193001f81cbc0eee0c9304328032c1d0606c50262822ec1c4a06dd000a8155c078e006700fc80bdc12e20335058d80a2c10ae0333023a80cb40dde0789085381c0c0742002304da826940a1e0ae102a9815442176039101de80ba4071900cb842880fcc10e211930007800fc00d2072f085381c0c0eee0c9302628155c11760857043281c54019602dd040b803bc0d8a01e503c481fcc03f2001b000a81b74095a08ad01dd825e418ea04eb0394812541b420337082281cb41cce118d014e807041342019504e640cde01320851042b82ea41ca609b501b1809841b0900ef83bb8324c098a0557043880fcc1176085304578127409d60e5d02558128c0cbe0bed06af810a201970069038a8214407e6087108c98003c007e072f085381c0c0eee0c9302628155c117608650601838940d8a06dd01e381e24013207ed03cc80054006a01f9016a80b6408c208a903778032c092a00ef05c38203c1e1900cb80348464c001e04c5060181b140e2a10a70381802640eee0c9303c4822ec1c4a06dd042880fcc10e2003f0397821940aae03c703f68005403f202d503cc80b6408c208a9037780084006a009501458215c1ca6047504b88411405f6072d013480a0c01160ad100658153c0aa20511047482334167a038b01d88049e077a10ba8077c0194025a0c03036281b74002a079903f681e240e060689034e82324092a0b870257812ac00ba00610394838fc077e07fb00778405c024e012306cb81f4c103a07a10680407e60d8a0777064981e240132003501458269c229a10b68034c214407e6087108c98003c007e04c502ab822ec214e0777042a8214c10ae0865003483a0c05ee0f1704b880ccc066a032d00fc80cdc013601e501e58205c072a0da1028c8146c0a2a091506128357419f208ad020b8117407420623025dc2194077a02e908c58336c06210479828d8215410a610bb070e41176117603f3020b8205c0fca01e5004d80b7c10a20865036c81bac08ba03ed020881034088e0e290386800dc038e0e96822ec1c2c102e07e500f280b7c0e0e018f00dd8074c0c060b5703c882dec081904178432811241b2103cb80fc80cdc03ca009b016f801a40eee0865017b825c4065a0335045d8464c001e0e83078b8214407e60871001f81314214e085504298215c0e1e0e11037d80e840f1205b1001b826d41366007708738143c15a20ae101e5811e421760c25088d80ba419ee116703a180c4415f2075503cd803cc16f103cb8213830e41e1209f0819bc07e405be006903bb8219405ee0971019680ccc11761193000783a0c1e2e085101f9821c4007e04c502ab8429c10ae0e15036081b440d7e03a103f28205c079603370317812ec013a091303668175408ba0499020b8446c0c6e0509031c80a740a4d0639843283a0c0da20e9704df835f40d9d0637842880fcc10e211930007800fc0da208170262822ec180a067b00de810a4084e029d01238104c22820c5a820bc1b340da208170364818140f3600f300c781af4037603bb00eb8074c0246012900f8814cc09fa0d4f07318105c0ef20cd1021441756095604ad030281af208bb0865045d80fcc00d20e83042883854214e06c101d080bdc001e119302ab8131410e2003f078b807e40da2081701e580b7c0fca062f025d80274122606cd007881ddc12e2032d035f833e40baa0881045682b441632031108ae81af41e0206cf017481814039e029d022e818da01e300f10721418de10aa0ad108b28093c0a120bdd01f68124a0c5f03a1043283a0c10a20e1503bb80bdc12e2033301f9821c4007e0557042a8214c10ae0da1028c8146c0a2a0c2506ae8459c19f206cd045681af40c0a111b0311c42ec179a060781ee833c20c0b06d1040b81b2401e6018f00dd817d603a60b5681e5c07e410ca006907418214407e6087108c98003c007e06d1040b81f94214e06c101d081ddc05ee0971019681afc1c2a02df0199822ec1e2e04c502ab82b3c13a2117f00f1824dc1d2e06cd00e78075c053a116901e5809f407260cf902ea82204122a115d01f6840ea0bab0557067c8220422ba09cf04b181406134209cc81e5c205c0fca03a1016f821c410a2085504298215c1e1600d9050d80efc231603cb028c8146c179a0c25085d833c2079704c502ab8132c0a1e050101428357415a2024b0299407e600d20777043280bdc12e203350199822ec2326000f074183c5c10a203f30438800fc098a0557042b811d403f2009b01e380f2c05c2039503dc800dc136a00e5028782f441e12042d815c81542072b02e107ca80e52079708650428822ec07e6119300078155c098a00690741807e4078e009b042b81ddc0795) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3f0397813140aae08bb042a8215c1c4a03c7023a81b740f320015058d803bc05aa02d900e0809ec014209130395807e40932016904048203c17da0d59021481ca40e5a041306a4806fe1a620d4f06a3805be1052113080b4c214407e60777064980bdc07420865074181b140f1204c5045d838940dba0799000a8155c078e006704b880cd41636) (ReplayFast.packedGroup 1 0xb4c1f0421760913025d403be01960777043280bdc12e203350199801a419260e83036281e24214e070301d08019c10a203f304388464c001e))))
def a6 : List (Nat × Nat) := [(52,0x1fa0f8067832418009904381e40b0041), (101,0x1fa0f806783241800b604c821c0f2058), (119,0x1fa0f8067832418009904381e40e0058), (120,0x7403401920c6044015408a005), (147,0x7f83f41be0cf05e82e816a087), (180,0xff07e83c41d00df068033c1920c605d02e016a09904b022010e08403880d0042018), (183,0x3e81ec0f4079834816e0b5), (223,0x1fe0fd07d03a81cc0e406902dc16a0a2), (411,0x2520e005c02d4132096044021010006102c01540a004d0120030010005), (523,0x3a01ca0d5068032418c099), (534,0x8003fc1f40f607702f80ee03f), (572,0x1fe0fd07d83d81dc0cf05b827010e07e), (605,0x7e83c41d00d4068032418c0b805a828013a09904b02100e2034), (640,0x8003f41f40ec05a81f00c205d), (746,0x7e83c41da0e005402000e205802a80a0040005), (762,0xb083300e205c028013408802d), (770,0x3801980a804001c40b005501680a0040005), (771,0x3fc1bc0b7050027c13208e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23d08638036c0fc60b188199c025c21960751013083c8c20de0ba705bf81f8c05b20209049883b3c1fa90325804b8228c089603a904288215410a6085704328252c1ef6040b040a80b6405ba0df7037481bfc0f32078b0105836ac174e07e3058c8431a05bb0261010282e9a05b306f507a181d4204e303a90865830ec10aa0853042b8219403ce0f5f086c8252c1ef6044b004c81f94102e024d038d81c940dda071f005f808142351024d83f28432c012e01c9081981d7c0dfe0be5005a8320a0393074b037a81d44040e11a080e0c1f94021e103303af81bfc17ca00b5009bc072c13e1010f840b81d2c204a0750804cc43242196072103b181d6c0dca06fb03a68025c017210b904b5400fe00460c3b00078215410a6085703b281b4c0e46074f016b80984017203a9004b8019c1d52003f07bd80fe407ea06fd03ae8086c03620cfb0643840d200d307bd006d4019e0e46009703b2802e404c202d7000781d3c187611c5014081d84052202d302258228c01b60f4503f182d1c169a10fb062781bf410be0859017a8087421a1003f804b81d9401720261016b81d3c0da60c3b042a8214c10ae0ea907bd81bf4007e01a705e880b2c1681003f83a781d9410ca076102258228c08160f45008780424168e0fea8011c30ec001e10a7038881c4c0e02070903608432c04c200b9004b8202c040a0ba707af81c34002201b108ca83fc407f211a28008c1c4c1e56070e8007c2194117603f304388464c001e04c500118228411620067000883b94007e09db085d84612007f08bb01f98003c232604c50011822c400ce0011042a8214c10e20857068c81e7c114205570428800fc038203e505de82f6a007f08bb01f98003c232604c50011822c400ce10a70008837340e020557042a8214c10e20857068c804dc0d820099003481fcc10a2003f038780b7410ca00a10271812b409520e4f02fe81bac22e600210386826d408f6050d07d240706214e11930011822ec07e6000f0262822c400ce001106e681c1c0e020557042a8214c10e20857068c804dc0d820099003481fcc10a2003f038780b7410ca00a103cf833e4092a0da100e08393c17b6044503758394c0a5e0537001084114032a024d00778247c136501c1842b83684092a08bb02ab8131410aa08b10429821c41a32013701f98019c1142085103bb82194076e086705d680f9c129a0e5305f6825c40cbe06790180841842101013783cf822c411420851042981274075604eb01f282ef409560bda8034c22ec07e6000f08c981314004608b100338429c00220dcd03808219410a2055700508215410a60871042b834640f3e08a103bb8300c1c4a1063050f83bbc0d8204ab06ae802641c9e0bdb022281bac1ca603e70010825c4208a03cf017d803bc0116028f04f980a0c09e605308033c215410a60871042b834640f3e08a1042883c0c074603c90651841ec075e03b905ed8461c1359001180338026c10ca0851045d80fcc2326000f02ab81314004608b100508228410e2003f08538215410a6001103f280b8400d2064f032c8205c17da0d5902148109c0c9204850241826fc126609ad014e809fc0cae00ef01d38453c07d20d3902a18128c0a6500ef83808032e04d2070c8034c004405c207e500338464c001e04c50011801a410ca0851045d80fcc0aae08b100508215410a60871042b834640f3e003f085382e0c1c4a1063050f83bbc09320d5d025582f6c088a02e70065803bc074e04f10298833dc0c4203248077c07240e0100cb85c181264116204c50438822ec10ae0f05023d83e940c960ea08008c22ec2326000f02628008c00d20f1704328214407e6055704588028410e2003f03908004405be064f02154019e2326000f02628008c00d208650428822ec07e6055704588028411420871001f8429c00ce06c103f280b84074e03b506838453c145206c303648463c101e0e97014e8260a01430acf0606809c409d50069860180eac23550067838781b44074e11ab06014008e10a203f304388464c001e003f02628155c214e0777042b8219400d20c93038181cbc01960e83017b8019c074206c504b880cd401de02dd040b807940046009900508244c0e5601c10272812641b4204e3009b8446c0072028b016c814240a4a0c5c816cc1ddc00d20c9304328032c1d0606c5016c81b74002a0799085381c0c00ce02f704b880cd401de01e508c98214407e6000f0438800fc0742072f016e8205c004600a1048981cac038204e5042b8368409c60137001c8131411760c05023e845f205b3006903bb8324c214e070304328032c1d060067017b825c4066a06c50077807942326085101f98003c10e2003f01d081cbc05ba08170011802841226072b00e08139410ae0da10271804dc007201c70145813140aae08bb01dd832fc22ca07c1062e826fc08fa050f02a9400e60d8a0789058d800e40dba02d5800d830a2026f072b042880fcc10e2003f039781ddc192604c502ab822ec0e52079b00c7803cc05aa012d00e3804a413320485009b8109a05ab072b03bb8324c01e606c503c481cbc10ca0b1b001c81b740036078301dd83c1c10f60b1903968399c086a1043013dc2b440a6501c1836281e240aae08bb0432803c4038204ab067c82204115a115d036e81e6403f30015054b82c6a038306c503c481cbc0aae072903cd8063c02d20cf9045681b74002a0337058d405a60e52079b0362812bc095a0123036e804b41635002380348219401960e830362803bc03ca085101f9821c42326000f001f81cbc102e02dd03bb80bdc12e2032d037780cd419260789085381c0c0742006702628155c117608570011800dc136a01c70287805a409ca0da102a981544090a09bf01e982e340f820e19085d405a60eee0865017b825c4066603a1026280fcc11760851042a8214c02d20519028d8245408f20c25020b812ea02d301e5040b80b740eee0865017b825c4066a03a107418214407e60871001f813140aae08bb02a981544090a09bf01e982e3402d1) (ReplayFast.packedGroup 3 0x667075107a9830ec238a0097040b8432c0dfe0b17086481d7c174e0bd30106836241fc1032580078008c007e02710865830ec064a072103b181d34012e106f016e40c96001e0023001f809c4075210cb061d82194089608a307a280c940e360725040580814168e0333024b80e8c21f60b1907678216421920923064280eae018a06ed01d3c229c165503a3804e83f5a06670725059d808ec1016085504298215c10ca0f7b037683214017e09f1086480cac122e10448192c228c0896027101d48432c18760865004b80c940666080b016e80e5606c606ff07ee82c5c072310c905d340d8e101600970865830ec10ca00b50105836cc174e))
def a7 : List (Nat × Nat) := [(7,0x7e83e019e0c904c821c0f2058), (8,0x1fc0e005a01e40dc058027810406e034), (17,0x3f81fa0f807803401920c005b02d013208703c8160082028), (28,0x9403f419a0c005a82c015006802000c004c005), (31,0x3f81fa0f807803401920c005b026410e0790380160082028), (51,0xfe07e83e01e00d0064830016c0b5054826410e07903801a00b0041), (52,0xa0030010005102080f8070030), (76,0x1fc0f0070035819c0c005b02b81580790388180082030), (80,0x8003f41e20ee068032418c0b004402100f2069), (101,0x1ac0b403c81dc06e034), (119,0x1ac0b605a01e40ee034), (135,0xfe070035819c0b605702000f20710308138082026), (155,0x58415c07102780f805e026), (180,0x1fa0f107683301800a803401700a004402000c004c005), (224,0x1fc0e006b033816c0ae04001e40e206102c010406e026), (228,0x1fc0f8074035819c0c005c02d415c0a904401e40e206102c0138082037), (252,0x5402100d004401800b405202600a0030010005), (294,0x3f81f00e8070035819c0c005c02d415c0a904401e40e206102c010406e030), (312,0x3f81f00f006803381920c606002d816a0a904c821c0f20710348160082028), (317,0x10007e83e81d80bc05a81f00f2075), (362,0xfd06682d41600ad01600a404a005), (364,0x1fc0f8078033815c08003c81c40d00580280138070037), (366,0xf807802000fe07903881a00b005002780e006e030), (402,0xfe07e83e01e00d006483181800b6054826410e0790300160082028), (409,0x1fc0f807803381920c005b02a413208704001f80f207103401840b005002080e006e030), (433,0xfe07c03c01920c005c028013208703c81c40d0058027810406e02f), (456,0x1fc0f8078035816c08003c81c40dc06802c0140070030), (458,0xfe07c03c01c20df06483001700b6054828013208704001f80f207103401600a004f02080e006e030), (467,0x7f03c01cc0ce05f02bc1520a604701fc0e202e), (469,0x1fc0f0073033816c0a905302380fe07102080fc06c02e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x765016b81d840fca0c6700e580754034e0809039c821441bea06b903bb81bf40f4a021b005f82d2c00da0aa108d48476407f2083b001581e2c020a00fe819cc003c004610a7038880ccc005e032903b280b5c0742074f017b81ddc10aa0853043280fcc089608a3087d82f8c076a07e302f5817a405d20f45076283f3c0eba03f5058b83ec408be0b09037e80ce411260a1b05fc8104e052209a481f9c30ec0ec2003f0404802fc1f5a0b17037e40ed6001e0023085381c44074203b5024b8219406520bb9037380ccc005e0765016b81d3c05ee0c3b03bb8112c114610fb05f18459c0fc6075701f98229c162e034103ae80e0c1f9e0b0b01cf83154080b0291062540fce05ae0739035c81bf40f4a021b005f8286c01d202910036801bc04fe0281067a820f407d3004501e5c093c16d5002f83b280b5c0742074f017b8215410a60857043283aa4005e009b004e83e641ef610fb01fa81bf40ec2075d010d802fc0fca080908d4400be1d52032903b280b5c0742074f0428837d405ee0c3b01da81e24005e003100f483ec40eba01b1012f80f9c114e086f01e5800fc018a00bf07d5830d2079703a106fa830ec10ca044b0451843ec17c60c3103f180bbc079503e783b281bf4043600bf08cf40f2e110e034303cf80e0c151e0c0b01cf40ed60eca02d703a7830ec10aa0853042b821941f320f7b01fc80fd40dfa075d010d802fc0362025f015e8321c1439033383528215410ae0739035c82fdc0eda0d43054581d9405ae000f03a781a44214e0711001180bdc18760777042982194012e0261005c800fc089608a3004c843ec193a07e302fb81bf401b60f450138c0b2c16990023861d8003c214e08650011822fc117a090f013880ccc0e360725038081c840e3207e5078c8319c0d86024701d482cec172601e700fa8252c0db503338007830ec004608bf01388243c117a0885043c81f14110610a7042882194012e03cb01f281c4c1bee076303f280ccc0daa078900f28408407ea104501da82ea404da0269001b83e94079301c701e440cce117e0763004b830ec04e20851042a8214c10ae086501d480ccc1eda01e700f2809361ef6024c81f2c025c121e0851042a8214c10ae00b9010280b742066001100f3807940e8606d101d48252c1ef6033b037281bec15aa03cf80fa826c207970097038481d440e9a00b903f28471417a201e500e781b2c1e26100f01d481d24072b02f908b3409c60eca072303a78019e01720097001f4008e1876000f00118026c00ce10cb00f2809c4072a071b03928202c040a0b3b05d3808dc2192025f01fa80be407960ffb087b81c8207970c3b03bb81f8c0f1a0f6f001b81bb41fee09dc81cac09c40046006700f28432c01360c3b00078429c10a20395040580b740e260df703c480edc10de03cb04318218407ea10c906e381d7c174e10b7014880b4c0416020d000a81ba4114a036b005d8036c17a2096b03f1843ea0797002300338432c03ca10a70007809c4072a0c3b004d8202c05ba03b70428837dc0f120693039d81a9c0d76071303bb82194076a10c701368096c04d20267017c83e9413ba0ba9001b826cc01ca004100e3808dc15a209fd04e5820b405560947012980ee421f6076303f280f261ada01bc81dcc099c0fc6000507a88036a076f080b07d481bfa076b08510865807940136080b016e837dc0f120777014082e9c216e09b5014f832ec0416020d000d80054004e09fd017281bfc0dd20acd017a8229407760c7505df80daa072b01e508658026c1876070903a88098401720f2308e2841bc05020ba705bf81edc075e02d9014880a7c04120931085b8217c05ea09c304e482d7400ae08a50370409c60046006700f28432c01360c3b00078429c10ca0271048681c6c0e4a080b0102843b4174e07c103f182c642191027180118019c03ca10cb004d830ec001e10a70199809c4101602dd038981d8c0752044b045180e541e89027180078019c004601e501998432c01360c3b085381c240e9a075101d78112c11460261083782dfc10be085907a280b6421d60ba68033c008c01360c3b00078429c10a20777043281c441bea0765039181d3c0f1202d70130802e4007e044b04518019c013210b308dd84714050209b5085b81bf41e8a02d300138005410de09dd05a383ca40dce02f5010e843ba013300b9016b830ec10c210fb03f182d44030600da8033c30ec0046009b03b28003c0e9e0723005c800fc08960261085381c4410ca00670754807a4005e0e3b03ae806c42162086101fc82ec421f5003f816b81d840fca0c8306334008e1876000f001f8432c04e203f901fa84324004606cb036a81b0c0d9e080b005c8025c03620ff28011c09c407ea10c901fc800fc21960c3b0007802640046071b039281c7c10160205059d806c404860923064283f2c018a08a708184008e0132027101fa8432410c2003f08658008c1876000f004b80ccc0502029f01d78202c16760ba706d981d8c1fba044b045183152075f009703a681d4421f607e3079140266004603a9013880fd4219203f9001f8432c001e085504298215c03ce0f7b004c81c6c0e4a071f03768202c064b01b107f54026610ae0853001180ea410aa003f00f383dec04e203f501fc821841876000f042882194012e009903f280724049a10fb05f180bbc064a0df7065581d7c0747078707de40c96012e03f50102846841f850099804b809c410c2002301d48219410c6003f00f380cec11021167019e80c6c063a08570429821541ef601e3061b80fd421960c3b0007821440132044b087d82f8c1e8a040903f180bbc1f920edb03a8837dc0dd206ff01f78202c0f0e07990756409c6007e10cb061d8003c10ca0271036581b540d86080b0130802e4040a009705d3842cc22fe044b08ca81b4204e3003f08658008c1876000f013880c940fca0817019981c6c0e4a01a7059d843b4053e024701228027418ce099b087d8339405f602f9038e8432422e2071e8199c205c21960c3b004b847140665) (ReplayFast.packedGroup 2 0x3a1000781d3c0d22085106fa80bdc187607770429821940652002f019c8026c013a0bb9087d8244c0dce055f03b081d5c0f3207e504048069c18ce02cf014e8075401fe08a7058b821bc140e0c9d01a0825d40eba049b01fc8100c04be0cdd059082d2c15f6030d056882d0c070e0383006280f44073602c106128144c0a4208d104c3403fe0e9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d03bf800540dce08a504ac8221c06de074501ad8201403fa0b58807fc086c1911002f819981a9410aa0857039c81ae417ee076d06a182a2c0eca02d700118429c0e22) (ReplayFast.packedGroup 0 0x82c275c1f9a028505e580af4041e021d055d82b140052))))
def a8 : List (Nat × Nat) := [(17,0x7f03f41f00f0064830016c09904381e40b0041), (23,0x1fc0fd07c03c01a00c906002a413208703c81c00b0041), (31,0x78038018007f03c81c00b004f02080f8070030), (51,0x3c01c00c003f81e40e0058027810406e030), (76,0x1e00e1064831c1800b504c821c0fe0790380104070037), (127,0x3f818008003f81d80bc04f02080e005e020), (130,0x2fc1780ab05302500fe07c03c01d00e106b03401920af0540298140099047022010e08003f81e40ec07003301900bc05802b815409e048023010807c03801b00c005c029011002000c005), (294,0x3f81f00e8070035819c0c005c02d41520a2049022811008703c81c40c205802080dc060028), (312,0x14107f037c10007f03b013c06e02f), (402,0x3f819c08003f81d80ae050027811808202f), (409,0x1fc0fd07c03c01a00c9060026410e0790380160082037), (458,0x6b83541920b805a8280132087), (465,0x6b01e40bc05802b81180700370100064028005), (471,0xfe07c03381920c005a826412c07903881a00c0058027010406e030), (475,0x3f81e00ae04001f80e2068027810406e029), (476,0x14008c030010007903b81a80c805802a810808203801b80c0044019009002800c005), (484,0x2520fe070037c10007e03081600a0020), (485,0xa603c81d40e406a0330154084036014009c044006), (487,0x7802b8100071028013c09a03e01800bc05a026), (498,0x3f81f00f00700330160099044021c0fe07903881600a004f02080dc068030), (499,0x7f03c01800ae04001d80e005e0278104070026), (500,0x2980f207503901980aa04201b00bc05a02b014009c044006), (514,0x17906002fc0fe0790308104070030), (521,0x14107e83d416a08003c81a00b0038)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5eb02f783d14036a1003037f83fbc050209a5013580e64073605e701eb80f4412920381006d82b740a5a023d07364095e10ca03a1017b8242c013a0be300058432c0fc6085106fb81e1c1f1e03290405830ec177206e903cc836ac0dfe0fef045380a040682026b0081c0e0c073500d5819481d44101603a10428837dc05ee085504298215c10ca01e700f28078c1eb20e8107cc80cf41ef6094b03af8220407f2031d037f81ba422ce07a503ac8457401aa076303f2832ac1f160be4806ac21940896090b020481f8c0f0e00f7065b40146005e10cb001180bdc1876000f08538219400a2080b006a8040c1676024701028026c013e009d048581b440fca0bb48102c30ec1676029f011e80814101610cb017b82194174e025f01318095c21ee101303ad81c3c088e03f501d08097615fa089d057d4095e187610cb040580814174e025d012b8098c04be0b3b014f809fc05ba023b011b8090c05a2023d017b8219405860b7707d2806e4057e036f048581f8c1ede10e1080240afe040a080b01d0846bc0d0a0699035681c140dd607a5005f83dbc00de0143006f80afc0f6e07dd03ef8211c0ff60821001a820c4138902c3861d8432c1016020505d38097c16760237017b821940d9e11b101b7843741215010381028202c219602f7061d81ddc10ca112700f2845fc03be01db081c80e840d5206c700d88097c0206009d004b8242c122606d1036681f9417ca11a9016780764048e00c301a580b0c172603f907b0820fc13ae010584938335a0207117f012f840e403ca0205017b830ec10ca01030368840cc232a00c501a58218c06b5010388bf8097c036208510730840e4101610cb017b830ec10ca044b048582f8c216607e303c38002c10c603f901fb83ef406720ff2806ac00bc00a2020504058432c004602f7061d8003c10ca032901d280414167602d101218091c06de009b004e8242c075e00d500818319c114e086f050382bc40eb603f900d88097c165a02bd006282d0a075f032904328267c10ea0b148081c2cec048e02d104058035418ce033303ad81bec0206115a806ac1f9401aa075b012f825aa06df0c3b059d808f4040a080b017b8219405ba0ba7012f8098c073200c5006d82f440f8207e3058c8242c0eb5010581d280ca4040a080b086580bdc001e10a7042a8214c10ae086500f3807941ebe0e8107cc80cf41ef6088101fc80414013a0097013b8242c0622033303f28069c1fd611d9037580314125d010584328079403ce0f9901fb80fe410ae085301d2821541ef60f5f01948202c219602f7000780414066607e508198319c039e00db050d803140df2039901cf8097c1619033383ad81bec03620231812f83faa020b086500f28079c1f3203f907408220410ae085301d2821541ef60329019e83d7c101610cb017b8003c214e044b048582f8c0fc6020901c1804140736039f049e803141fe601a705a383d12020b044b0865817dc02090209838681bac040f01b100dbc097c01fd005180178432c001e01b703658026c03ca0051087b81d3200a3000f03658079401360023085381c24074210cb017b830ec0eee08650451843ec22ce07e303a483c8c00a2032d05bb827740e9603f701f9401460d96078d03f18079401360733035981bd4040e00bf07b78286c0f5e08110072803a4047a02910037800d404620c0f013f82cd419ea0051056683714105a0dae80dbc008c214e000f038480e84005e10cb017b830ec10aa0853043280ca4066601b7004d80274177210fb048981b840abe074d03a481f94102e1153039e8446c0392025f00d08274c19ba0c85014e8091c0dea09310590808b4193208a7050382bc415a2020901a0840c40806036f01eb80c34070e095a80e4c0ca405ee07770432825840e9602e5043a8267a036f000f061d8008c005e10a7038480ccc039210cb00db81d340fca081707ff83f6c050101b78007830ec0046002f085381c24066601c9086580bdc089608a3087d81f8c075e05eb07a282d1c036e08a7058b82bc40bc6074b081880f8c164501b780078429c0e12033300e480ca4074210cb017b81ddc10ca06f50103802fc189e01b70131825840e96039901cd82c2416a903af81d080bdc1146116703a4843ec0fc6086505f180ca41876077705dc81b84075e08a7058b80d040e960383058580e7c07c70291060540ebe0e6606b3037a8081c017e0f6f050d81ebc01d2023d0148801bc00da0231013f80a0419ea0045041e820b416d5033381d08432c05ee085504298215c10ca01e700f283d7c1d020f7b03a5822040dea0207005f806dc013a10fb03a681f94102e11a880dbc097c232a074d0225843ec1e8a07e300db831f2039310a7000781c2405ee01c908e280eba0393009708538003c0e1203a1086580bdc10aa0853042b8219403ce01e507af83a041f320f7b0440807240e9a044b087d804161f920f448017c008c05ee0c3b00078429c10ca071103b281d3c05ae0333001781b4c0136010501f1843ec0ec2003f03f282024017e0951083881bf207c706d3004d81a9410aa0857039c81ae417ee076d06a182a2c0eca02d700118429c0e2203a1034880bdc187607770429821940fc603e3064e80cb416ee03f703ae80fce04be0b23014880ce401b503e383f1821441bea06d303c48026c0eca02d70388830ec0eee06fd005f8286c01ca0291001b800d4134a0281058580cd40036026303ae82d6c073203b581fa82c2407c5010583698026c0d4a0855042b81ce40d720bf703b68350c151603a103b281a4405ee0c3b03bb8214c10ca0ea906d4838ec0eba025f0082800fc018a00bf037e83274065a035b81fb80872020b076506d483aa41c76075d012f80e8405ee086502258228c21f6040b08b381f8c10c603f703ab80414067300c5010ec2c3c0731010583b280b5c0da6009b06d483aa41c76075d00d88097c01fe06fd04328112c0816085d01fc8218c114601e100ee821441bea0789039c81ae418760777006d80394025e0183014880b2c0209) (ReplayFast.packedGroup 2 0x2300178432c00a210a703898035406520751040580e8405ee0c3b04328228c121607e3004e806d40ebe0b17058a81bfc01830cbb01b1836cc174e023d06978036c0182039880dac429c00a2071304328008c074202f705f180ba41216000b0428837dc0f0e009d03f18228c0896000f00178432c01aa032903a88202c18760855042983e3c04ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xc183b181f940652080b086580bdc18760865012b81d7c162e0b15037f821d40181025783b181f94101610cb061d82f94039e029d01238036c134e0db307f2406d6001e) (ReplayFast.packedGroup 0 0x2578503803741fc20caf01a08100c077e03d7018680e2412b5))))
def a9 : List (Nat × Nat) := [(23,0xfe07e83e01e00d0064830013208703c81c00b0041), (40,0xfe07e83e01e00d0064830013208703f81e40b0041), (96,0x3f81f00f007003241800b805b82a413208703f01e40e206802c013c082038), (106,0xfe078034019c0c905b82d415209904382000fc07903881a40b0041), (129,0xf605c02dc16a0a6052825812a036), (130,0xb704c81c80d4066032010806c02200f006002e006), (218,0x1fc0fd07c03c01c20d0064830015209904381e40b0041), (219,0x7f030010007f03c81780ae04f02080e005e020), (228,0xce06482dc152099043815809c018), (258,0x3f81f00f006703241800b7054026410e07f03c81c40d00580278104070034), (259,0x3f818008003f81e40ae04f02080e005e020), (260,0xfe06b03001680ae04001fc0f204f02080e0068020), (270,0x3f81f00e606b02f81700b705302580ec036), (280,0x7f033810007f03c81780ae050027811808202f), (299,0xa004001fc0fd07703b01920c706002e016e0b505802bc1520a604e026412c092047022811008704001f80f8071037810407c03001700a0040018), (302,0xfe07b03801b00d706703181700b704c825811008703f815809e018), (409,0xfe070035819c0ae04001fc0f2060028013c08c041), (429,0xfe07c03581920c705f02e016e0a604b021c0ec036), (471,0x35c1920b7054826410e018), (474,0x7f035c1920c005f82e815c0a6044021c07c006)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x503cd803cc017f0013005f83ef2007f0023083c815641146044b045f8003c0e9e085106fa8429c0e220c3b043280ea4007e02f70194823e417c607e303c38026405c205f702f58182c0c3a091105dc83b140702038501c181b9c067a034103cc8126c10ee08a7048a82c540dfa053103ae81e94134210010550833fa013308a3017b8459c0eae107902ac8112c117e085106fa8215410a60ef70247812342146075d02398115c172a074501b9804ac1221003f885381c4407520023083c815641146044b045f82fdc0eda000f03a781a440d4a085106fa81ae4187608550429821940e460097001f80b841dee0a2b0247812341c4210a303ae811cc08e20455022b82e540eae0745013481e6c01e6012b017d8218410be0859004c8081404ae0789012f81bf404c708a704438308c068a0444812fc1e94004200b5063f4095e0eae085106fa81d1401e6079b01d48228c089608bf042982194186e10ab01738126c110e0edb04538103c0dfa078b065e4081610aa085305468215c0fba07df03f18333c0612014f0177805ac0313018900bc404ae01e6079b004b8228c10ca090b08ae81f8c0f0e0fbd00068004c017f012b066a82a6a007f0723004b8429c0e2203a90011841e40ab208a30225822fc001e074f0428837d418760865001f80bec05f20861042f81d7420020269005f81f9401aa0983007ec0a440536029d006c805e419fe081b03eb844a201ab00970428837d410aa0853042b83aa421620f7b02058252c0dfa011103738030e0f320d62805fc1d7404d208bf02258228c2002086507108428c01320983014d805dc016700f907ef402660e8a07570754842c42155003f83918025c214e071101d48008c20f2055904518112c117e000f03a7821441bea0c3b04328242c17c607e303c38002c007e0067075483e3c0eba0b170233835bc1f7500678305821441bea07870225822fc10ca040b071d80fe41f7e075c801fc2194214e071101d48242c17c6000b0428837d40f0e07e303918025c0046107902ac8228c089608bf061d8003c1dee0f45085181d7408e60fbb058983ef2005f06a5042a8215c0e7206b905fb81db41a860a8b042981a44151a000f03a78429c0e220023061d81ddc10ca02d7001781b4c0136009903b08019c007e07e504048069c1e2a0723078480ae4016600c3005f80aec18ce0ad1017b80e840dfa01cf00ea8076410de032d05bb8327401b20a2303ae80fe4077e02af029d814fc0a8e014700bd814cc06d2036b040f80d5c018b0d510060c029c0dcd0099816b8429c0e220023042a8214c10ca08bf02258228c0ab20099039180bdc0742090b030f83d14091a0549057082e520133002302ac8228c089608bf0428837d4005e06d303c48026c05ae10a70388830ec10aa0853043280984013210b308e2846ec216e0f45024681bf4002a054b02a682e5410de112b0373400be214e071100118003c018208bf001740306075202d703a7830ec0eee0857043281d840fca080900d38319c053a01d500e58019c0e4602f701948244406ea00c1004d80274075e091303ae81d5c018a0497024d83aa41a62111d05908209c049e00d50453821bc07b20af1026883de406d500d583a7820240e7206b9037e81e94043600bf0648801b401fa0b6a8062c1d3c10aa0853042b821941f320f7b01fc83c7a01830067039180ca405ae076103f28319c039e003f050d83c24144606fd02a383f9a005f10a7038880ea405ae0023042a8214c089608a302ac800bc0e4602f70194823e41222061f01b9830b41e89002f8011815641146044b085381c44075202d7042a81a9410a60691054682fdc0eda0739035c830ec10ae0865004b809840172009900178471405020ef707a2812341c42075d023982e540eae10a903e6842d41215002f82ac8112c10a208650754842c40816066d0308838842146090b03ab81d1410be10aa8011c003c214e085104328008c05ee002f044181f1410fe0885045f822f400a200c10389837dc0ec6074701d08459c0f36075908ae8063c01e60cd300e98048c16ae0acd037482b94077606d501ae81e2406420a948060c22fc121e08bd044281f1411060c3b04328030401aa03e5006282cec040a0247004d81b440fca0c668062c243c05ee0c3b042882194224e01e5073080e8422ce06d1036481b340fca01a7063384574039e1043013e8286c01b606bf08a180314206100d5848781d340d96009b00f2843da018308bf04878221410f207c5044180bdc18760777043280ca4162a02e5020080ffc1d0208f9004d807940fc605e5081183eba00a308bf0487822f40f8a0883017b8003c214e0851043281c440d720df5039c81d940e9e076103a280e8422ce07e5063381e6c0eae01d7014e8074c22ba018f00798398c0246012904c480924105a0acd04208007c0da6009b03c48303c22ae0a94800fc22f4110a0879044180bdc10a20777043280ca405ca040101ff83a04068608f9000f840a2005f0023017b830ec001e10a7042882194005e10cb002881c4c0ea20df701d08202c018206d5004d807940f1200d503b181f9404ae07e504058432c17ca019f08178073c053a093301968036c134e026b061e4035610a20df7036a81e2403ca009b03a88202c219602f7061d8219412160be303f18002c01aa025783af82ddc0dfe01b586d9836ac046e0c50806ac1f8c10a20df7036a81e2403ca009b03a88202c0e7606bb086581ddc1f1e00d5037f80cb4036a026b012c80994073203db006d80394047a0037001a8272c19fa002880dac1e2403ca009b0405842dc174e028104da81dfc04060291054f800a401b600d903d18034407b607f70067403560fc6080b0105836cc20060ba7011a83e220183002f0007801440ea2080b00118429c0e2603a1086580bdc18760855042982194065200d500da8157c0ec607e500608026c013a009705dc80ebc122606e903af81d6422a60be503a38073c048e111b064c836cc045a0b37037f83f941976020d04538095c15e1) (ReplayFast.packedGroup 2 0x78307c7400060eba000d01348182c05c207e30428837d40da60789004d8112c117e085503528214c0d220a8d05fb81db40e7206b9061d8215c10ca0ea908598019c07f2077d00008001402ee075700c180764154a0e4d05e8833fc0f4607450057835a2040b107902ac8228c089608bf077b8123c091a0e21085181d7408e6045703ab81d14001a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x86501028182c000203f502338185c1c760e55085983e9404af08d3059f4000605c207e30428837d40da60789004d8228c089608bf061d81d742002026900008019e216e) (ReplayFast.packedGroup 0 0x3))))
def a10 : List (Nat × Nat) := [(0,0x2000ff07e83e01e00e106c03401920c0054026410e07903801600a004f02080e006e0300100064010005), (15,0xb083c01a20c905c02dc15209904381c0088014), (17,0x3f81fa0f8078032418009904381e40b0041), (23,0x7e83e01e00c9060026410e07f03c81c00b0041), (31,0xfd07c03c01c20c906002a413208703c81c00b0041), (40,0xfe07e83e01e00d106482dc13208703c81c00b0041), (51,0x7c02a010007903b01a00b005701c00dc0600290100064010005), (76,0x1fe0fd07803841920b805b82d414c09904381e40e006002c013c082030), (89,0x6c03501a00cc0648318152088042015c09e047), (95,0x6b03300f205e02e01600ae050027813408803801b80c004001900b0050018008), (96,0x1e00ac038010407a01d), (97,0x60020009e04902080e006e02f0168080010005), (98,0x6ee2be83c01580a2038016808404101e80e804401e), (106,0x3c01b00d006483181800b805a82a411008704001e40e0069027810406e020), (126,0x5e41e00d6063030013208804382000f207603801840bc05802b8140082038018008002c005), (149,0xe106b03301920b805a826412c07902f01700b005702a814009e04d02080dc060005), (196,0xaa83580ec05e02c015c0a4016), (218,0x1e00a804001c40d005002780e006002f0148080010005), (299,0x3e01ee0f00748314150068), (303,0x16c076028013c08203801b80c005e0290100058018008), (305,0x1fe0dd06803301760af054829814008e044021c05c00c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d303c48026c0e460761040481f94121e0c2b00cf8073c038e093305e8800dc0a1e0e6e812ac21441bea000f00118429c0e220001001f80bfc0da60789004d81c8c074202f703a781d84101207e50487800bc0d220739035281ae418760777042b821941d520da908598078403ba0e3b0204830c410c603f903ae830ac033e01cf014e8074c03aa01c700ec82f4401b20f0903fb8288c0a1e028507b0805ec15a202af03ec8213401aa00cf0068809541582002901298209c007a015b06a381dfc07da0745019cc046c025102ff839180e8405ee074f03b0820240fca090f061d81ddc10ca0329048880ce4088e075d06158067c039e02ff01a48026c013a036f01728100c0735036f843a821dc125902ff819c8111c0eba044903ab81c8c05ee03a10194824440e9e0761040481f9418760865075480dbc07f202ff004d8027407370e8101bec0cf41102092a81b7c0ca4074202f70428837d40eee085504298215c10ca0af1017283e6422d206fd043a821dc0f4e07890018845741a7a0cb701b1c0c5c0dcd0339839180bdc07420329048881d3c0ec2080903f28243c1876086501ab80ce40eba0e9902858073c1f010339843281c8c05ee032901d08244406ae074f03b0820240fca090f061d830ac033e01cf05e880d241446050b019c40d5e0742009b004e823e4061a0881051040d260fca0bd106e0824ca06730723017b830ec10ca0ea9003e80fe405fe009b004e83a04110208f8817fc1d3c121e076103f2830ac03b201d5014e8073c033e0723019480e8405ee0809034881ce40d4a085106fa81ae410aa0853042b82f4401b20dc1078481fdc14460f6100bd80a140fb2084d0415803540dfa0fe70453813441a7a02cf818d8351a01ab019f040481e940282014504198084c103e09c503ea826041ab5007d8432842c41f31003f800781d3c00020761040481f94121e085106fa8429c0e220c3b04328025c007e00d5017d80be410c2085902b481d741856019f0134801f413f201cf014e8076412660449017f80bf4060200f905e880364050a0179075481d5c081a00b501df82b4402ba116d037e844b420ea0eda806ac21441bea003f036981e24012e000f03a7800040ec2080903f28243c10aa06a5042981a44151a0bf703b681ce40d7210a70388830ec10ae0865006a81124088e075703ae830ac033e026900e78075c053a01d300e38076412660bd1006c80a14189a01e100ee802bc016e00b501df80abc0492113b037e8054c07f20f6100bd801fc02ba003d020381dfc003606e70452825e40e8a0129008d82d64158a01fd8566807f202a70757012481b4c03ba01e10754821441bea078903b0820240e7206b903bb845a4081a09dd05d483494080e078303bf8006c0dce016b0452825e40e8a046b00948046c16b208d50675403560ad6085106fa800fc0da60789004b8003c0e9e000103b08202400460c3b03bb8219400fa075d01fa842cc1d161139001b81bf4004e09dc803ec21441bea003f036981e240aea009702c68003c0e9e000103b0820240fca090f02eb816f4005e05d3085381c4400460c3b02e3816640b5a0587042a8214c10ae0cc502e6821940b6a0c2b00cf809a4039e029d00ea8071c03b205bb02e5824cc17a200d90142831341d5210b300f0807741e1200af005a80efc15a202af02d0838ec186205bf043180fe410ba0f6102cb815fc0dfa059302e4817440b66059b02b98167c02f600850006801fc00fa084d02c5815b4007a058303c18006c002a056702b780e2c0af606e70452825e419160c2301b5816a40e8a08b701a4813541cf60d9501be815dc0b8207d702d28145411da05b702e7816bc0ac9003f804b8003c0e9e000103b0820240fca090f0428837d4214e07110011830ec10ca03a9007e800fc05f602f9043081d7401aa0c2b01348112405fa01cf014e807640eae00d9014283b9c15a21129050680302007f002300008003c0e9e07610404803f41d5210a7038880ea4012e07e50487821540d4a0853034882a3417ee076d039c81ae418760857001f81124088e075703ae830ac033e026900e78076417a200d9064f802d40dfa08a70578834f407f2031700bd81b9c029e00a70881400fe00460001000781d3c0ec20809007e83aa4214e071101d48025c0fca090f061d8215410a6085704328035410c603f901fa81d741856019f0134827e4039e029d000682f4401b20285018583c24016a03bf056880abc1102089d044f81bf4186a0d3d05e681344062e031b001f8264201fb009703b081f94121e0c3b074a400fe0752009703b0820240fca090f061d8215410a60857043283aa401aa086301fc80fd407ee075d06158067c04d209f900e780a7403b2000d05e880a1402f6030b01868244c1e1200b505688213411020757037e830d41a7a01530268814e40636038306ff40006001e074f0428837d400460c3b0432822fc089608a302ac841e4007e06d3004d8000405f602f9043080bdc10be0859017a81d74216607230800809a4059e07e50170803f4231902cf839181d7404d20559045f8003c0e9e044b04518400410a20df5036981e240136107903528215410ae0739035c82fdc0eda0d4305458214c0d220a8d085381c44091e048d07108428c08aa045705ca81d5c0e8a0bcd03e680ec40f3600f3015f842b404be06fd016780a0c13e60ad1028f82f3c006a038b000a822dc0dce02d184528308a059f0295014d82a7c025202c3809a805da057f014f008c805e4030a01288000c00fc004605590225822fc001e074f085381c441876085504298219421f607e3000081c8c07420be30174802640c16061d015c82f34057609110431842cc040902bb842a8214c06e6038101c282b740a6102b9845181f2c07ba09c08102c218c20e5009981d0821441bea06d303c48026c20f205590225822fc10ca10a3004c81d1410c60335019681e6c21660037063781bf2000307e30428837d4007e06d303c48026c0046107902ac8112c117e000f03a7830ec0001) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xbf703b68350c15160853034882a3410a20df503bb82194193a040d017281bf42316086d06ad802f411260797066640f5e185601c70428837d40da6078903b082024066a032d001e81bf407a3077f06ad40e6e10a20df5036981e2401360723017b81d84101207e50487830ec0736075d074c8142c039e01c705e880e961cde003681cdc21441bea) (ReplayFast.packedGroup 1 0xf8e014e0827054a81b9c1a8e001b05cf40f6e1c76075d038880e8405ee0761040481f940d4a0855042b81ce40d72))))
def a11 : List (Nat × Nat) := [(0,0x7e83e01e00e1064830013208703c81c00b0041), (31,0xfd07c03c01a00c9060026410e0790380160082037), (62,0x3a01b00d0064831816e0a904c821c0f2069), (76,0x1fe0fd07803841920b705a82a013208703c81c00c00580278104060020), (106,0x14e070033810007203481900c205802b814c09e04602100f4074030017808804001e00b8048014005), (126,0x7f83e01e00e0064830015209904381e40e006802c0140082037), (169,0xaa05302500fd07c03c01c00d4068032418c0bc05782a012c08804382000f807903b01d40e006902f01700b004f02400e006e030), (254,0xb603f40f807003681a80c802c), (258,0x7c03c01b00d006482dc1500a7044021c0d0048), (298,0x1fa0f807803601a00c9060026410e07903801a40b0041), (348,0x1fe0e105b827c132087), (349,0x4001fa0fa07082dc16a0b304f025410e07c), (351,0x35819807602f01700b605802b81540a004f026811002c00c), (353,0x2ac0d603b01780b0057027812c02c00f), (359,0x7f83dc1d40b705a82a414a0a2), (360,0x3fc15e0ad055029811c02e), (383,0xff07c03c01c00d006703241800b5054826410e0790380160082036), (412,0x14c06601ac0b8050027813408800c), (420,0x5001fe0f8070030016e0a904c821c10007903401840bc0580280104070030), (427,0x6c02dc16a0b3054829813209604401e4082039), (433,0x1e00b505482940e002c), (439,0x2e016a0b305482981320960478220050018), (446,0x7402e016a0b305882a414c09904b0220050018), (461,0xff07c03c01c00c906002e015009904381e40e006802c013c082036), (466,0x4a01fe0f605c02dc15009604381a007e03801b00c0052008), (488,0xe004001840b0057028013c06002f0128080010005), (491,0x1e00e005b82a014e08704001c00b005702780e0060020), (493,0x5bc07e83c01d00e006a03401920c605e02e816e0a604c821c10007002c013c09004101f80d0060008), (497,0x5841fe0fd07b83d01e00e806202dc14408403801ac0c804402080f405201d00a0030010005)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29d0574827ac050a00ab056d4117e0e160709038281ab40d320685040b8215c0316019105298290c147e0d41051d8296c0ed20a6b0004821a4112e088702988229c04a206eb075780a120013085103bb8215410a602f105818002416e103d783858078c03ce0409038481c1c16f6018f01eb4095e089608bf043283b0c122a02568213c1c24033e08170428800341f6a017704538061c137206ea812bc112c117e08a302ac8114409220463072681c1c1dda0865020481c2410a2085504298249405d6043b044983acc07b606d9071e807d4114e022f037580226048609b8800fc025c0046055904518112c117e0001016f830ec001e10a703bb8215410a60857077b828ac091e048d07108428c08e60471022a8115c172a0bcd000f8095c0e96117f036781c341a4606a1039a81a340d6a075303a08202c05ba10fb051d81f8c0f1a076b0519829b4084e002107e880f541e92080b016e81e6c01e600050215809b401120551022ec004c046b02350718410ae10160ba7014080a54153e0429809c804a2084f0097016f826d4006e026d0072808dc07ff00db0131c38c40bfd0257804b8112c117e02df061d8219404d20263087d81f8c001a03e3040580fcc05ba098305d380a440536020d006d805dc1e1203f9007c8154408160257020740fce10a201e50730842cc0d9a0787000280fe41f7903e38006809a4012e02df03bb81b2c03ca078d04c1826d4053600210013805dc178a06f48131c09a4012e02df061d8215c0d0a069903568148c0e121127038381c2c1466080b04c182e9c14da0291014f8082c041a00d5006d843140dd60f09036c821bc2255001f8238811cc012e08a30225822fc05be0c3b042881ddc10aa0853042b82194003e074b03868348c0d420735034681ad40e8210fb01d4828ec0fc6076b0519829b4028a0863042e806141e460f49040581e6c0f0e0dab013183f42030b01e700f28078c0812033d018d83b6a028b080b004b822fc05be0c3b086c82bc41e46097b07e8400be016a091c800fc1f34012e08a30225822fc05be0c3b04288214c10ca026900178202c07c610fb01d481f8c001a031300058007c0f6207ab03c381e340f1e0d75070d83f7c10c603f9042e830dc02ee02e7080c8060c0536018500c380914110e0e8705748036c1306028505ab826e4028a08a70053802dc03be01db0124820040d2e068303558318207c7080b042880e6c10c603f901ed82e9c03ce01e301eb82dec081103db810580834223e06ea81ebc1c1c101601e700f28078c08120edb046c824a4067e06d9045382d5c0dd6014d80a6826e20737080b086c82bc402bb0ba7009ac082c0dd500d584288215410a6086503ee81f7c0fc60997049282a2c17c200090544400be012e08a30225822fc05be085504298215c10ca0709034f81acc0e66068b0527843ec07520a3f03f180c4c1a82000b051d81dac14660a6d000f82e241516109d05814007e1f1e0fbd01fc8436200030023061d8003c214e0851043281c441bea074f00008243c0ec207e50404800bc1106087f0442822f40e8a079b000f81b4c01360789006a81c8c05ee03a108b381d5c01e6018f08ae8334c152a01cf00e98006c002a00d9009181b9c077e0dd8806ac21441bea0023085381c44001e074f0000800bc003e06d303c48026c117a074503cd81d84101207e50487830ec10ca00d5017d80be410c2075d06158067c04d201cf014e8074c03b20aa104fc805e412660c4d009a83aa402ba0ebb00798328405ff044903ab4057610a20df503a281e6c1b36012900cb844a201ab085106fa8008c214e0711000781d3c0002002f000f81b4c0f12009b045e81d140f360885043f821e41106076104048243c187608570432803540eba044701fa84114007e098b05d483d5c065e02ff00ae83a2c006d02ff836981e240136080903f281c44039e01c7055082ba417a2003d03d280efc1e12001b000a81b9c1916035d06a7812cc071602558476834c202bb00d503ae8111c004610a703888003c0e9e000100178007c1b5203f507548279c0da601dd00f0821e4208a085103b0820240136090f045e830ec10ca0883001f83d5c065e0b7705d48262c0e8a07e5042a81a9410a60691054682fdc0eda073906fa81ae410ae01bb00de83634133a081900c78065c03520fa503ab844a41aa2050d0473813e407e200eb0148802bc050a0d3100488209c02b3084f04f74035610a20df500118429c0e22000f03a780004005e001f036981e24013608bd03a281e6c110a087f043c8220c0ec2080903f28243c187607770432830ac033e026906ad8073c038a01d300e381bf415d203bf006a800fc089203ff03ab8277401e6018f05d48349402460407000d82b3401fb035d03734035604d20789040481ddc17b2000d03c18349413ba0f5b07b0400fe21f2030a800fc22f40e8a0879044181d840fca090f0428837d410ca03a9001f81c8c05ee032908b383d6c0eae075d08ae803cc003e0c2a801fc0ea410a20df5045e81d140f36088503b0820240fca090f061d8215410a6085704328025c01fa0ea9001f80bec05f20861042f81d741a7a0c2b00cf809a4062e01cf014e8074c03b20285037382ba402f20ad10053844a4029e015906cd81d5c1d76044904fb400fe012e03a9045e81d14110a0879044181d8410ae0739035c82fdc0eda0d43042a81a9410a606910546821441bea0c3b03bb8219422ce075708ae8063c19a601cf00e282f44193e0f5b017280cec0eba03ff04d582fea005f000f03a7800040ec2080903f28243c005e073905fb81db4148a0a43051f8350410aa06a5042981a44151a085106fa81ae4214e07110011830ec10ae003f039180bdc074202ff03698026c0f12039b0754836a403c201dd012a838ec0892075d03ab830ac033e01cf014e8075403b20bd1006c83c240fee03bf01eb824441446037302878297c050a0a370568809240ed20a6b01ed80fe407f60f6100bd81f6402ba00d500a78057c019e0d51056081f5407c5) (ReplayFast.packedGroup 2 0x23061d8003c214e0865038480e6c10c6085d012b835fc17a60ba7037583c2407af08a707384095e10ca10a7061d8000405be08bf02258025c04d2000f038480e6c07ee085d01fa80fe410c6001f00cf8205c0fca002302ac8228c10a201e700f28078c0812042704928095c0e1603d702298259407da0eed024881b64122a0463022f833fc039e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x9fd02388122c077e0acd070940e26117e0ec502ac8214410aa01e7086c8102410c60185019e8114c07da0bdd01c4825f204af026900008007c102e00970225822fc05be) (ReplayFast.packedGroup 0 0x109e15d2))))
def a12 : List (Nat × Nat) := [(0,0x3f41f00f0064830013208703c81c00b0041), (4,0xb780d405a0278138095043815402400a), (15,0x1fa0f807803841920c004c825810e0790300160082037), (23,0x171060020008203801b80c005e020), (31,0x36016a0a004c8258110018), (68,0xb883380e205e028013c08c02f), (106,0x2df03841ba0d406482d013c09c04c825810e055020808402400a), (126,0x7803b01780b005202300e002c), (154,0x1680ae03881bc09e034), (162,0x7c03c01c20df06c032418c0c0054825811008703c81c40b0056027810406e020), (166,0xa683380e205e028013c08c02f), (172,0x3d00f807503501980c805402100d0066022), (174,0x3e01e00b405702000f207603881a00b005002780e0068030), (194,0x1b00d406803301920b805a82a414c08804201e40e2069), (282,0x11907f83c01de08003881a00a0030), (298,0x1d40e6072034c1660a2), (299,0x7e83e01e00e106483001680a904c825810e07902c015c082037), (305,0x2e010007f83e81ec0f004001f80e2068028010407e030), (383,0x1e00d906482640e0054), (452,0x3fc1fa0e106c03501920b805a82a412a08804381f00f20710348120050014), (461,0x7c03c01b00d006483181680a904b022010e08003c81d80e205802780e0068030), (491,0x5f02bc1520a604701c40de04f), (493,0x1fe0bb05a02a414c08703881bc09e034), (497,0xf806b03381920a804b021c0f207102f01600ae04e02080dc060019), (505,0x3c01b00d606a03401920a8044021c0f207103481780b005701c00dc040019), (511,0x1700a004001fe0fa07b03c018008003f01c40d005002080e0060020), (531,0x5c028010007f83f41e00e106f830016a09c049022810007c03881a00c205002080dc060020), (532,0x2980cc03781700a004f026811001e00c), (533,0x1f00f006602000f207603881a00b805802781340880380180080018008), (558,0x3fc1e00ef04001c40d005802800e006002000c8058028008)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8610225807b42166000100558205c0fca001f017a8217c05f202fb004b8008c0ab208a3016f830ec001e10a704288215410a6026904c1835fc17a60291014580a6c053a029f0784802bc016e0ae90718827f4077e0acd015981454200209fb00e1826840a5e052b05e6813e422360edc828ac2f9c0ab208a303bb81a7c0d9606f5080e821f4114a0da3037081d24014e0ee70284c44fc1c0901ed805581f94003e0003017a8216410be0861017c80bec012e08a30225822fc000202df0011830ec001e0851043284364238a01ed022f81d4c0a120ec507ef8446c12ca047b03718144e0496051184f6827aa0a1303a9040b8025c0ab208a30225822fc05be0c3b042a8214c10ae086503138182c0cd60c37018480ba4179a04610229811ec092209cd024b832641ef6023d077e83f4209e70817016f80a04174e02910105808341e160fd9037c4117e087a0ce480f6c30ec117e10d908e28205c0fca0559016f809a413060d7f05e980a440536029d014f83c2415d209fd07b280efc05660acd0800827ec03860ec50083c103c13420eb68055c007c000602f5042c8217c05ee0861017c80bec012e002302ac8228c089608bf000080b7c1876000f0853821440eee0855042982194091e048d07108428c08aa045705ca82f34015610b3076e838a4102a010703a581a840e6a068d035a81b3c0ea60741071180b741e9e06e300f6809b407b6029f0120808dc134a027f05048092c049e0321050982bd4159a012281edc38c41b66055101ea81be203db06cf05d3826d401f6010b845283962020f08150428838a40ab208a3045f8112c091e0473004b80b7c04d20983014980a6c053e0dbf00bb805e401f207c70429821540ab208a3045f8112c091e048d05ca8115c1c4202df00078429c0eee107d035981a2c0d96074904088431402a20ba704fe8272c0dc208390566807b403e20a13047b813f40f1200f304bb83234216d00ab842982154004605590451822fc0896048f024682e5408ae10a307108007c00060859042f8218405f20097000080b7c1876000f04288219421b20fdf040a802ac0e960741071183d3c0dc608ab061b8221c0c56079f007d808b4053e024104d28048c159a0a12807dc082c041a0d09037c402ae000208650428822fc0896002302ac8388421460003043083f7c102a10d90429821541146048f024682e540f9a045702398007c10b2085f017c80bec012e02df061d8003c0eee085701348260c052a029b014f82f9c02ee017904fe8272c01f2010b007d8041c0f8e107d035981a2c0e920b5700f682a3402a2014f0370823dc1d4e0c3703cd81db40c5a10ad07164007e00060859042f80bdc10c202f9017d8025c0046055904518112c117e0001016f830ec001e10a703bb821940d0a0699035681c140e12070d00778202c2002001f03f280f6c216606c104c1835fc17a60291014580a6c053a06eb0057802dc15d20179067f83e8c056a081b03eb82294138e06d90055844fa07b7080b004b80b7c187610d906bf82f4c174e06eb0784808341fcd001f88538003c0e12080b004b815641146044b045f80b7c10aa085304328123c091a10a305ca81c1c003e10b304c182e9c053e020b0106843140dd606d900a2c0f542255001f84058436407b60ba68001c025c0046055904518112c117e10a704288007c028a00030042843ec0c16043d022f8119c1c760e5508a88124208bf000f00118007c000610a7004b80514010a10fb021e8117c0c3a060b061d822fc0002117f08e2815641146044b016f8215410a60865036781d4c0f1a1139037c821bc098a086301fb8138c0e8204d50239806a4092204550275809b418660c2f05e6413ae0df2081703f280b7c174e0281009f83e8c1a5204e5845281b8a09c7086f04518219422361075023d41356102e07e500c78337c19fe06e300e78091c114a0f628262c102c081e08d30599410f60c3a055904518112c117e0855042980bb409f20451030a810f41dda0491021f80fac07e2046702318184c192e0e0f069a814c411a203bb04c2402160ab208a30225822fc10aa0865038680fd408ce0eff04c583e941afa0491027f80eb408a20d33030980c2a0007014500008007c102e07e5004b8008c0ab208a30225822fc05be0c3b0007821440eee085504298219404d20085087d8182c0c3a000d030b8120c090a098305e980a440512029b014e80a7c1e1200af005b82ba413fa09c101df82b340006019f00bb833fc07f209a102058103c0a5e08d305e68446c1db50003800682f9c0d3e06cb03a4826ac1dce0003000283812090b01e5081f80fca090706170006818740fca0559045180bb409f20451030a810fc0922061302398383c02f2053100c18095e077e0ae88042c09a4028a0001000f8205c0fca00970011815641146044b045f80b7c1876000f085381ddc10ca0685034c81ab40e0a070903608449c033e098305e980a440512028b014d80a74053e0f090057802dc15d20cff04fe82704056a09a103eb82b3409220d8d02138242c04ae03ad0385818fc010a0ee7023ec44fc138d04278451817dc135603ad01c4c002c0625025782ac8215410a60865048582494075a02eb031f8374a028b001f03f28025c0046055904518112c117e0001016f830ec001e10a704328095c084e10fb01d4817ac0c16061d08b380c4c1d8a000b017480e2408be0145043182174186e047b01fa8118208f7055904518112c117e085504298215c08a60eed024882f3408c609cd044981294096203b1023cc353c1321046183718025c05be0851042981d040f3a10c50173808f4110e0bd10453810ca028b08bf0428805141ade0fde822fc15641146044b045f821540e960961023383bfc13160fa504738184c1a6504278225822fc10ca0709038680fd408ce10cf01cd4095e0002001f040b81f94012e002302ac8228c089608bf016f830ec10aa085304328095c21f603a9030f817ac0c16061d08b380c4c001602e901c48260c1afe0291014f8109c1fc5) (ReplayFast.packedGroup 2 0x519013f8148420ee07410292827f4047a0247011b82f4415d20def0057802dc077e02af03eb8063408f90525842a8214c159a02ab064b4148608a204f9040b81f940ab20c3b042a8214c0cd60665064b810fc159a066104fe8383c047a0257029841466102e07e5016f830ec0522029d014f82ba41bde09fd01df80ad418f105158432822fc0006))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2f900f6814540d9e06b5034681cd40d420865045f82184089610b30000802ac102e07e5000f80bd4012e002302ac8228c05be0c3b085381ddc05da04f902288124408c6) (ReplayFast.packedGroup 0 0xa43029f04d2414660006))))
def a13 : List (Nat × Nat) := [(1,0xfd07c03c01c20c9060026412c08703c8160082037), (15,0xfd07c03c01c20c906002d013208703c8160082037), (66,0x3fc1fa0f807083241800b4054026412c0870308158070034), (85,0xfd07c03c01c20c9060026410e0790300160082037), (125,0x1fe0d605d82c014c08e03881bc0ac04f), (131,0x8003fc1fa0ec07303601a00c906302f011008703e01840ba048), (133,0x35816c0b10568158052027), (162,0x3fc1dc0bb05782b411c02e), (246,0xfd07c03c01c20c906002a413208703c8160082037), (299,0x2800fd06002f416a08002080dc060020), (452,0x6c02e014009904b0220032015), (493,0xb804001fe0fa07b03c01ac0bb04001f80e206802b014009e030), (531,0x11807c03841b00c005a02a013209604401840b005701c00dc052019), (542,0x3fc1fa0f007083541920b504c821c0c2019), (559,0x3fc1fa0f007083541920b5054826410e061), (560,0x7803581a00cc06002b01520a004e023811008703c81c40d006102b010406e030), (572,0x8003f41f40f007503981c80bc05a82b014407c), (573,0xff07e83c01cc0e1066832416a0ac04e026410e07c), (574,0x4a01780a803e01a00b404201e80e807003401800a404401e00e0048014006), (577,0x3fc1fa0e106c03541a00c005a826412408003b01840b005702080dc060019), (578,0x7803601ac0d406803381920a8044021c0f207103481840b005701c00dc040019), (610,0x7c03c01b00d0064831815e096044021c0d0048), (618,0x7f83c01ac0c0057829811c08003881a00c205e02c01580aa04f0268104070030), (625,0x7f83f41e00e607083341920b5057826410e07c), (626,0xd605882bc0ac02c), (629,0x3fc1f00f006b030014c08e03c81d80e2068030817c0b0056027813408203801800b8052008), (633,0x3fc1f00f006b03001520a604701e40ec07103401840b00560278104070030), (644,0x4a019c0bc05401f00d005a027010807a03a01c00d006002900f0070024006), (648,0x7c030010007d03c81d00d005802080e005a020), (649,0x7c030010007d03c81a00b005502080e005a020), (650,0xfd07c03c01c20c9060026410e07902c015c082037), (652,0xfd07c03c01c20d5064830013208703c8160082037), (656,0x17107e83d416a08003c81a00b0038), (658,0x2000fd07a03701b40b504f021c0ea06d)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x817038d81c740e3206db01d9c400419bd039782ac8228c089608bf042a8214c1dda049105e68118c139a0893056680ec416ce03738568814c205d7044b045f821940c160ec5030e811ec115603bb02f980c5c12f10251822f8112c117e086500f38079403c610d900558252c1d8a0861088d811ec0c3a10fa8121c00040296081703f28000c0046055904518112c117e02df00078429c10ca0701038480bdc05720251087980214224e100101b980e5c07f2085d004481bac048604510229811340e16070701f58337c0db1024380018429c0e02002300078000405be0251089381564117e070902258228c10ca10f3017b8052c010a1001015c80dcc072e03f9004481bac07b2085d036081c140d5a069903428205c0fca0c3b03bb8215410a6085702488118c05d6070b01f581b6419be070701d98224c10d2041f014f8090c093e0281013f82b8c0f56078901328093c1cfa0140820fc205c1c620c9901b48107c11c60d37026ac18cc06a503b3816f8146c09aa023d014f8036413d6027f01d982b6a09ab051b071882cdc19320369045a814ba07d70855042980b44114a0b628175c008c089608bf0451815640922046300018429c0e02000f000080b7c04a2112703848219421e602f700a580214200202b901b980e5c07f20089037580f6410ba06c1038281ab40d320685040b830ec0eee0855042980fac112602eb049281e3408aa06d9024f838c413fa10c501b582b340e0e04b1843e838da093f029f011b80a04006e04d5001a4115610aa085306408367a07d700230225822fc1146055902488118c000610a703808003c000202df01288449c0e120865087980bdc02960085080080ae406e6039701fc802240dd603d901fb821740d820705035681a640d0a081703f2830ec10a6051b016881b6408aa070701f58127c1c9a04a10465812c409ea09ff0829814d2093f081702ac822fc10a207770714819ac093e029f011b80a0414120037026ac0994002a0b1c824fc38c419320369029783af408390455816f8431403ea023d05b38036413d604fb01e0c0ecc0a610397889381b040e120701038281ab40d320685040b81f940ab208bf016f830ec0eee0855042980b9413ba07a703758082c1b660ba7011e80a7c04860247011b8143c17a20f0b006c809fc028601c303fb802f4072e02af040e826840fae09c70248844fc08c608b301e08224a06e707090196808140dd60359807c8022204a30003085381c0405ee000f0384800040296081703f28008c0ab208a30225822fc05be0851042b82194121a0329047c802740bd6025101fc80fd410ba070d080080dcc0936049f004481bac114e03d9044380d0406e205df01ac80c8a06e7044b045f821940c160ec502f58214410ae040907da80cf411560fb68128c0bdc05be0c3b04328436415e2039b07f481baa029700030011815641146044b045f8000405be0c3b00078429c10a20777042a8214c10ca0ef70247812341c4210a30239811c408aa045705ca82f34026210f3012880f4c02960edd04318218407f2085d011f81c6c0d360717034381abc0e3a0719004481bb405a2071f01a2c046c0db502d181a280b420113080b0044836ca047f03a100c24052e05be0c3b0428838a40296071f036780bdc07420373026a843ea029708150428838a408e602df061d813ac05ee071b038e81c6401f200ed011f8044c07aa014b04dc81bb209d708150428838a408e608a3022580b7c18760865087d81f8c09d6051501d080dcc15c2031304888143c001605e101968400c136a06be828ac03e4102a0e29016f81c740e3200ed011f8044c1e120d668275c43ec0c220fd3036580e8406e604d58570824440a1e05e104da40f4e10ca01e5085981b0c235e086304308061204a3086508538228c0006044b061d8008c0002013108798215410a60559045f8123c08e2048d022a82f34172a045708518388414560ef7016f8003c10a20777042b81a140d3206ad03828148c0e020709038681c2c0e0e1127051980bdc07a6011b053681b6401aa0c81011f83b7410ba0241011e80a7c01b2027f015780944169e05330185c23541db502418405838c41b66112b0375408fe10160e29007c803b402260293011f80a0413be0e310775404c610a6085502ac8228c117e044b024781234172a045702398428c1c420ef7016f8003c214e0777043282434003e00ab01ed81c6c0d360717034381abc0e3e071d038c804c4101608630430821740626030b000580274023606db0455830dc0f1a1003061081bb20237080b0862807d41e9e079d014f8090416ce01250079820bc05020ae3008d82baa026308bf02ac8428c10a6085504518112c091e048d05ca8429c121a086507108007c07b60719038e83bdc0e3e00ab022b80b7c10a20edd040a804c401da009b004e83d3c121606db042f830da07b702f700f6404c610ca0851045f8112c0ab210a3071083b74102a10a704868228c091a001f00558214c10aa048f05ca80ec408e2045505e68115c08e602df000780f6c05ee085f042c81c6c0e3a0719007c803b41e9e06db0455830dc110e062b03c881e7c0226029300988269421fa0ae681edc205410ca0313018582bc40016078f00f681c6c200606ec80f6c0ca4030b03730488402ae10a210d9043180612003f090d0428821540e0202f7047c80c4c00160be08001c008c0ab208a30225822fc000202df061d8003c10a20855042982194012e0003017c8218405ea001f00558205c03da10b308e2814540e960519026a8102c081e0edd04698114c223604a1024882f3411ba08db02318154411260f0b011e80f6a09ab0515000180be40a32075300f681b3c001e074b061d802ac10ca08bf04308112c216611c5000f80bd410b2085f004b8008c0ab20001016f8214410aa08530714819ac227206f902958114c0916045503a082f3409aa0c330136813aa0a57081702ac8228c05be085504298124408e60463026a81d0422360bcd04498273407620c990293c14840a61) (ReplayFast.packedGroup 3 0xa330f7b0269813440a8a0341024d8353c1a62038305d5414560ab208bf02258228c200208170432836cc01120247007c8070c1d8a0191023d40bae214e090d01288117c102e055900078214405d602f9043080bdc10be071f038e813ac08a6111b088b80e5c049604fb80f982d9a09d708a30225822fc10ca0edd020f8189c186d02eb822f8429c121a055904518112c117e0851042a8214c10ca10fb01898182c0c3a02e9017583b7410c604eb01fa81c7c05720911027ac2f34057504eb887d817ac10ca0851045f8112c0c16045f04518429c121a0313017480bac1dba0863061b8187404a2081702ac8003c10aa085301cb8107c0572049f80f682b72083f))
def a14 : List (Nat × Nat) := [(1,0x7e83e01e00e1064830013208703c8160082037), (15,0x3741b00d405a02a4140099044021c06c034), (68,0xf006702000e206802f013c08c02f), (85,0xd806a03401980c905c02d415208804381e40e2069), (141,0xf8078033010007903881a00b805802b815409e04d02100e006002d0110048014006), (152,0x7f83f41f00f0070832415209904381e40e206002c010406c030), (165,0x7e83e01e00e1064830013208703c81800b0041), (194,0x7f82ec1700b705a829812c036), (246,0xff05d82e016e0b5054825810e036), (287,0x7f82ec16e0b5053026412c036), (288,0x2e00ff07802f81760b40568238100071034013c068030), (289,0x7e83e01e00e1064830016809904381e40b0041), (296,0x1fe0fd07803841920b805a82a413208703c81c40d2061), (360,0x3fc1760af056829811c02e), (373,0x3fc1fa0f807803841920b5054826410e08003c81c40c205801c00d8060020), (389,0xed06a033018a084), (418,0x3e01e00cc05b02b010007903881a00b805802b815409e04d02100e006c0300110048014006), (428,0x1e00ce04001c40d005e02b813c09202f), (441,0x10007e83e81b80bc05a81f00f2075), (459,0x7f83f41f00f007083701920b504e026410e08003e01e40e206802b8140070030), (473,0x2000f007083601a00a004001c40d006102c015c0aa050027813405a020), (480,0x8003f41f40f406e02ec0f803d), (489,0x3fc1e00d806803241760b5054026410e07903881a406c034), (493,0xff05d82e016e0b5054826410e036), (501,0x7f83841b40d005782b414c09e047022010e02e), (527,0x4001e00e106c03501a00ce06602d81580a004001c40d006102c015c06c020), (554,0xfd06d035415a0a004f0274132087), (591,0x1fe0fd07083741700b705a82a413c096049022810e036), (600,0x3f41d80d5066832416204c), (618,0x1d40e106582e81580ab05102280c204b), (629,0x2000f0070835019c0cc064831816c0b5054829813208404001c40d006102c015c06c020), (634,0x2000ff07e838416e0b50598278138095049022810e07c), (637,0xf807802000fa07903a01c40d005702800e006002d), (650,0x3fc1fa0f0070833819a0c905a82b015209c04c821c10007103401840b005702a813c05e020), (652,0x7f83f41f40ef06f83481920b805a82c015e0a9053028812a092045022010e028), (659,0x17108003f41f40dc05e02d410007c03c81a00b0038)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x115d0112c2274113e0b0680f9c45a401e60fa68080c219422ce0883049b4017e10ae085300008079410aa01e7009080ea41ef6086504a5809a400f6081703f28025c03c601db00ef8000c05be0c3b00078429c0eee06b3039981bd40dc200b505e88039c01d200eb00c18073c047a029100dd806f41d120285040c80ab403460ad1002f80bec05f2086107fa8213c1586094700808440404a5005f84328079c03ca03a904a581b8410ae0853042a83dec0dea068b039981acc0d3e01db00ef81ddc00be033b019e82204063a116703a48064c049209c5047b802941cf1019983cc8018a00bf085704298079410aa01e701d483dec0dea00b5034f81a2c151a086504a581b840e6606b301348025c03b601df042881ddc06520ad5066c802441226084f03a483a9c11ee019303b681e641aa200a500218017c030302250039401ee000201e500908000c00460851036880ea41f260c3b000080b7c012e0003000781d341016085704298079410aa06d100f38048407520f7b04328252c0dca06fb010581e94016a018101848430410a20e1103cc81a8c0d1e0a8d039b8292c0d6e01e300ed8077c214e026900f980bec05f20861042f83fd40676033d044280c6c126e037b03aa8446c217a024508568036c01d2023d014882f5400de0e87011780a140ef20053056682b44109e09550753801ec149a037f077d8259c033209388122c06bc19d101f38134830ec000202df004b8215c10a601e5042a8000c0da201e7009080ea41ef6086504a581b940df6000f03a68082c0f4a00b50184821441c220799035181cdc0d6e0a4b06a182a2c0d1e0a8d04058076c03be024b006d803a4047a029105ea801b400de0e87011780a141712077901958014c159a01f500f982b441226033b019e81d0c0eaa0881088d8092406220ea701c38293412ce0efb022d824e20303018300c080914217d024b80018000403ca06d1009081f040fc6112503aa8003c0e9a0857035b81cdc1496085503518214c0d1e0a8d061d80b7c012e01e701d483dec10ca094b037281bec041607a5005a80c24215a01af058c81edc04d20851070881e640eee115d012580cec067a0877018e80b9407f201868184c0294008609c3014bc03a400dd01878405826e4052e0187054980bae13aa02848125c1bec016a0851042b838440f32080b00f281b44012e01db00ef8079c05be0ad507668430c13e209b1002b80c6c09ee0acd054c803dc0925012180018000405be0023061d8003c214e0865038481c3c101607e5009081c040486024b038683a6416ee024706d981baa04970701038781f9410160705035681a640d0a02df03bb82f94033e02470718827f41396022d06d98080c0dd6086f019680f641fb20e71036082294013606d90499807bc04b211550014c2aec0051024383848202c0e1e086500f38449c03ca0f99074080fe407ea08a7038683e340dd5012188538000c0e1e07e500008003c0e12080b016f8008c18760865004b804841af6070d07ba836cc0dd60b1705bb81b04075a019580a58064605f20b1701fa8111c0eee086504ee80cc4006e078d03c882c6402c3088302624052e051601c7074640486012e10a7000181c3c0fca000f03848000405be0023061d8214410aa0853042b8219403ce112700f28052c0e1a026905f28067c024201cf014e80764048e02fb04308217c10b20bd1078582ba4050a0179005a80abc0dd60161018083dea02c306eb04268076c03be01e508938079c101607050356843641e4e0885045e80cfc0e0e036b046c839fc09a604d1069883b6c128e04ef00b08094a02970097042882c5c1ebe06eb043c8082c0f4a00b5082282b541bcd012180008076c03be01e508538449c03ce0097000181c3c0fca000f03848202c0e0a06ad034c81a1405be0023061d821440eee0865013482f94033e01cf014e8075403b2024705e883c2c15d202850057802dc016a02af037580c9c114e0b17043782bc41ce2033f01fc808bc0282014700bd82b34108207a903d58207c109a08f704e281f44014e06d906e480c6402420a948001c000405be0023061d8003c214e08510432822fc089608a302ac8000c02960817012180bac21e6030901e980be410c202f7017a81c6c0e3e100100ca81c7403e20453088d80e5c0322024b067f80fb6053a0b2680f8c1c741dba07190714803e401da018f00898074603a20cfe80cac429c05d6030904328228c089610f3040b80b7c08a20195088d841dc0cd6039680cac112c117e08a302ac8114409220463027c8003c0e361001085380bac0612086508798205c0fca02df042a8214c0e32019501cb8325c077a0455029881b6c0a2e0cdf04c282354165d0195840b807c4032a09fd0123833fa07a710a70011800040006014b0121830ec05d6030904328228c089610f3040b8156405be08550429843ec0c16061d021e80f4c10c603f501f681c7c074202b9048880c4c05d204f481f6c30ec00460001016f8000c02960817012180bac10ca10a704518112c21e60309087d8182c0c3a043d01e98218c10aa085301f680e840572023f018982b7405d2039681f6c30ec00460001016f8000c02960817012180bac10ca10a704518112c21e60309087d8182c0c3a043d01e980fdc10ba03f904318187c0fca0559045f8003c0e3606af038e84004011206ed027181c64083e018f01dd8229419fe0fa300e78091c0502027f057182f4401b209cb01328093c228903d382ac8228c089608bf04288215410a60865076e8102c081e0453088d80fb41dda049101cb8128408ce0463038f8237c0703023f044940c260ab208a30225822fc10aa085304328079c03ca01e3085980f4c0d8611af04318218405720afb048880c4c15ba061d01c083ae4057502eb83f2815641146044b045f80b7c001e10a704288215410a6085704328243408be025101758026c013a090b058c82d9406120861042f80bd40e36071f038e80ba4186e04eb05e68114c092204630449835240a2a06ed08908229c0a31) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f1034b81b5c1d0e00a7018c80bec05f2017904268251c138a0ee7012940c6604d2024b01fc80fd40d2e06f1035581a0c17ca01d900cf821941ec2017b000682134122609c500a781bda04970855034b8214c0d060a8d037881aac0eee08570432804040dee02490753823dc138a076d05228290c147e0d41051d81dac14ea07690535807cc131e) (ReplayFast.packedGroup 1 0xbf03a904a583dec00be019f05f28073c053a01d9012382ba417a202850157802bc016e00b5056881a0c0d56))))
def a15 : List (Nat × Nat) := [(1,0x3f41f00f0070832418009904381e40b0041), (20,0x2980e406a0330190084036017009c044006), (47,0x1fa0f807803a01c00c906002d41520a204c824811408804382000f207603881a40cc06403081600ae050024010407003701a00c0050020), (61,0xfd07c03c01920c004c821c0f20690300160082037), (128,0xe806a832418c0b805a826412c048), (144,0x3f41f00f0064830016809904381e40b0041), (165,0x9483fc1f00e006b832413208704001e40d006102c0140070020), (176,0x7c03c01b00c906302bc142096044021c0d0048), (192,0x25c0ae03881b40d203e01800bc054026), (195,0xf806b033810808003c81d80e205e02c015c0aa04f02300e005e02400a0030010005), (200,0x12807c03c01ae0c905c02bc13208703400e0060029), (202,0x7f83e01e00e006b83241700af04c821c10007903401840b005001c00c0052020), (204,0x9602b007803001680a8048005), (232,0xa482000c205e02e01600a0041), (248,0x6c03501a00cc064831816c0a8044021010006803081780b0057028013c082036), (249,0x1d00c906302b811006902a811405c005), (274,0xb7857d050826403c01c), (289,0x3c01c00ce06482dc16809904382000f20710348160068020), (290,0x15606b01d80b605802b815409e016), (293,0x3a01c00c906302e016a0ae04c825810e08003c81d40d406903301900c205802b814009003a017008003c01c), (331,0xa082b80dc03e01800bc05400e), (373,0x2f015607c035810007903b01780b005702a811808a038), (388,0x6002b810006e02080f807603801800bc05a00e), (448,0x7f836816e0b5053027813809904b0248114036), (502,0xb083e010007903a01a00ae038)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9af04dc83a8c159a03f90080832740d9a0071013e809dc005600bd0821802c40d9208bd088d838ec081600f108b180594226e09190531402f6102e077903be840f2016306cd036582f9403aa01d700cf8205c208606c9045e803c4139e016700a8839d2005707e504d782b340f4a020b05f28072c03ae01cf042881ddc00da00dd00e68241c005602b30172807fc10ea01fb08ae8398a00e307e500ed8077c03ca02df05e880364016200bd015980dfc1746033e802ac0004001e0c3b00118000c024201e700f28017c01ea081703f28076c05be10a7042881ddc10aa0853042b82194121a094b07bd801c41efe0f7d03a58348c0d420735034681ad40dc6071f010581e9405ee0d0b0194807b41f3201b30440821dc067a03f9004e8459c063a0753002a83c24016200bd06e08297c146e076905358257403560315053281d9c15160a8905c481e64000a0a9f055082a9c050a014180b1806ea00ab009d03d28082c102e07e5016f82f441bce00e9011e800ac00de022f0557801541ea90071842b8214c000201e5042a8079c00be10a7048683dec10ca012104a58003c187600230001803d4102e07e500f18076c03be02df042881ddc00e202fb017c8218405ee085f038d81a6c0e2e0687035781bb40db6033b019e8067c17ca07a500e682214063601cf014e8075403b202470751824dc13a2037b038e80fbc0282027d013b809cc1dce0179088680544000e08f680a0c1c740dda06af034381c5c0d3607e5006c8443c014e018b0884401c610ae085300008079410aa01e7002f8429c121a0f7b0432804841296000f061d8008c000600f5040b81f9403c601db00ef80b7c10a2077700a18027404fa091300d981c6c0d360717034381abc0dda06db038e8067c17ca020b03d2826bc03aa01cb0123805041d4601f501fc81c64117a09d101f78073404e602ef0188821d405ca0ad5003880154207a07790558409ce0fca096304c78064c221901cd83f282f94039601cf0885803720367085504298215c1a16032901be824420287085704298000403ca085500f38017c214e090d07bd821940242094b0007830ec00460003007a8205c0fca01e300ed8077c05be01b300cf82f94039e029d00ea80764048e0bd10785803640fee01cd00a181bb40d0606ab037881a5c0dae0f8307cc837041d0e00a701fc80a141ec2017b012481f6415bd014380f38079403c6081700cf80b7c0fca0be500ea80734187601cf006c8091c053a08570429821541ef6086504a58076c03be020b03d2826bc1372014307518200c07f2079507cc804040d3606af036d8029c03ea1109038c8062c117a0f5f04e880fbc221d01cd842b8214c10aa0f7b04328073410c603f9019d826e411021167037b4073610ca0f99008081c720367085704298000403ca085500f38017c214e090d07bd821940242094b0007830ec00460003007a8205c0fca01db00ef80b7c0d3e06b3039981a2c0e3606f503708342c06520f9904408221410ee087d019e82444162a03f901fb8459c0636037501c181d241a620313041380fec036601cf00ec83cec17a200d90139809240fee00bd0053827140336100c80d9c1f940376102704d08063c035f04a5020e403d605be0851042a8214c10ae0865039081d340d6e0e1103518292c0d1e0737036880bdc07420d0b019483e6410160a8d04a583dec11020877019e82444162a03f9037281bec0706075b03cc80c440fc6009d03c382f54196200db006c806cc035e07f7003dc029c1aa1005f80008079402420003016f8008c10a2007b03f28017c039a06cf08bf83984088e03f5017c8262c10fe0885045e83c9c01ea0605021c81af41db603bb025980c7c06b900f5861d8000400f6000f00f2807340d9608510730821940242005f08bf8220c0d9e02f90223800fc0f0e08bd036481e6c07a6087901fa81ddc05ca0ba901c380cbc16ee0817016f83c9c01ea0ec10442821fc0046098b036381aa403b601df00018429c10aa0853042b81b3409f20d57021780fc41a6204d1020f83c241c12036d01a68224c077a0d64820fc1f94012e0bd100758073c05220d8d04ce83e94081f050d0048c0a1402b2009081e9c1f94012e00b505ea82f42070f009707b581afa060f07a506f44073600be0001003d8205c0fca009700ed8077c03ca01e700908000c05be0023061d8003c10a2085504298215c10ca03a904a583dec1efe06e3037c81d2c0d420735034681ad4041607a5005a8379c17a2032b00748073c047a0291019d806ec037a022f043e82064159a01f503a0838dc0ea6019308828023604b61106802fc000400f6081703f28025c03b601df00f280484000602df0011830ec001e10a704288215410a6085701348017c1cc206cb035481a540d8e068100cf82f94151a01cf014e80764048e0ae905e880a14077e02af0057802dc016a0ad1035f80d7c06fe06cd04f782134011a02fb017c805e2011b01e5036582f94048e01d900ea80734033e0269040b8078c03ce008d018340dfe055e01db00ef807940492033e81afc21bc10aa0853043283a1c1cfe06bd03648229412b2086b025a836f406be044f076940c1e10aa0853042b82194089211670489804041a9a000d07b04023610de02af042a807940d2a0853034082a340d96085107308076c03be08570432802340492033f0743839fc040206bd0364808bc114a08bd04ac82104060e014701fc842ca067f03bf051781b1c0d520abf075381db4148a0a43051f835041a2a033103e4802b414c6111b030240cc619920a73051a81b1c0d520d45051b81da414e20a6f018cc2234111e02f384ec829541b61008d817980e8415a201e5036381aa404d201e300ed8077c03ce0851042a8214c10ae086503668343408920e7f04f782134109e031907ad83534178e0ba9000680232063302690432805ec02f203f90006842cc04a70883001f4017e04d20001003d8205c0fca009700f18076c03be01e500f380484000602df061d8429c10aa0853042b8219400bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6c70354821441cc201db00ef8215c17a200d9014281f64077e07f7056880abc109a035f0038c0cfc13dd002b800080b7c0006000f061d8008c024201e700f28017c01ea0055036581f9417ca024700ea80a7403ae01cf00cf821540d020853034a82a3410ae0dd5054581b0c05ee10a708d781aa410a20e61040b8078c03b601df03bb821940f4a) (ReplayFast.packedGroup 1 0xb188a180fe40d8606bf05bb80bdc214e11af01ec80cb40732050f00bd8205c1ec20247014e8073c10aa0681042981a54151a))))
def a16 : List (Nat × Nat) := [(21,0xfd07c03c01920c004c821c0f206902c015c08202f), (42,0x7e83e01e00c906002a413208703c81a40b0041), (47,0x7e83e01e00c9060026410e0790348160082037), (56,0xafa0fd07a038016a0a8051026410007c03a81c80e206a03301900b004201e80e8068028011008003c005), (61,0x1bb8afa0a202d010808203d01d00b404401e), (70,0x17807c02000f207302c0154070037), (72,0x17809b03e01e80b604001f00f207603501980c805802a010807c03801b80d004c022), (88,0x2c215607f83f41f00f007003241800b5054026411008704001e40e206903081780b0057027810407003601800b8050020), (94,0x38010007103081600ae04f017808002a005), (122,0x7f83a01c00ce064830016a09904381e40e206002080d8060028), (160,0x2c00e004001d40c205802a814008a020), (215,0x7e83ac1b80d0066831011804c), (217,0xff07402e016e0b5054826412c08804380d8050018), (297,0x3601a20b504c8258110018), (377,0x1bb8c420da05d016808403a), (387,0x6002b80f206e030813c08203801b80c005e026), (396,0xddc62104f816808403a), (408,0x37716941500a202d00e805001e), (447,0x57d07e838016a0a8051026410007903a81c40d406902c015407a03a01a008003c005), (489,0x3000f2071030813c08203701800bc018008), (519,0x5e026c0ff07c03dc1e80d705b02000f807903501980c805802a010807c03801b80d004c022)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16383fc842b200c7073705258291414860a3f06a0821540d1e0853035182a340d6e03a904288215c10ca0e2b0188800fc05d20403044980d0c18320055818b81b9200a7005500298018c01bb02f907fc4018e001e002300008000c0242002b002a8014c01ba0063040b81f94075202df061d803d4013a005b038f83e6c0f4a0db3014f8091c047601bb00de8363403520162802dc0ca400b5016381d48219412260851042a8214c10ae069b034381abc0e3e071d05468111c07ea098b058b82c641f4a018f00c9821d4113a089f0286813fc0e320f5b053180a1c222e0ad505328056c1be20a6b069981da4112204dd051b403d6102e07e5016f830ec01ea01cf011e80a44037a0e5b0718836cc0e3e06f9068f824fa01eb0817061d80b7c1f2a07e505e883c2c01b207f7007a83e6c1a3e034907688288c0352019d014e8142c019e01bb035081a340fae0ab4807ac205c04160db305d383dd41b82071e806ec018c102e03a9038d81d2c05ee032900e48016c1f0d005380008003c004600030090800ac00aa0063040b81f9405be0c3b08538215410a608570432803d4033e0be500e780a74048e0e3104fe8272c045a0db301018347c186e0155002980bec05ee02f5034d81c5c0d0e06af037684464224206db054683f9c22a6111d00f783c240e320ea7006e8446c0eda00a700528224c0f9e0bb306a84014e1a3e02df040b830ec1c6207e5002d81bb400a60fe707848037200b7009d01d481ddc10ca005b04884014e10ca0d1f061b8205c05be09fd056680ea410aa0853042b81bb422321121036d821bc1ef60fe7045382bc422a6005301ef8308c080203fd038c80d4c1b16015785cc8224a02ab0d1f040b80b7c06920f0b07f381bb201eb000f0011800040006012100158015400c603a9061d8429c0eee0865038d80bdc065201ed048880ddc186e06e100768027400b70357002d806ca01db068b039981acc0d3e081703f280b7c10aa085307ca803b4039e023d0148806ec037a0e3104fe8272c045a10c5059b826940502027f04d082064034601a50566807bc106e073d0287809641b820dbd04f78446c18720ac7050080efc032603dd011082714179a0043015382aa201db07330527828fc1a82085503458214c0d3e0a8d035981f9410ae0bd101a480364033601a303fb8029c18320ccb0529834fc14a20a3c8031c0ea405be0c3b03bb821940e42074d007a80bdc06520911040583e44047a029f003183b44013a005b01ab4039e1b8200da8031c0ca405ee03a903bb821940f8207e305b28016e06de0940802ac04840752002b00018000405be0023061d8003c0eee085504298215c10ca0097002a8017c0fca081700a78054400c60bd1078582ba400b600af005b80efc05f202f7042f8216405ea0d23035081cd40d1a06b5037c813cc186e0a8d07bd83f9c114e0d99024b8126c09a20e3101a08308c13d600a7060c8353c048e0239018e806ec037a09a1040c8259c138e0acd04c281e6400c2111b07704018e1876000100158003c0006012101d48219400460055002f80b7c102e014f00a8847140fca0097085381ddc01ce01cf011e80a44037601bd0718827f41396022d04d280a0404fe09a1040c80ac41cb601a900d582b34105a020301368096c0d420735034681ad40df20dbd04f7837ec1872086f01938229c077e03bb00c980f6406820c2306cc82714063a07990024c012400c5005b861d800040056000f0001804840752086500118015400be02df040b8053c02a207e5004b81ddc10aa0853042b82f441e160ae90057802dc077e000b043780c9c162e0fe7045382bc4186e0fa307388348c0d420735034681ad40dc60e3101a08308c07f209a50546827ac014e0247011c80c7419360c1900dd8067413420a5704e38259c148207990566828f400c20d3f01a78332a001701210007800040006002b01d48017c0fca0c3b016f82ba4077e009705e8802dc015e0023040b8053c02a210a703bb821940d0606ab037881a5c0df2044701fa8262c1eea09fd04e5808b4159a02b301018058c0dee000b0862807bc014e005b0379822f401da01c500eb80a74134a028106de8096c134208f704e28084407720155086a80c3201db08bd0000800ac18760817016f81f940006002307ba808b4040609fd05668272c0242077700dd806f41b760d87040c8396c027e021104b38271405320a9f027e8055c0ef201668005c1bdc07ea0447040b80ea410a20865036b822ac062e0ae504bc821ec10fe0fdf06e582c640626060900768063c0016018b8669805ae03ae016a80b1c0ea405da04f908b3828341b7a0881036b81164218a0dca80a8c205c012e02df07a94053e0fca009703a582c5c1d2606f4802fc025c05be0c3b0428821940e9a075b040580b7407ea02f9058b838ac10ea0879058c81f8c1eb90055804b80b7c13060291014e80a7c00aa07e5040b847141afe0f0b05f283d9200ab029f01488215410a6085703a681adc0d460a4b034781cdc10160a8d0522838c41b660a43086681bec147e00db006f80c9c1fce0d4103ee830dc07be03d50372843141832056103a1400ae0242000100118429c10aa085304328079400be00550361846bc05ee002b0367845fc088e0d7d02858220c06260481023b802c615c20c6c8015c2154000201e5002a81a0410a6069505468017c0d8602f70853846bc0d8e06a9000781b2c10a20e61061d8008c0006012100f3803d4102e07e500ed8077c05be0777042b82194033e0be500e78075403b20247001581afc2286086f05bb80cb407b203f901fb8244407320375028783d8402f600b1004e8244c0d9a015100a78058c01ba07d9066b8249c040201470420808ba02c706bf036381aa402c606bd074381814014e00a507538446c14c6076d0534835141ced016381df822941916036b07388353c1a620539029e808bc096601438159814ca01630001016f8000c001e0c3b00118048403ce01e5002f803d400aa06cb03f282f9403b2019f0432800ac0161) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7d705598271c015a014f800a83a6a00c70c3b08e28205c05be014f04c1835fc17a6029f078483d9200bf03a9016f830ec10aa0853042b81d340d6e06a3052581a3c0e6e005f040582a3404d2098305d380a44051e029b0105808340df610cd043780c9c162e08a7006d8037c1fb207c103ee81f8c07be03d5089281d5400c60167817d83fd4048a) (ReplayFast.packedGroup 1 0x2e15d2000b0057802dc1d3a0e9f01df821bc064e0b17045382bc41fb20735035a813cc1f460e7101fc838c40102027f064d8091c046e02af00ce806ec0327))))
def a17 : List (Nat × Nat) := [(5,0x5001fe0fd07c03c01c00ce064830017c0b605a82a413209604382000f207103401840b0056028013c08203f01c00dc06803001700a4040006), (21,0x3f41f00f0064830013208703c81a40b0041), (36,0x12c05602ac07803b01800b404800c), (41,0x7e83e01e00c906002a413208703c8160082028), (42,0x1c00b505482940c002c), (45,0xff06482dc16a0a904c825810e07902080e406c028), (47,0x3fc1f00f007003381920c005a82a413208703c81c40d006002c0104070037), (49,0x1fe0f8078038019c0c906002a413208703c81c40d006102c0138082037), (88,0xff07b03681700b705a827813209604a8248114036), (110,0x9904b821c0ac036), (115,0x14007f830016e0a904c821c10007702080e0060020), (118,0x1fe0fd07c03c01c00ce06002e816e0b5054826410e07903881a00c205802b813808203801a00c806002d), (122,0xff07c03c01c00c906002e015209904b021c0f207103401840b00560278104070036), (161,0x8003f41f40f407602f00da03d), (167,0x9401a007003001680a404c005), (168,0x3c018007903881a00c204f02080dc06002f), (170,0xa003fc1f00ee070030015209904381e40e206803081780b004101c00d806002e), (171,0x7e83b01d60d0066831017409e04e024811404c), (177,0xddc57d051016808404101e80cc044021), (179,0xddc57d0ab04d81ac0a204c825c10e07602c015c0aa04f021010407c03d01c00dc044021), (181,0xb083500b805802a8148088014), (197,0x7003500f206102e01600aa0520280110082014), (201,0x4a017807c03401740b404201e80e807003401800a404c02200f0048014006)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81703f280b7c10ca11af00e681b3c07ea0f7506d98450a039b06c3017b8205c0fca02df061d8219417ca104100e78091c0a1e0bd106d98288c10c6114280cec429c001e0c3b0011800040006012100158002c00a6013f042a8214c10ca071b017b80e84033a074b0223835f40a160481023b8068e15c20c2508bc8224a033b06cb03998205c0fca02df03bb8067401ca01cf011e80a44037609fd04e5826940502027f04d080ac4159a082d012c8099412ce0ddb01dd81e2416d206e080cec1b2c0e36068b039981acc0d3e081703f280b7c0eee0bd1006c80efc0fee019b014f8091c046e027f00dd806f4055e081903eb8068c0a11019b83f280b7c01b203bf05e88205c0eee09fd04e582b340566016104d280a0404fe096702878096404ca082d04d08288c11ee0cd3019a8066a02c307f7014e8064c02ab07db00de404fe05be0851042b81c840e9a0e11036880bdc07420789004d804fc047a029f011b808ec134a0281001a800dc15f20335067b8018e0a1e085503518214c0d1e0a8d039b8292c0d6e0721042b8288c07320ae1006d8037c07b203dd03d68018a027f06d104288215c1c220789040581c84045a0db3037d821bc07b2032d01cc839c40a1e08a5085b804ee002a06e48029c002c0056012100018000405be0023061d81ddc012e005303f28205c238a013f06bd8054402aa013b00728073c047a02910747806ec037a0e3104fe8272c045a09a50140809fc0e6a06f904d080ac403560acd04168080c04da025b06de837ec187203bb03c480f6416d20d98809dc0554000202df00018014c0fca0817004b800ac027e0d7b00058048400460c3b085381ddc17a20ae90057802dc077e013b014f8091c046e0f75013f806ec037a0b1f035081cd40d1a02af00b0404ee0242005303f2830ec000202df057480efc012e0bd1005b802bc00460f0b00aa8000c102e002b009f835ec238a000b085381ddc10ca0e3104fe8272c045a0acd01598080c033a044700a5804ec0502027f012d80204105a0037001d81e340f12005706db80c84038a01cb817c800fa038b087b050a404ee07ea03bf042880a4c053a01bb00de836341342081903eb804ec18720967089f8141c09f204f706ba81284031e0e1b045e8102c182a101080cec1f9415d202b3056680efc012e0bd1005b802bc0d420735034681ad4032609a50140809fc1b7a025b0040820b413420dfb06698066e0f120b8a80c9c0a2c053a01bb00de80586103207d7023e40556000202df00018014c0fca0817004b800ac027e0d7b00058048400460c3b08538214410aa0853042b838540d520695036381a040d9e0a8d07ba83a3c13fa09cb011682f4415d202030057802dc05660155014e826940502027f012d801c6105a007080aac205c05be09fd03f282ba4056603bf004b82f44016e00af034081a540d5201bb00de820640fae11350559802b414c610c5088d81b22027f000100298205c0fca00970005800ac02420003016f8008c1876000f0853821440eee08650365804fc0e960961022380be402960e8f05e8802d4126206f5082282ea4006e078d03c880584007d013f836581ccc0d3e081703f28025c05be026904c182f4c12660291014580a74053e00af005b8066c15d201bb04fe80efc056607d702844014e012e000b00158048400060001016f8008c1876000f0853821440eee085504298215c10ca074d035b838440d46068f039b81b441016078905468014c0eb6044701fa80be401ea06fb043782774175209b304da800dc15a2084901368099c01ca0041011b83e941c6209fd04e5811dc105a02ab04f783a9c07720a4d001f81f04184a0ae903e680f541df6112b005381b9201eb080b06d9803b6046e0ad88029c21540006068f042981a8c151a000b03688214410ae0e1103c480004001e074d040581cdc149606b7004b800ac024202df0011830ec0eee086501348260c216e09b505d380a44051e029f057c8005400320021001380094040209fd037281bec159a03bb0452821bc1846035d073880b44068e087b043383c2407be00db006f8224c0fba07df03f181f3c199a10ad053581fe40ed20ff5051b82774007e0a3901fb80fec08060d3f06a782e7c147a0a8505be4002e0056012100018000400460c3b00078219407520053004d8002c027e00ed00aa8037401e90155840b81f9405be019f05f28073c048e0e3106d98055201db000104328003c1876002300018048400560053004d8002c027e081701d481c6c01da074b07c38072201db012100078002c0e3602f7001180ca40752091101bb80dd403da00010432830ec0006002b00298026c027e0817016f8429c10aa0853042b803b40dc208ab01dd80c5c12f20d3d024b8126c1a6204a701ae831d410f6087301a38459c1eb606f508138073c1f0a0bd0809fc0ea405be085504298215c0e42074d035b81a8c1496068f039b80bdc065201ed040582a341f22023d014f808ec1da2028103e081eb40fc60dc1028780c4401be0399017480f6407ba0063844981bec0f9e020b08568017e0ff6006e8005c014c0136002b00908000c000202df0011830ec001e10a703bb8017c0fca08170031835ec02a201c5000580be410be0859035081cd40d1a06b5037c813cc114e025b013383e8c134a027f00c98073c047a01bb00de827f41396022d04d080ac4027e0acd0416823dc033a0dbc80c9c205c0fca009b016f81ddc17a20f0b0574802bc016e008107f380efc055e0e310123808dc037601bd040c8064a038b081703f28026c05be0c3b019481794075e06f904378229c14160fa30718808f41da1000b800080b7c0006000f00118048400560053004d8017c0fca08170031835ec1876077700058073c047a029100dd806f41cb609fd04e5808b4134a0281013f826840562013f039a82b34105a0203012d836f41bf6019d81dd81e241b32079905124002e1876000100158003c0046000300908014c0136005f00318054405be07e5040b835ec214e077705e883c2c0015) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x84904168268419a601c7058f8452c0742050f013782b240de20191039a4015e0fee0777014580a74163e01bb00de81f5c035200cf00688034c015a005708a4800ea0337081703f280b7c033e0be504998073c053a01c70123809ac04b2026505e8809fc163e09fd04e5836cc105a114b075380bdc0742076d051184194065a068303788066a039b) (ReplayFast.packedGroup 1 0x578101827f4159a0db304e580734033610f703f282f441e1600d901df80acc00ae09a50140809fc12ce))))
def a18 : List (Nat × Nat) := [(5,0x3f41f00f0064830015209904381e40b0041), (41,0x3f41f00f0064830013208703c8160082037), (43,0x5c02800ff07e83e01e00e0064830016a0a804c821c10007903881bc0d006102c014009e04101c00d8068030), (47,0x12e05701b807c03d01d80c005e00e), (49,0x14009703fc1c00c005c02dc16a0a604e025810e08003b81c40c004f02080e006c030), (56,0xafa0fd07a038016a0a8051026410007c03a81c80e206d03501980b004201e80e8068028011008003c005), (118,0xb882a00d004101b80bc052008), (122,0x3c015008003881a009e04101b80bc052008), (157,0x1c00ac03000a404a005), (159,0x7f83f41f00f007003381800b5054026410e07903881a00c005802080d8068030), (170,0x16007002000c205802800fc04001f), (176,0x2f20e005e02a010007c03401840b005002100fc07a03801a00c00520220100048014006), (201,0x5e41c00bc05402000f806803081600a004201e80e807003401800a404402000f0048014006), (205,0x3fc1fa0f807803801800b5054026410e07903881a00c205802b813c08203801b00d0060029), (206,0x7e83e01e00c9060026410e07902c0138082038), (209,0x1fe0f606d03601700b705a82781320960490228110036), (226,0x1d80bc056829014202c), (229,0x6c035c16a0a004c822010e018), (230,0x7f83e01e00e0064830015009904381e40e2068030816009e04101c00d8068028)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c10428821940d5a0705038481b04101201e100f480774003a0f4b071d8218407f2070d01348067c02ce0a03037581e94016a002106f382f440992021300718060c039e029105c38109c02f601c3062e80e4c1b4e084d01568056c087609ee80b3c1c3405c207e5004b81c4c041200b9045484654027304cf047f401960ab6044b05678230410a20865045783fb4213200650052c0ea400df0a1704a98182c1f8d00658567822bc192a0c8f060183cbc0ab607e5004b8230410a20777042b81a140d3206ad038281c240db2070703f781e7400ba0a0306b9813240dd6082903d2802d41bce0bd10195820d401d20a25047d801bc1236004503bd8316200bb02e1004b81c4c04c200b900d383ecc13c20bd08001c0004159e009704608003c214e0851042a8214c10ae0865000180b7c0fea01e501138078c1c76003103a681c3c0da2075b045780ea4131a097f01348465c142e0f7b04ba81d5410c60ecd037d80dec077e07a5005a801b401b2028d02ab8245422ca02848018c2b3c118201e3071d80794012e085104328112c1146055b070f8102c2146086101fc83f040d96117f0360838540d9a1001087d800140fc603a28001c0004159e08c100078429c10a2085504298215c10ca000303a681c3c0d6e0e11035181a3c0e6e0a8d001881b440fe201e100ee81e24014a05570501838d41c9206fb037281e94016a002103cc80054196a0065003b837c417d2006d026482e1c078e04af025480fdc00ba0a8500538037e149a0efa8052c2b3c118206d100f4838ec0eb6026903f881d34012e0763016b802e4036200a5007f8036c0df602cb045483dcc11fd00a58567823040da201e9071d81d6c0e9a076300d8802e405ae026903f881a8c10aa0857039b81adc14960d4305458214c0d1e0a8d004b821440eee086503d681ef4014a06fb0437822a411fe105f07b982484059602c5016480b3407f200df082a81034077e075501c9804e402ce02e4809cc214410ae0e1103c480d941a4a0af9000a80d840dc900a5805c81fc41182085103bb8214c10ca002108b783fac1682086f045480fe4059208ff064e82c0406ce0079856980b92006310a7000181c3c00020acf042a8214c10ae03a9001881fc40fd60f7b037d400c6000210a7000181c3c075211970601822bc10aa06a3042981a3c151a073704288215c1c2206b7000781d34159e08c10432804e40aae0a03076a838d41c9209010831835cc1dde04c9084c831a40df606e50257812a41a9e0829072b81e9400da007900ce800cc03c2003100ee82a8c00ba006103ef80294008a01d7877d807361d4a0a4c80cec01e41cae04af04578230410a20b9d050b80c7410c6085b002e80efc0152053102228221c0f820aa303c5825fc07850139885381c3c07520851042b83844001e074d000082b3c012e08c1043281d8c05ae0261005c83ecc01b200330018807a41c76075b07b9806c4059602cd01698036c18ba07c103d981eb40f7a07e304908449407f20755007882a4422ba010980af8435a01b3076308cb822bc159e085504298215c10ca0e47050b83dec12ea085f043181bec22de01b100dc8034e1f3e075a8001c0004159e0f2f00118472c00020acf0011823041146055b04d48428c0896048d070f8003c214e0851042a8214c10ae086500018034c14060cef071a811cc172a00d901d880424003a0f4b043080fe407ee0393087d8353c170e0e170264817e402720741037c83964016a019b840282fba027302db03f1809a4001a017700c180a6c15d202af062e4042610a608550000823041146055b04d48112c091a10a700078000c01a60b9504328387c21460acf0011811cc01b203b103e6833bc14060457063b83cbc10a20e15084d81af40d9a06c9035f81b3c1cae00f303d2809a40242012f013c804e421f602fb04308102c1c520109009fc2a9402ed013983c382a741a21012f8134802d40ab608a3004b842f401b6012f01488048c050a0acd05688385c170d0121842a81a0410a60695054681b2410a20e15007981b3c0d52085703ee81f7c0fc60a63087d8345c05f602be806cc2b3c11820a03042881c1c0d8206eb0402800741e9600b5001080fe407260d5505f74034e159e00230225823041146055b02468115c089a09a90851831dc1c3e0f2f04288219400a600cf000e83d2c209e03f701c983b6c115200d185c38232c210500cf804b821441c2a109b036681b240daa0e57007980b5c01720b47002b843ec0fc60787006d804bc05960a2500948026e02720f28802bc0be405ea04868029c2b3c1e5e08c1036c81c1c0d82079d00f48007410ba002b81fb8421200470e1f04518112c118208510432822bc20fe0c8f03cf80e4c110e000b842e81042000708c104518156c135210a302258123418ee0e1f056783cbc10a208550429821940e1206e1039e81e7420fe06cb00f4800741e96104f071d8218407f2085d01fb8258407260edb0454843ec210a026905c3813dc0dea07e30006811cc172a054100bb80ec40a66018305ef40006001e10a7061d8008c000202df0001804840056000b0029804fc0fca0817002b8026c0d9606c3004e8091c013f0be5074c81b3a013b009b004e82194013e06c3017b8244c0d9a0851070a8205c0fca02df042b838c413fa022d06d982b34228606bf043180fd410ba03d905c2839c406d2039f036780e641102087d04528067c21e60311035e80fec0806038301c28337c03de0605024981084015b08e306a34015e000210a70007830ec004600030090800ac00160053009f8205c0fca02df03bb80674039a019b002b808f4053e0247011b83dd417a200d9013f806ec037a0b1f035081cd40d1a03bf03fb81f5c055e081900d4811f200af10a7061d8008c000200030090800ac001600530007804fc033a01cd00cd80b7c21ee081703f2838c41b66005700e780a441d1e01bd014081c7c0df201ab028783bd200af019d0000800ac187610a700078008c0006012100058014c027e0817016f8015c0459) (ReplayFast.packedGroup 2 0x97005c807be034211c280f3c3cbc2396055b022581f94012e08c10428821940d960e15035e820240f32015b050181afc0f4a00b505e8828941c52078700efc102c03b70861087d4056e05c207e5004b81b5404c200b900d3803fc17a206bf0165822a402720f288071c0004159e0f2f08538003c0006006508e58156c1146044b017081f94012e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x88701c9835740f3e0445030a8412a03eb06ff037c8003403e901ff84048008419220cd903af407ee012e074b0006807d40ea20a03037a802d40042119b05e8407d604d2) (ReplayFast.packedGroup 0 0x1ff8568807fc03ea08a90647832541d56))))
def a19 : List (Nat × Nat) := [(0,0x1fa0f8078032418009904381e40b0041), (1,0x7e83e01920c004c821c0f20690300160082037), (5,0x7403601a00c9062023c110087), (17,0x1fa0f107403841920a904c821c0e0060), (21,0xfe07e83c41d00e106f83601a80d006703301920c7050027011c08804381c009000c), (24,0x3f41e20e1067032413208703c81c40d206002c010406e034), (41,0x7f03f41e20e106f83601a80ce06603241680a8050027011008703c81c00d2034), (43,0x7f037c1b40ce04c825c10e05e), (46,0x1fc0fd07883241800b405481e40c204f02080dc068030), (50,0x7e83c41c20ce064830015209904381e40e0069030810406e034), (55,0xfd07883a01c20d806803241700b0054826411008704201c00c2028), (60,0xc6053026411c088043821002e006), (77,0x5f81fc08003f81e40bc04f025810406e00f), (78,0x17007f83f41e00e006482d415009904381e40e2068030816009e04101c80d8068030), (79,0x5801fe0e006482dc15009904382000c2058028013c050020), (82,0xfd07883a01c20d8068032416a0b0054826411008704201c00c2028), (86,0x3fc1ee0e406582dc1560a2), (103,0x8003f81fa0e106f83681a80ce06603241800b505602a013208703c81800b804f02080dc060028), (104,0x4001fc0f107603a01cc0e506f833815c070), (105,0xfe07c03981c00de064831816c09904b01d80c0056), (108,0x1fc0f807883801920b8054826410e08003b01a40c004f01f00dc060028), (111,0x7022be838014406002100e804401c), (113,0x1fa0f807083241800b404c821c0f20700348160082037), (132,0xab035813209704381d80ea05e02c015c0aa015), (144,0xe106b03301920b5054027013208703b01780b805802a814009e04101d00a004200c), (151,0xff07e83e01e20e807083301800bc05a826410e08003c81c00b805802b81540a004d022010406e03001780b404000c), (156,0x7e83c41d00d005802bc0e006f), (159,0xd603b01780b0057028011806002000b0038018008), (173,0x3f81fa0f107403401800a803c81c00c204f02080dc060028), (179,0x7f03f41e20e806b03401800b403c81c00c204f02080dc068030), (205,0x33815c06e02f013c09a04601f00c005e026), (206,0x4bc2000fd07d03d01e20ed07403301920b805a82b0152088043814008203001680a001c005), (230,0x37683901c007203501980c8060), (235,0x57d072038014407203501980c806002100e804401c), (237,0x3841920c705a826410e018), (239,0x3a01c20d8068032416a099044021c090018), (243,0xfd07883a01c20ce064830016a0a804c821c0f2070030810406e028), (247,0x1ac0c003f81e40ec06102c015c08c04101f00e0060016), (250,0xfe06b030015c079030816008c04101b80c005c019), (253,0x4001e20e806b034019c0c005b01e40e006102c013808c04101b80c0052019), (255,0x14e09b04001fc0fd07883a01cc0e106c03581a00ce062830016c0b50560288140099047022811008704201f00f207503801840b004f023010407c03801b80c0052019)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x61b033f80114081208630430821740d8208fb0492822bc11b2062502ee8221c06460935043383ac200bb0001056782304005a01e3071d807940fea000300078429c10ca00330022801740d961033036a401760fea085504298215c0752024c8022c230410ca044b04518469c0c3600438430800fa00670709002e81b02005b0003000082b3c1182000f0030800cc005a07c3078b81fc411fe06cb001ec3cb40da9002d801980184000602e103f280004159e009704608003c214e07770032800b40aae0a0307248010c101200450784802bc016e00b5005c81afc0d0606ab037881a5c0dae01e9071d81be404d2019f05f28073c053a01d500e38076415d209eb062e80efc014e0ad1007b81324021a03f907b0805ec12ba0147003f81eac103e0cf3001e40436097e01e902ab82b3c1182085103bb8215410a6085704328007420aa040d01c9823cc0a660881043b8381c122a0bcd046c80ba419ee0b6101808394c05c900f7846082b3c1c920557071a8214410ae086505c380f1c095203f7048a834c4167a007382a8823a407150045840482304159e0e4902ab8280c05c207e5004b821440eee0bd10072803a4039e0be500dd806f4103201a90022807a41c7606f9037181a840e6a068d035a81e940042112f0623801d409920c5305c38289409560789070d8065c138d00458428838540d7a06bf036781e640f4a0e3b07148289200870001046082b3c005a0e4902ab8280c214e000f00018018400660065017081f94012e085103bb821940d3e06b3039981a2c0d9606f50370807a403ba00b50010838ec17a2074b0072803a4039e029101348317415a200f701fb8043409920de7003981eac0f5e07a100228010c196a01bb00de80054164a081901248271c032e0e5e8086c003c0e960557017081f9410ae0b87023a812ac0e7a080f0516806ec037a1027077c82684034a0449017683cf4087d00f7804b8155c159e08c1050181bd4016a0bd10074803940d96002100ee839240dc2068b039981acc0d3e03c7082a813240e920de70039809240f5600450592832d2005b10a70007800040006006100198019405c207e505678025c11820851042b82194021a080900ad8078403d201dd071d8431c024a01cf014e8075417a20ae9062e802bc016e00b5005c80efc15a20df7037f81d7c1152019f047f8133c0986002d025b812ac095a0d5d084481d1c0dd2082901fc8029c1cf5002d85248329c0eda075f00cf821540d4e0853034982a3410a20df703c481cec0d7610c7009280a7418ba02af00ec8071c03aa01d300ee8078410120857001680fe41ec2014700bd801fc109a081f001e835440f0a057d03eb81d1c02ce0c1104f7400b614920ca703b681d7c033e085503538214c0d260a8d0428837dc0f12073b035d8431c053a0c5d015780764038e01d300ee807a403c2080905678230410ae1055020681d6401ee0249089d8059c005a007f00bc8091402be0d5103ea82a5202cf0df703c481cec0d76003d020381dfc0afa07470091836740251012585f28319c0ebd010d88538003c000200030030800cc00ca02e103f282b3c012e08c1042881ddc10ca06b3039981b2c0ea201e100f48077404c200b90790838ec17a20ad103a58060c039e02cb00d08465405820999082f8210c0552084b047f8376c158e09ef04568088c1cd206e100108101a00cb02e103f282b3c012e08c1038481b0403d20e3b03868059c17ca055705018073c1dfa06ea8019c018400020acf00078429c10ae086504578300c006607f103f581fbc188a03a9038481bac098e04cf0008400ce00020c03045780184000602e103f282b3c012e08c100078429c10a20777042a8214c10ae0865003280ea4232e003302ab8280c1c6a0e490480835cc1dde106302648426418d20d4f0257812a41052004b007183c24015e00b7005a802e40de206970379804740d0606ab036b8073c03aa0ae900868029c10c603f901fa8285c0df201e100ee8067c1ce5011d82ab82f941de206f88086c1e7405c207e5004b82ba413d603bf0053814c413420cd300e9804940246011900868304c138d00e3817081f941182085705e88073c17ca01bd00d583da40df20f0507d24012e05c207e5004b821940dea073d005a8379c17a207a700e7806ec133a09a100c7814c40e9203b106c98112405da0887021f810c418490033800080ea4232e08af000180b840fca0acf004b82304001e10a704288215410a6085704328038c10120f2d052481aec1bee06a7039d81a4c148e0ca7054681db40222086f019383dec162e04bd02678130c1a7a003300f0807740ebe0d4f018b80c6c033e0be50374834c4039e01d503cc82f4415d20d5b0057802dc017603bf005380dc41df60d51053f82a0c0096011d01a98051c06f203f901c68007405fa0af08088c025c0dfe07a5005a8087c1bcd00e3845780b84159e00970460821940ea20261005c8417c17a21195016581d2c12c202bd022380be4003a007d00d6825d41f3d0065845780b840fca0acf004b823040e120809002e8155c14060e49063481bac0db2070703d2802d40f3a0bd100e78289417ca0111071d81c3200c30003017081f9400020acf04608003c214e0851042a8215c10ca044b04518156c1e5e006508e58038c03ce01e9000e83d2c1c76086101fc80fdc21f6061d02fb807ec00c20a03071a8353c02fe00b5037c809a4033e000d0241805dc0726018305c382ba4077e0e1680bfc472c012e0bd100c1805fc0df2026900fac067c144d017f88e58025c17a200eb0074803941012078d03f281e940042112f05128336400ea0149862981b8a00c300e30432800041182044b000782b3c000610a700328079c003a0861087d80fdc10ba03f90431807a41c760f4b07978472c10a210c700a4817ec016a00b900fa837dc0dd2075f0655822a406e20799000a80034191e05f100bb812bc02fe006080a4c431c0ab605f700fd818741e5e08a301708025c10a20853042b82f4401d601490148807fc18b9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1197050b83dec12ea098d04bf8218c122a09d1005080e4c09720d4f00538051c016a06f9062282f94039e0ae904f580efc0a650147817081f9417a20f6900e78392a014f02e103f28025c0dea0749005a8320c1e010065845781fd405c207e5004b81c240e1a0be500e782f441e1600b504b681baa00c308c104288215410ae086502258228c234e) (ReplayFast.packedGroup 1 0x14f01e500f1801840aae08c1071d8089c045607f5017081f94012e0851042a8214c10ae08650457801940752))))
def a20 : List (Nat × Nat) := [(22,0x7e83e01920c004c821c0f20700348160082037), (25,0x1fc0fd07883381920c005a01e40c204101b80d0060028), (30,0x3f81de0e005401e40c2058027810406e028), (33,0x6c031c16a0a004c822010e018), (34,0xf107403841920b504c821c0e2061), (37,0x10007e83e81e80f3070034019c0cc064830016a0b005702b013209204502100f206e03081600a004e02080dc060026), (46,0x7f03f41f00c9060026410e0790348160082037), (48,0xff07e83c41d00e1064826410e0710308120068028), (50,0x7f83c41c00d606703001680a904381e40e206102c010406e034), (57,0x10007f83e81e80f307702f81780b505202640fc034), (83,0x1fe0fd07883a019c0c906002a413208703c81c40d206102c010406e034), (113,0x3fc1fa0f107203801920c005802b813208703c81c00dc06102c014009e04101f00e0060026), (123,0x3fc1fa0f407883b81920be05e02d415009904381f80f207003480d005a029), (134,0x1fe0fd07a03c41de0c906302f016a0ae054026410e07c03c81a4068029), (136,0x7f03bc1800ae03f01e40c204f02080dc060026), (142,0x5801fe0fd07883801920be05802b814408003f01c00c2058028013c05c020), (146,0x16007f03801ac080030816009e020), (163,0x1c00d606002b80f206e030816009e04101f00e0060026), (164,0x4a01ac0ac05401bc0ac03801780ac05200d), (250,0x2ac0d603b01840b0057027811806e019)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xad900898045401aa0d2d00b9c218421010165842a8214c002600010225831dc0aae08c10451826a408e20bcd024682e5408e60a2b0851833bc1c3e008308538003c012e0003000c83c5c10a20857038481a7c0d16107d03a481d2c076200bb054582a24171e079b007980594025e06f480b2c09a408960003004b80004118208510432802d4012a00b9016d82b6402e6017d08408218407f20a27087d402ee0d6607330527828fc1a820a3b03b58427a012b0021005a81edc0fc60ad9087d80254011702fb017b8022a010710a7000780004012e00030009800640aae08c104288215410a60865036881b2c0d820e15084d84294089608a3070f831dc19de10a304d481e6c091a06cd0367811cc08e20b95022b809a4179a07cd01d880484010600bb035f804be098e08a901ea8389405ce0b90805dc0ec404d200f303cd823041e2e0557004b8214410a607a5005a802e405b6012f0568828640a6602e7026b813840175012f814180a64153e011183bc80592017708c104288221c1be6085d025783b741c520c6a805cc025c1dae00da8041c21441c2a06cd007981e6c089610a703608003c0d96000104608004c1e2e0557042b8219414060e35072481afc0d7a07a5009780b6c004e053305c380106097e0d4e8013c2304095e03930635838a40811001982ab8230410a208570432822bc093a0c03084c824041dde106300118280c1c6a0e490634813240e9a070f070883b541db206fb06a781b94075207a5000c80084002a006d003b83a6a0033049d04288285c033a0d048009c000c012e000f042881ddc10ca001903f280b840026004103f8847140ea20df7040481e241af6075f01fa80be4004e1139037f82ddc13ba0ba90197800dc1f3a01c706134009e00320003002081fc4238a02e1000981f94001e0751004b820241af6075f00008300c162e0b5300134010600260019017081f94000600970007801040d9606d5040483c9200830013000c8000c0002000f08538214410aa0853042b82194093a0c03001280ea4142e0f7b04a582b541b02002788e2804440ea10025838483cb40e250013800c80b840fca0003004b800041182000f08538214410aa0853042b82194089608a302ad800940fe211c5038981d441bee07890016844e40dfe086f005c81254034e00bb001380fd405f20b77077f8411421f60ba90305818740c2e0c0104da826cc1caa0f9d00208020c15a2048b02348004c192e02ef0002835741ad603928013c1fc4238a1139037f822a41012055b017081f94012e10c703af80a04136a019f014880a74004e01c3057480dac134202b501df8135c20a101a78428837dc0f1207f1089c81bfc10de009705e882f4c01ca075f00d2c00dc004e1044805cc2194118208a90451821bc110e079f085381c4c005a085106fb81e24001e075102ad8112c10a608570797823fc09ce0c95037483aac05ce0445026183574002a088b0248842dc02be01670863843ec0c2a0d6a8016c214410aa08530457817ac0c4e03a9076440096003202e100018025c0002000f085380094005a06d50130802e4034e11c5062781f0c2396105f00d0c12b41be5002d82258230410a20865045781274177600a5001981fbc0db10025800c8000c0002000f08538215410a60857038481b2c0ea208af024e80ea4238a0bbb07bd830fa00330003004b800041182000f08538214410aa0853042b800b40e9a070f035b838440d460a4b034781cdc0ec60d43054680b5c04c200b9054580a04052202d301458270c077e00a703f881e2401b607c103ef81f8c022e0bcf08dd826d4216e06fb001380094002a00190437822a4208a06e5065481d6c095a01b104b48313c05820495024c8083c0ffa015b85428037a022f076304328300c07520f73058c81d6a014f009703b180b5c04c202810169802e4214e070f000781d3410ca06d1045781274180603a907d983a041ee60a1704ba8313c0eb6085f0431806e41f3d002d80018025c000208c100078429c10a2085702258228c0ab60e1f063b8123c091a10a304618115c005a07f100678056c093a0495024c83b6c030601170053802d4017206ff06fb81d6402ce015f045482f040f1204ad01dd843ec1a9e0d3103f1800141f1e075f00cbc395408d2060f0815814ca022f07f102ad8112c012e08c104288215410a60857016b80b6c149206bb06fb81a9c0e76069303ac81d1c02ce015f065381e2401e6079b0402812b4115a03bb087d81db40fc6000506a182a2c022606ff05e08353c1a620533047580e2c179e001b800d82a5a022707a504ca82792014f07f102258025c10a200a706fb81d640e8e0789007981e6c100a015f087d81f8c000a00db07c78045c19da075f00898395202bf08a3017c8057a031f100103af4060e118607f100678025c10ae0685034c81ab40a4607130385828cc05ae0261005c82d1c14da028106278015c0522105f010d8036c0dd607b7006a821bc115209b5044d8281202b710a700078000c0002055b0451823040896048f02468230c005a07f100678428c1c3e009707978008c02b60167016b805fe017200a680b3c228c089608510432837dc0dd2075903a381e24002a0e570079800d4152e02ef00028305c21f6015f83af8400400ad00a7804b80984014d015b804b81c4c05ae0261005c82d1c189e105f010d823fc024708a903754033e012e070903a880b5c04c200b90053c2d1c050200570148843ec0fc600da8016c00040ab608c104518112c091a045708518123c1c3e0003004b8003c214e08510016812740d960e15036a81b34213610a5016b8098401720b47007981e6c05020c4f014a8417c04360123035f82b3400bb08a906f9400b60ab608c104518112c091a045702478230c21460e1f07978008c239606cb006781b0200070097000082304001e10a7042882194159e000303f280b84005a07f500f28078c00ba055700308029c22fe06cb05f28073c17a20f0b005a81afc10de04c7045480dac10c600a08053c2b3c014d) (ReplayFast.packedGroup 3 0x784608155c214608a30246828ac13520471042982154172a011503e68115c08e60f17042881dbc0ee2077303ba81e2415b2012d003b82fa400da04c9010c838941cae012f037181d4c0e820015007982014152e012905738044c000e011900fb81f74012a025b04e2404be04320ad900be80a2c01ca00b5004b809a4012a0283008980384100a0133039f81b7c17e2017b01248093c1a0501158451823041e2e0851042a8214c10ae0685034c81ab40a46070b038681c1c14660a6d00ce82a2c1512079b008a804bc0dd5019d83568148c14660a6d038282c0c14d6076907998296a022b080502258025c11820851043281e240f36))
def a21 : List (Nat × Nat) := [(1,0x3f41f00c9060026410e0790348160082037), (3,0x3fc1fa0f807883841b00d606a03241800ae054027013208703c81c00d006002c013c08203e01c00dc06802f014809801c005), (9,0x7f03f41f00c9060026410e0790380160082037), (12,0x3fc1fa0f1067032415209904381c00d006002080e006e034), (13,0x129052821008802900a0030010005), (18,0x3f81de0e006702d00f206102c010406e034), (19,0x3f41e20ed07403601a80cc06482a011008402e014009a044018008001c00c), (22,0xf1070832416a0a904c821c0c2029), (32,0x7f83f41ea0f107783a816a0a2), (46,0x3f41e20ee076038415e070), (65,0xfd07c032418009904381e40e006002c010406e028), (69,0x13604c825c10e07601f00e006e026), (74,0x1c20c905a82a013208703b01a008203801b80bc052021), (83,0x7f03f41f00f1070032413208703c81c00d006002c010406e028), (92,0x7c030010007903401600ae04101f00dc060020), (93,0x2c9836819c0bb051027813804e), (103,0x1fc0f8070837c1b40ce064830013208703c81a00b004e02080dc068030), (136,0x15406a01d00b805802a8110012005), (137,0x5401a00a004f01c00dc06002f0148080018008), (138,0x1fe0fd07883841ba0da06b03501980c905d82d015009e04e026410e07903801a00b004f02080dc068029), (139,0x2fc0fe07e83c41c00c905a82a414009904382000e0060027810406e018), (145,0xf105a02c406802e), (173,0xafa0ea07303901c00a203501980c806002100e804401c), (175,0x10007f03841be0da06c034019c09904b821c0fc04f), (178,0x1fa0f8070832418009904381e40e006002c0138082037), (179,0x10007f03841be0da06a034019c0cc06482d41580a804c821c0fc06802780e0060029), (185,0x3c41b00d40680330192097044021c108048), (191,0x3f81f00e106f836819c0c906002d413208704001fc0f206802c010406e030), (193,0x1fc0f807883841be0dd06a03381920c005a02a013809904381e40d005802080dc068029), (199,0x2000fe07083601ac0d005001f80be04f), (203,0x8003f41e80f307603841be0d706803241880bc04e026410e019), (206,0x2c983681760b40510278138034), (208,0x3f41e20ee07082c015a070), (210,0x12806b8324150099047021c0d003801b80c0052008), (211,0x3f81f00c906002a013208703f01e40d006102080f806e029)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85700098155c000e07e501708005c00960f1708e2801dc007604c707a0822a41c4a04ab0251812a41dde1063078d8353c010e10970040802d6238a02e103f28025c0152074b037182cf4015e0bd1057483c24077e00728057c073c052201bd0140806ac04da0c328054c471405c207e5004b809a417a609330052c3c241dc5008788e280b840fca00970365820241af606cf0040c3a3c1b1e0f0905e8400ee00ee000700018000411820013002583c5c238a0017017081f94012e000f0853821440eee085704328020c004206f5034181aac0de206970404835ec0df20447017c83a3c02960bd1057483c24077e003b025f812e41a9e00a5036b827ac02c202810043802041ca60037082281e3410ea003e8052c20240aae08c1025683924115a0da1008e814cc053a00938157809fa00770077000381f94000208c100098012c1e2e02e1000b8000c012e000f0041800840dea080906bd81be41d1e0ae901df82f441e12014b034b81bc40d56068308e28155c214e085103bb8215c1c4a0d8f036b8368413d60e3b00b0838a418e60c4c8010c0b840fca009703bb835fc227200b5001081eac0f72078905e88039401d20291074782c7c00760be90140809fc0d1a06a1039a820c418ad0083817081f94012e06bf0365835fc016a0809074881b3a00ef000700018000411820013002583c5c238a0017017081f940aae009700078429c10ae07090404835ec006a070d026383d0411520e8f06e783bbc0bfe0bd08025c005c000e02e103f2800040026055700018025c1182000f08538214410aa0853042b82194115e049d0601842641ae60eef05018392418d204c9001a80ea401060a17002581bd41af606f9022380fd405f200768025c00840095008388538003c0006001300038005c00020557084c82304093a0a03001a8300c099208af06348392410ae0eef06b980b840fca009704288215410a60865042f8218c15aa004b037a835ec0df20447003bc3d9c0821004b82788025c0fd600b507b48012a006b02e103f28025c0e1206eb06bd81fac016a0e9103864005e000e000100098155c1182085104298215c10ca08a3003b8005c10de04c707a083b7c11520e2502558128c092a0da104438353c0f3e0d930173811140a6208890174818740c7a0925042f8308c0c6a0352800bc000400260007003b80214006a006f00018003c214e0017004181bd2010b08a302258155c11820851043280fd405f20467087d812440c160451082e4020e0d5608570282829b410120697037881a0c0fe208a3017081f94012e0777042a8214c0df2026908c682f4c033e0291014580a6c053a0f090057802dc03860ae904e081f5c056a03bf004182dbc138e0a8b00c682edc223609968041c1f5c0f12113f001b8206c00fe0178800bc01dc00020007001a801bc0fe202e100098000c012e08c103bb835fc227200b5001081eac0f1a078905e88379c21f600e50074803ac052204c9017d80be405ee003b05f480a041c4a0093034681b8c0e6a0017012d8374200ef00010003800d400de000303f884714089602e100098155c012e10a7042b8219400ea118d06bf82f4c051206eb0784821bc098e08a9077980dac075a085f02138242a00eb0085017c81c3200df044b042882194115e049d02f58189c1f8a0cc2801ac228c08960007017081f940002001302ab8000c012e08c100078429c10a20853042b82194006a0f1703608079c092a0da1003781afc10de04c707a0822a4110e0e2502558128c0f3e0d93022281af41a9e049102988119c0c8209eb0148836e200df02e1004b835fc016a06cf05e88119c2225004784dd83e92006b044b02ab8230410a20865045781274177604e705018029410ae06d9037581fbc1afe070d02338373c1f49001582258230410a20865038481b2c075208af024e801ba000f000100098155c0006009704608003c214e0851042a8214c10ae0865000c83c5c0106000703a681c3c0d6e0e1103518292c0d1e073703c482a34148a0a43051f83504008e086f026383d0411520e250257812ac094604a907778418c1e3606e5084a8395c1a9e0b3d000a800d41a5603bf0054814c40716044501bc8221c0f820c2504ca801b60f460c188023c2154000e068f042981a8c151a008304288215c1c220789085381c3c001e074d000082304002600970001800641e2e0557043281bec0f4a00b5001082b6400ee0be90036801d409920219071281b940f32001500238311c01ae075b022380fd405f200e100898201c212a0e55025582bbc07de0ec703aa82a5c110200058002800fa01c307c103f1800fa01af0ad9014580394016a0737035b823041e2e0557004b809a413060c63014182b4401ae04ab05c3812641b42053304b980efc0eaa00e101248093c0fbe01d6806bc23041c4a06e5039b8292c0d6e074d078b8155c212a011303ef842b401ae0efb03e7834ac149a0acd05c38125409320da107874001e0002001302ab8230410a2085304328112c11460c7708518001c10de04c70454838941701000780008020c1c3e08c100098155c214610a700018003c012e00190225831dc19de08a30246828ac13520471042982154172a0165008a804a408ae0473078b81ddc10ae0007034181aac0de20697028281bdc0de606f90096c29b4001a0b6f0079c2a2c017f0b03053583d1c0ed1000d81348201408960097007981e6c01f210fb03f180034000a00be807cc214410ca02fb043083b7401f209f506964001e00020083070f823040026055708518429c0006000f004b8006408960c7706778228c091a0a2b04d4811c410a6085505ca80594022a0129022b83c5c10a2077703d2802d40042000706ba8386c100a0ad9003b82fa400da00750264808640f2607e70712840640f3a0113004a8096c04d206a1039a837ec164a082300fb8093c1ca1012982258230410a2086503c681e4402330173087d4001e01060021005a805940f4a10a700008000c0026000f004b800641c3e044b063b833bc000d) (ReplayFast.packedGroup 2 0xedd043080fe407ea10c7014080a440516029b001d8005c0306003f0094803840c320037078e8036c00fe004b80bb81d7a0077086504288230408960edd01fa8431c07f20861040581fd4012e0fc102f6818c421f60ff103894005e0daa017f03604004e10a208550432818340cce0057087d824940bb602f08003c000c012e000104608003c214e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3d5031d83f9a007708a30225821940752003f042f8285a006f02df038481bac0e1a020b03d2835841305001784618228c089607f5016f8025c1182085104328033c0026) (ReplayFast.packedGroup 0 0x1de124a05d90178400de08960851043283f040c1a003b001b8131c064e))))
def a22 : List (Nat × Nat) := [(2,0xd805a8280132096044015402a005), (3,0x3f41f00c9060026410e0790380160082037), (6,0x3841ac0d406803301920b504c821c0f205e02e01600ae055027813408203701800a4010005), (9,0xfe07883841be0da06a033819209c04c821c0e2049), (10,0x7e83c41c20ce064826410e0700308138068028), (11,0xfe07c03c41c20df06e835019c0cc064830013809904381e40e206802c010406e034), (16,0x1fe0f807003241800ae054026410e07903401840b004101b80c005e029), (26,0x1fe0f807003381920c005a02b813208703c81a00c2058028010406e034), (27,0x1fe0f807883841ac0d406703301920bb054826410e07903881a00bc05802080dc068028), (29,0xf1070832416a0a904c821c050018), (35,0x17807f83781ae0c904c821c10007903401600ac038), (37,0x15607f03580fc07602f016008c016), (54,0xc9857d06d828809e04101e80b404400f), (55,0x1fa0f1070832415209904381c00c2029), (58,0x1fe0fd07c03841920c005a02a01320870308158070034), (59,0x3c41c20d406482d015209c04c825812408804201c4052018), (65,0x1fe0f807003381920c005702a013208703c81a00c205802080dc060028), (66,0x1fe0fd07883841ae0c905a826410e061), (67,0x8003fc1f40f8077038019c0c906002a013208703c81a00c205802080dc060028), (73,0x2f00fd07c02000fa079034016007a038), (82,0x2000ff07d03b80fc06102f815c08203f), (84,0x8003fc1f40f8077038018007903401840b0057028010406e030), (87,0x28210007f83e81f00e005782000fc07903401840b005002780e006e020), (90,0x10007f83f41f40f807a03cc1dc0e4070035819c0c005a82bc1580a804c821c0f206803081600a004101b80d0060029), (95,0x16f8b260da05d82b814409e04e010805c022), (112,0x36016a09904b0220082021), (121,0x5be2b483681760ae051027813809202100b8044012), (124,0x6c03581a80d0066032413209704381e40ec05e02c015c0aa05002780a4010005), (140,0x1e20e106c03501a00cc06482d41320880438210090018), (148,0x1e20e106a03301920b504c821c052009), (150,0x5e807083681ac0d406803301920bb05a82b814409e04e026412408a04381e40bc05c02c015c0aa04f026810808203701800b80520220090028010006)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x1de10de0da4801bc112c10a20855042982194115e003702f6818a41d920cc301d48218400ed
def a23 : List (Nat × Nat) := [(27,0x1fe0f807883841ac0d406703301920bb054827013208703c81c40d005e02c010406e034), (59,0x7f83c417c0b005782a810e02e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val) < 2290 ∧ newAt (outRef (0+i.val)) = (0+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val) < 2290 ∧ newAt (outRef (64+i.val)) = (64+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val) < 2290 ∧ newAt (outRef (128+i.val)) = (128+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val) < 2290 ∧ newAt (outRef (192+i.val)) = (192+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val) < 2290 ∧ newAt (outRef (256+i.val)) = (256+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val) < 2290 ∧ newAt (outRef (320+i.val)) = (320+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 23, outRef (384+i.val) < 2290 ∧ newAt (outRef (384+i.val)) = (384+i.val) := by
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeEq (i : Nat) (hi : i < 407) : outRef (i) < 2290 ∧ newAt (outRef (i)) = (i) := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val) < 407 → wantedMask (newAt (0+i.val)) = get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val) < 407 → wantedMask (newAt (64+i.val)) = get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val) < 407 → wantedMask (newAt (128+i.val)) = get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val) < 407 → wantedMask (newAt (192+i.val)) = get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val) < 407 → wantedMask (newAt (256+i.val)) = get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val) < 407 → wantedMask (newAt (320+i.val)) = get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val) < 407 → wantedMask (newAt (384+i.val)) = get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val) < 407 → wantedMask (newAt (448+i.val)) = get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val) < 407 → wantedMask (newAt (512+i.val)) = get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val) < 407 → wantedMask (newAt (576+i.val)) = get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val) < 407 → wantedMask (newAt (640+i.val)) = get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val) < 407 → wantedMask (newAt (704+i.val)) = get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val) < 407 → wantedMask (newAt (768+i.val)) = get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val) < 407 → wantedMask (newAt (832+i.val)) = get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val) < 407 → wantedMask (newAt (896+i.val)) = get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val) < 407 → wantedMask (newAt (960+i.val)) = get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val) < 407 → wantedMask (newAt (1024+i.val)) = get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val) < 407 → wantedMask (newAt (1088+i.val)) = get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val) < 407 → wantedMask (newAt (1152+i.val)) = get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val) < 407 → wantedMask (newAt (1216+i.val)) = get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val) < 407 → wantedMask (newAt (1280+i.val)) = get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val) < 407 → wantedMask (newAt (1344+i.val)) = get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val) < 407 → wantedMask (newAt (1408+i.val)) = get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val) < 407 → wantedMask (newAt (1472+i.val)) = get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val) < 407 → wantedMask (newAt (1536+i.val)) = get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val) < 407 → wantedMask (newAt (1600+i.val)) = get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val) < 407 → wantedMask (newAt (1664+i.val)) = get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val) < 407 → wantedMask (newAt (1728+i.val)) = get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val) < 407 → wantedMask (newAt (1792+i.val)) = get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val) < 407 → wantedMask (newAt (1856+i.val)) = get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val) < 407 → wantedMask (newAt (1920+i.val)) = get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val) < 407 → wantedMask (newAt (1984+i.val)) = get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val) < 407 → wantedMask (newAt (2048+i.val)) = get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val) < 407 → wantedMask (newAt (2112+i.val)) = get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val) < 407 → wantedMask (newAt (2176+i.val)) = get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 50, newAt (2240+i.val) < 407 → wantedMask (newAt (2240+i.val)) = get4 s24 (2240+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i < 2290) : newAt (i) < 407 → wantedMask (newAt (i)) = get4 s24 (i) := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi
  by_cases he : i < 7966
  · exact h i he
  · have good := allReplay (seedInit f h)
    have q : i-7966 < 407 := by omega
    have rr := routeEq (i-7966) q
    have ne := newEq _ rr.1 (by rw [rr.2]; exact q)
    rw [rr.2] at ne
    change Replay.Sat f ((Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue) (i))
    rw [show i = 7966+(i-7966) by omega]
    change Replay.Sat f (wantedMask (i-7966))
    rw [ne]
    exact good _
